import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27003 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134999476013858856) (lf 90117) (lf 90117)) (node (lf 3288670225) (lf 8781325797102559870990) (lf 3288670225) (lf 3288670225)) (lf 1794139) (lf 3211543)) (node (node (lf 25840603766799) (lf 954863187500105782) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 9076843001849941131286) (lf 1531963) (lf 1531963)) (lf 16040960235) (lf 3162439)) (node (node (lf 10330573028832560988168) (lf 1117010366271782998) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 130855977467986) (lf 565315) (lf 565315)) (lf 66528305913909) (lf 3309943)) (node (node (lf 19730382888) (lf 8559964864919107715080) (lf 19730382888) (lf 19730382888)) (lf 16040714439) (lf 9372081034554964132026) (lf 1144003925751349272))) (node (node (node (lf 9740061028098951421956) (lf 963877534184423468) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 20535754804) (lf 8781532962685419290638) (lf 20535754804) (lf 20535754804)) (lf 6241820701) (lf 3359007)) (node (node (lf 113811198828687) (lf 981891933633462330) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074925) (lf 107763145932836) (lf 4094074925) (lf 4094074925)) (lf 132507057627309) (lf 3277139)) (node (node (lf 120407194837147) (lf 7600743184681767469072) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561655931074) (lf 137452107808836) (lf 116561655931074) (lf 116561655931074)) (lf 69827109511255) (lf 3539325)) (node (node (lf 97318121808009) (lf 115457848393736) (lf 97318121808009) (lf 97318121808009)) (lf 50033618231379) (lf 139104597409980) (lf 963859940924637212))) (node (node (node (lf 1812045835) (lf 927837191689322542) (lf 1812045835) (lf 1812045835)) (node (lf 466999) (lf 9076897040647423164430) (lf 466999) (lf 466999)) (lf 729169) (lf 3326247)) (node (node (lf 792713258540826760) (lf 1135017070347386952) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564735) (lf 115459727441956) (lf 1564735) (lf 1564735)) (lf 13503584176538449985582) (lf 3490145)) (node (node (lf 103914386186381) (lf 7896107270340352737310) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333745223) (lf 135255500439656) (lf 57730333745223) (lf 57730333745223)) (lf 1144050661371592886) (lf 810737552788455440)) (node (node (lf 11068532865974057410572) (lf 9076842994153359736840) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 134704470319301) (lf 17114783935) (lf 900827138461597726))) (node (node (node (lf 81000834017453136196747268) (lf 954862087988478004) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8120639543) (lf 7305793441184017317910) (lf 8120639543) (lf 8120639543)) (lf 1621361844068098088) (lf 3424565)) (node (node (lf 47832447000599) (lf 1117005968225271886) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 135253084520516) (lf 12819292319) (lf 12819292319)) (lf 132507192074417) (lf 3211631)) (node (node (lf 10671546511) (lf 7305541231908302716936) (lf 10671546511) (lf 10671546511)) (lf 59929625468997) (lf 69827377979483) (lf 756694357796782104)) (node (node (lf 7449485359) (lf 130851279847436) (lf 7449485359) (lf 7449485359)) (lf 118211661586583) (lf 3482023) (lf 819747502097350696)))) (node (node (node (node (lf 13020446858) (lf 810742501865848876) (lf 13020446858) (lf 13020446858)) (node (lf 11879702697) (lf 7748371179367729233934) (lf 11879702697) (lf 11879702697)) (lf 1558312547454246938) (lf 3375385)) (node (node (lf 43432789794827) (lf 981884785264377910) (lf 43432789794827) (lf 43432789794827)) (node (lf 11585104751533025091610) (lf 90170288537626) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 68726792478797) (lf 3293511)) (node (node (lf 101165338640520) (lf 1080983768276009050) (lf 101165338640520) (lf 101165338640520)) (node (lf 1630403) (lf 130857453863016) (lf 1630403) (lf 1630403)) (lf 1675405039931916340) (lf 3506553)) (node (node (lf 3288670245) (lf 9224047651573859532808) (lf 3288670245) (lf 3288670245)) (lf 130855776862350) (lf 68727732084845) (lf 783715955829489692))) (node (node (node (lf 92919001391241) (lf 1116987276527599660) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825639461) (lf 127552879132686) (lf 3825639461) (lf 3825639461)) (lf 1794263) (lf 3490079)) (node (node (lf 927837191354318991) (lf 1144016570873266234) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 127554355527716) (lf 8389107757) (lf 8389107757)) (lf 1080994218401956012) (lf 3424597)) (node (node (lf 837756402579759242) (lf 7895918115857467949080) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1468216364308684866) (lf 127556637229126) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1684415537923153974) (lf 3441023)) (node (node (lf 128104447385737) (lf 135249057988616) (lf 128104447385737) (lf 128104447385737)) (lf 133605092925651) (lf 14093884496544902529086) (lf 1116982328255512604))) (node (node (node (lf 10403029131) (lf 981891932828155950) (lf 10403029131) (lf 10403029131)) (node (lf 7986405399) (lf 90170020102166) (lf 7986405399) (lf 7986405399)) (lf 1925315) (lf 3506473)) (node (node (lf 96766755176584) (lf 954875282128011340) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341883) (lf 137449960325156) (lf 8523341883) (lf 8523341883)) (lf 1144046262788374734) (lf 3195235)) (node (node (lf 17044242358287) (lf 7379508373079091216430) (lf 17044242358287) (lf 17044242358287)) (node (lf 99135754527527676485877768) (lf 134156391448686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13872496543863466164280) (lf 900827137522073616)) (node (node (lf 130304007577741) (lf 82472767504396) (lf 130304007577741) (lf 130304007577741)) (lf 134154714497220) (lf 3187075) (lf 963859941058854942))) (node (node (node (lf 95118293049483) (lf 981891933230809140) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639513) (lf 8781541974282720559126) (lf 8120639513) (lf 8120639513)) (lf 136905372803241) (lf 3375425)) (node (node (lf 1252047979033116695) (lf 963886879429279828) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 129755660517446) (lf 17114325151) (lf 17114325151)) (lf 132507124957360) (lf 3441009)) (node (node (lf 29140078370853) (lf 6051171642093026263048) (lf 29140078370853) (lf 29140078370853)) (lf 100344827939109294114897932) (lf 69827243499579) (lf 810737553325326360)) (node (node (lf 131404458745999) (lf 115458116829196) (lf 131404458745999) (lf 131404458745999)) (lf 16577650839) (lf 3211529) (lf 900812295390167080)))) (node (node (node (node (lf 2483134469) (lf 900827139401121836) (lf 2483134469) (lf 2483134469)) (node (lf 11879686289) (lf 108861181181966) (lf 11879686289) (lf 11879686289)) (lf 138003407855771) (lf 3490073)) (node (node (lf 9961593097067841052682) (lf 1135007172595253302) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 137451705696443) (lf 1261594) (lf 137451705696443) (lf 137451705696443)) (lf 68727060930605) (lf 3391821)) (node (node (lf 32437673615371) (lf 1135039058432458864) (lf 32437673615371) (lf 32437673615371)) (node (lf 46734143692805) (lf 130857722298476) (lf 46734143692805) (lf 46734143692805)) (lf 139104933028021) (lf 3277179)) (node (node (lf 3288670217) (lf 7231862342004387381256) (lf 3288670217) (lf 3288670217)) (lf 5436465169) (lf 14020088509751603462204) (lf 878301993364799516))) (node (node (node (lf 92369178460297) (lf 810743601377476654) (lf 92369178460297) (lf 92369178460297)) (node (lf 11363716799950966136868) (lf 135249460641806) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1761487) (lf 3260709)) (node (node (lf 10035244958226898321416) (lf 954873083104755784) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12685107357) (lf 137449960325156) (lf 12685107357) (lf 12685107357)) (lf 62129856929871) (lf 3391835)) (node (node (lf 981886983952621706) (lf 7896134288639582126104) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117661167575234) (lf 137452242026566) (lf 117661167575234) (lf 117661167575234)) (lf 140204444672215) (lf 94568939282476)) (node (node (lf 1044936280432255140) (lf 9224263824355973709832) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 1089990970954113218) (lf 140204578889967) (lf 774708756708950046))) (node (node (node (lf 24740152582155) (lf 1144009973803499566) (lf 24740152582155) (lf 24740152582155)) (node (lf 104465954168982) (lf 108861718052886) (lf 104465954168982) (lf 104465954168982)) (lf 1597603) (lf 3457325)) (node (node (lf 14295670941) (lf 981896882039767116) (lf 14295670941) (lf 14295670941)) (node (lf 4228243487) (lf 9076843009546522525732) (lf 4228243487) (lf 4228243487)) (lf 1974385) (lf 3342691)) (node (node (lf 1288063580368977934) (lf 7896107282434980642868) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 128106595131529) (lf 137455329034356) (lf 128106595131529) (lf 128106595131529)) (lf 136905775554745) (lf 954852740864573456)) (node (node (lf 130304812884109) (lf 90169349013516) (lf 130304812884109) (lf 130304812884109)) (lf 65426781003799) (lf 3252619) (lf 1116982328389730334))) (node (node (node (lf 112711552868493) (lf 1144013272338382900) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622839) (lf 130851950936086) (lf 16711622839) (lf 16711622839)) (lf 136355549880488) (lf 3506497)) (node (node (lf 100066162573463) (lf 1080980469741125716) (lf 100066162573463) (lf 100066162573463)) (node (lf 1441185969646010416) (lf 1900648) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 16443662547) (lf 3539313)) (node (node (lf 1315079681179164676) (lf 8781289765007005958152) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 15839371404) (lf 140204713140443) (lf 900809545872900120)) (node (node (lf 130854635823246) (lf 135249326424076) (lf 130854635823246) (lf 130854635823246)) (lf 5973401673) (lf 3178765) (lf 927833893154439208)))) (node (node (node (node (lf 22541666230281) (lf 927848737165393964) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 130851414065166) (lf 16174686353) (lf 16174686353)) (lf 8389369947) (lf 3326235)) (node (node (lf 113809185431691) (lf 918836589504331834) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094124085) (lf 107762474844186) (lf 4094124085) (lf 4094124085)) (lf 139104396091627) (lf 3408207)) (node (node (lf 10404369013426366930954) (lf 1144050655733727352) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11953868503918561476612) (lf 137454926381166) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1117027414004367540) (lf 3416479)) (node (node (lf 7046766601) (lf 9076536749378697986056) (lf 7046766601) (lf 7046766601)) (lf 7583965257) (lf 139104664527037) (lf 918823944650850332))) (node (node (node (lf 900812294652559497) (lf 900815593925050414) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 9224317870850037137422) (lf 16443220149) (lf 16443220149)) (lf 1695903) (lf 3211559)) (node (node (lf 79724190736521) (lf 981894680869027912) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091061) (lf 8560181053094384680996) (lf 16980091061) (lf 16980091061)) (lf 69826438324271) (lf 3375457)) (node (node (lf 10478164998020038606860) (lf 6715398556030482104350) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933166964805) (lf 134154512400466) (lf 48933166964805) (lf 48933166964805)) (lf 140204310192311) (lf 734173610343907344)) (node (node (lf 1417261) (lf 134149546344456) (lf 1417261) (lf 1417261)) (lf 64327135158341) (lf 140204578824383) (lf 819744752982736926))) (node (node (node (lf 42333143965709) (lf 900827139937992756) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252682399894) (lf 130851950936086) (lf 135252682399894) (lf 135252682399894)) (lf 66528037642281) (lf 3277107)) (node (node (lf 14228553884) (lf 1144026466477916236) (lf 14228553884) (lf 14228553884)) (node (lf 12819325103) (lf 115461874925636) (lf 12819325103) (lf 12819325103)) (lf 13577312605488242360368) (lf 3342697)) (node (node (lf 105014032031887) (lf 9298113888429124780108) (lf 105014032031887) (lf 105014032031887)) (node (lf 127556839325832) (lf 9076870068527682142312) (lf 127556839325832) (lf 127556839325832)) (lf 136905708437688) (lf 1134996725959720976)) (node (node (lf 1062952877965025420) (lf 108861046964236) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14430134471) (lf 3326211) (lf 783718705078321192))) (node (node (node (lf 918828891648401546) (lf 900827140072210486) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416524441) (lf 8781596017478249103382) (lf 12416524441) (lf 12416524441)) (lf 7449976939) (lf 3195205)) (node (node (lf 117659959279767) (lf 1135023667417153620) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548473) (lf 2015350) (lf 1548473) (lf 1548473)) (lf 1126035163149394130) (lf 3342709)) (node (node (lf 98967322140834) (lf 82472499068936) (lf 98967322140834) (lf 98967322140834)) (lf 61028197523471) (lf 138004481663163) (lf 963859940656201752)) (node (node (lf 7583703087) (lf 8781713105571002810380) (lf 7583703087) (lf 7583703087)) (lf 8120901717) (lf 3375377) (lf 981877088682983464))))) (node (node (node (node (node (lf 141841429250052) (lf 1144006675268616232) (lf 141841429250052) (lf 141841429250052)) (node (lf 7583703081) (lf 84671925010446) (lf 7583703081) (lf 7583703081)) (lf 51133398278171) (lf 3277079)) (node (node (lf 43432789811215) (lf 954870335600754742) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124059) (lf 9224434968838395494422) (lf 4094124059) (lf 4094124059)) (lf 16846266603) (lf 3211591)) (node (node (lf 1261056277933662216) (lf 1135024764781297750) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 581699) (lf 134154512400466) (lf 581699) (lf 581699)) (lf 68727329169461) (lf 3342711)) (node (node (lf 19730448424) (lf 8781325793804024987656) (lf 19730448424) (lf 19730448424)) (lf 13893165199) (lf 9298289549712696230074) (lf 734173611149213724))) (node (node (node (lf 9740205143287027277828) (lf 981879287706239020) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 20535787572) (lf 7748524301755060109326) (lf 20535787572) (lf 20535787572)) (lf 8389369933) (lf 3408159)) (node (node (lf 783713206245908618) (lf 1080966176089964602) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094074909) (lf 108862657576996) (lf 4094074909) (lf 4094074909)) (lf 139104127393965) (lf 3293523)) (node (node (lf 120407060603019) (lf 7895891089861657165840) (lf 120407060603019) (lf 120407060603019)) (node (lf 116561924366530) (lf 8707908145663846449220) (lf 116561924366530) (lf 116561924366530)) (lf 69827109511223) (lf 3359103)) (node (node (lf 128104984289445) (lf 127552476479496) (lf 128104984289445) (lf 128104984289445)) (lf 1522263958689046594) (lf 2089087) (lf 963877533110681628))) (node (node (node (lf 1812062219) (lf 954858789453594670) (lf 1812062219) (lf 1812062219)) (node (lf 516151) (lf 84672461881366) (lf 516151) (lf 516151)) (lf 193520221225040) (lf 3408169)) (node (node (lf 79724123619464) (lf 1144024267454660680) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228341815) (lf 127554355527716) (lf 4228341815) (lf 4228341815)) (lf 132507192090831) (lf 3514795)) (node (node (lf 12684861581) (lf 7822338313941447966760) (lf 12684861581) (lf 12684861581)) (node (lf 57729259986953) (lf 137454523727976) (lf 57729259986953) (lf 57729259986953)) (lf 1144050111280234678) (lf 819744752043212816)) (node (node (lf 90673421238059478307602444) (lf 9003083039456151584776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14295916741) (lf 17114718399) (lf 918823944785068062))) (node (node (node (lf 86321394720907) (lf 954870335466537012) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825639465) (lf 107762206408726) (lf 3825639465) (lf 3825639465)) (lf 1621357445551554600) (lf 3359035)) (node (node (lf 47832447049751) (lf 1135020366734786638) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 137452107808836) (lf 17114325175) (lf 17114325175)) (lf 132507057856689) (lf 3244399)) (node (node (lf 12819095695) (lf 76974940848136) (lf 12819095695) (lf 12819095695)) (lf 59928551661581) (lf 69827377979451) (lf 878294296514854936)) (node (node (lf 4228243471) (lf 134149814779916) (lf 4228243471) (lf 4228243471)) (lf 135804116164759) (lf 3514795) (lf 878301994170105896)))) (node (node (node (node (lf 872488965) (lf 819749701120606252) (lf 872488965) (lf 872488965)) (node (lf 11879702673) (lf 8560027918612425900046) (lf 11879702673) (lf 11879702673)) (lf 16846119123) (lf 3408153)) (node (node (lf 43433863536651) (lf 981891933365026870) (lf 43433863536651) (lf 43433863536651)) (node (lf 138001394393243) (lf 90170288537626) (lf 138001394393243) (lf 138001394393243)) (lf 68726792478765) (lf 3342663)) (node (node (lf 1269787) (lf 1144034163059310682) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 134155988795496) (lf 1728707) (lf 1728707)) (lf 1675407238955171892) (lf 3187075)) (node (node (lf 3825541157) (lf 84671522357256) (lf 3825541157) (lf 3825541157)) (lf 5436465229) (lf 14020088513050675347548) (lf 878297595318222876))) (node (node (node (lf 110511187435657) (lf 1135001675037114412) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094074917) (lf 129751902421006) (lf 4094074917) (lf 4094074917)) (lf 1794255) (lf 3522847)) (node (node (lf 927837191354310794) (lf 918844286085726280) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107741) (lf 130852890460196) (lf 8389107741) (lf 8389107741)) (lf 1135037413930401964) (lf 3359063)) (node (node (lf 981871590655615114) (lf 7895981166252251250712) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1468220762355195970) (lf 130855172161606) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1684412239320891446) (lf 3473791)) (node (node (lf 128104984289417) (lf 137448081276936) (lf 128104984289417) (lf 128104984289417)) (lf 981902380739748034) (lf 1720444884832141374) (lf 1134996726765027356))) (node (node (node (lf 10403045515) (lf 1080959579020197934) (lf 10403045515) (lf 10403045515)) (node (lf 7986405399) (lf 8781388851895389683734) (lf 7986405399) (lf 7986405399)) (lf 1925283) (lf 3522857)) (node (node (lf 12147990681) (lf 963882481382768716) (lf 12147990681) (lf 12147990681)) (node (lf 4228309039) (lf 8781596025174830497828) (lf 4228309039) (lf 4228309039)) (lf 1144046262788374702) (lf 3228003)) (node (node (lf 1288046537603203086) (lf 6863008549512073887796) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 128106595147973) (lf 135255903092846) (lf 128106595147973) (lf 128106595147973)) (lf 13872496543863466033208) (lf 918823943845543952)) (node (node (lf 103915460010125) (lf 9076473701182937939980) (lf 103915460010125) (lf 103915460010125)) (lf 1761367) (lf 3195139) (lf 981874339568369694))) (node (node (node (lf 112710479093899) (lf 1080962877555081268) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639157) (lf 9076689879462610255894) (lf 12416639157) (lf 12416639157)) (lf 132506789159081) (lf 3408193)) (node (node (lf 100615985504407) (lf 963886881576763476) (lf 100615985504407) (lf 100615985504407)) (node (lf 9371806279240076607646) (lf 135253218738246) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 132506990739632) (lf 3457393)) (node (node (lf 24741763391493) (lf 78074452492296) (lf 24741763391493) (lf 24741763391493)) (lf 130305886822541) (lf 67627146502203) (lf 819744752580083736)) (node (node (lf 104465417232526) (lf 129751768203276) (lf 104465417232526) (lf 104465417232526)) (lf 135804116066455) (lf 3293449) (lf 900827139132686376)))) (node (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 1163278) (lf 16174686381) (lf 16174686381)) (lf 137453652033690) (lf 3522841)) (node (node (lf 9961593105863934074890) (lf 1144014371850010678) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 137451571470490) (lf 115459056353306) (lf 137451571470490) (lf 137451571470490)) (lf 62129722466349) (lf 3457357)) (node (node (lf 50029859659787) (lf 1135039060579942512) (lf 50029859659787) (lf 50029859659787)) (node (lf 11953868503918762827842) (lf 135255768875116) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 139104664330421) (lf 3342715)) (node (node (lf 7046832169) (lf 7305649318299359805448) (lf 7046832169) (lf 7046832169)) (lf 5436448841) (lf 139105067245805) (lf 837759151358033948))) (node (node (node (lf 109961364504713) (lf 819750800632234030) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622757) (lf 137448483930126) (lf 12416622757) (lf 12416622757)) (lf 2089175) (lf 3309861)) (node (node (lf 10035389090457605750796) (lf 954873085252239432) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16980091067) (lf 7305793448880598712356) (lf 16980091067) (lf 16980091067)) (lf 69826572574799) (lf 3440987)) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 117661570228418) (lf 9224317901636362715206) (lf 117661570228418) (lf 117661570228418)) (lf 140204444672183) (lf 98966985793588)) (node (node (lf 1044931881915941000) (lf 127552476479496) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1744981) (lf 17114816759) (lf 783715955963707422))) (node (node (node (lf 42332338626571) (lf 819754099167117364) (lf 42332338626571) (lf 42332338626571)) (node (lf 135252682408119) (lf 1228822) (lf 135252682408119) (lf 135252682408119)) (lf 133056612024482) (lf 3522861)) (node (node (lf 12080873624) (lf 1080976071694614604) (lf 12080873624) (lf 12080873624)) (node (lf 8523341871) (lf 9003083054849314373668) (lf 8523341871) (lf 8523341871)) (lf 62129856946281) (lf 3178857)) (node (node (lf 87421577519247) (lf 9371783759039157452854) (lf 87421577519247) (lf 87421577519247)) (node (lf 127556839325892) (lf 137455463252086) (lf 127556839325892) (lf 127556839325892)) (lf 136905775456441) (lf 963859940119330832)) (node (node (lf 846773498580074636) (lf 8707601870102859120652) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426780905495) (lf 3260675) (lf 1134996726899245086))) (node (node (node (lf 112711552966797) (lf 1144021519816441908) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 134150485868566) (lf 12416622761) (lf 12416622761)) (lf 131957033337000) (lf 3522881)) (node (node (lf 117658348617879) (lf 1080980471888609364) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564861) (lf 1933420) (lf 1564861) (lf 1564861)) (lf 16846348531) (lf 3178869)) (node (node (lf 1315079681447600132) (lf 9002650693891923230728) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 129756131000460) (lf 140204713140411) (lf 918823944382414872)) (node (node (lf 1450033) (lf 137448349712396) (lf 1450033) (lf 1450033)) (lf 8120901719) (lf 3293453) (lf 954855490918711336)))) (node (node (node (node (lf 40133852274697) (lf 954857689941966892) (lf 40133852274697) (lf 40133852274697)) (node (lf 8855234388183685070992) (lf 134149948997646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241869853) (lf 3375389)) (node (node (lf 96217938927759) (lf 927843788759089210) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 108861986488346) (lf 4094124077) (lf 4094124077)) (lf 139104127639757) (lf 3457359)) (node (node (lf 10404369013426501148682) (lf 1144052854756982908) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117111747322053) (lf 135256305746036) (lf 117111747322053) (lf 117111747322053)) (lf 1135041812513849524) (lf 3441021)) (node (node (lf 57727112224777) (lf 107761266884616) (lf 57727112224777) (lf 57727112224777)) (lf 5436416017) (lf 1139548161054703804) (lf 927831143905607708))) (node (node (node (lf 900812294652559497) (lf 900827139535339566) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443154597) (lf 8781695092272004923406) (lf 16443154597) (lf 16443154597)) (lf 2089119) (lf 3227943)) (node (node (lf 97316511015053) (lf 1080973872671359048) (lf 97316511015053) (lf 97316511015053)) (node (lf 12684992669) (lf 8781541981979301953572) (lf 12684992669) (lf 12684992669)) (lf 61030076637231) (lf 3408225)) (node (node (lf 1279072875734867980) (lf 7379517371482252951582) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 57729259987013) (lf 135254024044626) (lf 57729259987013) (lf 57729259987013)) (lf 1144050661371822294) (lf 756694357259911184)) (node (node (lf 26941055082509) (lf 137448081276936) (lf 26941055082509) (lf 26941055082509)) (lf 12544308438262711230546) (lf 17114816703) (lf 837759151492251678))) (node (node (node (lf 42334217707533) (lf 918833290969448500) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 134150485868566) (lf 1515577) (lf 1515577)) (lf 62129453998121) (lf 3309875)) (node (node (lf 1237015) (lf 954876383787122766) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 127556503011396) (lf 12819325087) (lf 12819325087)) (lf 13577312604388730732592) (lf 3457387)) (node (node (lf 10671579279) (lf 6051162634893771505672) (lf 10671579279) (lf 10671579279)) (node (lf 127556839309448) (lf 9076897093423981297774) (lf 127556839309448) (lf 127556839309448)) (lf 136905708339384) (lf 1135014318145765392)) (node (node (lf 1062952877763625100) (lf 1146892) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16577650899) (lf 3350935) (lf 878297596123529256))) (node (node (node (lf 918828892453707914) (lf 918834390481076278) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16711622825) (lf 9076743922658138800150) (lf 16711622825) (lf 16711622825)) (lf 8255283307) (lf 3260741)) (node (node (lf 1253401) (lf 1144030864524427348) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 2048122) (lf 1548465) (lf 1548465)) (lf 2007157) (lf 3211639)) (node (node (lf 98967590576290) (lf 7305586267904576503816) (lf 98967590576290) (lf 98967590576290)) (lf 1504246261309030414) (lf 9372081034555501134042) (lf 981874339165716504)) (node (node (lf 3288703017) (lf 9076897039547911536652) (lf 3288703017) (lf 3288703017)) (lf 5973385241) (lf 3440913) (lf 981891932425502760))))) (node (node (node (node (node (lf 1335435) (lf 1144021519011135528) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 90169483231246) (lf 7583703057) (lf 7583703057)) (lf 67626072694811) (lf 3293463)) (node (node (lf 43433863553039) (lf 963870386754863158) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254906427) (lf 9076897045045469675542) (lf 8254906427) (lf 8254906427)) (lf 16846282987) (lf 3227975)) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 680003) (lf 135254024044626) (lf 680003) (lf 680003)) (lf 1675407239156768852) (lf 3424633)) (node (node (lf 19730448430) (lf 9002686722688942260232) (lf 19730448430) (lf 19730448430)) (lf 131405532684431) (lf 9372076526007534436538) (lf 878288799225069596))) (node (node (node (lf 9740205152083120300036) (lf 981891932693938220) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 20535787574) (lf 9076689875064563744782) (lf 20535787574) (lf 20535787574)) (lf 6241755165) (lf 3440927)) (node (node (lf 927828394321764490) (lf 1116994973108994106) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107765) (lf 1343524) (lf 8389107765) (lf 8389107765)) (lf 1135039063399416012) (lf 3342675)) (node (node (lf 120409073885339) (lf 6420178589958019465240) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 8781695121958818873412) (lf 1630279) (lf 1630279)) (lf 66528440148023) (lf 3383707)) (node (node (lf 101716168319113) (lf 130851011411976) (lf 101716168319113) (lf 101716168319113)) (lf 1522266157712302146) (lf 69827243729007) (lf 1080953531236483100))) (node (node (node (lf 1197971795471335435) (lf 963865988708352046) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 450583) (lf 9076491721079005593622) (lf 450583) (lf 450583)) (lf 23757406274) (lf 3424553)) (node (node (lf 96766755192972) (lf 1144024269602144328) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341807) (lf 130852890460196) (lf 4228341807) (lf 4228341807)) (lf 140203907735727) (lf 3539297)) (node (node (lf 103364630364300) (lf 8043699242826365239336) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729259970569) (lf 134156257230956) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 837759150552727568)) (node (node (lf 97318390243469) (lf 78074720927756) (lf 97318390243469) (lf 97318390243469)) (lf 16443416787) (lf 1148555360443678910) (lf 927831144039825438))) (node (node (node (lf 95117487743115) (lf 963869287243235380) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639541) (lf 108861718052886) (lf 8120639541) (lf 8120639541)) (lf 1621361843598065704) (lf 3506491)) (node (node (lf 1252030385236410391) (lf 1135020368882270286) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819226783) (lf 1622086) (lf 12819226783) (lf 12819226783)) (lf 132507124990184) (lf 3285391)) (node (node (lf 1351843) (lf 8707493781512778776584) (lf 1351843) (lf 1351843)) (lf 12249124504285802504260) (lf 68727732002875) (lf 774708756306296856)) (node (node (lf 7449468943) (lf 135249326424076) (lf 7449468943) (lf 7449468943)) (lf 16577650887) (lf 3547567) (lf 837761900606865448)))) (node (node (node (node (lf 2483101701) (lf 837764099630121004) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 8781388847497343172622) (lf 16174686383) (lf 16174686383)) (lf 14698569883) (lf 3424537)) (node (node (lf 43433863667727) (lf 1080963977066709046) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001528610971) (lf 107762474844186) (lf 138001528610971) (lf 138001528610971)) (lf 59930564993069) (lf 3424585)) (node (node (lf 32437673631771) (lf 1144034165206794330) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 135255500439656) (lf 1613893) (lf 1613893)) (lf 139104933028083) (lf 3219847)) (node (node (lf 2751766537) (lf 8559982879317617229832) (lf 2751766537) (lf 2751766537)) (lf 5436465225) (lf 14020088513050675216444) (lf 810737553593761820))) (node (node (node (lf 110512261177481) (lf 1144008874291871788) (lf 110512261177481) (lf 110512261177481)) (node (lf 7852236853) (lf 130851414065166) (lf 7852236853) (lf 7852236853)) (lf 2089179) (lf 3178789)) (node (node (lf 1187857) (lf 918844288233209928) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 134151425392676) (lf 12685107381) (lf 12685107381)) (lf 1135039063399170220) (lf 3424599)) (node (node (lf 981886983952629915) (lf 7600842268271616311320) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468220762757849154) (lf 134153707094086) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1684415537855774774) (lf 3506559)) (node (node (lf 128105521160329) (lf 107761266884616) (lf 128105521160329) (lf 128105521160329)) (lf 1089988771796639938) (lf 1720444884832075838) (lf 1144003926019784732))) (node (node (node (lf 84671925944459) (lf 1116988376039227438) (lf 84671925944459) (lf 84671925944459)) (node (lf 135802102669463) (lf 9076536757075279380502) (lf 135802102669463) (lf 135802102669463)) (lf 1990851) (lf 3375405)) (node (node (lf 14295474329) (lf 963882483530252364) (lf 14295474329) (lf 14295474329)) (node (lf 4228309023) (lf 9076743930354720194596) (lf 4228309023) (lf 4228309023)) (lf 1080995317913600174) (lf 3260771)) (node (node (lf 1288063580369010710) (lf 9371765743541136310324) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 110514274869385) (lf 137454926381166) (lf 110514274869385) (lf 110514274869385)) (lf 13872496543862660726840) (lf 918841536031588368)) (node (node (lf 130304812884133) (lf 90169349013516) (lf 130304812884133) (lf 130304812884133)) (lf 65426781003847) (lf 3219847) (lf 981891931754414110))) (node (node (node (lf 95118293082253) (lf 1116991674574110772) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639145) (lf 9224263832052555104278) (lf 12416639145) (lf 12416639145)) (lf 136904835670185) (lf 3440961)) (node (node (lf 118208171548823) (lf 981901277938794580) (lf 118208171548823) (lf 118208171548823)) (node (lf 516145) (lf 137452242026566) (lf 516145) (lf 516145)) (lf 16577896691) (lf 3482023)) (node (node (lf 29139809902597) (lf 78074452492296) (lf 29139809902597) (lf 29139809902597)) (lf 15839371460) (lf 13946297033705294348346) (lf 837759151089598488)) (node (node (lf 130854635831471) (lf 130851279847436) (lf 130854635831471) (lf 130854635831471)) (lf 1108003719927611542) (lf 3326217) (lf 918826693899681832)))) (node (node (node (node (lf 4630814725) (lf 918841537910636588) (lf 4630814725) (lf 4630814725)) (node (lf 11879653521) (lf 115458251046926) (lf 11879653521) (lf 11879653521)) (lf 6241869909) (lf 3277083)) (node (node (lf 9961593105864873598986) (lf 900822190994817082) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 137451705688218) (lf 127553684439066) (lf 137451705688218) (lf 137451705688218)) (lf 68726792233005) (lf 3539277)) (node (node (lf 50031738740763) (lf 1144046257687216240) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953832472922519257092) (lf 137454792163436) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1135043461982863572) (lf 3375485)) (node (node (lf 3825541129) (lf 8560027915313891016712) (lf 3825541129) (lf 3825541129)) (lf 7583965261) (lf 139105067245757) (lf 900809546141335580))) (node (node (node (lf 109962438246537) (lf 878301994572759086) (lf 109962438246537) (lf 109962438246537)) (node (lf 16443187381) (lf 8781596013080202592270) (lf 16443187381) (lf 16443187381)) (lf 1761439) (lf 3326245)) (node (node (lf 10035389090457605750792) (lf 963880282359513160) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685058221) (lf 8560172045895129923620) (lf 12685058221) (lf 12685058221)) (lf 69826572574767) (lf 3539291)) (node (node (lf 1279055281468424204) (lf 9298077833243826683932) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1646665) (lf 8781695123058330501190) (lf 1646665) (lf 1646665)) (lf 136905775308983) (lf 734170311808974864)) (node (node (lf 1044936279962452104) (lf 129751499767816) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 48933972369477) (lf 140204578889919) (lf 810737553727979550))) (node (node (node (lf 42334217674763) (lf 837768497676632116) (lf 42334217674763) (lf 42334217674763)) (node (lf 1107989974287310998) (lf 115458787917846) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1908841) (lf 3162419)) (node (node (lf 14228357272) (lf 1135019267223158860) (lf 14228357272) (lf 14228357272)) (node (lf 8523341855) (lf 9076870031144286797860) (lf 8523341855) (lf 8523341855)) (lf 13577312605488510992432) (lf 3211625)) (node (node (lf 105014032031895) (lf 7896107283534492270646) (lf 105014032031895) (lf 105014032031895)) (node (lf 110514207752328) (lf 9076861061328427384936) (lf 110514207752328) (lf 110514207752328)) (lf 136905641238713) (lf 981874338628845584)) (node (node (lf 1062952877965025444) (lf 9076536751577721241612) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 12618104419557713788950) (lf 3293443) (lf 1144003926154002462))) (node (node (node (lf 774704907479523466) (lf 837769597188259894) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622745) (lf 135249997512726) (lf 12416622745) (lf 12416622745)) (lf 136355079848104) (lf 3547567)) (node (node (lf 117659959230615) (lf 1117009266760155220) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564857) (lf 1949806) (lf 1564857) (lf 1564857)) (lf 16577880275) (lf 3277173)) (node (node (lf 99517413531813) (lf 5682272789415183171592) (lf 99517413531813) (lf 99517413531813)) (lf 129756131000460) (lf 139105067163867) (lf 927831143637172248)) (node (node (lf 3288719405) (lf 8707908114877520871436) (lf 3288719405) (lf 3288719405)) (lf 5973401625) (lf 3211535) (lf 954870334661230632)))) (node (node (node (node (lf 40134926016521) (lf 954870334929666092) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959873589) (lf 137448483930126) (lf 3959873589) (lf 3959873589)) (lf 6241820749) (lf 3391773)) (node (node (lf 113810124972175) (lf 963872585778118714) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124061) (lf 134150754304026) (lf 4094124061) (lf 4094124061)) (lf 139104396091597) (lf 3162451)) (node (node (lf 87421711769739) (lf 5829855753602429288464) (lf 87421711769739) (lf 87421711769739)) (node (lf 954875284611965122) (lf 8707755023276515573828) (lf 954875284611965122) (lf 954875284611965122)) (lf 1135043461982617780) (lf 3473789)) (node (node (lf 57727649128457) (lf 108860778528776) (lf 57727649128457) (lf 57727649128457)) (lf 7583965201) (lf 139105000128700) (lf 927848736091652124))) (node (node (node (lf 1138699) (lf 918829992434565166) (lf 1138699) (lf 1138699)) (node (lf 1098981675520925860) (lf 9003083042754686468110) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1144034166482518174) (lf 3260711)) (node (node (lf 97316511015049) (lf 1117002669690388552) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091053) (lf 9076689887159191650340) (lf 16980091053) (lf 16980091053)) (lf 69826438094895) (lf 3440993)) (node (node (lf 10537361549) (lf 7896026205547059920926) (lf 10537361549) (lf 10537361549)) (node (lf 40136939708425) (lf 130857453863016) (lf 40136939708425) (lf 40136939708425)) (lf 1144050661371822262) (lf 774708755769425936)) (node (node (lf 33538124849165) (lf 8781695088973470040072) (lf 33538124849165) (lf 33538124849165)) (lf 12544308438262509879364) (lf 17114783983) (lf 878304192522305566))) (node (node (node (lf 42334217805837) (lf 918841538447507508) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 135249997512726) (lf 3825655861) (lf 3825655861)) (lf 66527500509225) (lf 3326259)) (node (node (lf 30238650343447) (lf 981897979403911246) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 130855037943876) (lf 17114325179) (lf 17114325179)) (lf 132507192107241) (lf 3178861)) (node (node (lf 12819095707) (lf 76974940848136) (lf 12819095707) (lf 12819095707)) (lf 1679437) (lf 136905574121656) (lf 1144003925214478352)) (node (node (lf 1433647) (lf 115458116829196) (lf 1433647) (lf 1433647)) (lf 14430134423) (lf 3416479) (lf 810740302842593320))) (node (node (node (lf 1171471) (lf 918841538581725238) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 9224317875248083648534) (lf 16711622809) (lf 16711622809)) (lf 8255299691) (lf 3293509)) (node (node (lf 1261038683667218440) (lf 981902377450422358) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515697) (lf 127557442535506) (lf 1515697) (lf 1515697)) (lf 68727597867093) (lf 3252619)) (node (node (lf 3691372585) (lf 82472499068936) (lf 3691372585) (lf 3691372585)) (lf 1504262754050629646) (lf 9372081034555501134010) (lf 1080953530968047640)) (node (node (lf 3288702993) (lf 82472901722126) (lf 3288702993) (lf 3288702993)) (lf 5973286937) (lf 3457297) (lf 1080956280485314600))))) (node (node (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 90169483231246) (lf 11879702701) (lf 11879702701)) (lf 12765696388745191374874) (lf 3326231)) (node (node (lf 25840603750411) (lf 963877534855512118) (lf 25840603750411) (lf 25840603750411)) (node (lf 8254873627) (lf 9224480004834669281302) (lf 8254873627) (lf 8254873627)) (lf 1941613) (lf 3260743)) (node (node (lf 12416393353) (lf 1144031964036055126) (lf 12416393353) (lf 12416393353)) (node (lf 1614019) (lf 137453047332946) (lf 1614019) (lf 1614019)) (lf 1675407239156768820) (lf 3449251)) (node (node (lf 1384489) (lf 9076473698983914684424) (lf 1384489) (lf 1384489)) (lf 16040714383) (lf 2072701) (lf 774708756574732316))) (node (node (node (lf 9740205152083657170948) (lf 1080958479508570156) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1482805) (lf 115458251046926) (lf 1482805) (lf 1482805)) (lf 8389369885) (lf 3473695)) (node (node (lf 927837190414786698) (lf 1135009371618508858) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094009373) (lf 115459727441956) (lf 4094009373) (lf 4094009373)) (lf 1135039063399415980) (lf 3391829)) (node (node (lf 120409073901723) (lf 7600770210677578252312) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 115462009143366) (lf 47834058006599) (lf 47834058006599)) (lf 69826975031351) (lf 3408255)) (node (node (lf 128105521160357) (lf 134149546344456) (lf 128105521160357) (lf 128105521160357)) (lf 1522266157846519874) (lf 1720444884832141422) (lf 1080971123422527516))) (node (node (node (lf 9597722763) (lf 981880387217866798) (lf 9597722763) (lf 9597722763)) (node (lf 974903) (lf 7305649325995941199894) (lf 974903) (lf 974903)) (lf 1990891) (lf 3457321)) (node (node (lf 96766755192968) (lf 927853684363739212) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228341791) (lf 134151425392676) (lf 4228341791) (lf 4228341791)) (lf 132507191861423) (lf 3162467)) (node (node (lf 1302559) (lf 8043735271623384268840) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 135255768875116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 66528440393833) (lf 900809545336029200)) (node (node (lf 130304007577765) (lf 9076437672385918910476) (lf 130304007577765) (lf 130304007577765)) (lf 16443416773) (lf 3162371) (lf 954852741804097566))) (node (node (node (lf 112709673787531) (lf 981883685752750132) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825541145) (lf 8560181045397803286550) (lf 3825541145) (lf 3825541145)) (lf 136905372803273) (lf 3350935)) (node (node (lf 1252047979033067543) (lf 1144027565989544014) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 115462009143366) (lf 17114325167) (lf 17114325167)) (lf 132507124990128) (lf 3375473)) (node (node (lf 1351717) (lf 5534662808028219293704) (lf 1351717) (lf 1351717)) (lf 12249124504285802504204) (lf 69827243630651) (lf 783715955561054232)) (node (node (lf 131403519221903) (lf 137448349712396) (lf 131403519221903) (lf 131403519221903)) (lf 14430036119) (lf 3178761) (lf 878304193193394216)))) (node (node (node (node (lf 4630585349) (lf 900814494413422636) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 107761669537806) (lf 11879686313) (lf 11879686313)) (lf 16846119067) (lf 3473689)) (node (node (lf 9961448981879765196810) (lf 1116992774085738550) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 104466222637210) (lf 108861986488346) (lf 104466222637210) (lf 104466222637210)) (lf 68727060930637) (lf 3539273)) (node (node (lf 50029859676187) (lf 1117024659922944112) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 137454523727976) (lf 46734412161093) (lf 46734412161093)) (lf 139104933028053) (lf 3244411)) (node (node (lf 7046766629) (lf 90169080578056) (lf 7046766629) (lf 7046766629)) (lf 7583965263) (lf 14020088513050138345532) (lf 819744752848519196))) (node (node (node (lf 110512261243017) (lf 1144021519279570988) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852171301) (lf 134149948997646) (lf 7852171301) (lf 7852171301)) (lf 1794207) (lf 3195173)) (node (node (lf 9346855575561) (lf 927851485340483656) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 135250937036836) (lf 12685107373) (lf 12685107373)) (lf 1957999) (lf 3473751)) (node (node (lf 981886983818403978) (lf 7896026202248525037592) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 113263121064130) (lf 135253218738246) (lf 113263121064130) (lf 113263121064130)) (lf 140204444672243) (lf 3539327)) (node (node (lf 828759099802157192) (lf 8560172030501967134728) (lf 828759099802157192) (lf 828759099802157192)) (lf 1089990970819895490) (lf 1720444884563640382) (lf 756694358199435294))) (node (node (node (lf 1155085) (lf 1135002774548742190) (lf 1155085) (lf 1155085)) (node (lf 135802505322647) (lf 107762206408726) (lf 135802505322647) (lf 135802505322647)) (lf 1990819) (lf 3391789)) (node (node (lf 14295670937) (lf 981896879892283468) (lf 14295670937) (lf 14295670937)) (node (lf 8523341879) (lf 8781695104366632828964) (lf 8523341879) (lf 8523341879)) (lf 1144045712696787118) (lf 3309923)) (node (node (lf 1288063580369010702) (lf 7600959377255090946100) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 128106595147913) (lf 135256305746036) (lf 128106595147913) (lf 128106595147913)) (lf 136905775554793) (lf 927831143100301328)) (node (node (lf 130303739076749) (lf 7231862344203410636812) (lf 130303739076749) (lf 130303739076749)) (lf 47834326425623) (lf 3227907) (lf 1080953531370700830))) (node (node (node (lf 112710479126669) (lf 1135006073083625524) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639129) (lf 129752439291926) (lf 12416639129) (lf 12416639129)) (lf 136355549880520) (lf 3473729)) (node (node (lf 118209782161559) (lf 981901280086278228) (lf 118209782161559) (lf 118209782161559)) (node (lf 466993) (lf 1720402) (lf 466993) (lf 466993)) (lf 16846332147) (lf 3506545)) (node (node (lf 1315075283132653572) (lf 8559928836122088685576) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 13758922892) (lf 13946306040904549089338) (lf 878304192119652376)) (node (node (lf 130853696299150) (lf 134149814779916) (lf 130853696299150) (lf 130853696299150)) (lf 5973401685) (lf 3358987) (lf 918841537642201128)))) (node (node (node (node (lf 1122313) (lf 927836092177694764) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 129751902421006) (lf 16174686377) (lf 16174686377)) (lf 6241869901) (lf 3293467)) (node (node (lf 87420906365067) (lf 900827140340645946) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548349) (lf 130852219371546) (lf 1548349) (lf 1548349)) (lf 13429734148749316948012) (lf 3359055)) (node (node (lf 50031738707979) (lf 1135043456478969976) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953868501719538221060) (lf 134156391448686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1135043461982863540) (lf 3391869)) (node (node (lf 7046897705) (lf 8781388844198808289288) (lf 7046897705) (lf 7046897705)) (lf 5436448785) (lf 139105067180221) (lf 900827138327379996))) (node (node (node (lf 109962438312073) (lf 837765199141748782) (lf 109962438312073) (lf 109962438312073)) (node (lf 12685058213) (lf 9076743918260092289038) (lf 12685058213) (lf 12685058213)) (lf 2089167) (lf 3162407)) (node (node (lf 10035389090457605734408) (lf 963880284506996808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12685058205) (lf 8781532974780047196196) (lf 12685058205) (lf 12685058205)) (lf 62129856700463) (lf 3318163)) (node (node (lf 1279072875734867994) (lf 9298113862040845713436) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 44535120453701) (lf 9076870049835984470086) (lf 44535120453701) (lf 44535120453701)) (lf 135805995245751) (lf 734172510832263184)) (node (node (lf 1044936280432255112) (lf 130851011411976) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 51132995625029) (lf 17114816751) (lf 878300893987373086))) (node (node (node (lf 24740957921293) (lf 900818892459933748) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252279746710) (lf 127553416003606) (lf 135252279746710) (lf 135252279746710)) (lf 66528037642313) (lf 3195187)) (node (node (lf 14228553880) (lf 1135019269370642508) (lf 14228553880) (lf 14228553880)) (node (lf 12819325111) (lf 1605700) (lf 12819325111) (lf 12819325111)) (lf 13577312605488510795824) (lf 3309929)) (node (node (lf 10671579287) (lf 9298122893429356281928) (lf 10671579287) (lf 10671579287)) (node (lf 1044945627757707400) (lf 9003083092232709718120) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905708437736) (lf 1080953530431176720)) (node (node (lf 1062946280693858444) (lf 107761535320076) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12618104419557713690646) (lf 3318163) (lf 774711505823563816))) (node (node (node (lf 918820095555379338) (lf 900819991971561526) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622837) (lf 137449020801046) (lf 16711622837) (lf 16711622837)) (lf 1925227) (lf 3178821)) (node (node (lf 963870386419859607) (lf 1135023665269669972) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564849) (lf 1998964) (lf 1564849) (lf 1564849)) (lf 16846315731) (lf 3309941)) (node (node (lf 94569275629730) (lf 6051207670890045292552) (lf 94569275629730) (lf 94569275629730)) (lf 1695823) (lf 139105067032763) (lf 954852741401444376)) (node (node (lf 3288719401) (lf 9076842996352382992396) (lf 3288719401) (lf 3288719401)) (lf 5973385289) (lf 3244303) (lf 963862690173468712)))) (node (node (node (node (lf 40134926082057) (lf 963864889196724268) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171806260) (lf 107761669537806) (lf 168229171806260) (lf 168229171806260)) (lf 8389369941) (lf 3490077)) (node (node (lf 113811198713999) (lf 981886984287633466) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 137449289236506) (lf 8389107771) (lf 8389107771)) (lf 139104396091565) (lf 3195219)) (node (node (lf 102815008792731) (lf 6420151563962208682000) (lf 102815008792731) (lf 102815008792731)) (node (lf 112163609419970) (lf 115461874925636) (lf 112163609419970) (lf 112163609419970)) (lf 2023543) (lf 3506557)) (node (node (lf 89464347826477860678565896) (lf 1114120) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1728595) (lf 139105000063164) (lf 954852741669879836))) (node (node (node (lf 1006739467) (lf 918841538044854318) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9076870019049658892302) (lf 1499191) (lf 1499191)) (lf 761945) (lf 3309863)) (node (node (lf 97316510998665) (lf 1135017068199903304) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091037) (lf 9224263839749136498724) (lf 16980091037) (lf 16980091037)) (lf 13503521126143666798638) (lf 3473761)) (node (node (lf 12684861595) (lf 9150422816960100646942) (lf 12684861595) (lf 12684861595)) (node (lf 57729796874311) (lf 134155988795496) (lf 57729796874311) (lf 57729796874311)) (lf 1117028513516011702) (lf 783715955024183312)) (node (node (lf 59926403915789) (lf 9003056017858387312648) (lf 59926403915789) (lf 59926403915789)) (lf 12544308438262711230532) (lf 140204310388927) (lf 900809546275553310))) (node (node (node (lf 81000834017446539126980612) (lf 927840490224205876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655833) (lf 137449020801046) (lf 3825655833) (lf 3825655833)) (lf 1621361844068098120) (lf 3391797)) (node (node (lf 47830836387863) (lf 1080977171206242382) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 134153572876356) (lf 12819292335) (lf 12819292335)) (lf 132507192107185) (lf 3244397)) (node (node (lf 105014031999119) (lf 7231754255613330292744) (lf 105014031999119) (lf 105014031999119)) (lf 44535388872717) (lf 2056315) (lf 734173610880778264)) (node (node (lf 3288719375) (lf 127552744914956) (lf 3288719375) (lf 3288719375)) (lf 135804116164807) (lf 3449251) (lf 878300894658461736))) (node (node (node (lf 25839664226315) (lf 927841589735833654) (lf 25839664226315) (lf 25839664226315)) (node (lf 9150418326558640242840) (lf 8781695096670051434518) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1630370142700273771) (lf 3342661)) (node (node (lf 1261056277933662230) (lf 1080981569252753494) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 104466222612656) (lf 129756465823826) (lf 104466222612656) (lf 104466222612656)) (lf 68727597867061) (lf 3277175)) (node (node (lf 161631833538600) (lf 7748308125674411048968) (lf 161631833538600) (lf 161631833538600)) (lf 12322920481182758518798) (lf 9372081034555501002938) (lf 1134996726496591896)) (node (node (lf 7583703085) (lf 82472901722126) (lf 7583703085) (lf 7583703085)) (lf 8120901657) (lf 3490065) (lf 1116985077504344104))))))
set_option maxRecDepth 524288 in
private def p27003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a235cc70b0de519c638586d288ff1b6c23f44458d9e1112221c6bf088519be35e84428bdf1ae422142f18ce20bc22ecc66f05e101162f780448007176400145cb8b96000a1d1c30507450e9e18283a698bf0c1c5b3432d86060cb261cc2a518bd0c7e183831e875b0c2c1d643ab86160eaa18ec30706390cc61848330865f0c2419743af86160eba1d8c30b076105de0b2817682f705940bd46c5860e30e2360c2bb0d81191638386448ce70bc422186c50ce5322e09e812e8cd319a41784c8985e219d43394c8782a60292642c3850665320e02380b900f1316e0a98c2696bf11ec57946e38096316a0f8c44516be1b8a0f7c1ef05ee07c2260c47d0981320618186408a6f03c429b80f298ff08fc1e58ba898fb151c29546af8d361bb43574c7b8a561a1c37fc6e50dfd1c46372871086530c0c1944c7988f22df25d4c303175206125d7c303175e061263bc6fd0dc51c3e5ae86788ba317443874c75830a175600185d50c7d31ce22280030baa1b3a5d1c28703ba2e8a638c15301f131be181832d0d07000c341870d0b9531b601680a498d718e40c144c18b4a130262dc15301551b8638686e08da31b44222461382060d2462d861298d308440624c678432031a632c2bf0b3d3186289859c8c13037c630814d0c421822631c481099d1ad6233846900690da6187839306d117f622185fd02a10d1e1fb830f068d18ae0a684070d6a18aa191c4a3064531861fa80df01fd317e20f85030b213176278830b078a0eba320c6410305316e33a868e98b31bbc2ffc6c30bfd315e102839d016531062138c41189e164262ac309069a0c7a629c42705561644628c137189f1c7c30fc6c30c3d3136276845296c30c242788b608bcb179431545df869a00ca1ddc71b0bbe1aa41dd403b819e00ea625c2ab084e04ea624c26507fe03fa323c6ed0c8d311e1008c348c1b1c1c306466d8cda0bc260dcc1b05e117ee30687070bf51876087861d02711c26134854b02061c24308c6c30c2131160b28008988712042644c41855604ea2fec6210d7117862f085fc8d6b179435a46e78dce1886392862081db03b406a46fb8e1a1bea61fc28716e5174e2e98002987b041407a4c3b860e30ea0bcc16502f130ee1e3832298730d4418f4b6596ca1112363c6c708891bae2f086ea986f0194004464b8bca192a61ac0b70bf6177c306810298672db43404c31840a0e7426d47178e321c5a617c6330cfb1adc33e4c2d89e2114a615c02f01ad30a60ba81b08cef111433b870b0d8d309e0258130984b0a440984c23874e1a8600186a10dca174a5d3c0250c6e179e38585e68c8319045d3832a98430f841994c1f8096002260ec4690ab909861f9826105961494178854d18371aec336433386120cca091c1230011305e2218c170b551c8e14f8563083e1c8a60cc4430b5e305e5f786b88cbf0b6417f45dd8bba197c1184c1585be2ff2391c5ab0b1a1c8c392871498270ac4608c2d705fd303e1ad8c0d878e035a605c2fd18130bd40f54925810a020c4924c0789de114a5efc20717bd301618d8354980701240044c01855a0bfa496c31b06dd249e4938081125919ae33582f097ff134c25f4bfd841207aa5fdc1cb05fd2fe6156829086430c1c1904bf197e20bc25fbc165035d2fd61838322959b012403a470589e614ea362c5e50d891aee2ef87048c3b110c30e87190d75193e38c864e8d8301cc0a246a78e321a9a2f1c5e30d82110a55ecabd079e2b325f9c25d0a4e0bc42d78bf18cd22fbe39287228c031c343004bed8e32197a5f5c23105e2197c38c866a97d30efc35385dd17cf1aec2214be5890612aa5f1c46d0ab92f8624184a897bf0ad417f4bdd841e0ad40ba81d28cc31c1c3304bdb89e6114a5ecc2b504792f5e13980d297ab0ad410782fe97a70c6c1ad4bd18906114a5e7c2d7051d2f361848008979704240694bc984f204225e3c30700112f1618384528d0b02542fb8684977b0aac5de4bc38c7617de37e85f68cc71c943314bc1890a114a5dfc5b10a852ef621382f1027619ac5ddc7190c392ee626c82f10dd61bb43374bb78dfa1c3a355c7250d551a8e37386978e4a1a5a2ebc6a30a16175c37b46dd8e161b725dac23b02f52ece31c81808d931b242224bb18c7a180e3728602975f2e8419446898d6e1a222e7c5cf00052eb631686369757000c2eac5d70ba9176e2ed8640975319041968ba78bb61a2a2e6c5cd06061a0c19645f58e1a17d25d2c3e101f12e8e5c4818497431a2435b863e973f0c141e6832d074e2e76341870d0d3d172633b85c90b8f171c0014b9b802a05ca31ac5db0c690e9618283a48d3b2db434e4b6b80062dac0b94b99848e0f345c94b978d6e1a8a366c445074a1b345cac6e50d4118e622286390e1a1b225c9c305074e08945c8c6a30d6e196a5c7c1e503092e360c781829717091c5b9c44516e608925c4c6390b9a195c1124b8796ba195a5c2c2211707195c5c0c5cd0c72060a5bfc24704492df6366844496f71954316c70b0c592de65bb8b7308892dde11782228be31c2c2f84b75878603625b9c6cd0cb31b9432c4b6f86162dba5b8c0b9008e029a5b7c3c306452db6385867696d718b438585c696d3112c2248b67808e00225b2c6c916c71c3434145d18ba21b2e365844496c30f841d84b5f8dfa1b2a5aec70d0c71) (q (ReplayFast.packedGroup 6 0x73c0bd464186020cf43204e19880a0e9a70bc34f065d076e634803083af075c17d81da9c2b09ac0bc4e1386f20cec1944e11840a0e7426c45fb84d20ffc08085fb0169383e04082d102a13836183830906a5382e134854a9c1310141d24bfb839a071c17f41c5838a2fea34ec3a30d3a0c5a630c2b918c1381e33e86d69c0b0c8c28e4e0380da034a700c5e7004937fe1e783a29bfb04f40944dfb86b60cc26fcc3b301ad37de21c812a8aff15fc2c284ef0b4137d626484cf1be708342754df184de09426f7c17b04e605da6f6c233034b06940bc4deb868a0c522f6c5ed004937a61f580f49bcf0ae40bd4de58aba14f22f6c5ed0cfd378e13b80d69b8f371c2324de187b60ec26efc42b08620ec26eec33b062d376e1b784a89bb309b46ea4dd7887210ec2674dd5841e0abc17f4dd38d3a0e926e8c3030c81373e15c849d18c22fd26e6c4a7057216726e5c4c7041a13a26e4c33b08c60ca46e3c6890dad37161e18dc3875a10a41d74dc181d20cb4303868a9b7f16c429d4d4b848a352a6dec4c9013e132a29ac53519d5313e1f184f507592f8e13d8be28273109c02e84950272313c2c74dbb83fe135a6dcc2bd0946167a6dbc219019136d60cc84650db2060a0a1c14301a536ce1f583329b630dac18f4daf89ba36b417384c89b5b13742664dab80f601dc10880c6852b1374254429385260bcc14a493d8292092449e4da9807e2eaa6d3c50b074a2e5c37b4da5802a0c5c617cc2f02e1368e0c38178982f0b5460b4da185aa16b26cfc2d50ce519de33b83189b3b2fbc2d64d9b824a0a3a6ccc0b90065365e0cc81808c830f4c12586409b2b09141104095808602526c9c3e10761024e2fa80929b230f2406b4d8f8c5a05c26c6c015062907c60f884c09b170cd418b4d8987720c5a6c3cb7d1b0b19641104d8380921bf26c0c2271aff04f406c4d7d8c722e3a6bdc13d025535e61e283ac9aef0f1c1904d758612114a6b9c015063135c60c7818084b3005412c4d6f8d3a0e8a6b6c377175135366a682228db3176c36c4d6b8cba2dda6b4c23f044134660c38d189acf12042294d5b802a356a6b2cb6d062d358e652832c812b052404a4d618cb60892388c7110add357e0f281809abb010c5d54d5b8cee0c5a6acc7fd100612d43ec4d5790a212cc4254d5582ca114a6a9c71717cd315e6188c5918ad35461228b7280bf00fc02f4d4f802a05ba6a6cb9107492e065c0862e9a9717540c14cdb8796336a6a4cc330651351e138855a9a8b051415b80d69a870aec0ec4d41841a139a36ec4d30dba125a69fc4f708220eba341c683065111862a384609a7b0cd42394d3b85be34e613782529a6f02ac0528d3584160322699c5450a5534c612381829a5f0b6c1474d2d8496060a695c41119bd34a614785849a4f09241124d258616300a691c30b183d3486676857c9a3f151c2324bb582ca2ed268ec3b90a15346e12382208a0f151c2834d19844e05e268bc24719bb060c0c38cdc9a2b06a40bc4d138dfe18f266eccdd02f1344608280d69a1f13442314d0d830e08fc0c14d0b820a00ca667c3d1199d34261e6832a9a0f2fc42d64d05899a08640534d03846605e2680c3b308020e9267fc3cb074533f60d4834f08e533ee1d1833507960cc267cc3cb065933de1f08cf58816337a679c6590ba533c62c18cef885a15f2676c2b90b4133ae138855884b30c54617816e84af096417a825699d3102c1ec8cde99cf06640c14ce589ee0f0c20583ae99c70f0c1904ce188e611bc13d85588dbb1b743634cdf89ee0ec205dc0bb00e917262e4831499bb089c1104cdb8d120caa66cc4851249335e2ac847099ab092465f4cd386a20c82668c3b30749333e12580e8999b0d34190458186960cba2bfc581088e15fa648c18d1921332e1258184999318040744cc78c520bc2379c6f30e0119963148664998b1a6c2214cc386960cc2660cb65065532fe1178220997b094c65dc26f01e532e619a8cb787660c8265ac52b08ba060a659c33b065532c605c8034995f041401b4cad86860caa655c6f3088932a618f8bf5066a0ecc653c32b194b2e741d14ca3820a00c2650c00f1755327e5d5865b044132760a980a299370a2c64d459589de12142c285830b72165417f4c9b851a0bfa64cc5b70991017e057805e992f089c1114c95867a0caa649c19b192300340b74c8f87462e441104c8d83ba13442664c8b84422fce5bd817297ab00440b7492780922f1a492c307180d1c9637d852a8e331214386c3090dd91c2e1dc83a28e0f041406a46fd827a01ea37ac30902ca300a379cb9707451bb60b28c068dcb012464546df8612300a36dc6eb08851b5601580c68da714b41d385a308021612361c2cf17e5184e1fe86128c3b106c30e46b7924a249a191c30706450d1e1c9834686d310741b4467584e62f52333c26d04a10c4e180831286330c0418c431786020c5a18ac30106290cae181832a8ca719d432946298d8618a2001c66700051976333865c8c33199c30c46078cce181a2f6c6670bd9185e35b86168c0b1adc30245f38d6e17ca2f5c6b70bd511fe376847e8d371bb434d46938dda1a4a328c6ed0ca11ab638386ac8d531c1c354468d8e0e1a32358c7190d611a4638c8690808b1c9402246cf8dca1bd230ac6e50c291afe37e86de8d7b1c3436a45e98e1a) (ReplayFast.packedGroup 6 0x146a49cc14903ca24e27b6c247171d3d5e1e883a3048a3d5a5c8c2871c122e445bf4a278086289a650c30119413dae1438b069ed32bec23e8af49ecf18e45524f6587723c62776c2271dda146267dc3b919f51aae35583d69ec70ee43664dd3880a374a7b0c67d1cf529c653b847d14e13d7e5c0816e9837306c2a54f4184923d02788cf11199d3d4e02181491ea6174a7aecafb09de2bda7adc4370a753d661e8824916fa2dcc3018b95199e04541d34f578d3e1a945ae865d0306346468d4f55876e0ed43394f538c0603a2379c3b90de53abe2a7853c9c6f0c047578e369ea313b47a54f4f88da156a7a6c5af0e5f05442f2c5e50e5d3d2e2a785189e93153c29d4e798a9e05ec73c85169b47368c0c146398c7209146c38f479a32060a7a2c51504ee156a7a1c48515e93d061228a449e7f34cc28c4f3d850e2ac279dc3eb19093cbe0c78f2e892f0c041b181bf092d3ce635e84629e6f091464f4cf3848a33ca79ac00f1e670d142e44f1f802a3c7a798c35d1b193cbe2ea8d5e9e5b0f94795c38306653ca617b81d49e4f0f94792c381066507c623e81f09e4718fc0c14f21857a15f278fc30118e51bce1e882490de631f278ecb970e013c6e16f81ea9e331a9433f8cfa9e2f19f45cb8cfb99f60c5a78ac245171d3c4e00a83011ddd2bb61438aec9e23044c1d34f0f84e21572786c5ef0d2e0df2785c69308853c2652f8a59177e2972664ccc904493c1e23c8af49e0b03a408a8224867f0d0419f8be89e070ee46554f0186763b1a2f9c5f30c6531ee63d8c7699f30ddc67c4eff8b6216125d6c18f175a35c277ec3b91bfd3b3e0208002973b0c0c7674aa19d8e2e746ff49cd939a004c5504ca5879e0ee46528ec68ba30854062448b880a0a1c23d85d109153bee06280309bbb084c2754b7b96f6088a5c3c3b91bb917d66ca8b871dc502462fa80908d0b1a141944ef98d7a117a072c0fb01c93bde23c8c729deb0914779c18d03a13bc625b81809ddf010c639493d87a624f261fc47b187d3bb62a284649abb0c0c6ae4ee3831e3b8a664ccc90cad3bae04681849dd30c0c7224ee7817201d2772c1871a613b8e12281829dc303ec0734d6f9ade35ca76fc24719013b6e1e78edb1d8d12261dc822f09113b7619d89949ba70ee46e94259868a066c12c46bf80620cd40c38258892f111436586c70cfa1afc3168d8d092e116c6a74b938d3e2e4c300811101d13b6e5ce83a69d930ee45504b79850e11ec5bc47138cba1c4a649cc931d923632766c33d07723b3276cc33d0651352619d8d491ce93b5e19e8ea29dab082c17f4ed3880a11f43664ed1879e0cb22e6c3cf0b9a37fa767c6a11bfd3b3618b8c331d8d3b2e19d862d16da19c46a78e751d93124c2314ec7879e0caa762c13d01a93b0e51783b9144d3b06109821900f13afe06380749d7b08f415b80d4823304cc08c4ebb8bd618ca74bc2ad0479122e2c4856c8913005474b848909153ae65c883a29d6f0cf46d24eb58d160caa759c36d00f53ac61178a3c9b0b082c06341d182e2361431841c983a2072417f4dd39ba60c5a757cb6d1cf53ab62d8853c9d57286423e8a1c9a27063c12581831a2631f2754c22f1a353a9e21684c89d4b03ec06b448d891a05ba751cd49062d3a8618b8c330655362e33e8d8a9d3f15146df4e9d869e0cc274dc60101cd36561178d949d331c3c18b448b863219fc33d86350d9e122c0b94e97802a0c045be86d11d021b3c31a850b092a05ca74ace7f0da1122600a848d091205cc68e86cf0c613a4e1e58bbe9d230f2c11f8e8f8a8a14fa50dc22f14353a361ae8d729d1708fc2d185429d130cf40c68da49d0f0a1c2028b929d0b0a1c2028d4c9d0708340f54bff88f22ffa655c3051955172618085c89ccb0b0c7324e81802a19da620c2ab188139b61028e6c9cc707e47314e7f8606000a70ac26d1c2938e60b28e3880bf002c02f4e57890a2f6a09cc2a9027115361ff854c9c3f0e7472b41b5884e387a0d9c1b505fa06ca719c4851c65382e1ff8e0a9b5b12046d64daf890236ba5dfc4f3177d36fe2798dbe983b09ec60e466785be199a73ec27d0ab939ee0078345062d39e615e859e9cef13742384e7586763632739c37903ca2ea2738c2f705fa0942737c41d06cd39b61ce80b318b2395a63bc3d3065518ee63b863a9cd7081c0f54e69839e05da733c1f909b1399614c825d0bb1398e25b84d88a9b09a42a64e6187d60cc272fc4270b21397620c858a8db70e7436d8c309cb7120462645d7845e175c1d14e59890213742654e57840a135a72ac1a902ed394e2a7846e9ca3153c2384e4f8cde393635683d49c97037412f8cc702a13306181833b1981392601b80c69c8f08440644e458086000a245c48b0a15390e15e8e41840e074a71fc48309de164c2c14dcf839e386c1b584a91b9e12aa71ec34d066138ee1d980d89c73075c4094dd985ae05ec6ec81789c6f11e43634677860219da5ffc6cb18ee2ffa366c3050d9917362e6869e97ab06fc5ea4e3589da150a719c5b1099138c61138e2f8502088a36ec4790db938b61e88b929c570f3c1228b929c530cd40c384749c4f2e841944bad975a05ba5f9c00117e6088a712c54f0a2d388e09b814d0c42186a336c60d0cd9388616a814e9c3f0aac2c64e1d8a9e11d2679ccf3044935966b286809c37))) (q (q (ReplayFast.packedGroup 6 0x19ee095828e8acb19fc33d867d0cba1b3c22282230aca142a34ac27b0343083c0db403983421a5401c4ea186763a826eacdd502f13eee1bc8ea29bab37540bd4fb9842a03227dbc1750a352cc617b82f508ce156c2ae8b2789d2396c275466d81ba097c33680fc95372a6c5988b269f6b105c7d9cbe708131ac42044349864e0d223b7c32706fd1db63b6876f00113ec616f8ed49f5f08440e947c18f7e1f0400446618e36198411847bd8f761ef40044fad80da31a27d5c06f02893ea603783709f4f05a45454f239b523c8a6e4c2e11ef1350e1078d428d2b08440bb465388560cca1b3c18f002a0cec6a48dc91f4e0ca47518681083a18b40b882a1145e01541ca81ff06ce1a5432981c09f4f35242498dc89f4b0b440a74fa385762c7a608c26b18213b7e1828baa99df164c2418cef1c7d32d637d8b5d16c60f341238cb51a11009e2f5867d004e0a0c18b41db820a076a58fc14501a52b261e68ede95332a64560cb1f080a2c82545ca8b159210145604abb94962b541e98aba9f2f028c21c80a69f2b0a6413186689f0f04140794f7d843203127bdc2210cae2d8c63b4f7585be3dc610682fe99330e0464c4f5989ba3d5e25484a5057a1672341c3430d053cc65fa83529c73235471c849111a53c4617082529e0b0a4c77ec29105b604aa6bdc0051af53b6e219857a9da710cc2c24ec387721a72752c42b07613a6e218832e9cf7215c42f832710c9398e11f8c3c985f30bc18a4e4b825210bc0974d5183ca2b72693c84b100e12444274cf3807e3dc266ac23b02f1333e19e818d1901122e182848a99930b347254beb86062eaa517c3030d0506561c78e62832306540c88bea937309d411e460781ce181c1104311827a034a141c0fb1bf1039607283cf13720a0c19d8f011db60c44343865b0c06091478249b993720392379c30916cd03960728a2f02ca2b941848009008e284c141824501ca28bc2b68cc902ca2b94184830115e630fc57d871915ee1bcc72b8af899930c045798af51e0e35f2141c28315e103960728ca58026276a517c0e5002a2a92389c17b1ef605da1cfc165189903965728301199e03941cf46ed855e0a3a072c30105062bc4184871301ca2a945178af71da61bb2517c30906020ee47618f1881cb0c04771818f0c7e18dc2ed8d4b0c0a18b478c811102e20ecc0724713860209141418af1061233cc112803d0cae2d747718c4515490e7e1808afb080a042c149839f08260a1c44f8309048a1c4c6a88c3f15e6276c23b8f69189a15b45174b938b2615ea387cce70e1e39ea324c3351e610396113821d01ca035a321c18f1ebd18461d9822701ad15b61228f7c850715b422a8b93001e00541e78245062218fc32d81850306089411081f70506098c0cf86490c8618445f682311dfa329434f83391d352e4e2b689b98602044e1e7824513722e4c08b8113199126e612283cf0ba6308c7ca8cf28c0f089c752456d8ada0c0466a8d27002a003c3038f1104920f447438309002a0c047ac847713721bb45524f11801e00540098f568c0f036c12b839f07da2bac1e88249110e221474386071eb211dc6034d278ada0c04667caf907a23c447ba865b1a4e333c08b86010d3e0e9a7abcaaf02ca26a44f2834f03522f340bb80650069335657b83b90ada2be466a8f571549333e66781111ee93d9e0b28bd08c0f3e1c55f456d8ada2b94303830906022a94769816517b53d2e11d8aa49da711dc7b34ec3800600f46224607802a13cc18086071e320ecc1dc8af71e96089c12282210cb619545d5862d008605c4509818d0706385c4cf4607802a0c04722865d0c0e284c1228003044a044407483cb1e553a461dc822f0a120e8c7488220937700541108c8b0cb606e433e8e8d095515b62b68afa937300540078ac91f2e26ea2b6c56d1372153c276828701b6091474382250796196c29f853b172e16fc7048251076609ac7a549b993723b4a563c3b915ed26e6143839f1f460ee41228e87044a0f2c32d8e9d190a26e47618043194128be14383011f460ee45638245002a3a1c67983cb008632145174ed3850e2cb41dc8ed29f470a1c769ce090d4a197412282248e270c04009804119e515b657a8afb1da60ee41d98405050e11f457b84ed1e963e0c113858704461c4c2b64ed39da62bea712c4ed1c4912fe25f8d3c97cb164c5f24fa189ba11ba7cfc0fb01ed3e76343868b0cb2345e2ed8d169b470f346d14d3d96c62d741948d3d03013e6e17b828e8d3b005434e4f998476146a7b7c4ef1edd3a6e0818e9a9f2f08ec68a4f958c0604540744b93879e2e4c1d34d65867635947804da39d720e8c34f86a516ba19746d18d1a9f27198c1444f918676063c6404cdd848a33727c7c50d094d368e113821d1b453ae61e68eb916fd3e3623a8f8b842e139a7c4c3cd07453e1e11d8d1513610c463448b971d8e0c446ff4b13955e2c4c70d89e49f0b18840a84ecf8602004c7674f8389da153c28a4e2d849238b2598c40516613e062c984a49e233c445d54f7f89ba11ca0d2c517034a156a69ec1871a793df670d8e691ef7089c0c38b849e230f447884f7984da094a788c605172e3c4266ac3d107723ae466a4f77806e00cc10a81b09eeb0f4412485d31846180c32c80e9022a349a25fc4d1097d3dce2778bd09ee317545c74f6f8b26) (ReplayFast.packedGroup 6 0x1dd439a83910b221dcc13d876104ee1da4138876b020215442aa844f02ca05a4390851b17a61dc400e89988e4309f413b87208b2309f413d876104ee1da4138876b09f61644390c50f01ad164639a820102ca096c17c82fd0efe0a94211893b0eca07540e98487009e164438e87210bc2322405982cb00fa302c3b3493b86ba00142258165037205a402d849500f212ac4e94231846204042aa827704fa303a433c81313ce2352118cd77046119be4c98edd132108c61978fb5020215442aa84fb02ca09ec13b827104fa096c17c82fd05ea035c06983c50a1e19bc433887710ae22bc3a38391043a2254147813d023e074c07883ed0461219e30580d301ae113c22583fd10ce24ec0a2804f12ea160c4c4874511360e44623498992fe41040c7898c92ff0a1c4d549758766113c2258429085a10bc07a8a610afa26244c3897f172225d249dc44f0896059409e81d32086103c2c1486781a60cbc0b2828f0522042c09e811f024a157c0e9836f01e224ec43383ed14c2378a337c7e10fba1fc43f488010e760ff41c6801b02061834337821d08321f946cd87f88c271fc43f483270fed182e00c801f0e8d08c61978a670462215c73d861284630cbc0b2823110ee203c45a874702d2038400c897684630ff400f81030c162fb4309901f02d20a841184613803e05944c9818f0c25299e1978a669f6b04042a8855504f609dc138827d05f20bf417a80d701a60f1c28790451f69299e3ee87e92062378c533504586b6113c22580c9027a01b41478cf120853ed6069876b0ed2001410e80c90eda04f4147486790be215c1c683fd10ce3ed442d50438522410c42987dd10ae007c820818f1381410e82190390fc1410e0b29043101a21d444a8169003e26661238998a087410c10e903aa08741040b4821d101541060b2898ea07f1f640b48806a07b0c9c54d503b8fc2007c43b50318fc203843fb501f902e0c9c40f4de382ca407c19387f11bc6205a80fc1650fee207c6f1c01f02d225da49dc3ed14c2299c49d4a619bc6221406e87c88eef03c4197831f0ed61dc43b987770ef21dd43af830f064e038c5304de381be03843dc4a6794c2299c1a2897a92770fb40b2893b0fd2291c0c6897a95071e543d083270f350f0614e810d1c4504062a8855504f609dc138827d006e378c287810107820f1c1a9466d813e302a1e0c0370062005c17c82fd05ea0f040698133203e1f644198767109e0a94541833308720e0c06287b320620b340fd866c9507213c2278005089610c4214843508660f9c267857b108e02ac3d9885109d215840628fad01ba349c03784ab1505407e099901f089e0014225903d086210a421a84330af602ac14880c5026240ec7d3c1651f4d40f6099901f089e112c0b28333085610dc1c180c50af63eb40378d83052240ec7d3c7e120663e9c444503b82fa40e610e87e4820300dc018825b10a61f74437810106a60f0481bc17d10610f06225816505f20bf417a8c0b03da027c05c8c8503a624b421984ab1be904063b48853002e0c6c1a683c110b640bc211886501c20fd4080860d0cde05f41c583951062217c6e5886a9bc709f46f150358ec205f43b35033901601b43c75031900e01b43c4502f886a03c41f645e5829a17942d5502d840619a2280c50104ca152a815c2d71a7140a6002829305b23fb2813ce8309912d965b28328a04b112c0798d3b01f2133c13782e304a5408e442832710ed40861b58bf49a7703cc69d80f89b87113c6e1501f889e40761ec901b9d4a0cca80cc165002e006c00c88570fba405e23681b2a02b059423581b2a027245c47b850110dd40463fe87ff08ae1fa2807c20f17ed40361598290a01722a425e8836a01300140b281d7055e01dc10881d4a00b05941079004a00f0594802c2af03a5400e13c800500f601dc107802917ed400615e8165093e084c0ea4f05800a3c127ffc38b06f93ff610381ec9ff70abc0974b1581e204140644ab1800a0ab47824347864e0d1a4f3c165113223642b18b1513ce06fc5584ff990260c3c40d4ff7805e2fda02cc05700b2204a7fac44b02ca075c252821303a53fce148876c9fe30e2c7da49c1848e27027d1c2050169019608281db00ca00c2034c10501a601a47d14fef800e00145e04fed82560ac41484d93984210ac6c94d7d848a2ec60c28bb101d126fe23e8d7c932b26fc11789949dff13cc2428efe9fd70f046e14fe9861613dc5e84c378612059472a81a9186e3f9e1a780349fcb0be41398b1e9fc72d7c57d48ad81a6035411383b3191d0c4e19d8312915722ac45684529daf003c76b4ecd801e3b3265bccb719553f860098ea09c8f01c47234d3782ee0c7c2508472838f071c10b81768be7012c0ad8d3681530b7c054405f8be6017a7efcf0715e53b465b28ed09fbb1d0c0be873e9fb711e42224fd988f611127ebc1b917c93f561e58cc09fa718d43684fd1831a2e9e5d381829f9f0a846cf4fcd830a2e8419545d5860617540c04c23860a308a7e5c01502e13ad61818eb49f9300340c68fc79f7a05c275bc3b91d6d3f160c68180898f131c0f64fc386960c827e0c00b175515e62bc8c069d6b000c75a495589e63d9a4a0c1651a4524ee4a0895501be24ea4a0c0e101ba25026dac5471b693efe37f8b7c9adb07746b64fbd975618ca367c23f1f21)) (q (ReplayFast.packedGroup 6 0x12cc42885b3086610b421d8291108e0ec40988a8a8c8b0b0c1228a4a8587063c1178b56854709f4138887f04ee214c0cf8231132604040b2827b04b60be417e82f5058600c42ab8645111a191c0f688330546063c25b8aaa8de30bf417a864703da113c00289c3015610ec2a14647889616f426446458a3e059412d82f905fa13ac27484af0b7a318c4498c0b013602e43dc81d305aa202c1fec5af054207ec5f842c384e209dc429819f0462264c08081651331067e118899304f609dc138827d04b60bf422a85530efe25cc1618467006e0324374876b10a621dc1fe80d3020604cc30790330c8e05a40fd819e858709f413889730efe154c1188993020209ec13b864505861ba6122898685870bf43bf827d04e209dc13d8101132608c42a98645018e032422a825b05f21dac429887f111a0a8c04d82c28c8b338422a844f0896096c17c82fd05ea0d4432284c908662632325c20303f6209a322c16503da259c151817d1096080c1c7864b033e191437484db090e16840ea8d268c9705f44188165207e380c0e942a382ca214c44688330406065437786f10c3e192c0cf81691016074c038804f206621ec15184250275270642088df096a239a4c6c42d076236424b9c0f1086a03d23bfc27d04f600c4118844f000a112c13882f905ea1dfc05289ab086a10ec0b0815b085e119c199828f076216144bc824510fe21dc442903d11111dfe4c9827118163f7413889931816259c13e827b07ea00c422a82310202059413b825b05f20bf41c8877f08ce26344298833010a25cc1178968931b08040b2903702fa20e41fe8103186a183c027864703a640fc0cf477f92ce112c266877f109605f4446496790fe05f4420477f82ca1dfc4298833096e26323bfc165206e05f44c684b310a210cc21d80f514c2259c3d943f5a06a1daa118c993020209ec138827d002e0fd4118876b0e6a00743b8877f08ce26ac60590349357001422582fd05ea029c05281ed08761322118c3f513ce005c4c9810104e209f400c860b0e861dfc2a984670462270c4d5423180321d0c002816501ea1d4c07082310a4e1d7421d80a51357302c0be89aa8eff155c361c3590c3b0f9419943f585fa005c06389e7000a112c13d827104fa0be417a877f09a20fd43b58ad1015607b4264821d0b6e3fca1fac2fd002e031c3bf84d11386264c10180c913ce0404227844b02ca09ec138825b05f20bd4161843b02b610bc04d828f076216142ce82a507ea187446e88fd108e242c25b86c28c3b063454543f5809e224c41988911f4e0b4c5de42c389a2270c4c9820300fa013c080844f000a112c13d827104b60be417e82f5015607b425784c90b6e10b42de859d05220ec42ab813108aa0a94161887f110a1ee44448fa7071e0fd430e42c3800a33243e287bd071e0b0c5dc42a585320a94453477f85fa005c063807d13ce264c080800504f609c413e82f905ea1dfc2ab89c10a3e1df400f903b1176087427584e914ce225463184af11860a3c04d82cf0b5e042c4c087c08efb01f400282f905fa0bd43b5877d043a13a4533876d095e1e04568828f059e16bc3af810b13031cb43148e208eff0bf400b80c700fa279c4c98101000a059413d827104fa096c17c82f513021dac3be8a670f020b3c56880ab0ebe07b425784dd0b4207543bf8765054a07ec3348bef0c4216bc125815095a3026c81a49818aa60bf400b80c713ce264c080827b04e209f400f898108ce40ec56880e101ba22d421a87be95a3299c46182cf15a205f441c4ad180fa00140b2825b05f20bf417a81ed013613743e085a103aa054445f880f0c420a940fd866894cf001417e82f5087602ac26281ec9303059444689c301ea23fc070898093cf005c4c9810104ee09c413e82fd0ed2406400f874110ae031c4e0845513ce119c43549e790be1da442982fd05ea1344101838f13862194070903700fa07b404d84af0f6a136416686e78dce05424e1c00508960bf417a8433086a13240f680aa9383155c796835893571d9c00c873e933326540c7898e81fb183407e498d931a265a4c9c27b1332040413e876104ee1f741388165135603d4818899293571d843f08165086a03c43d780dd1301266613b827b0fba09c43f082f905ea26642d982912071266613e827b04ee1f743b082710fc2040422781650a860fa421a87af01ba264e539822f1491263611789c2930b1cec01887f10ec21f8400280f10f5e029406e89678106259a4bbc977045e26124c4c7fd0e761fc4002844b02ca200c26484b303da1f6405380851d6228324c0c24704610df634d837c8e43149c118ca4d045e2a12080c27b04e209f42a882310e4204043f08761087210c40788a610fee16462938a5c8aab1cec00dc01b0fd1040611881010aa2155413d827104fa0bf421c843101e226043b5875f0ef2038c2c84981886210e4530859112ea006481d874306b20e0c063497582ca25d44c0459182ca16444e08975831e25da2c8c165031a1642390c231020215442aa827b04e209f43908437087210c43c0889301e229844ba83591186007c4c3c247130d25d617e82f5070207b43b9c17d10a11c8621b88028b2306641238ad08463059413b827d05f20bf47da82310e6a1dd41c885910ee61c843b281d300e6034a49dc01d0ee11c8613e82311f6a) (ReplayFast.packedGroup 6 0x1d4c4a1c16900b62742315c8030fe61fdc4a187f90f5e1f6416983a10c553fe627d816501fa2ae480080050b26137c609813120b23fe43f987e908861fb2764cdc309f6147c0b28ab92002113c002899918c612742c984df1eea2ad42a182d9085204c47648ff920b3233c476844311713fe60b28a99151605a47fc880e9d93200c3f987e90fe2250c3fc87af0fda1f941fb838b0ad2305a0e1c0d9164e0afc28f816515724004227800509d2139417b81f3041a0864243849d0b262fd47608291028a04c421584290666150c798825101b61d1c0e188030fe21ebc5f887d88e8f21c442f87b517e220c20e1c0350666113c225816504c636744a8880f118622c43a388ab10720b4c0e14d9da07e05a43d8882d102e2fc61688bf0964f0afc00285b30b7a10b421d85c118ca0a44274849d02623b040a2498582d225422aac0fb0aaa261255cc21703612ad6275859905fd26662258df509c90da61c6836892a325443378345067a2ae24a8c99103322ad24a7c50f0aad252613e855a8d2709ec0bd81b08ce70b4c3394443872610744cc41c3883a0e5c02d836908860fbc4a882a10385110e02d83970886178c2f08c390166252403e80850712253a1b4c41d07ee110c349836895a706340c789a2959707944fe4ab7831a063c4de4aad954e3b24556494795962adc1dc8ad28b372c9c17e855d0b36251c2c98e5709c92c9e2cd89471cae13a22cdc9470b3613b42ce82f90ab9166e593859b0932114a2cdc4eb05f6166a593c947164e114c17d84990b3d251e2ad82fd09d61264229850d0aad25161648d9d1f29250e4a18417083a251a4a1c945082a250a82bc2cf0a4e306224dc49b0b3d415613b85110479414e16a85aaa0a310cc5c9504f831e0742826c42b085e02aa5ffc1e517fd2e4e277848317250f7e27a83de9da30c14768504b87860eaa34ac23b176a335434a8518a09314fc823c4330a7941162788dc49f330f142788f98a087054c820c10501e13f46206865e9d3700347e84e3d9d3638f281ec439066540e60ab80f8a06f30f4082843501e140d60c381d09dc3121471984cf041a3c6a456c657115a1804770503385ae0b84094501f87fa0b940944b6586762d9280cc23705fd3dee1248f7a98f7151c1e9824918f53fce19d8d088177011c05d4fdd8dc633e46384bc189ee0c2c5e04fb5880a2bba048c03f015e02442e54fa7828e0f2c07c43df87be406a61cc1fb05420bc2070c25f01c203fa087c10f026d30461568c108cc3140c3308c389f473a742188e168c0f180c32c86068d431a841d14f2d86d61b12661c2f305f607aa2c0ccc3086216026c2c09f1b0930261048c09035d3cae135825305e608f2670cce1030104761238ce681db04740764edd87ce0cca75ec279036d3aee75d80248bbf03f4126853e80730c6c08285df0072019c06283e71d7931163608307188a05ec758c06b1d613af60b08f869d630adc0a24e5f86623e1c1ad4e4f885e3e1a721c1051c0538863198fca9c23091c6674e0386a600da6f1cebd01ad2e060c7824717023f2a6dac2471b69378617d82fd047930be19e818d185d366e0c78fca8a13142435c86c69af335e453a83e1165d35e61ef83e314c934fe1e28d3e9a8b351406a4ce1810a0092664c4370665321e18280410016174a62cc21704da0bfa623c2bf01b107660ec8f6703a530d62d884850995303e01581088edf0e343b74bf1811a12f47a646e784f206ba351c195011a0b44373437f871e12dc0ca86a306fd2fb6166815097d3129472184a897a70acc17f4bbd879203625dcce1118b219b25abc439086203ca574c007190d2b4613d82fe94cf13c46bc49e78556397a4e1c21708d613a24ccc3f7061e2fa24c9c4670ab5263615f8faa930f143c2ae49779e560d524adc2c7029d24ee24e84e6826b013c09a477f8a4216aa280c50f0ab10fe61fc85008efb0e84727476584fa042239ac27d0ab11c8629385aa8e230e5426b46f1859212cc2b18d068cdb0e747d1466b95462ba40df89d887770eec2c6464f88da2f8c2ad84ed0a35070e0b4866b0c9e070a32fc4f51bc119162ae81b3036e083c5da460b83ca28721fec2ad0cbd0a8e26e8c428463003c009895a82031c445be40fd84f609dc138827d089e04044c980fd087210dc21889730a86155c11883fd0ed640ec23382a287fb113c2a183fd14c21d7c071877887fb05941fe860b00321da43c087210ef1182e0b2875d0ea61c843a043fd82ca19b40c6817d149a214429388448547005c225816505fa1dac449888d14c200643a1866d018e36f441984b5031a292a118c10104e203f421b844f0862150c2ab842b076209f44b9843904f609dc118803706a23642118c6e902ca1dac4298a6112ed067e305893b0e6903f6118819f132603f4151827104fa25cc122897481fb0a8c0cf8231132604040b2827b04ee09c413e82f905fa00c42ab851f0c8a134427584e9095e16f46318c0b013601f405c81d30de2096c07e83fd01ba1dfa1fec78107fa1d9207ec07d04b61df407e877f8faa1ec41fec2cf07f903f6166815101fa1892378c76910e21ed416785af01ba1cba322c97305f20bf417a86470de207b406290370c8e07b40b286450efe05f42258165109640fc42084b303aa01c442884a50b6616723bfc44f000a05940be89671096)))) (q (q (q (ReplayFast.packedGroup 6 0x164c25384ef0a2a3dbc13b83bb111611062a1855a87770ef418583090906164c25384ef0a2a3dbc13b84fb0abe3e0c26e846709c60e2438f83bb085a15f41408401061211044fe8e2d1c562892220c42d0afa0ff414084010612110471682451c5620d40f28b368e3f2e4c71f85bb18011106200842d0afa0a0438f43bd8906164c25384ef0a2a3dbc1de86a90afa2e4c140840108823e0c2338bd108561d54197842f085203e438f8af90ec70f4412588848e3f29945cc8a748e3729842aa819f12f11ade35b8921123a023448f44418d522e4c7b78593090613bc2be82ad094e103c22046a98b2613bc28a8f6f085a120c2c984a704ee1aa21dec4830b26129c27785151ede09dc1de8b930d5338fc16e82ad0f6d0ef62778483077a0f2c1d685931ede10b42be82ad081e0a3c2158bcf05b60ccc2a180f91676295430fc3d315cd1106147842b0fbe0b6463143fb881e0a3a1dec4830b26129c27785151ede09dc11c87cd0ec63dbc11c8be50906164c25384ef0a2a121c21483bd11d2114a1dec429085e103c2158441087e13bc27d855f07ee0fec3f1858b0e361c7438f86a90bc2187c1de830d06de013c62587e701963eac49589291262248c04181fd01651f9e3d084528fc709dc4ab890317b6264a3b1cf6f04721d8a3efcf9b09d11d8e2418593094e13bc28a8f6f04ee1d8c3e6cb930b761ede44584e305fd1d8e241859309de13ec2af842908a623a44818763103d0eee3db88b71042241447582a9083e0fdc1dd47b78f6e0fc43e6832715cd1f3647288db0ec620623dbc8b3118220441f787638552107c1dd47558906164c2778755081e10b42be82ad179d1d5613b8b930e9b0b8c3a4c5b304a500ee1a88cd31a2a06a401d46b189ea0ec2349c23b01b119ce02380b91f2d17c610482df03d917760d483511a6d169e09e8acc8aa3164c1b8451187a6092c73944e5861613d46b340618be22db40308319026638ea24fc7290d5a0f5a138c271093e107c2108934893f09c4499842712b109c620e8423084a24da0e1c2710566070c183851106160c241a986930b32127c272803501ae25243b283e901b20a4c08f80f9049e0a42272c2710566127c272855b05ea0a42272c21909d209c4159849f0b3a167c0e1844d0aa216f455a82d705b2150c2188c62893f070c183830b0b321a4c184835304e218ac288849f02f611242af888b0aee1ac42c98df309d613946fa8dd703e60bf410c84af0862156c01a851f0bba169c3aa88b28b4f00d422684490f6e169c40888ab0fd620ec3a488c5116e0a84131839707de19ca2d3c3f70ec6169c1c9839b0e991ede20e841511a11d8e1838309100a261441745a78b4e178c39645dd90b2218c42e88730f6e0fdc1c9841d182d09c60e183070c560c2c2cc827115b61ac434981c306120c1c1a987df006a086427585930fce156c27485bd156a0c2c2cc85dd0c56127c288800708921d8c16f82e1099e10ac09887e3109221a43fd88d1104a23bc3e6890d03ee0a841318393083a0fdc6cf47df8d6213ec0e183070c560c2c2cc82710d26127c2ee851102f60c2456d87f50fbe19ba3fac3071336066c3fa84430fdd1f9e0e1830706161664288827d01ad1ac60e18307061616642888e7d01ad166628783c884e31a4c2ee81c306120c1c1a98511093e05ec3f3881b04e215742cc8219006a2542138c27d04e21ac22ccc4eb0b26166427481c30a221774349849f103605ec18580070892156c55a85bd103a3dd417084cf085604c454588d1061e23ba40ec511093e05ec3b18ac2893f084c24f84ea90371f9c40d816910c60c3c42e481b903a0c3c40a47e78fea0c3c3f747df860e0c241a1834515651ac60bc83070612380c4a886b10fbd1d8e2ee85110386113400384491036225c3b187e7026210ec21a8dd710451f9e0e185110bba113421684290fce208a3b1c30b0fc6104c3b14897889a11244458585085610a426788238a86208a445c5b30b6e208e2ad82fd09d11f8e185830706121f8a40dc5dd0386144410684e9098a1f9e3f38949129e035a3f3c30b060e113418480070a8610d42148eff02621d8c3f1ca9906762a6a3b1c8691142087444545dd83860c2418383530a22225c42c85dd043a21e22eec1c306120c1c1a9851110b2225c14c82711a8e157429988c505921a4c0bc87eb0bba084c10c8811006a05a45548199131d17760e1851110b21a4c3f582630a66231427d851f09d613a424f84af102216bc0b485dd0e4d1a4e288821709d6127c34946b1860e0c244a8866f0d621d8a3aac307061220744c287f48d63007c3f3821d0fc5144613b85110ab9166e55b89508387166c0b281c30aff0ae482a41c38b3603f4227855b130e035c06c8b27038610d42a180eb05c209420e1c0fd0ab6261c06c8b27057e035c2ae84fb03863c9c35883530afe218442b84430c56216a358cf2708962fd4190849d09d60d646fa859f05ee04142188251177d15fe07e855b1e4e2c9c15f89871b8615741a98ec91b9610c4215857f0c5712741b6457f889e150c25782bf0a3e059407e8ab9200200142258ff909d6167c2bf82f7043239c4760855f051e00d406d810b0c56274440d86b11046233c4a187549037059445889851035274639386230b4e1f544288e0f0eb91ac620a81650d62101c1d0881f1196) (ReplayFast.packedGroup 6 0x1c742558005063a0a3c085812500f619d4354871b06c31ec43e981390f050c7627d833506620c7c22584ab000a059417d82b1036201ec33a86a90e363e1c2cd87ae84e30cd418f844b089e15ec138840b079109c6382844f0a8603f4225857d05ae0944079855d083e0cd418f857b0e3a12ac28f855f077611cc2f8879118262fdc138802915ba0c74469839906c10c76187831d11f60b4c421479182ca0bec6f0871f851e049406c43bb8776139a20fc335063e112c38280fd089e15f42bd854305ae1c74255851f000a157c3c8841f0a9e1c7c17f8c1318221dc414b807b183a1aa4337840b07260c3c33a83c90f8e305c47d4791866a0c7c38280fd0896113c2be857b0a860d042ae871f1822102c6098bbc8eef0fdc1f888e88ee310ac719471f89c211cc1048c3486831c1407e844b089e15f42bd854305ae1c7412880f301b6147c7a483408e3b1bb415781251fea0724804434189f60cd4198831f0896113c2be855f17ca1c743ad871f07e2240c40f8495163a0d04591475b91b2235416a8da10e4e1cb438b8629036a05343cc810b0eb30ac4147471f8e3610742118675019a23da38ec7b10fa61f243e1849507e21c7a20fc705089e150c07e844b0afa0b5c2ae84fb066a0cc428f800502ca157c20f82ff0362304c6088297055e2f9403d866f0cea1aa438d87b10f061f4c335805d092a0cec4fa471b8726305c416891b092a1c7a354c3350662059419c83f10cd6207a33ac423084a1eaa337c7c311b21fb442d881305aa098c220c1fb1a0d107e2278543089615f416b857b07770bec1fd436191921f0c35488d8863b0e4c18788e90ea21f1c47888fb07e2414c60c872b06c21bac70f42b581460e2212ac16512a206340b28441135d05d627785931ede145413b8255056a0eec10982ff0d460b745c9842b07763dbc12a821309de164c28a827702ea0ad417f86a318220b6c20f831d05ba2e4c24183bd0942121c27d845303b2013c0368271085215e43ca879f0f121e6c3d6878f0f420e341fb84bd20ad15e662088f7117e238c1b488d4883f3dbc12a82b509de164c28a82770776084c17f86a305ba120c1de846718c613a218ec4ef0b26120c7b78255056a145413b83bb04260c742bc81750942121c614841f08a515e67b78255056a13bc2c9851504ee0eec10982ff02ea1a8c16e8b930942121c2348579083f07643f687f10fe61fa40278368877b0b9c16c857c863b061c2c98f6f04aa0ad41dd84a1077a00147fa832f006a01dc065819f01e2107c18e8dc307d90c76078800502ca09541dd84a1063a164c7c18975134611043e0887701ba1dc2220c18f0cdd107e0788187006a1c6c3bb43bd89de05d45e843bb89de120c0ba84530b26120c25284ef0a2a11040ba8f830f6e3dbc12a86750f4e115415a8277090e13ec1de8cf10f0a107c3c883bb112205f4427441f82ca01c47d743bb8abe107c38e86eb07761d3c61888de8777157c20f871d0dd60eec10184da877723fc3ab88f107220eea26dc38f09b5107e72e841f13ce23b43ad879e8ceb11542c98483094a09dc24384ef09f619d42298bdd009e01c403985bb0afa1e143ac8c410f121cdc3cd87cd0f491d6647189110eb2213c3e6c08518ad1ede215843717251e9e1de817509de164c241848709f6157c22987f10fee20043f987fd071e0eea1bfc32706fd1e46678878b85ae094a3c2c2d917bd11062c984411ede13bc7a2475b824a1b02220cf6f09de164c28a827704aa120c3ad82b505fe16d42be8b93085211023adc25505ee13bc2c984830b6615f45c9840f0dd90eee1f783ba8db7020451d46a987ee305a2c5c14707962984071876a8a631eb43c48bf10f35107e20f858a8777107c36d41759ede095415a84ef0b261454184830702ea0eec1a985310d520f2c22082f70dd9110613b84ef05fe304416e84408e5f1cbc2d446a9877613bc2c98f6f0a2a09540ba82b509f60a3c5e782dd17261aa436080d5077a150c4a443bb89de164c7b7851504ee095415a848709f6157c1dd84a1042611a423382ff0d460b7460882d917261d6c354c4290d511d6e3ad883b0fd605f443c475b8eb623e422188d68eb70fc438f883f0fde05f443e471f8726108c36dcbe70e2e162a354c8cd11d6110c45b46a389de33ba298c48319e10eee277859304aa0c1c24184a507763edc734836e8777164c24184a509de145418382551ede09dc29884ef0b26145424184a51ede09dc12a83bd02ea1b0422a82b5090e13ec17b81d3009e01c438f85bb085610bc2be8c1105b20eec62088f9122624143ad83ef08421b6a1ddc7850f4e1e2c3ce87a30f22038c35141759ede095415a84ef0b26145413b84830776129435487cd056a19d40ba87b68f9b13bc2c985151ede09dc12a82b509060eec25286a919aa0c1c29887b7800e0bdc16e82e903a601cc09446a9860e120c2c984ef0afa0a34298c1c906dd0eee241859309de084c64d82ff0b7615f212ac2550d5210bc5c9425589de164c28a8483077a3dbc13b853107761d542be82e30a6609523aac2d704a114c63aa80f8877b10a482843bb9ede13bc2c9851504ee0ef43db853107751ede241859309de1edc216857d0856001c05580a504160ff23dbc007172638fc21b82ad05ba02ac76a80a48a630c2c18483ed085214c45c943bb8906)) (q (ReplayFast.packedGroup 6 0x147c002844b0abe0bc4101807d01460b441a4c42b0b090b4616b828f05fe042c10883bb029621c4428882d0c52098c1688c38868f30d40e1854f09ba1682178c0b10e0a03f422785430a3e0014225855f064a10ac2c282d7051e0944085812b01e60eec483885105a2053431286ad07ae0fbc138c0cd11f5080e1c480b082670c7c46c88c311f60c3c12a40b1887a059438281390afe113c2a1851f000a157c2bb813305820bcc17b824f05be02ac05887bd0faa1f143da87b30b5612f439586eb032a1ebc0fb8944832b03f40b281b108aa11a40ca87ce8163112c26780fd02ca02c45fb81b1002e11542368469063a080c82987290e561a343758271108222bc46f83991ccd09c61b0884510720fc41c683488407241c473885111862454046837e8163112c26781650afe080c48388a911ce21c440188510532098c0fb808d1f2a322417886210d1e17fc4ad81510216043406f87ad0f0205143b280cd009e005c47d80b10eba00ac4c688c3068e2362101d05317de09c41b088310fb2125410181fb109640044034361811a12f450c42719136217c3f8884103ee3e52099c1390aee0594382857f01fa113c2a1851f0abe094406d813304e20d8421f82d520a61cb45f7862902a201f477081ef0a621d1c15f82ff03e612545f8889b1f2a1fc224ac8371f2a1f6221fc51f000a059445488e710e21eb440182c705320afc131843f20023dd442880ab1b3a0234502443f91ce38cc48a902d0c42054403e808d03de21421b0c27102721c1407e844f0a8600142af836111ce1eb415f82ff18b20824719831d10a202ac212c08d14310d86227854301fa094406d851f02ca0b54829872b0e5a1bac314815100fa305429882bf05fe31647c381f3042a0c740d984550a9e168424384d50eae020c46f427182ca1c1409c857f01fa113c2a1851f000a157c3de87d50f061f143da82c9057e16ac17f8bef04e21ebc62c8209042a38cc055831d0f661ce40428a1884e307cc1648f94826b059480b4133889e150c38280fd04a203cc06d81390aee05942bf851f000a157c0998271026a0d8421f87bd059216ac5f7842501b110fe28f855f05aa414c086872d113618a45f88151106e01f477081ee884b03f42878987019e2f8c23387b50f5e1f3c1018f9486c3157c28f80db04e20ccc00283bb0f7a0a7416485ab0e4e2eec7c38137084a10843e18c050f8d04d628f81390aee113c2a1870501fa094406d855f04e20ccc3ea88a911ce0b1c14e810d026a10fc71141358aee22a408682c7053a113c2a1870501fa094406d814d0c46189c37586a7177604d446c84251c4504d638280fd089e04d417f81f306c213ec7a4850f06a623ec1868421077d0d8607e855d0b421154233848709b6245209ac57711520a742cb813506e109c613889070faa22a447388c3058e043419383f1029a0f5c356862484e31254138889506c21efa24ac7c9113a0d8608683ba84e300141f882710f7a1f141648327093e16aa138c3f10776414c086872911361ab419383d682731c1407e844f0a86147c225855f0afa15ec16b825101b604e4215833306c213ac24a857904e222fc48187d311c60fc4193849f20a515e63c187a115061e5482983f1093d13ae092875884e31c14225844f0afa15ec2a182d701fa0944079813908560ccc0998495084e0aac1b080db0a3e157c13883bb05aa414c393872d0e2e18a40da858f02a213ec03e855d1dc2042c14786ed05f601f424381651e36139c693847317e202040d780290e9d09c63e487c504e21efa24ac42b01fa113c207828f0dda0bec15684950aba0d4c18d851a892b001422584671c66129c0f6837106da02ac18d8cd31d7d0d86225844f0af61c142a180fd0afa0b5c12880f3027210ac19980db0a3e241c48d88e7081e0a3c37682fb052e0ab4158882d10e21eb4213827111863fdc205880304c605a41b0866111f60c6c1e48f4906a50d862438491122a119c275427187e20c9c1c686ab0bdd04e622785430e0a03f4225857d05ae094406d857b0a3e157c38e827105f60a3c0858125092a0d841dd882d0f5a04e448d44958f8623641ddc2d50bc909c613884af08961c1407e844f0afa15ec2a182d70e3a12ac0f684e708560c721a0c493092a244218ec9c11aae12f425b891485531f0c46c883d17e2231a138c44b089e15ec205855f0e0a112c227857d0a860b5c07e825101b615ec38e8271055212ac1a0831d1e92103c14782fb09d61dc218ec0fd0896113c2be857b0e3a15741dd841f063a1dc423388b1101e22fc42b842b05621e5402e84950a0615e220fc1651d2d0eee07e855d07920c7c233842b0c8d0d06225870501fa113c2be857b0a860b5c38e84ab04a203cc06d851f000a05941a0831f17ea30ec2ae8be307761b1406680cf0856103c03d828f05f607b4064874713120fee6ce8aaa8683157c382844b089e15f42a182d701fa094406d857b0e3a09c415483411e920fec22584ab000a0ac403d8f871bf60d5c40788bf0f2a017424a89f886831c14225844f0afa150c16b857b07920c7415682b101b10c7607e8165047a1c7a154c0fd089e112c0b288ab0f86204c46a82a90eb613ec5f18e970cdd09c6382844f0a8603f4225857d05ae094406d857b0a3e157c20f827109f63d241a0831d0eb61f0a18ec4fb0896) (ReplayFast.packedGroup 6 0x20c3d980850e71020e04680830e7d0eee0b28a4b031a260a1ccc5550ec10dfe07e816508d22ae2191c18f141906463f080e30f5d04ee19e87e88163064407c813b0162001467a8cc9086e16cc2dd85b705a602ac1a487b910fe20cc046832314621d8c1e98a22869309140a64323886e0c8a1a3c015185d0c8e43f87b9000a16ec2db82d3106602ac0468acb14010b4e00281ed03de082c052429982ca3dda101c58b14c21d7a0c8c0b1032209bc07985b304ad07de3d980df0ecd06463a680b0827702c409d80f901e60b8c137874882d706640b2818d141504ee05885b304ae221409d814d848e297209dc257021904ce1238a448223032c066851a821b091444240e1876632aa058c0e10222241c16a82030162113c22581650abe091c442825701b634ec079884504de1e2c129857d0b0a227417b84010ca604ec432829902660534551810d0f423e1c06681af075a1fdc55381f7128a12f45cf413b84de1e2c44e825701b6059479580cb0a261e844748421078104ce05881110406091c442825701e609bc12982f705e6112c227878b0afa34ec42280e1120e0b540b2855f027608bc80081d511fe132c2c984b5162d044610180e10162113c22581650abe091c1a382571a7603cc137878b04a615f42c282c105e60bdc329834902661cd42bf84fb0b2607540c882d3022220c41bf903e8223036c0b2813b0e662154404829b029a044411086591f0e06bc3ee816b0ba504ee06d813b04562034398814d02220c8c3eb837f9f0e2fda191c1f7128a05b425c8c72827708a415081f5027619a40f28f8485a7059455183cd154d06460b2882d10e20a847c381af0322200a099c0f30ca6036c227816507320dfc06582f10532053408581451f0e033402781af0a32168424383bf02660b4c0fa81c10c9a2fbc31081511c1e01f40f280c71b421d72099c3bf08964004191807300da11c42658357077618a439683d50266200a1eac5210b5a12d448743bf90a2148442643bb82a2059470781e503be1d743a8813b128d05360a6866505110dfe1cc800502520dfc08687ad0a421ea21ccc8a90a4222921bfca8f079a2a4a1a4ca6706910d7e7c98668869302c41a382571a76080c1af852110a203cc137878b1152113c1d6844b0afa140412982f7058203840b2855f1e563e1c17881af019a0a6440183490f590d7e058844f075a0d1c12b80f304de112c3c5857d0a02094c17b82c11a76080c07081650abe22944268a671e563e1c17881af019a0a643ff87a9069307dc7ca810d1f250d1e101824701c202c4227844b01f20b4416480fd06921564280857b0ca60d7c533834686bf0f341e88a508693113c1d68881068e0f341e883a114a2194c444434794aa0f4c2c58195832a2b9a186c3d10c3d0bc6438852110d90b4e416852110510b46290852511250b2648c8527111d0ad6190836c853b09cc20f4271860a3b7c2224269819a04aa101c0b115f104ee114822b1a0d04e616c8cc3051d038605887d501c21f2412b87b901ff149c1228a5c81c303843e387d50f9202c4227844b0abe036c69d80f901e61ecc11f826f05a61e2c2be85850a0210043e8852107e61dfc39486bb0d5a0f540b283a50d4a197411082650a9608bc55740e18faa1f24058844f08960ecc1d680e101fe16143e583a10272095c65d878a82731f2407c87b90a4e091453d40e18faa1f24058844f0896157c2be87d3027203f43c580f90f720b3c29387210e4e1ca438b860d01c213ec281841f0f6903863c587b90fa60fbc1d9844f0276146c0da8783019603843af41398fa60ecc3e4844f0a2a1f4427e8521027204ec81580f88277095c54282450f7104e6079875f04ae298454240ff8f920fbc3ea80b1000a157c2bb87bd059204e43e885210efe1c9c394872d17761a9c35d860d07f21ed409d80f30ebe095c530826901fd04ee15c816504ea032c11e878309f6164c14e84210bc604ec1df804f06be0c341ba87c282731f5400285770f7a0b243e480b102ca03f42bf87b5053204e429387b904ae094c07982f305ee1cd427d859303aa1ec408280fd02ca06bc3d7819182d206444c7413982ca15fc3da80050aee1ef409c821d0f7106564a48e9d0ec904e62af87d5000a15dc3de82c90b561cac37581650afe1ed407e80b104ae094c06d8d3b01e60bcc17b87b30e6a164c21581d5204a1f140ca84bd07f61eba058c44f0a3e150c38280fd027202c410187c904e21f1c21583ef089e112c2af85850f960acc16b828f082a0e84128810b080e036c72686b284e302c409c870501fa113c2a18005089610ac2c282b305ae0a3c128812b019a03ca101c0b10856147c22785430e0a03f409c80b104060b7c12880f305a20ad406d80050896157c2c282b3051e042c09583bb04e10b4616f825101b6113c225855f08561614159828f1f623dd408583bb122a0e743ae42b5889e150c38280fd04060b7c12880db0272147c225855f056a1614159828f02160eec483890b07de10543be42b5885602c2101c0b10272113c225820305660d22101c0b102721c1407e844f0a86147c002855f068e080c16882d7051e094417f810b01b60bc41dd8803042a0ad2168c0b1089e112c1a4420381621c1407e844f0a86112c10180db04a20b5c1a442038e0a04e4058834702ca15fc07e844f0a86))) (q (q (ReplayFast.packedGroup 6 0x2e402e844b200610c4219821305864004266831d072e2c222ccc05d02ca03f42ad83db042616642dcc57f01b114860ec80730ae201b40b285e308e611bc0148521042515c62b8805d089e112c2dc8ffd05b20b9c21485848b7315c40398d85058616e42f1d001042516e6039805d089610cc6de42c3858607ba2b8c073042215c406345a983ca15e42c5c7f1011a1eba2b8c59700ba136e00284310155116e197896b08b6284419e8a0e88b722ec25b88ae87f3020c4b5439788b64042161c44f089639ac1de85b920021322039c59700ba00140b2821320020af403982c308a20e5c1038e6b03aa10c46d743978896136a161c05d08620b0a191c16515550b0e2cb8005014a07bc04182132002148c059c31d143101ce10982bd2002165c02e844f000a0594039820f036209b40ea82f501fa09e42c9843101e202947358083208e112c26683cb02ca02cc219831c816728ec5068a3d1402344c51f40738426400402e816501660e5c03982f507f2164c2ae8bd90862165c02e800502ca02940f78523063a0c8c161407384260af40ec859700ba113c002844b0a4615c40398429025634a22b8c1d90a46001402e844f089601dc2148585027a1bb2291c43300b913ae218805c872f084c8008597000a112c1cb84511cd6136e2668437099511461c380a4872f084c800805d089616e421884c8840b36842d487d10a461ee2059c213057a40040ec804f02ca1cec3fe82050166081c0ea84870b26128c1cb87ed095e1c4473686eb00fa39ac6058f1b05b22f6421f40b38ffa0e7410285970f5e157c3ec8081016617e45f7862108a215cc2b887e50ff204547d244519ab236844014397842640042cb87af03b2013c02e8005090e0e5c3ec81ef086202921cbc7fd0e76020473684b708621fc20b5c005014a07bc2bc84db02d625aa1bec44f089615ec275857c858711c421882c283b305940eb81d90946084e02e844f089610a476d41d983b2400410990070896113c2c1842900b907660b281d70b2e01741e58451089e0014225855f094a152c5f482bd0b16076405182f705fa083c6f08431085210cc2668585063a00741478335021604ac1be8397019a370c5fa85df0107020c3e2874f010221022efca3d144228347618a34872f112c26680310bbe14d42cd437d8e761fb41cb837c8b3703c400280a302ca0eec2f1859b1419178e04186b70f8a037443f45df806211c42bc849e89b7020c0f288408647020c1918a3a8587059442f84db05862b3a2cdc18d12e10df618e87af0fe21f644018da1011a0df4395457982ca15e200ec0050146059401a84730aba166c6ac845b0bbe079441888390e7e00744ca45df82d625ba2cdc473006a05942cd845b156e2b3a2cdc473000a028c3d7873b0fb2404436d4597886a01722c5c165057a3eba289c247138d12e61178eb6893f127c3f84491851e0ac415680d288bb0d0c3f4427f90fe20cc25e8892846b15fc06b419f800a084410380a68163091c12289ca80eb001422581e71a0901760cf80b1089e112c0b28439085e10ec02e857b05b60acc147811f05fe056c0ab82510a8601d4164859b0ab101d62258075099207bc18e8b4a80eb001410c900100ea27c402c849d06e1067e058844f000a112c17a82fd01fa067c137853f046a10e421d815b0b2e144c16481eb1bae2d2c18e84e7200212740838ebf018e162a11ac2f9092202c20cfc2f9016208d4248401b833e1cec00d8760846b08d4058827f0b2610ec2cb427f88ba34ac11a80fd05fa0bd4058844f000a112c0b2827f04d614fc07a84b901a20f2421c843b02b60c6c2cb82c903d629746eb85df1b0636ac8008f2d063a2d6c56a85f516b1177e17e82f902ca074c062858b80b2279225cc0b101aa10ec289427f8b1603f405885df04fd117622e815701611176058843b01fa162c23a8037046a0bf417a80b1089e112c2cb853b0a26164c12b82c902b607ac72484391bae178c22e831d033e12e22f1c165200212742d38059139627dc4ea85f513f5162e05882730b1610ec0584235816208d421d82f90162144c248cd2f00b908d611a826b01a50176227844b085e10ec2c24057800a01d4404878d0fba21ac437874100ae124402e45df889e10ec2ddc1570b6f14ec12b423597ae03f417c80b104fe10ec2cb82350b4116ce12388528b3715fc28780d88b2f0be417a844f089615f42bd8127051d163e0b289b88b17144c0694579956e12e40cc8ace8aab0bec0f643f982ca0bcc794405987f20164409454b88963e02290c57f01a5144e227844b0242047c2c24501857e034a26dc8e108b2237a168c2e11a710b2616882c91201117607a846f089e14ec3ff876120220b448188a8085a30b4448385231109116e22e890f08b622f222ec45908ba22ea25cc165156e265a24fc7ff0ec21fb43fc83ff1fe1006600c85fa80b30fe402c878687f3127c02b83f8893f1cdc02d8798892b1d0c10e8744891f2234451821d10d510fe3f087e51cca1f721fcc0590e950d061a083f880bb05944e9818d12c9016602c805d0e790f560b281d707aa238a211c165042a00a40d7442182ca1e1c541866a87ab0594481882b07aa22fa203c44f0bbd0fee10681ec87f3209c247882a87ab0c9c33543c19ffe105c66241b5836a109c62843bf8846123c6a9858e8107) (ReplayFast.packedGroup 6 0x20f44268fa901fa261c2dc42058196033428c407580ba10c42cb805d000a01d4102843305520a2c05582d905a50a2e0f780b2840b01d402c859700ba0014214843317263504102407580b2165c02e8005089601d42a5842908660aa414e81ff17260b647d4820d08a207aa03ac05d089614e40028597051602ac0f48075095e01742af84c508520aa422b828f05fe042c07e84088517017422582a90a7207fc10bc2d91d0504e602e844b03ba07fc002859703ba13ac055813900ba10a421982130552115c10b80b300ba10cc02c8429172601cc00284e71d8230ec0a7421780b22e4c002859703ba02ac039855114320c7427382f70432169c147413983ba0174225813903ff10c421984ce827301bc0ff81e503ba0164039859700ba10c4214843305522e4c2c5817d031a0b0c4d281390f62023440b413981060af44f08169053202fc608406f80b2017409c806f03ba10c4214843317263e2c18e8af483ff0794191414f818228b41b480b7102628ac1b18a1e816f06fc50b406f8b2e053c3d98073100e04e402c805d0abe10c4214843310822e4c42882d51f16212c18e81ff071e16b439585e10dd6136422a806f1b76124c41e406f82ca06cc00b8457042601642a8804f016e1cfc10a806f03620bd424f414f8272082414581ec827301742188523095e01642cb805d000a112c2af84cf099208241bf84290552115c14e8b9309220b6414782ff1bea01f4228810b035a053c7dc806f0781016609c8523059a016402e844b086214e41f484cf06fe199c29041398272148c1be82cd00b212bc2cb805d089605942af8501055210c421482130a72133c2d0821705b207ac26e849d03621104147437d85e60df2281c503202613f4436450181fa1562248c2d917f90a7602e844b0862115c280849e82730b34154829d01a6148c002859700b20174166827908461144227844b02ca10a42bd812b05660a3c09c85a105ee39640d842cd859a05946f08059095e165c02e844b0abe10c4214843304260aa422b8539099e33b42bf83fd0b1e0b640f5849d0922110603e810b0813053c1e0c7c311b226046d042cd80b212bc039859700ba112c2af8431085210cc10982a908ae14e426785a105b20834151849d05fe0a3c0f581c304b6042c03e814f0882216a0a7c3c1059a053c31386290d361cb42d68fff11cd0f063e287cb082e3ffc2048698859b0b5416688e71232242c449838b078209bc1ff878088831f0c40988d90fda0a8416a84408a07140c809454b80ba112c29cc4310866132229ac80b02d2214a290c44f1d59127e2cb805d000a127a280c2d9099d11c62d88de488af084c15982a886fb0afc1be405980ba016422b84330a020bd413785210a020bf417a81ed05f201740398597000a11c429a843101560aa406286fd051d12f642f84bd106114d60f6859700ba001421880ab018a01bc24fc4290cf60aa2238c50105f2168417e82f503da0164137826d00ba10cc22b85350b2e00c424f849d08e210c400280a302ca020c18e816b141a28f411787dc893f165c28082fd05ea07b400280a300b209b4137803105f2017429a855f0862020c21482a9051e042c24f896b031a0302280c05d00b210cc28082f71ce20fa4129450180b2140417f82d70551140602c845700ba0bcc12880ef0a020164179805d04a203bc22b852186fa034a22bc05d089e112c0b28de104d63cac608823d0a720ae42be405980ba10c402c436983ca271215ec1bf16210a9e403873f00b620f202cc59700b20b4c145c2d9055108160558a1280b300142cb80ab00b2284a060c165140901662cb82c30106016400280ab02ca0814140821d02520a646f082b70b1e08f409e82731df60302102c5970586020c02c8005015601cc10287b3106e0b34145836908ae0a9c15e825b04ba107c14c42a7900e0a84153829d0531115e039880703e607ec0ff8c9b0fb2212c63381ad09d10da641b82130b2e020c00280ab0aee15cc18e8d7b1ef90a9e4038083000a02ac0b282a705421e2414c8de10b1e031c09e8efa857b01742af8d0708662142102c5970586016403981e505960af41b487b103ea08140be87ae840b01cc2cb87b1010601742af82151936096c07e827305320a843348bef040a10cc3ea436983ca165c161808300b20014055808d0a42237c2a58c9b06d2031c07e88e1005a00a40d688af01e21dd422b80dd14fd152e041821506d11486633821909d2326c0d6836982fa1fc215ec2bd0f75016602c82a8857b023444d42a980ba113c22584291da5016629082bd0b2e01cc02e843304260c7413f82b30b420a3c3ef848705ea107c02c84670ab20c7c28f83e907b60f2406c8145009e0014055824515960aa4420884306d220e202cc31d000a09fc055844f0a7a01640a2807918ce40dc1a44059800a02ac03d8f7d010601642894521857a01742198213063a0acc24e85a0857b165c1098005015628640b28aab05660a3c17a841f053208bc5a442999062217c04687b483b32d2c2908a1280e7165c02e844f000a112c0b281d900e60844038806d053210c42148433042616140959001057a4024147854b05ea0b645ec80ab018e00ac0694521848e0b0e3dc887f011a20ca14cc1d900e601b42b8852105860a645eb803685870764039806d00e20c7c2b885210b32)) (q (ReplayFast.packedGroup 6 0x170416980aa8d3701741b2816106f51a460b28aae8c4f08bc1158c1a871701641498339089e0e2a311ccbd04ad16ae02c82930672017422780db048a21d41bd8365071710ac752873886f7095c227843b05c214ec07e825086cb001405582df05a50ce602c82930d6e20dc218843505a60b7c43a824500b20a4c21988a900ba01f400284350f7a0df4314872d0c4e1a6c31286bb0c461a4421886b7106e0b4c17b889b0e4e12cc45184e7090e13a422a82df10ea0bcc16a8429113e091c12085ab0ac2229c2ce893b09f622642a4838b082e22941bd83650bfa119c19c88948e4f016414986b7106e10c421a82d305be21d421988a9000a1ef416a805d00fa1cc439682450c520df235bc1dd00ba10d426d460b889e3faa212c0591ed62a4a152c7371111017602e8a9083ef1cdc423405d80ba016414981f708561ccc395889e83ef0174086c44f1bbd0176397805c811b113c2a180f906c204341e783d31609017602c8293089e001404687bd00ba10a4216889d115207dc2b988750a8603e4071859083ef017402c842d000a0a4c04681f70f790176305843300b9043e35b8a2c80bb017402c8293113e001404687bd089e22a421282d503de330c2b984af10ea1cc43938bbb0e760ebc62e80cf019a167442a8793054a043a398c2470b5d182e02c8293089e0ec439c408d80b20a4c217889f0e7a1cda02ec0590526112c046860b00ba133c397889b20162bd202ec44b03de0174813460b887610cc0794573889607bc6618c0b1eea1322212c059052607de44d844b106e133c8058424811b016414980050e7607dc3b6800500b20a4c39e87bd113615cc41b808d142515ce002805905261cf43de857310ea037452941f78e761cf40fb83610c1615cc12287b9022a2a42305c44f08020ec42258731050e15a45018433099e21440f28a9686c30164521828714bd07de529873b0e7a01642258361085a10a438f8e711e36133c0fb873f0c1607941438a028e7f016454b8287163107de0fb884486c31cec39e844f08960ec446e877b0f9603744448e7108663c6c48584cf06c2211a39ec44f085e10d41d8473b80b2104c149872f0e73227c39bca910e673ed4398c05915f51cbe02c8a910e570a1c57d47218592297238fca61048a080c497471da04621fa38dc00520991c5e483832711850c3e41e8843061e20e2388c841108a0c9c41c47058602356a37ec165006600c41a881b080c3089c03046f18686389c6cb430386020ee4284430186020c0c56b4069844e01a2337c53b1e1e150a181c3030cdd12962c384a48db70a1c11146b783ca284a359c05917811ab6198831b081a0eaa182c3e106660f84198831b06090c0e18184310d570f0c182c42b07550c0e182833306051aa66dc8de70b3d1a9e51a8a390b4a28da350caed151d1a662238dc48d1f0b64148468d8db2180a182c30515de0f64181411982320362181c30315c91a0e02c8c068cf701647f4467581923ee46db82fd19ad19be1828aee881713dc20583dd076101ce21d80728cd713d46e24599801a1662332c34d1aed19861d986068c9b28547228a928b132c1c2c48b028c97365c64686028c8b2b8c315c2871519187e30f80110016264230fc9cf001a257a301c19908c50efe0c68fca862b08c418a40b7938a02dc5024395872a0efa2a6c20f15a106761ff86bb0c1a15340ce81028bf73b1c65c8dfe8bf304146c8441d8e163c7463e43ef8cfe1a2c19d8329065639d415e838b1cde10741f78f0a8bdf0cd415445e58866332204ac1e51e2a2f0c04a40e9879e03a22f1c0591cad16e60a390408b5b2dec5cd45999f7a32422cbc2d917a5163e3ed87d9001100a613c80290211162e13983fc80e301c463444d7809602aa196c26d09ad0a5628d84ab07663a3202fc363037e017c5ea408b89020a52044c0491bf9021e1818087176203a46e086030116174a043c303010e1a2c196808d011231d2043c5db1cfe021c0c245858a8e3efc294457b887610b409845779e7a2a222b9ce711e3515c621a903c8aa3091c5c18cbe89d7091c275454b85b6028a291c233021111be7c6846e8a433544507450380b20c242778d668a030fac6d984391f0d13ae0068ef289b3119c0e144d7841206ba263c31b12ed12b66648542893f066c249c00d02e1124617b901e88b30a7c378445786061a0a204ca1b018104ce204813288a30b54397409180160242220c27b0c89106e2408f5882270c0c089440981b63d02155c3b30a0506d615581b487830c0c7e0438f869a38f2087c41b021d0e161818fda86fb0b540a8436989da3d22191c20d098d08c600a8230863f0b3c39042cd8476376215ec015062d0ae62428c9885530e14197429d86063a52109c54f09da145415c8f50827336c41b581cf1cd2386c4e18be102ee2fd418f8c61095a12ac24089c280eb0c143504073886a150a037c1bf1921017617282df01e1016602c807300de2f9409c84eb00ea01f42cb805d08960aa410b81ff01060864273406f827213ac03a807d00de01642cb805d085210cc10982a9172618ac4cc828b18ce085c041428b99a60d442878474827313ac03a807d027201bc02c80730b2e017422581650abe10a421982130a722e4c0f787d9100e1ecc420884b01060c74428864b071e368439586eb09ae1364249845508b2) (ReplayFast.packedGroup 6 0x77400c805901360cd421880f9047e040e5d780ad87061a8204dc01900b2017401683830d42023404f80a106ee07741c3843101f20b7c2f88323006a11cc04d86f1029900b6046801900b200b419786a1015a0b7c081811502a20fa40778f7904a600dc07e809b08ea0d0c0a64151800a01740818161014a02b400c8059005a0cbc35082c101e609bc2118613031a32bc04d411580ba02b4081816106ca12bc06d823f00320164016832f0d4202340ee807d0f7e22bc7e682c702a20f2c3148d3b0e5a147c2de85af0e2d040e04680ad05be006402c802d065e1a8416082510cce03f4137803708ea026c0a6818d08b902b600c8059005a0cbc350808d03ba02b41b082450e3a0f2c21984291afa224c4448569022a2a7a056c05d02c203e41f483dd08522be412382a4805b0b0400c805d00b2001419a802d031e06340a6809b06a2385c32286a1015a08fc122836102c225cc01580a4815b0b0400a808d03ba006402e81851f9a18fc31e83cb0d1219f432c82bd0766370c2128ec7044236241b0822715ee05847a88d3a805b023402e800502ca058c0168667065a0584636402d82c6023410481f7066a077400c805d00fa25cc1b0824502fe1dac31b86710402096c07e888f07fe02b404d8103035a00b4307814d0e8617843368462815b080400c8163011a08240fb897306c209140ee817f0c7e17ac19a82c100ba005c0069015004a02b44d54201858200640b1808d041207dc4b98361048a07740bf863d0cb236543b5833500b205945fb81b1002e385c23686a1111e37447e683f30e1107de13c8ff682c7006402e807d02c607dc25782010f5e0b1c10e823f048a091c5f683610c5203e439684330b5e200a10ec00500ba080405280ad02c607dc19a82c1011a077400c80590fc208741b08edd0d423f3474d83cb013600ac079421d811a077400c8059089e036c12b825102fe3c9c2de80fd0c7e1a8466d853a8403006402e8161086a0d841bd82450fc107de04680190e7e0b4c1fd843b03ed058e046801900ba01f40b282f305ea0bdc0f482df02c60b9c39f87e10f5e07dc10e8245048e09045f684e90fba189422a8467047a1aec3ff84fb0a91026e00c8059013507de3fe880309661fc20a6c01900b22a541438b0e811b0174002814d011a043402e871b03ed023602e83870032023439f84b504010b0600c805902ca15da100c10d00ba1c6c21b873712150236160810d011a080402e42c180ba00140a6c14d0155080638d8737121104ce25e8870811b04cc02e801900b2113c002814d0156028c26d8377070e10dc1c1810d043213a47ad86a1084a139c046862304ae0bd4079842308ea0cd40158355065236dc343836b0e6e2e546688bf4829b017400c844b1bae10d40b0843b08721cfc1b0837b033904ce00c805d01fa04cc39f814d02c6058421d843904a20d840cec24504fd053600c81330e7e0dfc02e807d00b2113c00280ab01460ddc10c84e908ce10dc26d83831d4a1c6c3508425011a08fc0a683b30b9a07dc16281e10e6e242c3e587f9074a0df435286210cba3e54110414d889e017400280ab00b2136c752843700320e0c350808d084a1c6c39f80fd064219140a6825304ae0b0406d819d11d20f3457c419d8032113c02e800501563a94212807d076a0edc39b87cb11720cdc2fe414d803201641908645084a017400280ab06ee03f40b2854f029a0d840fb824f058a078417f8737052e22e447687f9066e2ab40c58f54829b03942e683b9153904ce02e80050b56112c6eb409b92fe262a00cc133003216f404d8019089e150c21a8059052622a404d801910ea0b3c28f8133095e017403e80050f7a16bc3968629048a2fb204dc0190a3e04cc257805d00fa0164149800504020bb4177814d114a0b44219843511521ef404d88370b5e07a4394872d0c520df406d82510cce09bc3f2819d0ed9053600c8059052614cc0a688a885a30064099844f0a8a16f429d422d864e1dbc35783d6840301641498019040222a42de81328403006428f8133095e017403e80590526113c00285a3013620dc0f4814d114a14ec21a87bd05aa16bc394872d17de1aec314837d01b6094412d826f04d619a43b68855045a382a0a6c13300ba0164149809b106e07a400c851f095e01f400280fd04a2036c0b087bd05aa3d3204dc5a30266017422581dd070e133a00cc133089605346eb805905260ce402c8293029a0174050889b01361d141c8807d000a0e2c1688f111b921db407e87e5114a080400c438b80b20a4c43a80590526053421d88a900ba10d40b085911139053602c8293000a1ef41c588a90c1a0b9c219889d0c4634ec43a80e381c60532306c005026616ac02e438b800a04cc02e838b0b570e1c055438b800a016414987bd00ba01f41c585ab10ea095c06d837d0c4a183416f8d3b04a603bc07e826b0eda229462488548b57001402c82930f7a0b5409984af00ba01f4124837d0c521cb4398438b800a016414987bd05aa04cc257805d00fa16bc396862906fa0ce606d8257048a21d2099c6b7071616ac02c82930672227402e844f0d3621d439388a90a4e1cbc21781610762227c0998a87080a29ea397c05905260ce41c5869b10ea1adc2d580f902991c9e02c80050876171417380aa8d6f0e2c19c805d089e001434d85430876))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c07c40ad803200140658129025630440d64081803e006402c816501fa15fc056850f02a2167c07784d9033e156c05a8d7f01ae17cc061876502ae04346d7808103de04ea086c01902ae016400281c2816b03bc07e819f0ab605942bf80ad0a1e054402c859f021a136414580d701fa156c00b8455021a121c00f801900b200ac0bf810f08763c440ae8c4305220bfc0f7848f03e60c7426a8b4b0dde1bac2d985ff092a0e7405a843f048e259c0428832821f115407e801f00b2112c0b281f706de043c5f482f7099a020c14882530b8a123c18e8bb9092a1d020e1c29104a604c40d6c42901f1067e0b2857f015a143c0a880590b3e03bc08684d901fa007c00c861d0a9e191c1ac8f310946035c015817f03de086c17f815d0b8204ee04180b2821b30ac09a40ef80b205442cf80ad0a1e05942bf80fd0032112c19081ad01de153c0e1810d0362083c2548d7f06dd043600f864706420cbc00c844b02ca07dc1b7810f17d212a40cf8faf006a1d9409d81570b52040e22d810c81df06b4056850f1b860c8400f832f00b205442cf84fb02ca15fc07e8019129203bc0e9803508e63dfc10c9001093a0bfc0ae808103ee3df41b2810507da040c1018af9048e1c7444981fd0b4a2afa101c165157607f4100c247169507f629a87e083ef35fc00c40818032001404041d3929200641bf81ab1afe043e225816503a6376a077c0ad0a1e06b402c8949064205442cf81650afe03f400f801908961d946bf85f3018603bc1bf900f1bb503be00f80190be6055c19780590b3e11cc7bf9001093a07bc04181f7079610cc0778a11003e00642f98165021e2d2c4b88a0d1c222882087c01f03de09fc289810f054d07de0f7801f065e28440878710835b02b428781650469065600f832f0dd21c744bd417f803e0064002816382b602920a8c0ad0a1e05942bf8c46815b006402c80050b3a0afc1598e4a803f10c405681510562007c00c800502ae10ac0954151803e006402c8157015a03e416b8290821b14842bc810d12e20d143f4413b8642001441c858f061e095204fc2ab013e218208acfed026104362bc89bd164a04ec59a40ff85ee0bec14840e380b22fe204fc2ab202613fc47a409b90ca2154430883105e221c443782ab058a1c8a00fc1510862113c0d6801e81030b742bd401f813e02042188437059210e4086801f07a60f440ca8202803f007c21b844b0862027c16480fd132602b421c8059085640a4265855b021a026c04080e3111a224c41984b5077629e474e83cd14d1038e056843900b210ac81485270ee5027e04d8081086210ac21c80ad14ba0164002801902560ac414882f70406032c3488d7b048a401c29a409b803e10c404d87e1013e10dc1648a5d087202b438f802d005e042204dc439013502c61808bb28137020400f843100320164002842b086e02b409582b105220bdc04d8a5d0592149c04f880281371c7c0fb8190810310c40408437120d020621880810fee10ac4428059015a10e4814817d10890206215844f003e10c42d185430102027c164809b005e2f2204fc0fd1e9d026e47e844f0b46150c4428059013622742b48245150d026e22785a30a86006408f809e810300640028df6803f10c400f8437013605440568115200a0204058881f04f2108c3a980e3119502c6802844f0a8609e421180ff112623643ae882d00b602c207fd005089e150c13c842301fe1d0c43d880b01c7016c4ed4081813602b408a9005086e113c21881510a86007c13c8423003201640028165085610e4086812b20520ac406580cd01460a4419082f706ea06c472c816301c603fc3a188890f7220cc440808107421a9a071c89301c61f520b1c8b50ea6221448388e910ca23f440f87c907361ddc12e841503fa3f3a08ac019085610e46bd409b82a2058c08a809a82c7007c02c80cb08562ac40564115886e113c2188543003e0064002873509f635dc21584391af604ac066836f15f2091c43b8881088621ea081c8b511d2110c465409b886e113c2188543003e0b2404d81150211026e23a801f003201642278005089600d42158439015a04ac1588291019a04f417b83210a320314803859d070e0dbc274809b09520e5c5aa401f886e02b402e8165003e04540818215035e10c400c8059089e00142258543085610e4095871f02c636648028a7505920dfc2ac8d7706de12a4632809b14dd058e056805d086210e438f8059085640a42278543003e0cc4225838909960dfc3904103822a007c02c803302062fda08ac02d0159027e38f8a5c813b1c7c390401f82a210c408a8163013a1c7c04f80370032042c0b2820102fe023400f83f5048e097c5268243031a18243d7401f8fee1de400f88b48403113c0d6c4370a8505fe38f8978822b054401b811502c710c40b184390e3d058e00d803712f1054602e80ac829b01742a1411580b2031c081c2f705f60a44056c019000a10ac21c81308143016422584a918ca2bcc04dc44b09520d0471c408da0761daa02ec755005b016417a82f90521006602c805d003202340ee802d06ee026c1b0824501420f2c5d480ac8143028400c809b06c20914046802d06ee077402c844f06621a845d483cf1d4a1092050c01901360d84122808d00ba00b41bb81dd00b20cd4081409b811a017401680a106ee) (q (ReplayFast.packedGroup 6 0x20cc042896a811b04bc04e80fd01ba1e2c4b980bd006e007c00c805902b6135c81484290e3e065453a824701190376097809d01fa007c00c8059089e07dc06e84d702760b6481482d3098a10a4079814c81bb027407e81f7017a00dc097801f01ba085c633801b07f1037604e80fd03ee02f4097801f00b211cc3238135017a00dc097801f05ee0b5c063816b073102f609780df013a03f400f8059017a043c233813b01ba153c0fb864703de0574158829105ee0b74063831d010628f20aec09d01fa04bc20f80d28277007c00c8059000a112c0ad80a509ae0b6481482d3085a36f206ec0dd013a04bc07e878b12e602f41aa85590c160fb4087846700b204cc09ac29101c60ac40694133825e007c22582dd05b60b64267831d026a10f206ec09d017a043c233812f003e006402c800508960ccc30e83e7086a10a4219853904ae40a4095831d01560ac414882f7018e020c2cd8a010f5e1f8406e8760821f03f400f86c30ab502f604e812f01fa020400f8019089e00c4099855b0aba18740fb8353017a04ec17b82dd05ae031408785428277016422780050522038c17d82b1055e146c062831b00f502f604e80fd0266156c0fb855d025e020400f801900b2113c22584d7017202f416c83fd2052401c0f6851b085a37d449684aa82670274097801f00320164225846706a204cc0ad84d7017a0b648148ea703d904ce04e8467025e007c00c8059089604cc14882f705ba0b6c16b82d9018a132418e8d7b026b007c22784291432150c10082c282670204002844b05f60ac415780c5094e3aca097c09d01fa020400c8005026604c409a81f302ba056c21d81f704a2156c097803708ce04ea097c09d026604d407e8019000a04c40fb855b02b60574097846d035600cc17f8141018907ce00c8005026607ca09ac019000a04cc098809d01fa07e409a837f17ee08240ab801f08961334002832f003204c402c844f1ce210ec18e843503ee2d2c1d882471126222443a88850e3a294c2b483d1166507e600c8005026604c400f809d01fa020402c815702ba056c21d843503ee0944199813b1326319c00d86e91126222443a871d0ad226c209dc01f089613240f7831d1696091c43f876b1122224c43a87e1111a20cc13381f908b104ce2178133013a10a407980fd04a21c7c52941338032027421480f3000a04a400f80fd089e0bdc09980a509ae07a403682df05ce150c38f85590ab607f41e38081003201642258089027507f6040801f003201642258ec50be6334c09dc36f0956219c273834114dd04ce21682f7085203cc00f844b02660b7c0f784c9013a0dfc07e844f0a861c7c4c98e49006e006c0ca413385ee001400c8129003e04cc041813d018904ce00f844b099e0bdc50c801f0896133c04e831d06fe13a423380371c92006c4b640df813a03f400f8019089e0014225816509f604ec2ae8559035a0f240fe831103ee037c0988429085a03cc2a18e7104a20b7c05584cf018a020c37e8a19035e0c740998467045e006c4b440df89f6016406f809d01fa04ec2ac81f7003207f4069813f0622007c1d9800505020494148902905ee0b74055843d018a0f2c04183a3018235ac35240df813a03f409d84fb0ab207dc00c81fd01a604fc18881ad003e0164002816501be08140989029052202ac17b8202840b027409d84fb01fa15640d681fd01be07dc00c8311003e113c0028165085210b407985431ce2094416f80ab040703141178083141107de00c844f03ed07f6068841f016906b67e8801881bf027427d80fd0ab20064069813f035a113c06f81f782ae0574128807281bf21543b4808110de006402c800502621ed4214842d10ca03cc43880df0ac629f20d6c01f00320164002844b023e049414890290cbe0b740558299099e04cc51a413b89f6027407e81651bc5048621a843b0a75043643284ff163501b60b282bb00da3eba04ec019021a04ec0908429085a0272061c01f0032030c69a84d6827704ec00c8005026210ec00c813b000a04c422781f7035a10d429d41f7803204ec00281f382ae04c20d6c13b033f095c00c8005026210d40e9413b8032043409e813f003e016422780050896047c092829120520bdc16e82d70156133c0cf410d8032016406980b501c62ac416e815d0852027205ac019000a392a040c0b5010210ec216810c8103020421a813a8103113c04081ad0a7a074e1648af88387091453541ad8276020400c844f086a16ea09dc059000a006405a813b02520afc2ce810d0102113c2148205013904ee02c900c821b006402c8005025604c415f8290816b020400f801900b2113c00282f305ea0bdc2cf80b5021a054409d809d085204c42cb82d70156318c0cfc97320920314041819d146209244fe419d803e09fc50c409d889e03cc29d82570139054600c8005085a0b74098413b8032113c002813b05ae04c421480f30b6d04ee00c809d021f10a46bd409d889e41244b9809c821b057400c40b58032057402c82f30b3a020405a810f00b20bcc2cf82f705ea007c00c844f000a041406681290256165c16b810c821f0164179859d0b3e0bdc17a801f0032113c002851901961244082812902563044086c2dd085214fc1648c6301df2d2c0ce8a74816b0bdc17a8019089e001408480ad0a320334094812b0852) (ReplayFast.packedGroup 6 0xd2c6714059801a3bd202bd03d1f0d00b60028bcc805713cc2c9854f1ca633bc712847509c6304415682730a7a16d417f402986ee192a00fc18306763a6200ec3e10755006e5c48182803328a459e83791651001600c801d005a40e401580290036007c2258107000a07bc661805708760b947b884c880af00a40028cc303de006c016801d0102007c227844b00ba150c2648217016a032c066851b0e6a01b2002c02d089e007400d800500ae006402c812b085a150c00f844b099e01ec39a84fb005202d4042810b0136020c629848709ce0c740ec4083803e1e3c3c18247048a14c202cc02b0036015c05a8107005a006408580590896049c21d81f71bae3c1414b807b0e6a13ec041808d0136027c2b08419036a16343c7871517de0c7a04fc02d0692222204dc02d01020d24448408d805a0d244494083803a020400c810b12061e8448388fd0ac206d203dc02d003e007416480ee80af00ac00d81070102006422780cb027e033428d8057023e10ec0fb842f0e6a067a02bc05700bb006402c800502a210b461240578102113c28d801d005a006c2a1873503a500b6015801d0052006c040801f0032113c002844b04de00b42b984cf00ae095c02e82511ce20bcc17081290112032c06680c50a36020c3378cd300f5015e00d8105005500b600d826f00320014171825101d610b4098812b010a304a015c01d0036113c015802d0eca14ec29f82e31be100b6015801f003a00a400d80810032113c002844b080e00b402b81f7016a03e40448131019604fc061842d0a3614ec2b9866f0106133c03d832108ce02ca03dc0290102112c0b2836f1fea12ac05b814f100d015e042802d003a00ac203801b03ee03e40568c1301b100b600e802b080e007c19980290036020400c8059089e001422581650766033c06681f7035a02d409580f905020214200842d05ae3c6c37380c7099e14ec1488083055e0304016835506b2301423383c70956102402b402d80360594373802b003e00741998029005a40fc204854f1aee13a4081402d803e007419980291cf63534511402b803a006c00c802b005a055c07c826f0f16033405a402d819a042401680b48057006c0158109089e020400d802b0eca145412b801d005a09d406f806d813e0b2458d402b803a113c014801b0102007c00c800502ae34ec07c826f0f16022405a857b018600ac06580830a2a102404d402b8036020422787350196146a00ec01b0102007c00c8059089e00142258165086a10a42198131025600b40429029099e032c015806d011a146c03d86e7021200741f4855908ea13a203dc02b011a0c840368019086a00142148131005a04ac0428c13089e059401a81b100f6412435a8d7b200e0dbc050408d803610a421a8019000a09a203dc01f00560cbc2148435003200140988085005a04ac609844f075e41041f6406d805210a421a8019000a04c40428d7b018900ae00d8429086a016400c8005026240a40428029003e00ac36a80828057006c0148429086a016400c8005026240a400f844b0866133c015802d0256032c0428c130102113c066819d0a361cd404f8247148100ae19a8019003610d40028429026200b409580cb003e112c21980592052133c0428c13079600a4040844f02ca0f6c1f49049019a0424607851b010639f41a88467063a177a014c01f003201640028029086a10a426b9029026100a600d801f00320014199802902b605fc26b802b041617cc0368c711a76101c7d880ad011204f406c82af180a01ea036c019021200b404440298036020400c844f000a023401480fd016a056c0bf8131084610b403681110e6901b600f801909ae01b403e844f0a3e150c1b282df1f6212bc1288297056e036c06e80e3021e02f43df88c3112a158c2284029811a006c00c844f005214fc29d826f05c609442168c5a8053007c00c8005021a00a40ac80aa8053043416f82e700510436046801b01be00a41378f110c4500a6164802881bf0064002857a8053020400c8c7101be006c227802912020434067851511d213f458d410d9202113c28b810c80530064638808d003e0ccc00d800502ca02d40ad817f14ea01b40658131005210340c882450a6a2af206fc01f0666238c48188bf1122245c193852503850236227808d01be017429f81d3003e006402c843b085a40a426b40df811a007c00c8059089e054c3718d3b205210b429d408d810a00b403e801f0032042c02c813b02b60dfc26b82d920520b4c26283fd052204942578297055e023402e878b01b6147c071810f017a215c3df88c30fd2037c407410f803e006408588e70f8a217c3f880df102d038e00c810b0f92241c432881f0fee037e0a582d504c607ec66340dd803e238c45f8903017b0fc4116408d895e006400d801f066601f4040810b089e31c42a18765129232c415183d50842109c09b861b0d2e023404ec24715f1023600f887f10ee1dbc442401b813a04bc00d837f0276059404e80fd003604bc04281af036211b40198019011a10a406284351af5023600d809d01fa05940978085036211b4046809d00360dfc09782d702650236097808502ca027407e801b035e00cc06280590522038c0a1408580b203fa00dc0bd006e007c097809d01fa03743c5855b12e611cc046821718ce006c374887f0e86))) (q (q (ReplayFast.packedGroup 6 0x3e1a033c067142502562a7836918fe14f2033caef06fa0fdc2288067060e0df404a85e315f10256006899f002a0f340b683a70746100c1d98cd315e2063c5648551067d019e006801100020c1c57a899f13b60de404a8a53001210cc19a8d0b016e019c362416d8d4a197434f8b5d1a6205b468d44a38b6213cc24285a10af90fde1be8015001a0fda228c01515ad0fde572899f071e2b5a1f4cae51f46267a1becaef06fa284a1c6c3cd07d231bc75a807505a6100c1c683f71e190df61be84a308a2010c14b845315ea11d623a839c88a3157c2288af88947128c1be40819b7e14f41e58080895308fc7d344a3894635742af8af3070a3d0c57a845115f212a427982a715ee122456b44a98b6213bc2a78dbf0a7a10c477044519aba1c0432d863f079a1142251cee90d4a357437b849f8cb6124e241849715ee124c27982a71d222b5a24bc16509de33bc2c98af90502325c71241d986f207940ec437d86fa2bba20ac30905850df65098497093e2b940218af1031e105457a837d06ce08bc19b8af686fb010c76f863f15e2063c56b80e514a634c41be8af8893f2b942c0804304e62e541458b6d15ae127c67d8af6893f2bcc18480430d0612761698f428937140c57b449795ca120c18482f10d06010c24acedf0cb6124e57c848f9d522bda23fc04d001111e60c38ca288eb063c57844678712047222ec4f30359116e59f8b4f08af063c698445385ce2bc2030c061051511461238f6d1a622dfc68d852d03122512227c00b08ad112e00580af06860664222ce010515110e123822f065d10fe041816d013510f612283cf175110ce1bc81e5175e1a1411f85b887433a7c232411987660e8408c40f7828e03da213c247065d038e3448b9701c5109623f85d886c30de41b040e381c63e22042cc9518660212211c015031a3b6419e8ce086bf0f4c1af406180c20b3a210c63f1a61107e11781b4883311e424b441580860b9a204c38903050bbe12382ee880f005456c43ff801a06341c48d5e87fb005400889d686bf092c171429b85360d7a1fdc1e509810fe61e2817487eb35dc07e835887d30f3461143e7801a07e214ac2271a210a3e2418cef0b260a3c37682ad094e0a5428b84d10cf2151477c43d796ee0f5611a865a877700f400443b787023b721d8c72504a90ebe1838218873b2d745b185b1090a060c0c0823f03ba2efc67c84ce84270c1c10c8c3b078e084c24d8f8287370cac19a8cb687330634249438b8a9e13b41c54397845e0ee46a64391831a047a1c5cdb307d63d6a1c4c2350c7d0dfe0ec825486fb0fac2808dfa86030c04326437b86022d921bac3010b3100160028c2c86cf0c047e34365860216121b0c30117fd0d6e0028bc686830014272433986022de219bc00519b10246180809082030c040804331860226fa197c301193d0cb61808fd886470c042b2431f86023c8a18ec00516610c6e1808da882470014091430f800a1bca182c3011e6d0bc60028bda85df0c0467942ed860218e2173c3011e5d0b8e1808f5285ab0c0477742d386023bda168c301187d0b3e1808b6a85930c0472242c7800a396a162c00516cd0b0e0028d6685830c046a542bf800a2f4215dc30118f107c618081f0856f0c0436e42b1800a3492155c0051a450a9e0028bc4854b00144934299800a307a14bc3010b950a2e18085c684ff0c042e742738602174a134c3010da1099e1808b7c84c70c04363425f86021b2a12dc3010889095618086c8846b0c045d540038602000a116c0051249087600286de843300146264217800a300a105c00518bd08161808b7284070c045c54201800a114a0fec3e9187907ee19d8e751a9219e41bb86bd1a1e38ca0fcc30118e507de1b38bac810308fc04041f3800a0c2c5ed83c518ba15d47c141d98dc212fa05bc0b7206d074e1828b6e8387066404d41b586023f22097c3cd025d06be11784ea835b00141838bd082ff1bec0bf419f9efe1924045419d87c20cc461e835a801300140044195802a0d1424f819b044e009a0c8c1dd030e396473b85a30a8a14a2036c3e100d905fe699808082d7061c657416589de05d467783b305023ae20aec3cb187905460c7809a829f00f4016414d831a052e123809a8277063404d413797f637340bd4135827212046e7413384762ed41e38e04825f0dac6544129800a3dca093c3010da21b1c38286350ce20ecc7768fca824b0c0436887050c6a0ecc7e582271ea1047e1dc8015045e3c5c710411199d639da087c23b1aee00bc606410d8b7a3962083c4ed04760f1c7a8869482070f3c1228c8081fb0014183810500120f1c5fa87071d62035a077c3cf048a323a01cc00518aa33341838039001103ae7ce8da301c732e4684406f86023f4c03740df86020e7c23b863881bb0f2c02b40cb8602091c64f8bab044e18fc7728178818b06a470b8c3719fa3f9c04c8f7c81830304061c1051bf103061e68f89194e1a7c19a8b5d1dca32ba05bcd0b016e32ba05acd0b195e02d405bc21504da06c205ac3e7187902ce6c48e071a3d02b62a2808081430fac6fd409f85f22f2a04dc30118d5025e0028d74811b393c8254063800a3e1c0828009187a0b840188f2b04a6025c06982fd00c63bea042c33d0579020e1808d8681032d8c5ae832b1c52060a03dc3010a1101b63298b6080bb) (ReplayFast.packedGroup 6 0x11dc0378af282cb0c2414c4077827a01da030c06115ad01de025840f02b604aa030c06100ce00ac0258aef02ca276c09e80b90b4e01dc0dc835d03ae041452983cf048a35bc64583b31b010596033802b0096002422681650376089c1178af70b2608b471285170d3e2be42a286fb079a091c29541bb80960024224810b0abe06ec0de4165809e2bcc1b181bf02c906f60858af7077206f432d822106fa08fc82141bb8abe164c0ba83b3037a26ec319865b04822e6c0dd8228845b164c0ba8e2507663e2457c406180ce00ac0258402805701840158067045a13dc6e2806700c200ac116830b058a0ff2116c011080e0c1c16289dc80c30184672822c80c32b5c1168a9100ce0c2c1628061053701044ed406193b60a6c0308af2853708d432d830b09060bc457c83f9091d08b60158aee83af02e435f8d9882cb0dcc0eb881482270c2c004402b8056004400a829b00cd00ae0158a9100ce030408983070bc60cdc0b284948227044c0b2c0410511044e1388edf0cb639fc37c86a5045903062c08ae4815b0c3c572409986ba1292015cad7015a026401582bb010313bc4cf818d067a2b2457c85b10a9e0da429e83cb047e333a015c0ad15220264033802b15ee045c2448e7f1dbe2bcc35286f9093d00ae089807d14a600ac57980810082276c05c80c102ca195431684791f9505962778d1b0442115c57c40c1817212141138105018236640188af908d611b429c8dbe810313bc14b838d15f216c42a78080815b02640b28ad7015a0aee57b899f045e063475b40ad8056267c7ef818d067a02b40928af882cb2b5c548809900ce0cfc0b281178082276c57b8b6901720b1411783b9089a0aec14081171b4e161c67842bb845e00f45bb8bf30cb606e433e8e8d00f105965488099067e044c27781650502045c6778a5315ea2bcc7ef82bb015a1b3432c8af907663d441138d69206d0596529802b1fbe081411f9036805705940ba849715f20ecc32d8d8b00550cfe73f8edf1e3e1a9437c865b045b124c7ef409980ce026456b833f045a2b9219fc33f15ca0dfe57b8391133d0cfe2778ae50612025c094847715e601bc4cf409995ae2a4404c8066857b000c78c409981ca2b940168e17069e02646858a5285372b5c144c20b13b508b618789da80c306fc1b18060845727644ef895d13ca0d343328e6113c617d44e4418b93b2277c4ae8665031e15444f1406780be019c548818b054a067e00889da8317114402f4185877607e2056c3cd048e095405683b081c708d4210405f9426019c548805f01c6061457c83070bc60c1c5788af507760b9a0c2c18506360a6a071c0671522017c0c580e3033e2be43358aee833f08ac7b6819f15dd08ae123863f0c7a0c6c32c8cbf0442089c67289e9045a2ce2071c0e3060e2be4178847703c73d0c0f2837906fd038e0718185848e157c31f865b1a62061468d8b7f0312078c11582890cc63e520c5c05f00ce2a440c5803f15ca08744ed429b848e2bc44ed818f209e15441138af7045b0f1c6bf41f395ee2bc42fa8a5283bf08d432d8247197e077a0c5c18b053608bc0f98f43045a2bda0f9c4af07ee0e3c19f41df846a18fc28f8d3103e6116c0c7818d0cca26ca0c5c2350c7e000c14d822f04d20c1c23b82f103161a0c5a7418b9a6206341f4408784f614f202fca1315ae019c548805f010e062c2af8af1031e077c1138d7f06220ecc0de86330c7e353c6b88ee31a62357c0dc81dd14a62be457a85a7186a041463341df95e2063c02781df17020874317862d0c6a2be45728263073a3c1c1f7408780be019c548808703170ac4577408780ce2a4402f855f0316089c6bf83b3037a18cc31f8086837b19f45cb8d73057a0e8c0de83a4810f089c188821d15ca0e4c648899f020a021a1c9c1b902d2360c0c08d5f1a62077457a8af9021a0db20c5c21d15ca062c317863116c617a45ae8659084608844cf82b5847e091481b8a528317157c5cd8fcb0372062c0c48d8306ba08a432d867d063236341d983b9066a2bdc0ba82b4845308841148222859f35fc68086e4853708d432d855f059e0d9c110822303160624114c2430535077e6cd8af0837b105c1f883931f6506d61a78d0b0ba232ba02fc05f13b5067e3598af480bf019c02f8a9082df32bc6868c3c80bf0c6c32d863f0c6600fc2af8ad7033e2bbc02f899f02de2bc40c782e71ae2366c5ea825b03c6077c11582290849017e01f828b0bce0c6c31f80030d16063402f83ff036a108c5798af5045e126c572419f9a5634fc57b837d045e0f8c2138af882df00fc2af849d15ca0a740b7808794a60914043416f863618cc01f80030cfe06f40b78061030e0d8c0ed819f15e506f618d863f007e000c33f81b9037e06ec0de8af3033e061c1b385d51abe08a40f18424833f32bc0cf833508662bd224ec0030cfe1a941848f1919f60ecc57b81750d06127457944ab854a276a23ac48509e616c479084a288af08fc2d88eae810f0f3c04344539fbe09a2201c02d15c9019e0338a1287ef0ffc17389b286bf13dc7f7433f96560b9c59441f3965e115c594406780ce13dc0f98015067d07ce0218067052e0fdc0f9845315ea102c23a835e83e7010c139865908160d7c0f9837c86bf294c1af8af887ef13dc80e8ae486fb294c6ca8af6867f371456b416d87c2)) (q (ReplayFast.packedGroup 6 0x2a9411480dd1e0508a60728a5315ee08c4114871915ea09a432e825516ba080c7b68d1b0502284c11386a3061e05ec57989db03720d8c15b423181ca294c57d8287040608a62808af883ef2b5c7898a13061e0a6c78f41d3848e0f2c20e419d954a0314578419187720af20a4c01d15dd02ce32e8d1681530a3c031405f8152094a00ec05f07c20ccc1c1801c80bf0f7c00e80b315f2095c02f824719d217941498af515f62a442d2828712a502b62ce84a680bf0aac00eca13003a017a02ec00b051100761ef8af900ba00741c781d304920aa2036c3090461018e14382e280bb017402fc05f015a294a02ec05f00da007403180c515ae0f7c57c899f001e01747f1856d03220c6c4ed405f829201b457d8a5315ea0f7c61081e500be2be20a4c33700db33dc52983df15f21acc33d824b0292176c229406380da018a0a4cb8f15e901b6036851f14a6067400e406d82922b5c036801d061207dc184801d04523f8c23b8d550ada092c016803d1e4a0f2c1d48607194a09ca114c24b04aa1bec5788af718fa08061e58f2483ef13c41618fe305d90626007801312c50526359806d95ae091c00e8af5171e18fc31e8b5d0cb209541108fdf044e386c4ed80130635017613481f9059200fc54882b113b50076509806300ba08a400e405d803a2a44036805d208a074c2af82930a3e2bc457b8a53050e151c0a485710aae24fa036cafb19ca0072031c3df15f100765098aa5003a018c1ef806d03120c24142803f042e276a00ec01d14a5018e00e83251522010c03181f7050e080403683df05c60f5c5a742e387aa2dfa142caf708862be2100c2350cb62dfc5bb8d7914ce29ca0fbc01d14a633dc57d41f180562bea00ec01d154906161d9870e803b007418482450312002401e8185065d062610e8126830b089c1178af7078a317409180d8803b2a94548801d07be0a1c0218451046a0cfc6b0401d803a06141ef833f008608d432d82e3197e0f2c80d86b309e22d420c2c01503ee2c8202fc37703e1011627a8200803b284c022812700be061457a83df08fa09a419882c9069200745484185969a27cc1ef82ef16a50116552805f008a018c1848f690309018e00a800d14c626b42808062808b013c02f845106be28cc516824508fa020c10281f901360a1c142804503123e521afc05f066f2bec57a824506610c560218a1280bf0c54093805e862b0c5402fc05f15490c561ef84f71b260cdc12b802b158a29241a482b1062a2a440f78938867f092457c4337943e00545034315886a10bc66f4305801e0a5215dc24702db026c68c808280c70f84184816d187a299c6e4806285531c4c1e18b6f04521b045ba852301a90a564ae801313350a3e123843e85130b0468c8304834305e40d0817a833b0f840ce8e5f1c2a3c4212cc1791a8605ea120c14f03f108c623b8200845b3d8412d41918c7e1c041258ccb032234b2115d01902f508a65b783d90d5907ee650825a80cb01940bb41f786be00b2062c309018a00220efc5b11dc1075e2768e78837700fc225418b85ea1242096c2791fc9049e1fe89cc820f041c087c10f19a90496118861e800b0c2c0024117801e37aa066c2090b1500ae0b3802a804f003c01340b584f6193a059c3d9190902b61f08f24803b364c27a83e1184210ac00e8157174a03cc13780cd04a60b5c0964067954a00ae01580b300ce0c2c008801519ca02b2059c1250056102c529818f00ce036c1608ee30c7a196401580b51522010405989da816b104462e837c81670c2c16240ad858a275a015c02b15dd020631f86d70c9501460ba8af6805700ac033805100220a22015c12501020c94028802b00ce063c1ad803d00960b041b38a53045e0fd457b408180a20c1c01580670102004400682c5031608aa040c067015a014409280810056276c4cf835b007a0dd40ef81bf15f21174579408186b600f40c78367045e2bdc3328ae480a31144028802b00ce02045788ee30c7e2b5c4ed830f0d123c04572408180a200ac0338a5315ae2bc44ed818f008e02cc1878ae5067602040158af1031e019c1878ae506762b2457c84f3008e02e40dd8a91022e049c05a8af31fbe0e740fd862f091902d61478cef05b2152a059c18f13b60c3c5728e7f05163b2c1f74051824a063c02882451dc60b043218ad70c7e00f402a867d1cea100a028c12500a202cc092818f00ce294c56b833b15922be405a80411522054c7c3904107961b3a05ac1f90baa0a5c517839d09762bd2059c125016601460c78ad7133e0d1405a805104b2353c0298eba80a3013c02a80510bda0c5205acad71e66107c1ba835d06c62bcc7eb8af6816704940c780670166294c56b8ae50552321479d833507962be434e824707660a540e840b3824a013c5298ad715ea10645798ae5031e00ac033855f016a100c08283350096140457c8247016607447ae8af7044e0a3c1798b1e837b00f41ad4081836602020ddc153008e005416280b915d2028c1bb81dd03ed04960158af081030d5c3f5800880ef294c280899e80c3001c201402b80ce0184155802a80c30184033802b00960d6a030c06100ce00ac03b83fc80c301844cf8ad700ce2bbc0c681bb15ca0cf415d8ac901022be40928fdf0b2605d471283b3044e3a220ddc18d0abe0c24187811f06fe276c7ae80970252) (ReplayFast.packedGroup 6 0x3a41dd810e811f0c1c161808f09f20e1c2de82a2826f133c78d81eb063a1502086caf915ca04dc4cf408f860e120416184dd021a0f1c1548cd3011e10dc72c8cc3181239dc2868e41094d023e26e84811b5e36b47358c09011d043626e83070586120419f84f9021a330c72080ac82e72bd46af8a1282df40841528133876604cc54840fd838607e205ac0291b620d2c5728aef20420ecc6d88335067e0c1c57a825504ce2d8c5ca832902660de45488299142500a605a816700522bca037c2630c5a03b400881bf00de0cc40b940ed93c606f44ae40b595e62bbc7f1816f04c618b405a8aa5060e074c578818f17aa0a5c57289db01da294c10b80fc852f0d646bb41d39fc6098c316830715e2063c5ea8afb15ee276c19c8217152105be55281d306a235dc66983b31fc602d413186b901d22bfc2c48b03045e142a074c267172a09a42ed8cd307660d440748cff02dd074e05a8aa515de3f8c12a8b6303a635dc1098335029a342457c414d933a053457541d39fc6098c316899f15ee06f61178398826f063456441339c122bea074caef15ca03b452940b59fc6015c55281bd01030f9c4cf403f826a0c1c01f83bb026611dc5728f6915de2bc44ed80eb15f20b0c05a80e9133e0d0c22783c106ee0202099c307026a0eec5728aef01d6043c0b68af9047e07f2074c10502c214da05ac307142606ec4cf8009020a01340ab8536807f02d40be8ae5007e177409a84771ed2267c4ed82a709ba002c27c81371b5e16fc1bb8e59052e07a40e1403f8bba04d4183803f00120a6401e8aef15f6276c4cf8a91022e321a01fcaef13b6267c01f8a12816b0f1c5da8d7719aa30ec11d81331b7202d202ec44703d2170c265403980721604579813500ae03a402e81d305373da4083428b85362a4202ec05713b6267c0e1805d14a5074e642841507ca13e20e1c3371425069e005807680730d6c01c8af3026a0edc7b4803d021f07e44cf800b13b503de0b0848109ba14e41c380f91b5e094a014c48700522a9407b810f051603a2076c25501da099a083c2ed14a503de577830715f6284c14c8a9109162bda076cb9516c617ea038c30703a500a60148071056e2a92038c02900e2121c1c78fe304aa2be457880f7133d03a65da8cd5034e083c75e409181662c32014c071154a024401480e195e22b941b08af48053041c57d8307005211ec12a8b5d0c022b945778af7091603a40b68a9114a608fc0048c3d20820f2c07080ec80532bec23d82550d7a2d745b18af115ca267c0cc81c3068632b40148465047e0f2c2238e8e859318fc32d8cdc81232a940838afb15ee2bbc23d838f05da122c0b6899f14a62a446d983eb0dea0ddc04889da856f2be457280eb15dd01c60388aa4843326dc595821913d901c6243828b15f61604577807115ed00fe01f800b04e101c6196848b00fa00ec572899f15220864255403b8d8a3954038803a85170f1c6bb8cd5187608ec23686a90a39018e021806284ff002c164426589063e020efc17d1ba9069e11d8c0c82fb069c681414784ca189a07bcb5d0239025627785b10a9e025429e837703bd024e1238cb51fe6195c34f8687056e2dfa047cf8f1ced008e1e5823f0516179c13f85f7015e02441938025004605f407d80f7011d024611f803f00160a2c2f380af012602440be81471f3e0082074ced1048a3bac0744297852e137451783351a7a3e840ee852f1cb10d7e21682a286ab0d0c6da434f817e169a0d6cf69035a3f7a15bc6ff05020ada199caf706662be2163caf9058e2bda1a6c30708fd0cfe1b5841a866f00fc4ed43339ea22bc2198c22f134d0bbe11786da85cf27fc0728a1e822f185432c8116849309241e888ad04410b8e1138026822f2e5408d4053868a17ac33e802500a6045a08dc287080a386411284a902350b2601f82c88337066c1a2825b04d2098c33e86350ce2324a168c3d10a590b260578444847308e40a142bd87723592028c3b30772014215bc3cd0da50aa61b58c3a851f0394529409f85220ab404f4289885617ca142c0b9006104061338659050e0894745810084630cf463b4093807e024a114c00b05a5086601f83c0833b3db431d819c84030d5423741f787c61ac20f9c3c3020a3512049c00b015e024c14b41d385320fd20dac24705a106761bc83fa829307747e64029868600a419441198d1a339a05bc37903ca1bc203ac36f0115015e1c78057152201d41848217001200f456b89db002607e423b801d15de0a2c5b68273172a0c2467d8af701960e7c57c4097820a294a03acaa500ea3e8c1a68d77016e07ca03acaa500ae2a440a48ad70612085c00a802d053200f450980030d4a19fc03a8af91e3233ec1d98af709da0464578834f1c2e025c7c18e531c3a130c24c8f8a823300ac57d82e703f22bd41638b5e80eb284c4ed831b0c7e01d46988a53031e06d4578407584920f44139866100e90376184895480af0e3c02b4077863e3464197405781ba2b5c0fb814901ca005c0ce811915ee01dc02b406d89e601b202bc14901ca294c57c81d300ad04661848aa5001200f423b820115f608641438af916fe091c5c8865b1d0e185c7a58118840311dc38641f78292037456b802b1ed23f8c20a802b15f60a1c202839715ee13b457c824704023a1a06ec1f715ae05240728a53033a)))) (q (q (q (ReplayFast.packedGroup 6 0x440388fdf02962be2038c54f040100ee572803b00be2bbc0468af70772368c57c85b10152023c0388e58815316c4242817d0032020461a84cf09c20ddc64d8d63179e3a4a047c5b109e61214690847502f5023657b83b91b462be4242817d0b62023426783771dae375c218842b133e2efc77f8f870ea902362d881dd198602042518eff09ba0a8c2008377074a34f434f408182fa0b640ef80cd0f0a05da038c17d03d2079c5fd822a80772b9401d803f802200a201dcaef0076017c57a817d002200fc57b805100f6294c038823f01020f2c3858d63194e1a7c25d8335067a2d740c0816b133d020627984831aaa05f429f854301ea30f42da899f17f63b5c0bb817b096211a406788f280e313cc2418d550e2601c45fd407b9d9a03bc4cf82271a2901c612783c9110500fe241816d047e00fa02fc01115ad00ee0088fdf15ae2bbc008816d047e00ec224803f95ee098c35c84f307723c0c7b183cb080214fc2a185450b6a01ec28282270b0e077c2c1403b95ee096c279817d07723c0c1e5853f0a8615142da807b044e05ec68a81c507760c1411a402995f22bdc5778ad70772368a008c01119ca004403380290022015c2c0803b00be00a401f8581060e0a6402b828b00e2276c035c99f00d62bc2038c03b15f100fe008803b005200fc02b807100bf017c57c824702da1c4c7ef8ddd057101be0e1806e80e300ec0148af9048e070c02b806f93b6284c0d3899e80d70474005838880bf0dac0e78e691bde2f840e381b6805300a4572403b802200a401d8029060e00442f18fdf007e095417686bd15ca2bd45298af115e6015c73084d3133e0cd4301403f8052030201dc0dd15c900a601d820b060e00ec14c801100562a940148011060e178c01f845d002100fe1458fdf13b62bd45778af305da09c41c2816d14a6002c344823f133e30f41e5839a807700fc152803a80bb076c0bb403b80be284c02e801100562a9401d83070022178c5788af515de0de40f280b7087a267c5298ded03fa08fc1278bfb0e25017618380110bc6017401dc03b00bf00440158029154900ee008802b154a00ec18384f30bc60afc02f81c312d6271450c8229142d017e183801100562a942f184f3007606b4192825504b6076410c403f802200ac552834d007e00a40158aa5060e178c09c805d94260c940708af2807f00440158aa50052284c18380110bc613cc0d681e305e100be57889db0376267a014caef01d62be200cc2f3046e077a008c011003200a409a866b054a2a4457d8af9036a2bca014c01107860c8400e802f06b20044335803f005200be008801d15ca00646f6801116de19ac1e18321007e023c1558c4501aa00bc0bb8bfb0e0e3714250805d1ed20cd412a8b6306562be41e98a52807f004400c83c306420cd43358699003a0d3420683ab07960f7401f825516c60cac1768a50807f2be45728f69048e020200cc019041600fa014d045060e00a201fc03f00220f0c00e805f06b20c8202fc03f0022006482283070cd600a633a829907863514014810902c20f7407c86ab00bd00fe552801107860c841838019058a0aac00e8dc509ea0cd40f9904515ee2be4572822f1ef6294a014c2f91a8a051413a80d880330064552802900220f0c190801d06b200441e19021003a0d6c0268321066a371427a8071081a0eac1e58f6904aa2d8c195814c805300441e1801920420d3420683ab07ba004400c8dc509ea095c1e18cd3154a00740148ae480330064008803f00dd00660088b6f0022023c01f8fe3011a0f6c1e1830700d63f8c01f825516ba2d8c00c8aa480d70024035870680330064008408d954a0f0c04683ad09ea09545b18b5d0031023e1b88b6e80df00741ac8ce2807f2a9400883c3208a19ac669803f1fc601bc1588a91062a2bec0548af880530d24014808f02a22d045148b43033a2cf2047c01107860c8419a904500523aac538808f08fa14445a9408f967a2d2463d8b4a80530d2400883c306420cd434c8081209610342178029152228cc5a9893d14ed02061e5814903fd00a6215840d085a318c5d18a908033007482280290d320f0c190833506560ca41e58377209610b46fa801906922e32014c029165101c634c84dd0a72412c215835e807f2a945a289b5035e2d1a01ccba11abd00a659685f514c900460148011090e00e401f829b15de00a42408011090e00e401f8ae514a603ac1e7824515f232a438984a10b7a13246b684ca8023023c5528029016a0aa4577801101023da46bb833504b6098c1348af10d1203a433885db031e118c771807114a2296477883288103015c56980571ed20c1c076829905160202076cf6904d2176c0b9401189020ebc6bb833505522bc44ed8af9031e00441238ac9063e2b945098057190a267c29c84d1023103a60e180e915c902d60478aa500522bbc05a8f6904ce098c5ca862d02de043402b8ad301da00440b8822f15ed02d60478aa5060e02d457b8af113b608bc0c7801107760d9a086caa5060e2b941dd80e9833e0a7205ac0290902023c1838db120420dac105833507663d5c26f80b506b22b94550812f194e294c57c83cb03fa3e1c78d8dd6816b137c2408415070213e42de83e5026d023e552808f078e35dc1098fc319a60cd40868aee811f2bbc014808f1ed202d40608325060e) (ReplayFast.packedGroup 6 0x8740aa800f15ca02244cf8029182207f203bc3b9005a3f8c579848b0d9a2a44200806e80e300b457d406f827a012477e86e4804708dc0e5817a8033017c00c8af715de276c572801300ae053c4cf800b1ec9006602f8af715de276c1dc8023005a004c57d806f0516006452982bd00f62bc200cc013077201ac00c8af11fc22e1c1e5832318e2089c6ec406f805a0ee457d8e7f173a1a9433f8a53074a38245c3840115222bc400c8c5a80472bbc0e189db0772004c73f8b9d14261a9452980770e1608fc1e58023011901b6035801982a6012c00c80810522028c17b82d7162901ae62d815308523e1c1444051878a1a4a016c0510d6600b2028c02d09ee0c2c7b38fdf005a09a432e825516ba102c66e8a528073156473b402d805a2bba013c199068a009a016c03900ae0144016801115ae01ac187806d06922be4037831514a62a4409e899f0492089c57881851afd01b6008802d00ae2b5c529899f048a0c2457880df158e1c3a035c05715ae053c0378ad7029e015c0c4800300da09a2016c02d018a017c187806b00e20c5410e8a9080e30d240be899f001e08d4197863f044e05e45e58187027a34c454880e514e901ae18483bb0612178c03680c500e2021c007806a810f0bb44be402d818a004456b8189010e00b41a481c3046a0cbc31f8f46810f021c016c02d00960a3c54840878612178c0628189038601c4035c2d315e9014601c83090022002401e805100ae01ac56b80a100df2be4578899f001e119a035c309001200f4008817d15ae01ac57c8057133e003c065406b89e636cc73083eb086e12b429d824f08da07140bb405180a200e402f89db0612002401e8057133e01ac0fd806d15f1014601c80c50612002401e801115ae01bc0288309031227ac094819113dd01460628309001200f40098af3133e01440058f1880e30374579406f802200e456b89db0612002400980c5007a01c402581f900da0274037407186c6004c24380c5007a01344cf81fb0b9217bc7ef403f8476344434a403b825a06da005c00b000500e65728071007600e401f40419a621b6468f403f812600fa01cc071090600ec279805f00722ed466a823b0b2605d40e781cd030e145c1d9854d088216d45c9857d08020a046ec828d05b641040438a9313ba295402080130581021e1d28e2b0d4a27247678a428073017c04380710076023c57782270072294c02880ee807308cc01c81871cd205dc5fd824f0122025458b8b0913c20ee40cc8fe102ba269204ac18700222bc419d8199012a057c820899e812b01744d3896b052a0ee47dd40398466089c5c2823f01222bd41198011012a073c7348039058a2bc402881fd06760d5c0db88b301a202ea01cca1300722bc204ac9db15e20144009833b062e029c75140398072384a047caef00e205e40c38e1b00be021c01d8095011e13cc52b8a5b13920cec05483b900263a8c52c8b87014f12c479c8678812b05e400885f9034209e46c8409189e611c2047c245030618fc3028b97079e039c1418dfe810f00ec038808f0126121c2af80110122021a049c4ef19aa08ec2c98517034a1102048c25504d2098c1768b6316ba1af432e809116da1ae4659837b0676024c1138095032e064c0cc80a7160a2c0c123854706ca141c10f845908bd029e1e583cd0442297473189a8812b0cec698846508c62c1458d83f304460ee468e8313053e0e52049c16702f2061c6988b0516362c4c0098b86811f13cc03884830076017c0478227047608cc134826305da197435c8093030e05dc5fd8e2f0b6a15f42c38095198206641e580a714aa26841278c3c814f088468e823f14b630f44d340959616347457e409384aa1af428f855f013602c41ce823f01260dec19d8cc108c60f2c25b8f09187a2c5c58089a5077208b2049c2630d7209a432e8b0b15fa2c241dc8d1d0606088c0f08cab053e0982047c05f02f2061c28f855f04aa0bb41ce808e80e32b94008807109de08ec01d80a715ae33540c380b3012a2bbc23b84ef01262be204acafd012a2c32059c4ef15e23f7c054c33b0b6202a411f8bbf0a7a0f2c2a28dc7196502a60c18c810c6e0f2c33883a0814f33540c3823b00be157c04d825504d2096c176823f048e023c1ce809114ba0cec6608027079630f44d4408f8162026c11f8af104aa1af412d837b067633040138463079612dc7848c3d134901c6572803b00e2017c5778af115f23e747f9408784aa2b8456c8cb515b501c6572803b00e23f7c57880a70cae16c4279808f0502021a053c01115ae16c42798b6319660f2c33740718076029c038808e814f004456b8aef05da05b411f8af515e62bdc5788a5307723c0c71b83cb011b30f44cf408784460894113823f02f2021c6f2407184aa09a41ce865d030e38c40bc403b82fa00ec2778bb519aa08ec0d4808d00e2120c2c98bfb0a2e0ef4234812904ca001c72387b7014d01c601d801100e22b9466a81a9030e08ec277801115de02a45708095848e368c1e680b307661c0c79f408d807633545da823b09de00440468593039e145c234836f04c902360468ae480e333540d181a909de05f42a780711b7e16c429e82cd08521652046c03b19aa06a40c38011011a02545778ad701532be4564833d133d025624285b1012a0da40ee81fe811b00ec66a81a9030e)) (q (ReplayFast.packedGroup 6 0x2bd45728309003a2bbc00d824500b2159c0c1822f0c7a0b1c37f82d0801b294c006801f1ed100360108025007e003c4ed8af1000a06340068003002e0044092828b00be0d1479a805b0889009601081b9001e004403a804c804300fc0068005001e0a2c1ba400f800a017c007800d1522000c552802b15f60084572801d061e2bbc18a811704e500860158afb000a06340068a91009a0cf402e8aef0826374c009829315920a1c450800a801b000c5528005031a00bc0dc8c910c5e2d740c081dd0bd22d8c0068f5f047e18cc0158f69002e091c57c8235009600845098fdd1e762b92010c005031a0604006804d00fe008401280fb066a37a46d88ae508462b5a025c1c3009601441088c9c805f0014001804d00222a94006801f15ae063402e8aef005e2b941848165023e002c0718217038500be002818d15ae3da40268017064a0cf45648af909722bdc0058063005e13740458c051ca5018e57c8ad7000a0cf4192818d1ed2013400b8af7001600bc0458f5106ba089c1a3405d800a063400e8ae5067a018c1d98c4f15f2091c275805d1901018e002801d15ca0cf40c68da5010a017611783cb14ce2bda028c0c91939013600f8fe2807313b42a79048804f00440934005800a007e015803e800b000c23b805f009a00744cf8aa515ca00540028af1003e009c57c401f8676000c552818f1ba2294c00a8b81048e089c061801e800b00745728003154a3f8c7b48477000a0d0457b8af9045e014412381d114a62bec0c38e77022200e439a82f505f209dc0788291129610ec2b3894c80a3091c1e98d9502fe195a026caef00be267c026805715c901360288af915f6000c55280151fc63da402683cb079e294c08280f3187a0b8411f824d00ba2bc426e806300ca061c0d581d108120bfc113814301a604fc14540659ed23f8c26e801508e6394419a8af71b1208bc1914063802a000c1d983b90666378c11390351ca1017600a818f209e184400f404d80062a9400a804d15e2063c19d8ea11f2232cc1da86810d1618b433885db1b36353c2328d71048607d40a3404d80062a947f18f6909ba01741dc804c80bb3da47f184dd15f22bdc7288e53030e0cd415a8c8080a32bec0018aa5079a091c7c88af102fe195c34f8b7f0ad60e9a026c4770bae02646b7404796e210e405140458ce6011c1038044808f07b417981d5008b0db46414041820a0a1201fc003154900ee0c6833d05c60efa017c00303660d5c3f5402d882600a602480b9070e058a011c0471dcd004e2028a9080170b1c7b440038006017a004c01d15c9000e009800b000600b46f68023001211dc7f18f6915ee39a470d81cf068200a40c38dcd15f22bc42688d310db21182011c02304763e6470d859e8013041c00580030616004c162800900ca061c017401380060074572803b00060c2c004803d13b6294c0098beb059100ee001830b0776002c01d82ab007e276c57c8013048e000c18580090e2601a4213403f83ee0f8c727403b8016000c1858009005a013402e803f030e06a40178af11fc63da457b833b0682010457c402f813608fc1238c3d07c62be2014c1a90071009e18580448017004456b800b004e000c00e8ae5000611dc01d8a5305921a244cf823115f1009e0178003003a0c2c01682c505323f8c4cf8ae51ed20d040148af915ee0d54578800306160a641628027068203da005c00b005e000c185802d00220a64031400b80060c2c01782c5001500a65da8051005207340a2400b80da000c145801d001600441458305053901b601789410005018e5468645005a0044571800305da080c5278ae107c607dc27a8401020100be02f802f000601b423b803b1522284c016899f15f62be4007806280db01840fd899e80c30c54548403b861613d46aa402f805e0ac4001402f8076000c00e8ae5005e284a01dc0030616085c001803f0076000c00e8ae502fa000c016818900c2284c4cf8fe3067a0d0457c82470072061c5d380af13b501860e18189053900fe1858c5d0246014201dc189005a3da407e402984760964028401b848a006a013c233025a05e200cc5c105d5002e0fc8013001e2582001caef005a00645da8003039e3f8c005823b04ce2e5412d802d00222bc456b8107004e267c08283110266035a005c02d00322ed400181cf0476075c7f182bb15f1000e577801115ae276c009801919aa061c5da820f047600b40388fe3039a002c578803b00520c242268ae50676040c529803f07660c5c653801f0cfe0f2c11f800318e2070a01dc01115ae276c0098187051600ec58f82c1012d002e01680711fc6004456b89db00262bec577801919aa061c11d8d150016267c014806d00c101c6577801115ae276c009802d15f6006411d807115e2041c133825b0636284c03b806b02ca054c6ec8ae51faa03e203bc28b022e2a42038caef00222b5c4ed8013005a2bec00c8cd5030e08ec68a899f001601b41208ae480db2bbc0088ad713b600b419e810304fe294c0368a128053004456b89db002633540c383bb09f608d4065863f058e0a640b9400b9a2a267c22a89db09f60a2c548800b019610143528cd106650066577805f00e200640118af7077201dc70d82271d0a2a4400c81cf1bde008c73485a7042a0bfc6c1835d1c36089c02f8af7002215b41918a530632) (ReplayFast.packedGroup 5 0x1400c825500462be41858309048e2b9400d8aee80470064005830b06120414012801d205e38341368033017e06c200ecc3d1b923e1a00cc00b060e1134184801905e60bd417b824f004608f482082e90a7a153c00e402380320bd417b80230362002c012c3070612390a011c00b0032093c01c800b06160c1c2fc40198032002c011802505fd008e005844d00450096082830b060e0be411c83c91bc5008e1268043209100760d88e428033002c05f8019041e328a00cc0bf0032008c0d5801d0069008e05f800b060e0c241a98d0a803b0c1c1848007043601e41a984e306d9006600f83070612001c22481eb05f602fc1038209041a00d403c83531ca202b41b6400b80160064021844d20920064005801d00860114137826d006e0cd411f8023003e2a9417a8307000e112401283cb08523f340ee81ff022a14845488015005e3ad2012c00b04de09b40188019003a010c135801f154a113429d831101a610b45488fad007e0092022c44d0241008e0058019003e0074011826f04da00c41358043154a1134025853b00620c2c184831101a610b4022404b86122a9418584290622034c022ca9b1f5a0092011c02300870c1c184827b04fa154c7014023889a412200ec44d00460074824402384f609f4142401986160c241f682570032008c00c830b04ae2954002830b06120fb40218a47048e00ac102808314da099c1408287044e2e541678a9080332974185825706120fb41228019110d010e1e68247110d008e185830904960c34443400b8616002c12b830907da0d2444383090032008c02183cd14c9010e1858a5480470c2c184830c80330c2c53a8b3b06120f3c597400b954a008c003800b04a204f4819400b8056008c226800700e6002c08a844d085a10a42a1400b889a01cc015802300160bcc00c82dd0a8610a40374023801619cc552801f0616104c548802f0526010c01188a08087001418583070c8a0a1c00a8271160d00fe011802f86160c1c02182e7144d008e002830b060e3c7c560400b8046007c661868f001607bc01781eb1cd60d3a017c44d000e0b7c2df82e50a8610a40984023860e001c05c800b00ce008c022802f007e0564052842b184d00fe05c81c90b4d00be16c85550521008e185800703ce07a401682ff02823fec011400b95220c2c183800a804b21a43fd8169104900860028f1e803b09bc136828480370f340bf4017800a098a009c00504b5003e00281f8801b004c57d400b94a62b5c0728aee800b0044007800d15ae001401f818d0c820cf4015804d02060164577822f0616002a007c00f03e200fa007c00d000a00fc0c6804d08fa))) (q (q (ReplayFast.packedGroup 4 0x14a016cd8f002d007e1dc803480170f3c0164007809204f401785a7003e00e401f8007011204ac21580ff018e002c16c80aa801700e46bf802f1b06001c2d38049027a00fc0958429003e022407f80c7098e01f4158842b009e042c148809f05f20acc06d820b18e20a64371836d0792094c0f6848709f6147c257800b008202f43d18c53120901063cb8c53118100e600f802f0b4e04f40248039085610bc0448bf905ee062c00380ab018d00e600f8038807f00bc2d38311000e056c0ab80c705fa0422017c04105e600bc372828d00dd00be001804105e60bdc0ea81b9085e0224140803f06d6010c001803f06ba010417982f703aa0dac6bf83b3154a00bc56b403f808210bc04482d90856012409e80ab007d010e1138aa50b5a2b5a020c13d0092392c157801f052100fe0038daa80731b94156806e800b00140cd4037800a04ea01ac0050ced00ce002829c8063001416a402f800a3a02016c005195500a60028266804b001412f4023800a15ba00ec0050409006e0028202800f001c10b4019800a09a2006c2c5000f000c003400b8f3a31044724007803202e400580070036003402381fd0be20102006c01f00320c2c016802915220a4c00e872b001a228200ec30b15dd006e00c800b0172001c0828285003a10d45ab80a48033) (ReplayFast.packedGroup 3 0x945db80190cba2b8c31582ef003a008c56f823f0b4638d2006c02b000a00a45ca80190cba186400a80350036147c0038a91006200dc0068a1d00c2046c4fe403780562bec0148b95003218d40098e0907660ee44cf8195077e089c199403595ae001400380e5152100160048ad90036002400a8019000a268400680070601001600480190bb618d4009804f006e32441df8fc5054207d412e82cb0bb219440e08245045e001452a8b0315fa00ec1c58ae4803700ac57d8af900360a1c01a4033847e00e2013c003004d00260048003154a017c00a8033007a044a01cc281003900d60038a90805f001c03540018002)) (q (ReplayFast.packedGroup 2 0x9c0108019002e004c01686350bb62db40008227192201546b9801f076634c41994007933e002400280070052015c572828b0386003452983cf00160914330400d82a600bc0199040800f0014003400980122bba003c027001d00160088005003600ac0068ae30052001c5ca8a8d080a38641e58a8d0056) (ReplayFast.packedGroup 0 0x3154a004456b800513b6001c0c68009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27003 : (runProg 6 (evenMask 217) (s27003,get4 s27003 0) p27003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h101 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u19 := (R (R (R (R (R Z7570 u21 21) u37 37) u83 83) u85 85) u101 101)
  have u25 := (R (R (R (R (R Z7635 u21 21) u37 37) u85 85) u89 89) u101 101)
  have u17 := (R u49 (R u19 (R u1 Z846 1) 19) 49)
  have good : Claims4 f s27003 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1218 32),Z7064,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2295,Z3424⟩,⟨⟨Z308,Z4486,Z308,Z308⟩,⟨Z1466,Z7386,Z1466,Z1466⟩,(R u113 Z2708 113),Z3642⟩,⟨⟨(R Z590 u16 16),Z4682,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7669 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2962,Z3856⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),Z6773,(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,(R u111 Z2020 111),Z3155,Z4118⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4348,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z7133,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2361 48),Z3460⟩,⟨⟨Z346,Z4536,Z346,Z346⟩,⟨(R u32 Z1530 32),(R (R Z7502 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2776,Z3703⟩,⟨⟨Z648,Z4743,Z648,Z648⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7747 u37 37) u101 101),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3005,Z3879⟩,⟨⟨Z1027,(R (R Z6822 u21 21) u85 85),Z1027,Z1027⟩,Z2084,(R (R Z3210 u110 110) u128 128),Z4166⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4390,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 (R u19 Z1362 19) 25),Z7170,(R u25 (R u19 Z1362 19) 25),(R u25 (R u19 Z1362 19) 25)⟩,(R u48 Z2465 48),Z3506⟩,⟨⟨(R Z400 u80 80),Z4584,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1572,(R (R Z7539 u37 37) u101 101),Z1572,Z1572⟩,(R Z2813 u51 51),Z3762⟩,⟨⟨Z705,Z5271,Z705,Z705⟩,⟨Z1826,(R (R Z7806 u37 37) u101 101),Z1826,Z1826⟩,(R Z3050 u115 115),Z3998⟩,⟨⟨(R Z1119 u21 21),Z6872,(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2170,(R u111 Z3256 111),Z4216⟩⟩,⟨⟨⟨Z272,Z4442,Z272,Z272⟩,⟨(R u32 Z1420 32),Z7353,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2650 u50 50) u51 51),Z3566⟩,⟨⟨Z522,Z4638,Z522,Z522⟩,⟨(R u96 Z1604 96),(R (R Z7650 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2873,Z3820⟩,⟨⟨(R u111 Z768 111),Z6722,(R u111 Z768 111),(R u111 Z768 111)⟩,Z1941,Z3108,Z4058⟩,⟨⟨(R u19 Z1155 19),(R (R Z6978 u21 21) u85 85),(R u19 Z1155 19),(R u19 Z1155 19)⟩,Z2230,Z3335,Z4266⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4318,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u96 Z1232 96),Z7088,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2319 u37 37) u47 47),Z3432⟩,⟨⟨Z315,Z4494,Z315,Z315⟩,⟨(R Z1490 u21 21),(R (R Z7399 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2742,Z3649⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4694,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7674 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2970 u50 50) u57 57),Z3863⟩,⟨⟨(R u19 Z990 19),Z6778,(R u19 Z990 19),(R u19 Z990 19)⟩,(R (R Z2026 u101 101) u104 104),Z3163,Z4134⟩⟩,⟨⟨⟨Z184,Z4358,Z184,Z184⟩,⟨(R u25 Z1309 25),(R (R Z7146 u37 37) u101 101),(R u25 Z1309 25),(R u25 Z1309 25)⟩,(R u112 (R u111 Z2428 111) 112),Z3465⟩,⟨⟨(R Z351 u67 67),Z4550,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),(R (R Z7506 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2783 u114 114),Z3710⟩,⟨⟨(R Z665 u73 73),Z4931,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7770 u37 37) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R (R Z3021 u51 51) u57 57),Z3883⟩,⟨⟨Z1031,(R (R Z6827 u21 21) u85 85),Z1031,Z1031⟩,Z2112,(R Z3233 u64 64),Z4178⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4404,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u25 Z1376 25),(R (R Z7312 u37 37) u101 101),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u113 Z2516 113),Z3514⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4594,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1576 32),(R (R Z7545 u37 37) u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2834 u115 115),Z3767⟩,⟨⟨Z735,Z5511,Z735,Z735⟩,⟨Z1843,(R (R Z7812 u37 37) u101 101),Z1843,Z1843⟩,(R Z3074 u64 64),Z4012⟩,⟨⟨Z1137,(R (R Z6920 u21 21) u85 85),Z1137,Z1137⟩,(R (R Z2183 u108 108) u110 110),Z3318,Z4230⟩⟩,⟨⟨⟨Z281,Z4452,Z281,Z281⟩,⟨(R u32 Z1432 32),Z7366,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2672,Z3614⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4650,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z7655 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2891 u104 104) u128 128),Z3828⟩,⟨⟨Z894,Z6734,Z894,Z894⟩,Z1950,Z3121,Z4070⟩,⟨⟨Z1194,(R (R Z7009 u37 37) u101 101),Z1194,Z1194⟩,(R u111 Z2234 111),Z3352,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4332,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1241 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2340,Z3437⟩,⟨⟨(R Z322 u3 3),Z4506,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2749,Z3672⟩,⟨⟨Z632,Z4714,Z632,Z632⟩,⟨Z1727,(R (R Z7678 u21 21) u85 85),Z1727,Z1727⟩,Z2985,Z3870⟩,⟨⟨(R u19 Z995 19),Z6796,(R u19 Z995 19),(R u19 Z995 19)⟩,(R u48 Z2039 48),(R Z3184 u64 64),Z4144⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4370,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),(R (R Z7150 u37 37) u101 101),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 (R u111 Z2432 111) 112),Z3493⟩,⟨⟨(R Z374 u16 16),Z4562,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u96 Z1548 96),(R (R Z7511 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2790,Z3735⟩,⟨⟨(R Z670 u73 73),Z5030,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7775 u37 37) u101 101),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3031,Z3915⟩,⟨⟨(R Z1037 u83 83),Z6855,(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R Z2135 u73 73),Z3248,Z4194⟩⟩,⟨⟨⟨Z250,Z4418,Z250,Z250⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7334 u21 21) u85 85),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u113 Z2520 113),Z3531⟩,⟨⟨(R u74 Z504 74),Z4604,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1580 32),Z7555,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2840,Z3774⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5611,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1860,(R (R Z7816 u37 37) u101 101),Z1860,Z1860⟩,Z3082,Z4022⟩,⟨⟨Z1141,(R (R Z6951 u37 37) u101 101),Z1141,Z1141⟩,Z2205,Z3322,Z4242⟩⟩,⟨⟨⟨Z289,Z4466,Z289,Z289⟩,⟨(R u96 Z1446 96),(R (R Z7373 u37 37) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2676 u114 114) u115 115),Z3618⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4658,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u113 Z2927 113),Z3832⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6744,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R (R (R Z1974 u101 101) u104 104) u110 110),Z3134,Z4082⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7014 u37 37) u101 101),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u48 Z2247 48),Z3372,Z4282⟩⟩⟩,⟨⟨⟨⟨Z158,Z4340,Z158,Z158⟩,⟨(R u96 Z1247 96),(R (R Z7114 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2351 48),Z3449⟩,⟨⟨Z330,Z4518,Z330,Z330⟩,⟨(R u32 Z1520 32),(R (R Z7445 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2762,Z3682⟩,⟨⟨(R Z643 u9 9),Z4726,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1737 u50 50),(R (R Z7684 u21 21) u85 85),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R Z2996 u114 114),Z3875⟩,⟨⟨(R u19 Z999 19),Z6804,(R u19 Z999 19),(R u19 Z999 19)⟩,(R u48 Z2047 48),Z3202,Z4154⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4382,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1352 74),Z7157,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 (R u111 Z2436 111) 112),Z3500⟩,⟨⟨Z380,Z4570,Z380,Z380⟩,⟨(R u96 Z1558 96),Z7533,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2802,Z3758⟩,⟨⟨(R Z695 u16 16),Z5223,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1820,(R (R Z7800 u37 37) u101 101),Z1820,Z1820⟩,Z3044,Z3982⟩,⟨⟨Z1095,(R (R Z6860 u37 37) u101 101),Z1095,Z1095⟩,Z2144,Z3252,Z4206⟩⟩,⟨⟨⟨Z262,Z4432,Z262,Z262⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7339 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2646,Z3559⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4618,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1600 96),(R (R Z7645 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2865 u64 64),Z3800⟩,⟨⟨Z764,Z5800,Z764,Z764⟩,⟨(R (R Z1869 u104 104) u108 108),Z7838,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R Z3101 u108 108) u128 128),Z4042⟩,⟨⟨(R Z1145 u85 85),(R (R Z6973 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u111 Z2226 111),Z3327,Z4258⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4476,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1456 96),Z7379,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u49 Z2682 49),Z3633⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4668,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2942 u89 89),Z3849⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R Z6767 u21 21) u85 85),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,Z1996,Z3151,Z4098⟩,⟨⟨(R u32 Z1210 32),Z7027,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2254 48),Z3392,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4310,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1219 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2302,Z3427⟩,⟨⟨Z309,Z4488,Z309,Z309⟩,⟨(R u25 Z1472 25),Z7391,(R u25 Z1472 25),(R u25 Z1472 25)⟩,(R u113 Z2712 113),Z3644⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4686,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7670 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2965,Z3857⟩,⟨⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),Z6775,(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,(R u111 Z2021 111),Z3156,Z4122⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4350,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z7138,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2362 48),Z3462⟩,⟨⟨(R Z347 u67 67),Z4538,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1531 32),(R (R Z7503 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2780,Z3704⟩,⟨⟨Z653,Z4745,Z653,Z653⟩,⟨(R (R Z1763 u66 66) u114 114),Z7754,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3006,Z3880⟩,⟨⟨Z1028,(R (R Z6823 u21 21) u85 85),Z1028,Z1028⟩,(R (R Z2107 u9 9) u57 57),Z3211,Z4168⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4394,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u25 (R u19 Z1371 19) 25),(R (R Z7295 u21 21) u85 85),(R u25 (R u19 Z1371 19) 25),(R u25 (R u19 Z1371 19) 25)⟩,(R (R u48 (R (R Z2471 u16 16) u47 47) 48) u64 64),Z3509⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4586,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1573 32),(R (R Z7540 u37 37) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2816,Z3763⟩,⟨⟨(R u74 Z714 74),Z5383,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1828,(R (R Z7807 u37 37) u101 101),Z1828,Z1828⟩,(R Z3051 u115 115),Z4002⟩,⟨⟨Z1121,Z6878,Z1121,Z1121⟩,(R u74 Z2171 74),(R u111 Z3257 111),Z4218⟩⟩,⟨⟨⟨Z275,Z4444,Z275,Z275⟩,⟨(R u32 Z1424 32),(R (R Z7354 u37 37) u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R Z2651 u50 50) u51 51),Z3589⟩,⟨⟨Z531,Z4642,Z531,Z531⟩,⟨(R u96 Z1605 96),(R (R Z7651 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2879,Z3821⟩,⟨⟨(R u111 Z770 111),(R (R Z6723 u37 37) u101 101),(R u111 Z770 111),(R u111 Z770 111)⟩,Z1943,Z3109,Z4060⟩,⟨⟨(R u19 Z1165 19),(R (R Z6979 u21 21) u85 85),(R u19 Z1165 19),(R u19 Z1165 19)⟩,Z2231,Z3337,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1235 96),Z7089,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u111 Z2333 111),Z3433⟩,⟨⟨Z316,Z4496,Z316,Z316⟩,⟨Z1502,(R (R Z7403 u37 37) u101 101),Z1502,Z1502⟩,Z2743,Z3651⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7675 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2971 u50 50) u57 57),Z3866⟩,⟨⟨(R u19 Z991 19),(R (R Z6781 u21 21) u85 85),(R u19 Z991 19),(R u19 Z991 19)⟩,(R u48 Z2032 48),(R Z3179 u64 64),Z4136⟩⟩,⟨⟨⟨Z185,Z4362,Z185,Z185⟩,⟨(R u25 Z1312 25),(R (R Z7147 u37 37) u101 101),(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R u112 (R u111 Z2429 111) 112),Z3467⟩,⟨⟨(R Z352 u67 67),Z4554,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z7508 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2785 u114 114),Z3716⟩,⟨⟨(R Z666 u73 73),Z4960,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7772 u37 37) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z3023 u51 51) u57 57),Z3884⟩,⟨⟨Z1034,(R (R Z6828 u21 21) u85 85),Z1034,Z1034⟩,(R Z2131 u73 73),(R (R Z3234 u47 47) u64 64),Z4182⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4406,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u19 Z1380 19),Z7316,(R u19 Z1380 19),(R u19 Z1380 19)⟩,(R u113 Z2517 113),Z3515⟩,⟨⟨(R u74 Z497 74),Z4598,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1577 32),Z7548,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2835 u115 115),Z3769⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5587,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1847,(R (R Z7813 u37 37) u101 101),Z1847,Z1847⟩,(R Z3075 u64 64),Z4014⟩,⟨⟨Z1138,Z6930,Z1138,Z1138⟩,Z2189,Z3319,Z4234⟩⟩,⟨⟨⟨Z282,Z4454,Z282,Z282⟩,⟨(R u96 Z1440 96),Z7368,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2673,Z3615⟩,⟨⟨Z544,Z4652,Z544,Z544⟩,⟨Z1624,(R (R Z7658 u21 21) u85 85),Z1624,Z1624⟩,(R (R Z2892 u104 104) u128 128),Z3829⟩,⟨⟨Z895,(R (R Z6736 u21 21) u85 85),Z895,Z895⟩,Z1969,Z3125,Z4074⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7011 u37 37) u101 101),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2235,Z3357,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1242 96),(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2346 u101 101) u110 110),Z3439⟩,⟨⟨(R Z323 u3 3),Z4510,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7427 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2750,Z3675⟩,⟨⟨Z633,Z4716,Z633,Z633⟩,⟨(R Z1733 u50 50),(R (R Z7680 u21 21) u85 85),(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2991,Z3872⟩,⟨⟨(R u19 Z996 19),Z6797,(R u19 Z996 19),(R u19 Z996 19)⟩,(R u48 Z2041 48),Z3189,Z4146⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4374,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),(R (R Z7151 u37 37) u101 101),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 (R u111 Z2433 111) 112),Z3495⟩,⟨⟨(R Z377 u16 16),Z4564,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1549 96),Z7522,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2795,Z3737⟩,⟨⟨Z671,Z5158,Z671,Z671⟩,⟨(R (R Z1817 u67 67) u115 115),Z7781,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3032,Z3923⟩,⟨⟨(R Z1038 u83 83),(R (R Z6857 u37 37) u101 101),(R Z1038 u83 83),(R Z1038 u83 83)⟩,Z2136,(R u111 Z3249 111),Z4198⟩⟩,⟨⟨⟨Z251,Z4422,Z251,Z251⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3534⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4606,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1581 32),Z7561,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2841,Z3793⟩,⟨⟨Z761,Z5662,Z761,Z761⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7817 u37 37) u101 101),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3087,Z4026⟩,⟨⟨(R Z1142 u85 85),Z6954,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2209,Z3323,Z4246⟩⟩,⟨⟨⟨Z293,Z4468,Z293,Z293⟩,⟨(R u96 Z1450 96),(R (R Z7374 u37 37) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2677 u114 114) u115 115),Z3619⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4660,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2930 113),Z3842⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6745,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R (R Z1975 u101 101) u110 110),Z3135,Z4086⟩,⟨⟨Z1201,(R (R Z7015 u37 37) u101 101),Z1201,Z1201⟩,(R u48 Z2248 48),Z3378,Z4286⟩⟩⟩,⟨⟨⟨⟨Z159,Z4342,Z159,Z159⟩,⟨Z1250,(R (R Z7115 u21 21) u85 85),Z1250,Z1250⟩,(R u48 Z2352 48),Z3451⟩,⟨⟨Z334,Z4522,Z334,Z334⟩,⟨(R u32 Z1521 32),(R (R Z7453 u37 37) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2768,Z3684⟩,⟨⟨(R Z644 u9 9),Z4730,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1749,(R (R Z7685 u21 21) u85 85),Z1749,Z1749⟩,(R Z2997 u114 114),Z3876⟩,⟨⟨Z1005,(R (R Z6819 u21 21) u85 85),Z1005,Z1005⟩,(R u48 Z2048 48),(R Z3206 u128 128),Z4158⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4384,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u74 Z1353 74),Z7159,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 (R u111 Z2437 111) 112),Z3501⟩,⟨⟨Z382,Z4574,Z382,Z382⟩,⟨(R u96 Z1559 96),Z7535,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2803,Z3759⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5248,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1821,(R (R Z7801 u37 37) u101 101),Z1821,Z1821⟩,(R Z3046 u115 115),Z3986⟩,⟨⟨Z1107,(R (R Z6862 u37 37) u101 101),Z1107,Z1107⟩,(R Z2159 u10 10),(R u111 Z3253 111),Z4210⟩⟩,⟨⟨⟨Z263,Z4434,Z263,Z263⟩,⟨Z1413,(R (R Z7340 u21 21) u85 85),Z1413,Z1413⟩,Z2647,Z3560⟩,⟨⟨Z512,Z4624,Z512,Z512⟩,⟨(R u96 Z1601 96),(R (R Z7646 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2866 u64 64),Z3806⟩,⟨⟨(R u111 Z765 111),Z6717,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7849,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z3103 u108 108) u128 128),Z4044⟩,⟨⟨(R Z1146 u85 85),(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u111 Z2227 111),Z3328,Z4260⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4478,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1457 96),Z7381,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u49 Z2686 49),Z3637⟩,⟨⟨Z565,Z4670,Z565,Z565⟩,⟨(R u96 Z1649 96),(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2946,Z3852⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z6770,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,(R (R Z1999 u37 37) u47 47),Z3152,Z4102⟩,⟨⟨(R u32 Z1212 32),Z7034,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2255 48),Z3394,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4312,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1221 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2314,Z3428⟩,⟨⟨Z310,Z4490,Z310,Z310⟩,⟨(R u25 Z1479 25),Z7395,(R u25 Z1479 25),(R u25 Z1479 25)⟩,(R u113 Z2718 113),Z3645⟩,⟨⟨(R u74 Z593 74),Z4688,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7671 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2967 u50 50) u57 57),Z3860⟩,⟨⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),Z6776,(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,Z2022,Z3157,Z4124⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4352,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z7143,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2363 48),Z3463⟩,⟨⟨(R Z348 u67 67),Z4542,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7504 u21 21) u37 37) u85 85) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z2781 u114 114),Z3706⟩,⟨⟨Z654,Z4923,Z654,Z654⟩,⟨Z1765,Z7755,Z1765,Z1765⟩,Z3009,Z3881⟩,⟨⟨Z1029,(R (R Z6825 u21 21) u85 85),Z1029,Z1029⟩,(R (R Z2108 u9 9) u57 57),Z3222,Z4174⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z4398,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u25 (R u19 Z1374 19) 25),Z7305,(R u25 (R u19 Z1374 19) 25),(R u25 (R u19 Z1374 19) 25)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3510⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4588,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1574 32),(R (R Z7542 u37 37) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2822,Z3764⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5385,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1834,(R (R Z7809 u37 37) u101 101),Z1834,Z1834⟩,Z3052,Z4006⟩,⟨⟨Z1133,(R (R Z6889 u21 21) u85 85),Z1133,Z1133⟩,(R u74 Z2172 74),(R Z3259 u128 128),Z4222⟩⟩,⟨⟨⟨Z276,Z4446,Z276,Z276⟩,⟨(R u32 Z1426 32),(R (R Z7362 u37 37) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2652 u50 50) u51 51),Z3595⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4644,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2887 u104 104) u128 128),Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6726,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1945 u37 37),Z3114,Z4062⟩,⟨⟨(R u19 Z1167 19),(R (R Z6980 u21 21) u85 85),(R u19 Z1167 19),(R u19 Z1167 19)⟩,(R u111 Z2232 111),Z3339,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4326,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1236 96),Z7091,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u111 Z2334 111),Z3434⟩,⟨⟨Z320,Z4498,Z320,Z320⟩,⟨Z1508,(R (R Z7424 u21 21) u85 85),Z1508,Z1508⟩,Z2744,Z3654⟩,⟨⟨Z621,Z4708,Z621,Z621⟩,⟨Z1712,(R (R Z7676 u21 21) u85 85),Z1712,Z1712⟩,Z2973,Z3868⟩,⟨⟨(R u19 Z992 19),Z6787,(R u19 Z992 19),(R u19 Z992 19)⟩,(R u48 Z2035 48),(R Z3181 u64 64),Z4138⟩⟩,⟨⟨⟨Z186,Z4366,Z186,Z186⟩,⟨(R u25 Z1314 25),(R (R Z7148 u37 37) u101 101),(R u25 Z1314 25),(R u25 Z1314 25)⟩,(R u112 (R u111 Z2430 111) 112),Z3488⟩,⟨⟨Z353,Z4556,Z353,Z353⟩,⟨(R u96 Z1546 96),(R (R Z7509 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2786 u114 114),Z3719⟩,⟨⟨(R Z667 u73 73),Z4971,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7773 u37 37) u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z3025 u51 51) u57 57),Z3885⟩,⟨⟨Z1035,(R (R Z6840 u37 37) u101 101),Z1035,Z1035⟩,(R Z2133 u73 73),(R (R Z3235 u47 47) u64 64),Z4186⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4410,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1396,Z7318,Z1396,Z1396⟩,(R u113 Z2518 113),Z3527⟩,⟨⟨(R u74 Z498 74),Z4600,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1578 32),Z7550,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2836 u115 115),Z3771⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5597,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1848,(R (R Z7814 u37 37) u101 101),Z1848,Z1848⟩,(R Z3077 u64 64),Z4016⟩,⟨⟨Z1139,(R (R Z6947 u21 21) u85 85),Z1139,Z1139⟩,Z2203,Z3320,Z4236⟩⟩,⟨⟨⟨Z287,Z4458,Z287,Z287⟩,⟨(R u96 Z1444 96),Z7369,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2674,Z3616⟩,⟨⟨Z545,Z4654,Z545,Z545⟩,⟨(R u32 Z1629 32),(R (R Z7659 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2921 113),Z3830⟩,⟨⟨Z897,(R (R Z6740 u37 37) u101 101),Z897,Z897⟩,(R (R (R Z1971 u101 101) u104 104) u110 110),(R Z3130 u57 57),Z4078⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7012 u37 37) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R Z2239 u108 108),Z3359,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1244 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2349 48),Z3446⟩,⟨⟨(R Z326 u3 3),Z4514,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7428 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2754,Z3679⟩,⟨⟨Z634,Z4718,Z634,Z634⟩,⟨(R Z1735 u50 50),(R (R Z7681 u21 21) u85 85),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R Z2993 u114 114),Z3873⟩,⟨⟨(R u19 Z997 19),Z6800,(R u19 Z997 19),(R u19 Z997 19)⟩,(R u48 Z2044 48),Z3191,Z4150⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4376,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1349 74),Z7154,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 (R u111 Z2434 111) 112),Z3496⟩,⟨⟨(R Z378 u16 16),Z4566,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1556 96),Z7525,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2796,Z3741⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z5163,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1818,Z7783,Z1818,Z1818⟩,Z3035,Z3974⟩,⟨⟨(R Z1039 u83 83),(R (R Z6858 u37 37) u101 101),(R Z1039 u83 83),(R Z1039 u83 83)⟩,Z2138,Z3250,Z4202⟩⟩,⟨⟨⟨Z257,Z4426,Z257,Z257⟩,⟨(R Z1409 u89 89),(R (R Z7336 u21 21) u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2628,Z3553⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4614,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),Z7562,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2862 u64 64),Z3794⟩,⟨⟨Z762,Z5666,Z762,Z762⟩,⟨(R (R Z1866 u104 104) u108 108),Z7835,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3093,Z4030⟩,⟨⟨(R Z1143 u85 85),Z6957,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2212 u47 47),Z3325,Z4250⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4470,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1451 96),(R (R Z7375 u37 37) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2678 u114 114) u115 115),Z3620⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4662,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2933 113),Z3847⟩,⟨⟨Z920,Z6764,Z920,Z920⟩,(R (R Z1976 u104 104) u110 110),Z3139,Z4090⟩,⟨⟨(R u32 Z1203 32),Z7022,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2249 48),Z3384,Z4288⟩⟩⟩,⟨⟨⟨⟨Z160,Z4344,Z160,Z160⟩,⟨(R u25 Z1255 25),(R (R Z7117 u21 21) u85 85),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R u48 Z2359 48),Z3452⟩,⟨⟨Z335,Z4530,Z335,Z335⟩,⟨(R u32 Z1522 32),(R (R Z7465 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2774,Z3697⟩,⟨⟨Z646,Z4734,Z646,Z646⟩,⟨(R Z1759 u114 114),Z7736,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R Z2998 u114 114),Z3877⟩,⟨⟨Z1008,(R (R Z6820 u21 21) u85 85),Z1008,Z1008⟩,(R u48 Z2050 48),(R (R Z3207 u110 110) u128 128),Z4160⟩⟩,⟨⟨⟨Z194,Z4386,Z194,Z194⟩,⟨(R Z1355 u89 89),Z7167,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u111 Z2453 111),Z3503⟩,⟨⟨Z385,Z4578,Z385,Z385⟩,⟨(R u96 Z1560 96),Z7537,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2807,Z3760⟩,⟨⟨(R u74 Z702 74),Z5252,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1822,(R (R Z7804 u37 37) u101 101),Z1822,Z1822⟩,(R Z3047 u115 115),Z3990⟩,⟨⟨Z1112,Z6870,Z1112,Z1112⟩,(R Z2161 u10 10),(R u111 Z3254 111),Z4212⟩⟩,⟨⟨⟨Z267,Z4436,Z267,Z267⟩,⟨(R u32 Z1414 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2648,Z3561⟩,⟨⟨Z518,Z4630,Z518,Z518⟩,⟨(R u96 Z1602 96),(R (R Z7648 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2867,Z3810⟩,⟨⟨(R u111 Z766 111),(R (R Z6719 u21 21) u85 85),(R u111 Z766 111),(R u111 Z766 111)⟩,Z1924,(R (R Z3104 u108 108) u128 128),Z4046⟩,⟨⟨Z1148,(R (R Z6975 u21 21) u85 85),Z1148,Z1148⟩,(R u111 Z2228 111),Z3331,Z4262⟩⟩,⟨⟨⟨Z300,Z4480,Z300,Z300⟩,⟨(R u96 Z1458 96),Z7382,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u49 Z2692 49),Z3639⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4674,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u96 Z1652 96),(R (R Z7667 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2958,Z3854⟩,⟨⟨(R u19 Z941 19),(R (R Z6771 u37 37) u101 101),(R u19 Z941 19),(R u19 Z941 19)⟩,(R (R Z2001 u37 37) u47 47),Z3153,Z4106⟩,⟨⟨(R u32 Z1215 32),(R (R Z7056 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2260 48),Z3395,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1229 96),(R (R Z7087 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2318 u47 47),Z3430⟩,⟨⟨Z314,Z4492,Z314,Z314⟩,⟨(R u25 Z1485 25),Z7397,(R u25 Z1485 25),(R u25 Z1485 25)⟩,Z2734,Z3647⟩,⟨⟨(R u74 Z605 74),Z4690,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7672 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2968 u50 50) u57 57),Z3861⟩,⟨⟨Z989,Z6777,Z989,Z989⟩,(R u111 Z2023 111),Z3158,Z4130⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4354,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1307,(R (R Z7145 u37 37) u101 101),Z1307,Z1307⟩,(R u48 Z2364 48),Z3464⟩,⟨⟨(R Z349 u67 67),Z4546,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1533 32),(R (R Z7505 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2782 u114 114),Z3708⟩,⟨⟨Z660,Z4929,Z660,Z660⟩,⟨Z1770,(R (R Z7769 u37 37) u101 101),Z1770,Z1770⟩,Z3018,Z3882⟩,⟨⟨Z1030,(R (R Z6826 u21 21) u85 85),Z1030,Z1030⟩,(R (R Z2109 u9 9) u57 57),(R (R Z3232 u47 47) u64 64),Z4176⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4402,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u25 (R u19 Z1375 19) 25),Z7311,(R u25 (R u19 Z1375 19) 25),(R u25 (R u19 Z1375 19) 25)⟩,(R u113 Z2515 113),Z3512⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4590,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),(R (R Z7543 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2823,Z3765⟩,⟨⟨Z724,Z5398,Z724,Z724⟩,⟨Z1840,(R (R Z7810 u37 37) u101 101),Z1840,Z1840⟩,Z3054,Z4010⟩,⟨⟨Z1134,Z6899,Z1134,Z1134⟩,(R u74 Z2182 74),Z3317,Z4226⟩⟩,⟨⟨⟨Z277,Z4450,Z277,Z277⟩,⟨(R u32 Z1430 32),Z7364,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2671,Z3613⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4646,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z7653 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2890 u104 104) u128 128),Z3826⟩,⟨⟨Z883,Z6732,Z883,Z883⟩,(R Z1948 u37 37),Z3120,Z4066⟩,⟨⟨Z1184,(R (R Z6981 u21 21) u85 85),Z1184,Z1184⟩,(R u111 Z2233 111),Z3351,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4330,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1238 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u111 Z2337 111),Z3436⟩,⟨⟨(R Z321 u3 3),Z4502,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7425 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2748,Z3660⟩,⟨⟨Z622,Z4710,Z622,Z622⟩,⟨Z1723,(R (R Z7677 u21 21) u85 85),Z1723,Z1723⟩,Z2984,Z3869⟩,⟨⟨(R u19 Z993 19),(R (R Z6794 u21 21) u85 85),(R u19 Z993 19),(R u19 Z993 19)⟩,(R u48 Z2038 48),(R Z3182 u64 64),Z4142⟩⟩,⟨⟨⟨Z187,Z4368,Z187,Z187⟩,⟨(R u25 Z1316 25),(R (R Z7149 u37 37) u101 101),(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R u112 (R u111 Z2431 111) 112),Z3489⟩,⟨⟨Z354,Z4558,Z354,Z354⟩,⟨(R u96 Z1547 96),(R (R Z7510 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2787,Z3721⟩,⟨⟨(R Z669 u73 73),Z4996,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7774 u37 37) u101 101),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3026,Z3886⟩,⟨⟨(R Z1036 u83 83),Z6842,(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R Z2134 u73 73),(R (R Z3236 u47 47) u64 64),Z4190⟩⟩,⟨⟨⟨Z247,Z4414,Z247,Z247⟩,⟨Z1405,(R (R Z7333 u21 21) u85 85),Z1405,Z1405⟩,(R u113 Z2519 113),Z3528⟩,⟨⟨(R u74 Z501 74),Z4602,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1579 32),Z7553,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2839 u115 115),Z3773⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5609,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1854,(R (R Z7815 u37 37) u101 101),Z1854,Z1854⟩,Z3080,Z4018⟩,⟨⟨Z1140,Z6949,Z1140,Z1140⟩,Z2204,Z3321,Z4238⟩⟩,⟨⟨⟨Z288,Z4462,Z288,Z288⟩,⟨(R u96 Z1445 96),(R (R Z7372 u37 37) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2675 u114 114) u115 115),Z3617⟩,⟨⟨Z548,Z4656,Z548,Z548⟩,⟨(R u32 Z1636 32),(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2924 113),Z3831⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6742,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R (R (R Z1972 u101 101) u104 104) u110 110),(R Z3131 u57 57),Z4080⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z7013 u37 37) u101 101),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u48 Z2243 48),Z3361,Z4280⟩⟩⟩,⟨⟨⟨⟨Z141,Z4338,Z141,Z141⟩,⟨(R u96 Z1245 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2350 48),Z3447⟩,⟨⟨Z328,Z4516,Z328,Z328⟩,⟨Z1519,(R (R Z7430 u21 21) u85 85),Z1519,Z1519⟩,(R Z2757 u50 50),Z3680⟩,⟨⟨Z638,Z4722,Z638,Z638⟩,⟨(R Z1736 u50 50),(R (R Z7682 u21 21) u85 85),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2994 u114 114),Z3874⟩,⟨⟨(R u19 Z998 19),Z6802,(R u19 Z998 19),(R u19 Z998 19)⟩,(R u48 Z2045 48),Z3193,Z4152⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4378,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z7156,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 (R u111 Z2435 111) 112),Z3498⟩,⟨⟨(R Z379 u16 16),Z4568,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u96 Z1557 96),Z7527,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2797,Z3756⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5176,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1819,Z7792,Z1819,Z1819⟩,Z3041,Z3978⟩,⟨⟨(R Z1040 u83 83),(R (R Z6859 u37 37) u101 101),(R Z1040 u83 83),(R Z1040 u83 83)⟩,Z2141,(R u111 Z3251 111),Z4204⟩⟩,⟨⟨⟨Z261,Z4430,Z261,Z261⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7337 u21 21) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2645,Z3555⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4616,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1599 96),(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2864 u64 64),Z3799⟩,⟨⟨(R u111 Z763 111),Z5777,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R Z1867 u104 104),Z7837,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z3099 u108 108) u128 128),Z4034⟩,⟨⟨(R Z1144 u85 85),(R (R Z6972 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2214 u47 47),Z3326,Z4254⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4474,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1452 96),(R (R Z7376 u37 37) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2681,Z3632⟩,⟨⟨(R Z563 u67 67),Z4666,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1645 96),(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2936 113),Z3848⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z6765,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,Z1977,Z3141,Z4094⟩,⟨⟨(R u32 Z1206 32),Z7025,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2253 48),Z3385,Z4290⟩⟩⟩,⟨⟨⟨⟨Z161,Z4346,Z161,Z161⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R (R Z7129 u37 37) u101 101),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,(R u48 Z2360 48),Z3456⟩,⟨⟨Z336,Z4534,Z336,Z336⟩,⟨(R u32 Z1523 32),(R (R Z7467 u37 37) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2775,Z3699⟩,⟨⟨Z647,Z4737,Z647,Z647⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7741 u37 37) u101 101),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2999,Z3878⟩,⟨⟨Z1015,(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101),Z1015,Z1015⟩,Z2083,(R (R Z3208 u110 110) u128 128),Z4162⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4388,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z7168,Z1360,Z1360⟩,(R u48 Z2461 48),Z3505⟩,⟨⟨Z391,Z4582,Z391,Z391⟩,⟨(R u96 Z1561 96),Z7538,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2810 u51 51),Z3761⟩,⟨⟨(R u74 Z703 74),Z5265,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1824,(R (R Z7805 u37 37) u101 101),Z1824,Z1824⟩,(R Z3049 u115 115),Z3994⟩,⟨⟨Z1114,Z6871,Z1114,Z1114⟩,(R Z2162 u10 10),Z3255,Z4214⟩⟩,⟨⟨⟨Z270,Z4438,Z270,Z270⟩,⟨(R u32 Z1419 32),(R (R Z7342 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2649 u50 50) u51 51),Z3564⟩,⟨⟨Z519,Z4634,Z519,Z519⟩,⟨(R u96 Z1603 96),(R (R Z7649 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2870,Z3813⟩,⟨⟨Z767,Z6721,Z767,Z767⟩,Z1937,Z3105,Z4054⟩,⟨⟨(R u19 Z1154 19),(R (R Z6976 u21 21) u85 85),(R u19 Z1154 19),(R u19 Z1154 19)⟩,Z2229,Z3333,Z4264⟩⟩,⟨⟨⟨Z303,Z4482,Z303,Z303⟩,⟨Z1463,Z7384,Z1463,Z1463⟩,(R (R Z2705 u21 21) u37 37),Z3641⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4678,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7668 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2959,Z3855⟩,⟨⟨(R (R u19 (R Z958 u17 17) 19) u51 51),Z6772,(R (R u19 (R Z958 u17 17) 19) u51 51),(R (R u19 (R Z958 u17 17) 19) u51 51)⟩,(R Z2002 u47 47),Z3154,Z4114⟩,⟨⟨(R u32 Z1216 32),(R (R Z7060 u37 37) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2261 48),Z3397,Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27003 ok27003)
