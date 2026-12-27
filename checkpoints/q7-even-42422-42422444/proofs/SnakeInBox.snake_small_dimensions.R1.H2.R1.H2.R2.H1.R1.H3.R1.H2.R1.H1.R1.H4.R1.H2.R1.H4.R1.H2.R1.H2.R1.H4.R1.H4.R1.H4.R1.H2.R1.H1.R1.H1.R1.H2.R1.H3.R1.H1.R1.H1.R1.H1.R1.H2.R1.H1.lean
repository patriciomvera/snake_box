import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34180 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 8559982882616152113166) (lf 90117)) (node (lf 3288703017) (lf 7822239225953552613400) (lf 8560235114981610897478) (lf 3288703017)) (node (lf 120410953392339) (lf 7896107282434980642868) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 945864784204152902) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745353871) (lf 711652308504789016) (lf 84669643309078) (lf 11745353871)) (node (lf 12416622745) (lf 8043591149838238384156) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 8043744299713359953998) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513274) (lf 945832893064773640) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1286173) (lf 1117005965339246659) (lf 84669643505690) (lf 1286173)) (node (lf 516145) (lf 7896044219945569435678) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 909815644810723340) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 137447141163016) (lf 3244303) (lf 3244303))) (node (node (lf 10846928735012546469922) (lf 6198808653873847435288) (lf 137449960325156) (lf 10846928735012546469922)) (node (lf 58829979607051) (lf 9150485872852442087464) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129453998121) (lf 891801247240732698) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666164741) (lf 3408249) (lf 9002758783581515202574) (lf 22541666164741)) (node (lf 32439284441139) (lf 8855337958876459368472) (lf 9224471024023693590598) (lf 32439284441139)) (node (lf 14832804051) (lf 8043708257722201391158) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537923153974) (lf 1157552661139882058) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252850316) (lf 963857187447791646) (lf 137447141163030) (lf 7674638256168252850316)) (node (lf 16845889723) (lf 9150485866255372320796) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 9372062999808240975958) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 9529573384) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 6420151563962208682000) (lf 9076707896060143026202) (lf 1302559)) (node (lf 2105529) (lf 9150512888952648220702) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 747686058359308302) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 1044950569250865160) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 7526983234382605828120) (lf 11140956198) (lf 22542605918217)) (node (lf 114912724082829) (lf 9298275998224501112872) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 891802896977936420) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195211) (lf 1044912086343630860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42333143932939) (lf 3473789) (lf 108861181181966) (lf 42333143932939)) (node (lf 31339772796967) (lf 9371909843336049639448) (lf 134153975529546) (lf 31339772796967)) (node (lf 52232641470487) (lf 7896107285733515526202) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957162926262) (lf 1157560358258262098) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252030385236410391) (lf 819749694678155308) (lf 1044950569250865174) (lf 1252030385236410391)) (node (lf 12685107373) (lf 7379454321087469649950) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 84664610144264) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 747682203089190920) (lf 1056881) (lf 1056881))) (node (node (lf 999887088878043278) (lf 6715326490739862650896) (lf 137449289236506) (lf 999887088878043278)) (node (lf 15302557900) (lf 7600842277067709333544) (lf 15302557900) (lf 15302557900)) (node (lf 1810641) (lf 141297579147286) (lf 1810641) (lf 1810641)) (node (lf 3227941) (lf 16509747208) (lf 3227941) (lf 3227941))) (node (node (lf 8560118009301034123428) (lf 7600815246673852039192) (lf 945866977925742642) (lf 8560118009301034123428)) (node (lf 114912858267791) (lf 9298140892434703007788) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749316948012) (lf 909818394999078950) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391829) (lf 9002920912068589207564) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112161730035853) (lf 819734301515366416) (lf 9003056021156922195982) (lf 112161730035853)) (node (lf 1107989974287311014) (lf 9297870667660967264284) (lf 1126027458379612264) (lf 1107989974287311014)) (node (lf 1108007568621101266) (lf 9371864833728054919240) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854496202495295672) (lf 137449758998636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32437673615371) (lf 1116992771199516707) (lf 7305649328194964455450) (lf 32437673615371)) (node (lf 8523341879) (lf 6862999530218191224862) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 134151224066056) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 91262820859912) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 9150404794865009737744) (lf 7748524313849688014884) (lf 1351717)) (node (lf 1646665) (lf 7896026211044618059816) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 10805411862) (lf 16443580645) (lf 16443580645)) (node (lf 3440941) (lf 747674506507763724) (lf 3440941) (lf 3440941))) (node (node (lf 11879686285) (lf 7527055291976643887128) (lf 884786) (lf 11879686285)) (node (lf 14027448525) (lf 9371864819434403758126) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 111061479538738) (lf 16577880275) (lf 16577880275)) (node (lf 3195235) (lf 747675606019391502) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548875) (lf 3539313) (lf 9076491716680959082510) (lf 548875)) (node (lf 7583703081) (lf 9150404799263056248856) (lf 9076743949046417866822) (lf 7583703081)) (node (lf 133055269994707) (lf 9372080995515052818484) (lf 133055269994707) (lf 133055269994707)) (node (lf 9298276040563618513108) (lf 108862456561734) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 927837191354318991) (lf 1116976278524944408) (lf 1125984577425457174) (lf 927837191354318991)) (node (lf 16711622809) (lf 8043600157037493141532) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 9150666037728258162766) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 1098955282677071880) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962124) (lf 1135023662652096579) (lf 1125984577425653786) (lf 10478020867438799962124)) (node (lf 96718788214909369626001440) (lf 9297996769550045495326) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 1157552656979132428) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 108858899480584) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348203042) (lf 7379400274593406222360) (lf 1098969576328544294) (lf 1324087980348203042)) (node (lf 99740291233316286277107722) (lf 9371864816135868874792) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1621357445551554600) (lf 1157552657918656538) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473729) (lf 738667311950757900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 909805195020877838) (lf 40134926016521)) (node (lf 1378133375436873762) (lf 7600977376260437671960) (lf 115462277578826) (lf 1378133375436873762)) (node (lf 16443416787) (lf 9371900852629469298742) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672215) (lf 1107996569813041226) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14295474329) (lf 1116979577060089886) (lf 108858899480598) (lf 14295474329)) (node (lf 1548349) (lf 8043735265026314502172) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 9372063014101892137072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186634616894) (lf 84664140349448) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870927) (lf 7895891089861657165840) (lf 9002956948562189631514) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 8855401012569777553438) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 909815644944941070) (lf 761945) (lf 761945)) (node (lf 3277083) (lf 1108000964973576200) (lf 3277083) (lf 3277083))) (node (node (lf 57727112241161) (lf 8043492068447412797464) (lf 135251071254566) (lf 57727112241161)) (node (lf 14027432077) (lf 9150395803058917769260) (lf 14027432077) (lf 14027432077)) (node (lf 8255283307) (lf 141298250907684) (lf 8255283307) (lf 8255283307)) (node (lf 3375437) (lf 1125976880844259340) (lf 3375437) (lf 3375437)))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 8560199055398266290190) (lf 42333143965709)) (node (lf 34638307680279) (lf 6198817663272125448220) (lf 9224480033421971603530) (lf 34638307680279)) (node (lf 65427317907479) (lf 9371864826031473524794) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393817) (lf 17248878696) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1253401) (lf 1135001672419401772) (lf 1108000964973576214) (lf 1253401)) (node (lf 12685058205) (lf 7895963155152276619294) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 91270269943816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 1044919782924828680) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 7600770206279531741200) (lf 747687701452734500) (lf 1318945)) (node (lf 1468216364308684866) (lf 6715425583125804515368) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105561) (lf 141298384551958) (lf 2105561) (lf 2105561)) (node (lf 3162407) (lf 5682236762817187397644) (lf 3162407) (lf 3162407))) (node (node (lf 1044936280432255140) (lf 8855193843688383250456) (lf 1107996566926999602) (lf 1044936280432255140)) (node (lf 122609439662223) (lf 7379508373079091216430) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132188794928) (lf 1157552658723962918) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3359067) (lf 945832894810177548) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43431850270731) (lf 927820693310562320) (lf 1098956382189486094) (lf 43431850270731)) (node (lf 3825655833) (lf 6641584557038233780252) (lf 9224480049914646020200) (lf 3825655833)) (node (lf 1777753) (lf 8855401035659521736776) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 16778535034) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404224882845128286218) (lf 981886979388497978) (lf 90170288537626) (lf 10404224882845128286218)) (node (lf 12819325111) (lf 8043591150937750011934) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 137449758998536) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 11140382728) (lf 3514795) (lf 3514795))) (node (node (lf 10773132748219717271556) (lf 7600959357463881646096) (lf 9076689887159191650340) (lf 10773132748219717271556)) (node (lf 14027399367) (lf 9297978760649094119464) (lf 14027399367) (lf 14027399367)) (node (lf 16443547813) (lf 134151224066070) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 9395421196) (lf 3457327) (lf 3457327))) (node (node (lf 846773498580074636) (lf 8043564126041450856472) (lf 16509747250) (lf 846773498580074636)) (node (lf 14027432137) (lf 9371873826633658515502) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 127554154201138) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342691) (lf 945833992576483342) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 2483134469) (lf 3342709) (lf 90169483231246) (lf 2483134469)) (node (lf 11879702673) (lf 7600896311467144855576) (lf 13288439878) (lf 11879702673)) (node (lf 64327403610195) (lf 7896107283534492270646) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298262528114529304756) (lf 13288611910) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44531361898505) (lf 756691601501478942) (lf 11140382742) (lf 44531361898505)) (node (lf 67624193450035) (lf 7896044218846057807900) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711884953) (lf 9372026969911710318676) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 738668406630367240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020239958028) (lf 1135026961187029059) (lf 891797395863027738) (lf 10478164998020239958028)) (node (lf 1564833) (lf 7822320294045380313118) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 1157559254048997388) (lf 14967070935) (lf 14967070935)) (node (lf 3227927) (lf 1126008766681628680) (lf 3227927) (lf 3227927))) (node (node (lf 12282306727) (lf 9371648634557661675544) (lf 7748524314949199642662) (lf 12282306727)) (node (lf 13826097355) (lf 9150512894450206359592) (lf 13826097355) (lf 13826097355)) (node (lf 128108608430249) (lf 1098966830100152346) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 747674507313201164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006739467) (lf 3244411) (lf 9529868302) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 8043708241229526974488) (lf 1044946171472969802) (lf 93091568025198314593337380)) (node (lf 16443482325) (lf 9298122883533751631926) (lf 16443482325) (lf 16443482325)) (node (lf 135805995245751) (lf 1157552661676752978) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14228357272) (lf 774711499381112872) (lf 1126008766681628694) (lf 14228357272)) (node (lf 8389107771) (lf 9298140883638609985564) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 2105377) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578693311) (lf 111055640641544) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 52228882882575) (lf 9297843639466133225488) (lf 127553684439066) (lf 52228882882575)) (node (lf 14295867593) (lf 9371927861033094037534) (lf 14295867593) (lf 14295867593)) (node (lf 729121) (lf 88520216379406) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 1099005860212703240) (lf 3440925) (lf 3440925))) (node (node (lf 89464347826477860678565896) (lf 9371657641756916432920) (lf 9224480013630762303526) (lf 89464347826477860678565896)) (node (lf 44535523139655) (lf 8043618180232095678508) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722712141) (lf 1098968479837356068) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408207) (lf 108861046964236) (lf 3408207) (lf 3408207)))) (node (node (node (lf 81000834017453136196747268) (lf 3539327) (lf 9076707889463073259534) (lf 81000834017453136196747268)) (node (lf 34638307581975) (lf 6862900449926877265948) (lf 14093746258) (lf 34638307581975)) (node (lf 135804250415315) (lf 8043744288718243676218) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 1157560359734657128) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14564139161) (lf 1135002771931029550) (lf 135247849947158) (lf 14564139161)) (node (lf 16980091037) (lf 6862963501421172195358) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 111061479538696) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 1107970178647539720) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 6641584550441164013584) (lf 9224119724561060380708) (lf 270353)) (node (lf 13893181639) (lf 7896017203845363302440) (lf 13893181639) (lf 13893181639)) (node (lf 9445732885817342951584) (lf 108862456250390) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309863) (lf 7305550241306580729868) (lf 3309863) (lf 3309863))) (node (node (lf 1523884) (lf 6420241640352802766872) (lf 14093533234) (lf 1523884)) (node (lf 999913480378695822) (lf 8043618181331607306286) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140753663492272) (lf 1098969579348983846) (lf 140753663492272) (lf 140753663492272)) (node (lf 3375457) (lf 9224416948942327840780) (lf 3375457) (lf 3375457)))) (node (node (node (lf 25840603750411) (lf 981863889644314640) (lf 135249460641806) (lf 25840603750411)) (node (lf 3825541145) (lf 7600815248872875294748) (lf 1126034055449444460) (lf 3825541145)) (node (lf 5973401625) (lf 9298276015816687157320) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630683) (lf 1157562559697469558) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 120407194837147) (lf 1135017065582231619) (lf 8560036932408750424090) (lf 120407194837147)) (node (lf 12819292335) (lf 7896026205547059920926) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 725164211797442572) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 108856349179912) (lf 3260681) (lf 3260681))) (node (node (lf 125906229469349) (lf 7896134284241535614992) (lf 9076707901557701165092) (lf 125906229469349)) (node (lf 15638143177) (lf 7822257249148155150376) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 137449758998550) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 6051225687487578062860) (lf 3277107) (lf 3277107))) (node (node (lf 11879702695) (lf 6715425574329711493144) (lf 1126035154961088562) (lf 11879702695)) (node (lf 14027399313) (lf 9372026949020989390894) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 2105394) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3342697) (lf 1098956382188781582) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 13288915086) (lf 3277175) (lf 7453232281387094294542) (lf 13288915086)) (node (lf 16174686381) (lf 7600959361861928157208) (lf 134153707094086) (lf 16174686381)) (node (lf 1531287651155091538) (lf 9371846809433940754486) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 69827109511223) (lf 1107994370789785670) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316511015053) (lf 837756396606275614) (lf 7248166934) (lf 97316511015053)) (node (lf 11585104751533025091610) (lf 9297996768450533867548) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905947) (lf 9371927891819419615318) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606975676) (lf 909805195020582920) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186381) (lf 1135043453861691459) (lf 9224263834251578359834) (lf 103914386186381)) (node (lf 1548449) (lf 9298059819944828796958) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 141296773808142) (lf 14967038159) (lf 14967038159)) (node (lf 3375385) (lf 13556596744) (lf 3375385) (lf 3375385))) (node (node (lf 15503581351) (lf 6641539518842936737816) (lf 909818391442309158) (lf 15503581351)) (node (lf 59928551710733) (lf 9150548923247225389096) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789159081) (lf 747687708901818404) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342663) (lf 9224119711366920847372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033287691) (lf 3375485) (lf 7453376396575170412558) (lf 5033287691)) (node (lf 12685058213) (lf 7896161310237346398232) (lf 9224416983027188301898) (lf 12685058213)) (node (lf 48934106587207) (lf 9298276005921082507318) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372063017957968363734) (lf 17248698450) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30238650343447) (lf 1080956277062393896) (lf 13556596758) (lf 30238650343447)) (node (lf 4094009373) (lf 6420223629252828135454) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 88520215609352) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 180232) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 6862891436130552741904) (lf 1098962979259252762) (lf 122606218076303)) (node (lf 125358554317000) (lf 7600833269868454576168) (lf 125358554317000) (lf 125358554317000)) (node (lf 1827025) (lf 1157559254183215118) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 134148204101640) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160359) (lf 6715371531134182948888) (lf 108858899480626) (lf 128105521160359)) (node (lf 12322848423588720623686) (lf 9371864818334892130348) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68727060930605) (lf 91270270042150) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227987) (lf 7748542315054057996300) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112711552966797) (lf 711647910458277904) (lf 115458251046926) (lf 112711552966797)) (node (lf 104465954168998) (lf 7895918118056491204636) (lf 137453047332946) (lf 104465954168998)) (node (lf 135804116164807) (lf 9150566947541339553850) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 2105452) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32437673631771) (lf 927841584031383587) (lf 16778215446) (lf 32437673631771)) (node (lf 4228341791) (lf 7379481342685233922078) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 141302814277640) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 891802890870751240) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 7895990169053459496976) (lf 90167201644580) (lf 1319057)) (node (lf 127008023109831) (lf 9371756729744811786280) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 115459526115350) (lf 1892581) (lf 1892581)) (node (lf 3506473) (lf 78074720927756) (lf 3506473) (lf 3506473))) (node (node (lf 11068316686594672459788) (lf 6641611576436974796824) (lf 15570108466) (lf 11068316686594672459788)) (node (lf 5436448785) (lf 7896107279136445759534) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1125991177113255974) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 135249326424076) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9961593105863934074890) (lf 1116971880478695440) (lf 747682203089190934) (lf 9961593105863934074890)) (node (lf 12416639145) (lf 9297915703657241051164) (lf 137455463252086) (lf 12416639145)) (node (lf 8120901705) (lf 9371909871923351961676) (lf 8120901705) (lf 8120901705)) (node (lf 13946297033705294348346) (lf 747674506507681800) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 119857371906203) (lf 954876376337989699) (lf 9076545766473557393434) (lf 119857371906203)) (node (lf 17114325167) (lf 9371765731446508404766) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 1157515273583230988) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 7248166920) (lf 3244301) (lf 3244301))) (node (node (lf 125356406538405) (lf 9372026932528314974224) (lf 11006738468) (lf 125356406538405)) (node (lf 58829040082955) (lf 7600959370658021179432) (lf 58829040082955) (lf 58829040082955)) (node (lf 1108013067185733798) (lf 747686059164614682) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3424565) (lf 7748326142271943819276) (lf 3424565) (lf 3424565))) (node (node (lf 12819226767) (lf 6863008534118911098904) (lf 111063962566726) (lf 12819226767)) (node (lf 12470404365078758056002) (lf 7896026217641687826484) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905641320629) (lf 141303753916466) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342701) (lf 6125012664882062114830) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 693632415188598798) (lf 286725)) (node (lf 3288702993) (lf 7896026202248525037592) (lf 945864780647383110) (lf 3288702993)) (node (lf 133605361377491) (lf 8043681235024925491252) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461525) (lf 1157540566243360838) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892837519) (lf 783709901133471768) (lf 10334978070) (lf 13892837519)) (node (lf 16711622837) (lf 6863008536317934354460) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 9150548944137946316878) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 1044912086343319560) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 33537051025421) (lf 1135020364117164099) (lf 10335174682) (lf 33537051025421)) (node (lf 499769) (lf 8043618172535514284062) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 945844441829752844) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 909835981346619400) (lf 3326223) (lf 3326223))) (node (node (lf 10846928735012546469922) (lf 6420169582758764707864) (lf 1044926379994791974) (lf 10846928735012546469922)) (node (lf 99740291233317385855918146) (lf 9298059825442386935848) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66527500509225) (lf 909815645750247450) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 738667308058443788) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 9076545759876487626766) (lf 40133852209157)) (node (lf 11289668611578937106466) (lf 9150485864056349065240) (lf 9224480031222948347974) (lf 11289668611578937106466)) (node (lf 14832804051) (lf 8855364996966898057270) (lf 14832804051) (lf 14832804051)) (node (lf 1684412239320891446) (lf 111061479817290) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 936845490254913678) (lf 1080950779503992862) (lf 909835981346619414) (lf 936845490254913678)) (node (lf 138001528610971) (lf 9371846795140289593372) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961290) (lf 9372081014206750490710) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243728959) (lf 1098956382188716040) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 17044242358287) (lf 6715299469142098378768) (lf 8560235090792355086362) (lf 17044242358287)) (node (lf 1450145) (lf 9371873817837565493278) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 88520215904270) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 115455969345544) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241189) (lf 7600770210677578252312) (lf 1107976775717978150) (lf 57727112241189)) (node (lf 14832738507) (lf 9372062974519473537064) (lf 14832738507) (lf 14832738507)) (node (lf 9150634525732254580904) (lf 909817295487451172) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244363) (lf 76973062111244) (lf 3244363) (lf 3244363)))) (node (node (node (lf 15944059559941) (lf 3506557) (lf 9002902898769591320590) (lf 15944059559941)) (node (lf 31339772796951) (lf 9372026936926361485336) (lf 135253487173706) (lf 31339772796951)) (node (lf 65426781003847) (lf 8043681238323460374586) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372058511608756486326) (lf 1126015366369067090) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1252047977422454807) (lf 900814488306475052) (lf 115455969345558) (lf 1252047977422454807)) (node (lf 12685107357) (lf 7527028273677414498334) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 88521021014024) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 84665750994952) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609754) (lf 6862900443329807499280) (lf 9076897047244492931098) (lf 999903581619609754)) (node (lf 1630279) (lf 7895990182247599030312) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 90170758299670) (lf 2105565) (lf 2105565)) (node (lf 3260709) (lf 16778215432) (lf 3260709) (lf 3260709))) (node (node (lf 1044931881915957412) (lf 7822176175558769311768) (lf 1044946171204288562) (lf 1044931881915957412)) (node (lf 122609439695047) (lf 9372026947921477763116) (lf 122609439695047) (lf 122609439695047)) (node (lf 13429788191944845393964) (lf 945847192018108454) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424597) (lf 9076707888363561631756) (lf 3424597) (lf 3424597)))) (node (node (node (lf 918828892453732493) (lf 900799095143424016) (lf 9076842997451894620174) (lf 918828892453732493)) (node (lf 135252682399910) (lf 9371657643955939688476) (lf 134155988795496) (lf 135252682399910)) (node (lf 1108004270019068102) (lf 8855365006862502707272) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 17248977012) (lf 2056315) (lf 2056315))) (node (node (lf 50029859659787) (lf 1116992771199623222) (lf 7748371185964799000602) (lf 50029859659787)) (node (lf 4228243487) (lf 7379508364282998194206) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 141303619682312) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 945847186716147720) (lf 3416479) (lf 3416479))) (node (node (lf 29139809902597) (lf 9371765723749927010320) (lf 8560181053094384680996) (lf 29139809902597)) (node (lf 57730333745223) (lf 8043600163634562908200) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908965) (lf 17247862806) (lf 1908965) (lf 1908965)) (node (lf 3457325) (lf 76969169567756) (lf 3457325) (lf 3457325))) (node (node (lf 12684992677) (lf 7600842268271616311320) (lf 135247849947186) (lf 12684992677)) (node (lf 14027448521) (lf 7896134300734210031662) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 111059332055090) (lf 16846315731) (lf 16846315731)) (node (lf 3228003) (lf 78068681195534) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1161964990027087876) (lf 3178869) (lf 6125057700878335901710) (lf 1161964990027087876)) (node (lf 7583703057) (lf 9297978751853001097240) (lf 127556637229126) (lf 7583703057)) (node (lf 133055538430163) (lf 7379535399074901999670) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513076) (lf 141300532609094) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187857) (lf 1134990677303123992) (lf 891802890870751254) (lf 1187857)) (node (lf 1531963) (lf 9371765730346996776988) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 9372026966613175435342) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 1125976880843948040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164982626875817996) (lf 1144030862041055299) (lf 7453376403172240179226) (lf 10478164982626875817996)) (node (lf 1564861) (lf 9371783745845017919518) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 141296640294924) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 13288128520) (lf 3490065) (lf 3490065))) (node (node (lf 100617059377319) (lf 7600761203478323494936) (lf 1107976775717503014) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 7822347321140702724136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361843598065704) (lf 88521021685786) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506497) (lf 90169349013516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 945833992576712718) (lf 40134926082057)) (node (lf 1482805) (lf 9371864807339775852568) (lf 9002956974950468698186) (lf 1482805)) (node (lf 16443449557) (lf 8043744286519220420662) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672183) (lf 1157560357721391178) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295670937) (lf 1134993975837745182) (lf 13288128534) (lf 14295670937)) (node (lf 4094124085) (lf 8043744272225569259548) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 9372081028500401651824) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577273406) (lf 91262015422472) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52228882915343) (lf 8043465042451602014224) (lf 9076743924857162055706) (lf 52228882915343)) (node (lf 581699) (lf 8855419026968287068190) (lf 581699) (lf 581699)) (node (lf 761937) (lf 945844441963970574) (lf 761937) (lf 761937)) (node (lf 3293467) (lf 1126015363751493640) (lf 3293467) (lf 3293467))) (node (node (lf 57727112224777) (lf 8855148807692109463576) (lf 137450094542886) (lf 57727112224777)) (node (lf 14832738445) (lf 9297969755648862617644) (lf 14832738445) (lf 14832738445)) (node (lf 7315742795) (lf 11006148641) (lf 7315742795) (lf 7315742795)) (node (lf 3457357) (lf 7453376395475658784780) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42333143932933) (lf 3408255) (lf 909805197302775822) (lf 42333143932933)) (node (lf 30239992635415) (lf 6346391615862070296604) (lf 127557442535506) (lf 30239992635415)) (node (lf 65426780905495) (lf 7896134307331279798330) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 1099005863232700520) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774806) (lf 927837185984806947) (lf 1126015363751493654) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 8043537107742221467678) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 10804936712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 84669643309064) (lf 3162371) (lf 3162371))) (node (node (lf 270367) (lf 7895918111459421437968) (lf 7305658340891777351716) (lf 270367)) (node (lf 1468220762355195970) (lf 7379508369780556333096) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777825) (lf 3355713558) (lf 1777825) (lf 1777825)) (node (lf 3211559) (lf 6051171644292049518604) (lf 3211559) (lf 3211559))) (node (node (lf 12550791341) (lf 9150341748868272947224) (lf 1126010965704917042) (lf 12550791341)) (node (lf 999913480378728646) (lf 7600878309163263246382) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13577380161131920359472) (lf 141298385125414) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3391835) (lf 115458116829196) (lf 3391835) (lf 3391835)))) (node (node (node (lf 25840603766799) (lf 954842291477438480) (lf 1107963581578444814) (lf 25840603766799)) (node (lf 8120639543) (lf 6715371533333206204444) (lf 16375513196) (lf 8120639543)) (node (lf 5973401685) (lf 9150548940839411433544) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002907) (lf 17249026170) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10404368998033204142090) (lf 981894675969933379) (lf 9002749782979330211866) (lf 10404368998033204142090)) (node (lf 12819325103) (lf 6863008537417445982238) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 725157614727577612) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1098969576328445960) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418740527108) (lf 7896107262643771342864) (lf 7748542328248197529636) (lf 10773132750418740527108)) (node (lf 14564270279) (lf 9371765736944066543656) (lf 14564270279) (lf 14564270279)) (node (lf 1876133) (lf 141303619682326) (lf 1876133) (lf 1876133)) (node (lf 3162419) (lf 1098955282677153804) (lf 3162419) (lf 3162419))) (node (node (lf 1433647) (lf 9150368770466037219352) (lf 16778215474) (lf 1433647)) (node (lf 16174948557) (lf 9150548926545760272430) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 141302814277682) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178857) (lf 1044913185855029262) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1368207) (lf 3211639) (lf 9076536752677232869390) (lf 1368207)) (node (lf 16174686383) (lf 7896044216647034552344) (lf 1098987168515063878) (lf 16174686383)) (node (lf 64327672045651) (lf 8043681236124437119030) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040562678857908) (lf 17248600134) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849072140) (lf 783713199668355102) (lf 111055640870934) (lf 82209907429036952849072140)) (node (lf 67623924949019) (lf 8043618171436002656284) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 9372081013107238862932) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 747675606019325960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361549) (lf 1117024657037197379) (lf 108861986488346) (lf 10537361549)) (node (lf 2105535) (lf 7896107270340352737310) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 1107974028415385612) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 945866977925742600) (lf 3277079) (lf 3277079))) (node (node (lf 15503532199) (lf 6198817661073102192664) (lf 108862791794726) (lf 15503532199)) (node (lf 14631403723) (lf 7896161319033439420456) (lf 14631403723) (lf 14631403723)) (node (lf 128108474212521) (lf 1157559254988521498) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211591) (lf 7453232280287582666764) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1812045835) (lf 3277179) (lf 1098956382189010958) (lf 1812045835)) (node (lf 11363716799950966136868) (lf 9150512885654113337368) (lf 127556905664586) (lf 11363716799950966136868)) (node (lf 1810645) (lf 9371909859828724056118) (lf 1810645) (lf 1810645)) (node (lf 140204310323415) (lf 115459526328402) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 116560313417880) (lf 783718697226534947) (lf 945866977925742614) (lf 116560313417880)) (node (lf 4094074925) (lf 9371927859933582409756) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139035) (lf 141303619682337) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099733975230) (lf 115454224023560) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431767) (lf 9371630615761105649680) (lf 9003056027753991962650) (lf 52231030431767)) (node (lf 15369609417) (lf 9372026940224896368670) (lf 15369609417) (lf 15369609417)) (node (lf 106390194915959185433296928) (lf 141296774512654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 1108013059601661960) (lf 3473693) (lf 3473693))) (node (node (lf 97318121824421) (lf 6346436649659320827928) (lf 909835981346619442) (lf 97318121824421)) (node (lf 44535523139599) (lf 7822320301741961707564) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129722712109) (lf 1157559255659610148) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457359) (lf 9002902897670079692812) (lf 3457359) (lf 3457359)))) (node (node (node (lf 95118293082253) (lf 684626312694005776) (lf 9224281842053018107918) (lf 95118293082253)) (node (lf 65425170161687) (lf 7379409283991684235292) (lf 1126015363751706706) (lf 65425170161687)) (node (lf 135804250415303) (lf 9298122885732774887482) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 1126027460996972648) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118759605141657) (lf 1116991671687995444) (lf 137447141638166) (lf 118759605141657)) (node (lf 1564735) (lf 7379472335485979164702) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 115459526115336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 1125984577425457160) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 6715371526736136437776) (lf 891802890870865956) (lf 1319071)) (node (lf 127008023060679) (lf 8043591156435308150824) (lf 127008023060679) (lf 127008023060679)) (node (lf 876611) (lf 141300532297750) (lf 876611) (lf 876611)) (node (lf 3326247) (lf 7453124193896525578252) (lf 3326247) (lf 3326247))) (node (node (lf 1523886) (lf 7379472332187444281368) (lf 1108000964973576242) (lf 1523886)) (node (lf 7583965263) (lf 7527172397661583638574) (lf 7583965263) (lf 7583965263)) (node (lf 140753663295664) (lf 1157559255793827878) (lf 140753663295664) (lf 140753663295664)) (node (lf 3408225) (lf 9396125708) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43433863536651) (lf 1080943082922598416) (lf 137448483930126) (lf 43433863536651)) (node (lf 8120639529) (lf 7895963154052764991516) (lf 1126035154961088620) (lf 8120639529)) (node (lf 5973385289) (lf 9372062992111659581512) (lf 5973385289) (lf 5973385289)) (node (lf 69827243630651) (lf 639588113840177160) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 120409073885339) (lf 1144024264971190339) (lf 747682207786909722) (lf 120409073885339)) (node (lf 12819292319) (lf 8043600158137004769310) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 693631317086257164) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 111055640870920) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 9150512881256066826256) (lf 115459727441956) (lf 125906229502117)) (node (lf 1044953874766045382) (lf 7896044225443127574568) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781959) (lf 141304022384662) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 6125012663782550487052) (lf 3309875) (lf 3309875))) (node (node (lf 11879702671) (lf 7379508360984463310872) (lf 7748542346939895201862) (lf 11879702671)) (node (lf 16174948497) (lf 9372062977818008420398) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768820) (lf 134151224066098) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3178861) (lf 1107963581577740302) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 13745036271621) (lf 3309943) (lf 7748380186566983991310) (lf 13745036271621)) (node (lf 11879653521) (lf 7822320290746845429784) (lf 135253218738246) (lf 11879653521)) (node (lf 1531287651155116117) (lf 7896125297933001785398) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 66528440148023) (lf 1157560357452955718) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059469) (lf 927828389891694622) (lf 409622) (lf 114908697059469)) (node (lf 12685107355) (lf 9371783744745506291740) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694859) (lf 9150666042126304673878) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 945833992576417800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684861581) (lf 1144050653250650179) (lf 8560199061995336056858) (lf 12684861581)) (node (lf 2105533) (lf 8043699237328807100446) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 725164211931660302) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 1098989367538040840) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981531660455) (lf 6715326495137909162008) (lf 111061815083046) (lf 1035927981531660455)) (node (lf 12249052440094493458444) (lf 9371909852132142661672) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835670185) (lf 90170758414372) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457353) (lf 891789696731332620) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5033385995) (lf 3391869) (lf 7748524301755060109326) (lf 5033385995)) (node (lf 16443154597) (lf 8043744270026546003992) (lf 13556875338) (lf 16443154597)) (node (lf 48934106587159) (lf 9372062982216054931510) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372063017957968363702) (lf 1098993768604794962) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47830836387863) (lf 1116985074618007587) (lf 1098989367538040854) (lf 47830836387863)) (node (lf 8389107757) (lf 6641584558137745408030) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 141296773742600) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 134148203397128) (lf 1056895) (lf 1056895))) (node (node (lf 122608365592731) (lf 8043483056850111528976) (lf 1107970178648211482) (lf 122608365592731)) (node (lf 14228750536) (lf 6641611585233067819048) (lf 14228750536) (lf 14228750536)) (node (lf 2105567) (lf 1107974028549603342) (lf 2105567) (lf 2105567)) (node (lf 3490079) (lf 135247849947144) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289445) (lf 6862945483724127797272) (lf 13288128562) (lf 128104984289445)) (node (lf 100948774286038799349235726) (lf 9150539918246993887276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 141298384650278) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277139) (lf 8560199054298754662412) (lf 3277139) (lf 3277139)))) (node (node (node (lf 94568470151309) (lf 756683906732064784) (lf 9002956941965119864846) (lf 94568470151309)) (node (lf 1107989974287311014) (lf 8043492070646436053020) (lf 9076897078030818508882) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 9298140900131284402234) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360888) (lf 141303619682412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50029859676187) (lf 927841584031490102) (lf 1108019656671526934) (lf 50029859676187)) (node (lf 8523341883) (lf 7895990176750040891422) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 17247862792) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 909817289648668680) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 7379517363785671557136) (lf 11006263332) (lf 303139)) (node (lf 14430101703) (lf 7379517376979811090472) (lf 14430101703) (lf 14430101703)) (node (lf 1990885) (lf 141301337702422) (lf 1990885) (lf 1990885)) (node (lf 3522857) (lf 9002650696090946486284) (lf 3522857) (lf 3522857))) (node (node (lf 11068532865974057410572) (lf 6715398552731947221016) (lf 1099005860212703282) (lf 11068532865974057410572)) (node (lf 7583965257) (lf 8043681231726390607918) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 1157562554328760358) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 137448349712396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9961593105864873598986) (lf 1134986279256350736) (lf 84665750994966) (lf 9961593105864873598986)) (node (lf 12416639129) (lf 7379472334386467536924) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 9372026965513663807564) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 76969169485832) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 981886983952629915) (lf 963883575726948387) (lf 891797393312727066) (lf 981886983952629915)) (node (lf 17114325151) (lf 7379535385880762466334) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 747686058225090572) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 409608) (lf 3293453) (lf 3293453))) (node (node (lf 125356406571173) (lf 9298275985030361579536) (lf 1125990074984267812) (lf 125356406571173)) (node (lf 58829979639883) (lf 7822320299542938452008) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 88521021210650) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 8559982881516640485388) (lf 3359035) (lf 3359035))) (node (node (lf 855780697969049742) (lf 7379517368183718068248) (lf 9002920943954426413126) (lf 855780697969049742)) (node (lf 1522263958689046594) (lf 9371765743541136310324) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664576213) (lf 141304022384690) (lf 139104664576213) (lf 139104664576213)) (node (lf 3285391) (lf 693632411296284686) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 84671925010446) (lf 548869)) (node (lf 7583703085) (lf 8043600154838469885976) (lf 115462009143366) (lf 7583703085)) (node (lf 1089990970954121427) (lf 9371864822732938641460) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664461493) (lf 1044943976006484038) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892968591) (lf 783709902542848024) (lf 1098962979258581014) (lf 13892968591)) (node (lf 12416524441) (lf 7379517370382741323804) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 9298122896727891165262) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048782010) (lf 76973061799944) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 51129237069837) (lf 1144027563506122819) (lf 1098962979258777626) (lf 51129237069837)) (node (lf 499761) (lf 8855274911780210950174) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 1157540562351046668) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 945864778902454280) (lf 3408145) (lf 3408145))) (node (node (lf 1324083581899038754) (lf 6715317487938654404632) (lf 91266713272358) (lf 1324083581899038754)) (node (lf 99739700883462732043010058) (lf 9371846801737359360040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361844068098120) (lf 945844442769276954) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3408193) (lf 7305649320498383061004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 9224119712466432475150) (lf 22541666230281)) (node (lf 1378131176279400482) (lf 9298059816646293913624) (lf 8560235117180634153034) (lf 1378131176279400482)) (node (lf 16443416787) (lf 9150512902146787754038) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537855774774) (lf 13557309514) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 936845490254913676) (lf 1080950779504255006) (lf 945864778902454294) (lf 936845490254913676)) (node (lf 16845856923) (lf 8043699236229295472668) (lf 16845856923) (lf 16845856923)) (node (lf 104575551798932480008470554) (lf 9372026973210245202010) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14093889002893577470046) (lf 1107963581577674760) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 34636696870935) (lf 7379382255796850196496) (lf 945840591391571994) (lf 34636696870935)) (node (lf 2105521) (lf 8043735266125826129950) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 141296774037518) (lf 778333) (lf 778333)) (node (lf 3195163) (lf 14093533192) (lf 3195163) (lf 3195163))) (node (node (lf 26940786663433) (lf 7822131139562495524888) (lf 1125991174495895590) (lf 26940786663433)) (node (lf 13758980237) (lf 9372080988917983051816) (lf 13758980237) (lf 13758980237)) (node (lf 9150666052579047833768) (lf 945846092506480676) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293515) (lf 9395650572) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42332338626565) (lf 3539325) (lf 9076689875064563744782) (lf 42332338626565)) (node (lf 31339772698647) (lf 9372062965723380514840) (lf 137452510462026) (lf 31339772698647)) (node (lf 47834326425623) (lf 9150485882748046737466) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 141302814310504) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033067543) (lf 1080958476085649452) (lf 14093533206) (lf 1252047979033067543)) (node (lf 16980091067) (lf 7600815249972386922526) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 84671052595208) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 891797393312530440) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843104910) (lf 7379409277394614468624) (lf 9224470999834437779482) (lf 8191210140627843104910)) (node (lf 12027664488512367419458) (lf 8855220874082240544808) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810593) (lf 141298250317846) (lf 1810593) (lf 1810593)) (node (lf 3309861) (lf 1126034055449444360) (lf 3309861) (lf 3309861))) (node (node (lf 1044936279962468516) (lf 7895963151853741735960) (lf 111057922768946) (lf 1044936279962468516)) (node (lf 113813078204559) (lf 9298276000423524368428) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1157540564095877158) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 9224281840953506480140) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1171471) (lf 900799095143686160) (lf 9224416950041839468558) (lf 1171471)) (node (lf 1515577) (lf 6346436651858344083484) (lf 135255500439656) (lf 1515577)) (node (lf 1108007568621101254) (lf 9150512912042392404040) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979499) (lf 16510099574) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 50031738740763) (lf 1135007169977540662) (lf 8560027925209495666714) (lf 50031738740763)) (node (lf 8523341871) (lf 7600869293167915466782) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 135250735710216) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 1044926379994693640) (lf 3449251) (lf 3449251))) (node (node (lf 10773132750418941878306) (lf 7896044212248988041232) (lf 891802893421166628) (lf 10773132750418941878306)) (node (lf 57729259986953) (lf 8855256902879259574312) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1318934) (lf 15638241445) (lf 15638241445)) (node (lf 3506477) (lf 891789696731103244) (lf 3506477) (lf 3506477))) (node (node (lf 11611185293) (lf 7822203197156533583896) (lf 137447141638194) (lf 11611185293)) (node (lf 16174948559) (lf 8855364992568851546158) (lf 16174948559) (lf 16174948559)) (node (lf 1126035163149394130) (lf 115459526115378) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3260771) (lf 891790796242731022) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 872488965) (lf 3277173) (lf 738668407570071566) (lf 872488965)) (node (lf 11879702701) (lf 9371765728147973521432) (lf 9003056051943247773766) (lf 11879702701)) (node (lf 133055538446547) (lf 8043618185729653817398) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618382004) (lf 13288128545) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9346855575561) (lf 711654505380560924) (lf 909817289648668694) (lf 9346855575561)) (node (lf 33539064487963) (lf 7379535384781250838556) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 9372062995410194464846) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 78066802081800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020239958042) (lf 1117010363385823299) (lf 7748524308352129875994) (lf 10478164998020239958042)) (node (lf 1564857) (lf 7527172388865490616350) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 10805673996) (lf 8523604047) (lf 8523604047)) (node (lf 3162391) (lf 1098987168514752520) (lf 3162391) (lf 3162391))) (node (node (lf 11745435815) (lf 7895909108658213191704) (lf 1125991174495420454) (lf 11745435815)) (node (lf 120410416455883) (lf 7896134297435675148328) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404873) (lf 10805788698) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522881) (lf 9002749775282748817420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152083120300036) (lf 3187075) (lf 1044913185855258638) (lf 9740205152083120300036)) (node (lf 64324987412517) (lf 7822347312344609701912) (lf 9076743951245441122378) (lf 64324987412517)) (node (lf 1777877) (lf 8855401025763917086774) (lf 1777877) (lf 1777877)) (node (lf 136905775308983) (lf 1126010968322555978) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295670941) (lf 1134993975838007326) (lf 1098987168514752534) (lf 14295670941)) (node (lf 4094124077) (lf 8855419025868775440412) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 9372081032898448162936) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889002893308837950) (lf 3355623432) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52231030431771) (lf 8855121781696298680336) (lf 9224317877447106904090) (lf 52231030431771)) (node (lf 614467) (lf 9150566932148176764958) (lf 614467) (lf 614467)) (node (lf 1056861) (lf 1044923633766301710) (lf 1056861) (lf 1056861)) (node (lf 3375389) (lf 127550597431304) (lf 3375389) (lf 3375389))) (node (node (lf 89462576903014139050622984) (lf 9150296712871999160344) (lf 9076897053841562697766) (lf 89462576903014139050622984)) (node (lf 990906280989769868) (lf 9371765739143089799212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8255266891) (lf 11006910500) (lf 8255266891) (lf 8255266891)) (node (lf 3490125) (lf 7748524300655548481548) (lf 3490125) (lf 3490125)))) (node (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 111060204470286) (lf 80999653353768227677749252)) (node (lf 65424633258023) (lf 6641539521041959993372) (lf 9003056058540317540434) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 8043708259921224646714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 1157559260223012968) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 1080959575597105187) (lf 15570108438) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 9150341752166807830558) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 108862456250376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 10334978056) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 8043492064049366286352) (lf 7453232293481722200100) (lf 270365)) (node (lf 1468220762757849154) (lf 7600869298665473605672) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2105553) (lf 10804936726) (lf 2105553) (lf 2105553)) (node (lf 3227943) (lf 6124958620587021942796) (lf 3227943) (lf 3227943))) (node (node (lf 12483674284) (lf 9297915701458217795608) (lf 1044950569250865202) (lf 12483674284)) (node (lf 8191291231262545068174) (lf 7896026214343152943150) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 11141390374) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3440987) (lf 127552744914956) (lf 3440987) (lf 3440987)))) (node (node (node (lf 43432789811215) (lf 963849490866135056) (lf 1125977980356362254) (lf 43432789811215)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 16509747308) (lf 3825639449)) (node (lf 5973401673) (lf 9298239987019668127816) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002875) (lf 1157560360539963508) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10404369013426501148682) (lf 1080973869248479299) (lf 9076536759274302636058) (lf 10404369013426501148682)) (node (lf 12819325087) (lf 7379517371482252951582) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 1157503178955145228) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 1107976775717404680) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 9150485859658302554128) (lf 8560199067492894195748) (lf 99517413531813)) (node (lf 15638012103) (lf 7379535391378320605224) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 135250735710230) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 1107962482066112524) (lf 3195187) (lf 3195187))) (node (node (lf 34637770711055) (lf 9297942723055982067736) (lf 1108019656671526962) (lf 34637770711055)) (node (lf 14027432081) (lf 9371909855430677545006) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 17247862834) (lf 66528305913909) (lf 66528305913909)) (node (lf 3211625) (lf 78072573509646) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1630351) (lf 3228023) (lf 9224110705267177717774) (lf 1630351)) (node (lf 11879686313) (lf 8043618169236979400728) (lf 1107994367904022598) (lf 11879686313)) (node (lf 1531274456747122770) (lf 8855337975369133785142) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2023543) (lf 1098987171535028294) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 819741997224189982) (lf 115454224252950) (lf 82209907429036952849072136)) (node (lf 11585104751533025091634) (lf 8855274910680699322396) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 51133398278219) (lf 9150566962934502342742) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 78068681129992) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684861595) (lf 1144046255204073507) (lf 9002902905366661087258) (lf 12684861595)) (node (lf 1548473) (lf 8043681222930297585694) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 1157560353560641548) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 1044946171204288520) (lf 3293463) (lf 3293463))) (node (node (lf 12282355879) (lf 6346391613663047041048) (lf 7748542329347709157414) (lf 12282355879)) (node (lf 14631420107) (lf 8043744278822639026216) (lf 14631420107) (lf 14631420107)) (node (lf 136905372803273) (lf 1107974029354909722) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 91268860657676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033271307) (lf 3309947) (lf 1107963581577969678) (lf 5033271307)) (node (lf 12416622757) (lf 9298086838244058185752) (lf 9003056054142271029322) (lf 12416622757)) (node (lf 2007253) (lf 9150666024534118629430) (lf 2007253) (lf 2007253)) (node (lf 140204310323383) (lf 141301337915474) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14228553880) (lf 819747495654899752) (lf 1044946171204288534) (lf 14228553880)) (node (lf 4094074909) (lf 9372026939125384740892) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 88520081375240) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061709118423230) (lf 127550328324104) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550798350) (lf 5829873768000938803216) (lf 9076843004048964386842) (lf 86441664369572614550798350)) (node (lf 15369674953) (lf 9372080983420424912926) (lf 15369674953) (lf 15369674953)) (node (lf 1827037) (lf 10805690382) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 1126027458379579400) (lf 3490077) (lf 3490077))) (node (node (lf 101716168335525) (lf 6420223625954293252120) (lf 945864778902454322) (lf 101716168335525)) (node (lf 43435743043599) (lf 7896107278036934131756) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 1107975679092113444) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162451) (lf 9076689873965052117004) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112710479126669) (lf 702640709056036880) (lf 8560235084195285319694) (lf 112710479126669)) (node (lf 65424633159703) (lf 7526983236581629083676) (lf 134154512400466) (lf 65424633159703)) (node (lf 122609976631495) (lf 9371909862027747311674) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456473) (lf 1157562558757945448) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 1135006070465912884) (lf 16375513110) (lf 1269787)) (node (lf 4228341815) (lf 8043555122140730982430) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 141301337702408) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 747687700647411720) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 7895963147455695224848) (lf 909817289648783396) (lf 1319069)) (node (lf 14430052551) (lf 8855247895680004816936) (lf 14430052551) (lf 14430052551)) (node (lf 876579) (lf 111061479538710) (lf 876579) (lf 876579)) (node (lf 3424553) (lf 7748272099076415275020) (lf 3424553) (lf 3424553))) (node (node (lf 1417261) (lf 7600833261072361553944) (lf 1126015363751493682) (lf 1417261)) (node (lf 5436465169) (lf 7600959373956556062766) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011328954544) (lf 1107976778603741222) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3440993) (lf 1107962482066817036) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43433863667727) (lf 1080943082922860560) (lf 9076897040647423164430) (lf 43433863667727)) (node (lf 8120639513) (lf 8043537106642709839900) (lf 135256305746036) (lf 8120639513)) (node (lf 8120901717) (lf 9372081006510169096264) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 76967290437640) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073901723) (lf 1144026463994478627) (lf 91269800181786) (lf 120409073901723)) (node (lf 17114325175) (lf 8855256897381701435422) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 1157509776025010188) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 115454224252936) (lf 3326217) (lf 3326217))) (node (node (lf 98967590600869) (lf 9371873810140984098832) (lf 9076743930354720194596) (lf 98967590600869)) (node (lf 1663051) (lf 8043618178033072422952) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 738678859909857306) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 693631311784656908) (lf 3326259) (lf 3326259))) (node (node (lf 12819226791) (lf 7600869289869380583448) (lf 8560199086184591867974) (lf 12819226791)) (node (lf 1728595) (lf 9372080992216517935150) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 141303619682354) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3244397) (lf 1125977980355657742) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 22541129293829) (lf 3342711) (lf 747675610717143054) (lf 22541129293829)) (node (lf 16174686377) (lf 7896107267041817853976) (lf 137452242026566) (lf 16174686377)) (node (lf 14564368595) (lf 9371864823832450269238) (lf 14564368595) (lf 14564368595)) (node (lf 69826975031351) (lf 1126008769299300422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 792721505079378060) (lf 954849988058832926) (lf 134148203626518) (lf 792721505079378060)) (node (lf 16845873339) (lf 7896107269240841109532) (lf 16845873339) (lf 16845873339)) (node (lf 50033349713947) (lf 9372026971011221946454) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606779068) (lf 1044913185854963720) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14832345229) (lf 1144052852273938499) (lf 111061009776666) (lf 14832345229)) (node (lf 1515697) (lf 9371864810638310735902) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 738678859104550926) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 1107996566926999560) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 6862900447727854010392) (lf 115459861659686) (lf 1384489)) (node (lf 12249124504285802504204) (lf 9298239969427482083368) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9150666052579048063176) (lf 90168610930724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539273) (lf 909804095509250060) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1155085) (lf 3416479) (lf 8560181040999756775438) (lf 1155085)) (node (lf 1098981675520925860) (lf 8855401009271242670104) (lf 1098989367538319434) (lf 1098981675520925860)) (node (lf 48934106488855) (lf 9372080996614564446262) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372063017957968232630) (lf 1157559258746617938) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447000599) (lf 1116985074618228776) (lf 1107996566926999574) (lf 47832447000599)) (node (lf 8389107741) (lf 6715371534432717832222) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 10804707336) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 135247849242632) (lf 1056893) (lf 1056893))) (node (node (lf 122608365592719) (lf 6198817656675055681552) (lf 134150754304026) (lf 122608365592719)) (node (lf 15302492360) (lf 6715398561528040243240) (lf 15302492360) (lf 15302492360)) (node (lf 1826977) (lf 1157560353694859278) (lf 1826977) (lf 1826977)) (node (lf 3178789) (lf 137447141638152) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160357) (lf 7379454317788934766616) (lf 1098987168514752562) (lf 128105521160357)) (node (lf 114912858300615) (lf 9298113870836938735660) (lf 114912858300615) (lf 114912858300615)) (node (lf 68726792233005) (lf 891803996489564198) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293523) (lf 909804097791148044) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112160656195725) (lf 783705503086960656) (lf 9224317870850037137422) (lf 112160656195725)) (node (lf 135252682408119) (lf 8855148809891132719132) (lf 15570141288) (lf 135252682408119)) (node (lf 9076798002144061571270) (lf 9371927876426256826426) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 135250735710316) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029725442059) (lf 963870381587324982) (lf 1126034055449444374) (lf 50029725442059)) (node (lf 4228309039) (lf 8043564129339985739806) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1318920) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 90167201529864) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 7527091316375616405520) (lf 1107975676205875236) (lf 319523)) (node (lf 15503843527) (lf 7600878305864728363048) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 127554154201110) (lf 1990887) (lf 1990887)) (node (lf 3375405) (lf 693631310174011404) (lf 3375405) (lf 3375405))) (node (node (lf 90673421238059478307602444) (lf 6862972505321892069400) (lf 1108013059601662002) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 8855337970971087274030) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 108862456250418) (lf 16443662547) (lf 16443662547)) (node (lf 3539297) (lf 693632409685639182) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10671497359) (lf 1134986279256612880) (lf 891797393312530454) (lf 10671497359)) (node (lf 16711622839) (lf 8043555121041219354652) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 9372062994310682837068) (lf 8120901657) (lf 8120901657)) (node (lf 138005018534075) (lf 891789696731021320) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119859250954395) (lf 963883575726948419) (lf 945840589646479386) (lf 119859250954395)) (node (lf 9371806279240076607646) (lf 7527109338470707314718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 88520081686540) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 134148203626504) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 9372080975723843518480) (lf 134151425392676) (lf 1368103)) (node (lf 50033081278475) (lf 7896107275837910876200) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642313) (lf 141297579343898) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 84671790792716) (lf 3473723) (lf 3473723))) (node (node (lf 3288719405) (lf 7527091320773662916632) (lf 9076707920249398837318) (lf 3288719405)) (node (lf 1522266157712302146) (lf 8043618184630142189620) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028053) (lf 909835987185123398) (lf 139104933028053) (lf 139104933028053)) (node (lf 3375473) (lf 7305604285601620901902) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 286731) (lf 3506545) (lf 9002704740385986658318) (lf 286731)) (node (lf 3288670225) (lf 8855256894083166552088) (lf 9002956972751445442630) (lf 3288670225)) (node (lf 119861130461395) (lf 9372026952319524274228) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664330421) (lf 1157552660871446598) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198828687) (lf 927825091357073432) (lf 1107970178647539734) (lf 113811198828687)) (node (lf 16711622825) (lf 7896026204447548293148) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 9371909873022863589454) (lf 14564368585) (lf 14564368585)) (node (lf 1144052310303523002) (lf 9395339272) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 51131384569883) (lf 1117009263874179139) (lf 1107970178647736346) (lf 51131384569883)) (node (lf 1056829) (lf 9150422816960100646942) (lf 1056829) (lf 1056829)) (node (lf 6376087583) (lf 1044923633632083980) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 1044943972181000200) (lf 3440913) (lf 3440913))) (node (node (lf 1324087979945549858) (lf 6862891440528599253016) (lf 11140481062) (lf 1324087979945549858)) (node (lf 99740291179273090748661770) (lf 9150503887250951602216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361844068098088) (lf 1044923634571608090) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440961) (lf 7748371178268217606156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 891790796242960398) (lf 40133852274697)) (node (lf 1378133375302656034) (lf 9371846792941266337816) (lf 945866979670638666) (lf 1378133375302656034)) (node (lf 1745107) (lf 9298086854736732602422) (lf 1745107) (lf 1745107)) (node (lf 140204444672243) (lf 17248632906) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12147990681) (lf 1116979577059827742) (lf 1044943972181000214) (lf 12147990681)) (node (lf 1126004373065261210) (lf 9371864809538799108124) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961242) (lf 9298276037806919712880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093889002893577470014) (lf 1125977980355592200) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 52228882915351) (lf 7600743184681767469072) (lf 115459056353306) (lf 52228882915351)) (node (lf 2105505) (lf 8043744273325080887326) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 891801246435426318) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 1098993765584617480) (lf 3244315) (lf 3244315))) (node (node (lf 31338833174537) (lf 7895918115857467949080) (lf 134151559610406) (lf 31338833174537)) (node (lf 121509793849485) (lf 7822230229749414133804) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052578913616040) (lf 1044925284308811812) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342667) (lf 1107962482066341900) (lf 3342667) (lf 3342667)))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 7748542316153569624078) (lf 24740957921293)) (node (lf 34638307680295) (lf 9372080980121890029592) (lf 9224471026222716846154) (lf 34638307680295)) (node (lf 65426781003799) (lf 8043699252721969889338) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393833) (lf 15570575464) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1252047979033116695) (lf 1116987273641484332) (lf 1098993765584617494) (lf 1252047979033116695)) (node (lf 12685058221) (lf 7822176178857304195102) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 90170758299656) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 945840589646282760) (lf 2105593) (lf 2105593))) (node (node (lf 999903581619609742) (lf 7526983229984559317008) (lf 9224480007033692536858) (lf 999903581619609742)) (node (lf 12027664488512367419458) (lf 9150368779262130241576) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1777873) (lf 91270269943830) (lf 1777873) (lf 1777873)) (node (lf 3326245) (lf 639588114377064460) (lf 3326245) (lf 3326245))) (node (node (lf 1044936280432255142) (lf 8043537104443686584344) (lf 13556596786) (lf 1044936280432255142)) (node (lf 122609439694991) (lf 9372080991117006307372) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695761) (lf 1044926383820439590) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359063) (lf 8560235083095773691916) (lf 3359063) (lf 3359063)))) (node (node (node (lf 25839664226315) (lf 927820693310300176) (lf 9530343438) (lf 25839664226315)) (node (lf 3825655861) (lf 6420223628153316507676) (lf 137454523727976) (lf 3825655861)) (node (lf 1108007568553951430) (lf 9150539933640156676168) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827377979483) (lf 17248993398) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738707979) (lf 1144014369366499382) (lf 738675008532152346) (lf 50031738707979)) (node (lf 8523341855) (lf 7896017198347805163550) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 141303753916424) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 91266713174024) (lf 3482023) (lf 3482023))) (node (node (lf 10773096719422698307588) (lf 8043618164838932889616) (lf 108862657576996) (lf 10773096719422698307588)) (node (lf 12101532535098593320968) (lf 9150404808059149271080) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2007269) (lf 2105366) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 909804095509020684) (lf 3359023) (lf 3359023))) (node (node (lf 12684992653) (lf 7895990173451506008088) (lf 16375513138) (lf 12684992653)) (node (lf 14027448465) (lf 9150512897748741242926) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 141301337702450) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 909805195020648462) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 2483101701) (lf 3309941) (lf 8560027918612425900046) (lf 2483101701)) (node (lf 11879702697) (lf 7379535382582227583000) (lf 9224416980828165046342) (lf 11879702697)) (node (lf 1744981) (lf 7822320307239519846454) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 13288874054) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 26939175854089) (lf 783712100156727324) (lf 11006148630) (lf 26939175854089)) (node (lf 67624059232307) (lf 7822257242551085383708) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564270233) (lf 9372081009808703979598) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419772) (lf 693632409685573640) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 1144031961552699459) (lf 8560181047596826542106) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 7600959365160463040542) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 17248124940) (lf 8523603999) (lf 8523603999)) (node (lf 3211543) (lf 1107994367903711240) (lf 3211543) (lf 3211543))) (node (node (lf 127005338443943) (lf 8043483061248158040088) (lf 7453376409769309945894) (lf 127005338443943)) (node (lf 119860593524939) (lf 8855364989270316662824) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835915977) (lf 17248239642) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 9076536751577721241612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083657170948) (lf 3219847) (lf 78072573739022) (lf 9740205152083657170948)) (node (lf 11363464596172608782372) (lf 7896134288639582126104) (lf 9224317903835385970762) (lf 11363464596172608782372)) (node (lf 16443449557) (lf 9150548930943806783542) (lf 16443449557) (lf 16443449557)) (node (lf 140204310421719) (lf 1044950573076250706) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12080873624) (lf 1144001175226966046) (lf 1107994367903711254) (lf 12080873624)) (node (lf 4094124061) (lf 9150566931048665137180) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 141302814277665) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889951) (lf 108856348950536) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 34636696838159) (lf 9150269686876188377104) (lf 1044919783193903130) (lf 34636696838159)) (node (lf 680003) (lf 9298140884738121613342) (lf 680003) (lf 680003)) (node (lf 1056857) (lf 1157552657113350158) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 15570108424) (lf 3391773) (lf 3391773))) (node (node (lf 89464347826477860678582280) (lf 9297870665461944008728) (lf 9224471006431507546150) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 7379535393577343860780) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 17248321572) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359055) (lf 891789699281633292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 9002920913168100835342) (lf 81000834017446539126980612)) (node (lf 65424633258007) (lf 6715326497336932417564) (lf 9076843034835289964626) (lf 65424633258007)) (node (lf 119311441748167) (lf 8043735281518988918842) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 1108013062487457896) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774792) (lf 1135002771930857507) (lf 884758) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 9297915704756752678942) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 141300532297736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 1098962979258581000) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 8855148803294062952464) (lf 91270471270436) (lf 270361)) (node (lf 118211393167559) (lf 7822230227550390878248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 17247387670) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 639588116256112652) (lf 3260711) (lf 3260711))) (node (node (lf 1425580) (lf 9371702677753190219800) (lf 115455969345586) (lf 1425580)) (node (lf 999913480378728590) (lf 9150404811357684154414) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140753663492304) (lf 17248337958) (lf 140753663492304) (lf 140753663492304)) (node (lf 3318163) (lf 9076842996352382992396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43433863553039) (lf 963849490866397200) (lf 134149948997646) (lf 43433863553039)) (node (lf 8120639541) (lf 7379454319987958022172) (lf 16778215532) (lf 8120639541)) (node (lf 8120901719) (lf 9372026963314640552008) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 1126035157578367094) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102815008792731) (lf 1117002666804314179) (lf 9224110711864247484442) (lf 102815008792731)) (node (lf 17114325179) (lf 7600878300367170224158) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 88520081457164) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 1125991174495322120) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 9371864802941729341456) (lf 111061680865316) (lf 125905692598437)) (node (lf 15638077641) (lf 7600896320263237877800) (lf 15638077641) (lf 15638077641)) (node (lf 15638257863) (lf 141303753916438) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 1125976880844029964) (lf 3227955) (lf 3227955))) (node (node (lf 1360121175547961358) (lf 9371729699350954491928) (lf 1126034055449444402) (lf 1360121175547961358)) (node (lf 16174948553) (lf 9150666020136072118318) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 1318962) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309929) (lf 9529638926) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1630375) (lf 3252619) (lf 747675606824828942) (lf 1630375)) (node (lf 11879686289) (lf 7527172385566955733016) (lf 1126008766681940038) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 9150485880549023481910) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511255) (lf 1157559257941311558) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849055752) (lf 819741998096760862) (lf 127550328553494) (lf 82209907429036952849055752)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909905995) (lf 9298140915524447191126) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975708) (lf 891790796242665480) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14832345243) (lf 1144046255204073539) (lf 9076689881661633511450) (lf 14832345243)) (node (lf 1548465) (lf 9150485867354883948574) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 88520215674894) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 111057922768904) (lf 3326231) (lf 3326231))) (node (node (lf 127005875364007) (lf 6420178589958019465240) (lf 8560199068592405823526) (lf 127005875364007)) (node (lf 1679437) (lf 8855401018067335692328) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 1157560354500165658) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 9076545758776975998988) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812062219) (lf 3342715) (lf 1125977980355887118) (lf 1812062219)) (node (lf 16443187381) (lf 9371873814539030609944) (lf 9076843030437243453514) (lf 16443187381)) (node (lf 1761367) (lf 9372026953419035902006) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 14094180434) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14228553884) (lf 900812289283219496) (lf 111057922768918) (lf 14228553884)) (node (lf 8389107765) (lf 6346436652957855711262) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 141296639508488) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061708849987774) (lf 7247937544) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86441664369572614550765582) (lf 6198808649475800924176) (lf 10335649818) (lf 86441664369572614550765582)) (node (lf 15369674957) (lf 7379472340983537303592) (lf 15369674957) (lf 15369674957)) (node (lf 1827033) (lf 17248141326) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 884744) (lf 3522845) (lf 3522845))) (node (node (lf 128104447402149) (lf 6641584554839210524696) (lf 1044943972181000242) (lf 128104447402149)) (node (lf 52232104534031) (lf 9150485875051465343020) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930637) (lf 1125990077601628196) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195219) (lf 9224263826554996965388) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112711552868493) (lf 711647908310794256) (lf 945833994321805326) (lf 112711552868493)) (node (lf 135802505322663) (lf 7822131141761518780444) (lf 135254024044626) (lf 135802505322663)) (node (lf 135804653068499) (lf 8855419042361449857082) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238745) (lf 1056876) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 17044376608779) (lf 900819985864613942) (lf 16509747222) (lf 17044376608779)) (node (lf 4228341807) (lf 6641611579735509680158) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 127554154201096) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 90163309215752) (lf 3260675) (lf 3260675))) (node (node (lf 1319065) (lf 7379481334988652527632) (lf 1044925280483164196) (lf 1319065)) (node (lf 15503794375) (lf 9150395800859894513704) (lf 15503794375) (lf 15503794375)) (node (lf 194620672196642) (lf 141300800765974) (lf 194620672196642) (lf 194620672196642)) (node (lf 3457321) (lf 8559928838321111941132) (lf 3457321) (lf 3457321))) (node (node (lf 59926403915789) (lf 7895981166252251250712) (lf 127550597431346) (lf 59926403915789)) (node (lf 5436448841) (lf 7822320302841473335342) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011328954544) (lf 1157560355305472038) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3473761) (lf 134149814779916) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9961593097067841052682) (lf 1116971880478433296) (lf 738675003700232214) (lf 9961593097067841052682)) (node (lf 12416639157) (lf 9150341751067296202780) (lf 137455329034356) (lf 12416639157)) (node (lf 5973385241) (lf 9371900864724097204300) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445885018) (lf 693631310173929480) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 102265185861787) (lf 1144026463994478659) (lf 9002758790178584969242) (lf 102265185861787)) (node (lf 12819226783) (lf 9150404802561591132190) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 738678858970333196) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 127550328553480) (lf 3178765) (lf 3178765))) (node (node (lf 125355869667493) (lf 8043744265628499492880) (lf 127554355527716) (lf 125355869667493)) (node (lf 58829979623499) (lf 7527172394363048755240) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 1157515274522755098) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 7305604284502109274124) (lf 3391797) (lf 3391797))) (node (node (lf 11745419407) (lf 7896017195049270280216) (lf 909835983628353606) (lf 11745419407)) (node (lf 50033618231379) (lf 7379517383576880857140) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 135250735710258) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309933) (lf 6051225688587089690638) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 40133315338245) (lf 3375481) (lf 91268994875406) (lf 40133315338245)) (node (lf 16174686353) (lf 8043681219631762702360) (lf 9076897071433748742214) (lf 16174686353)) (node (lf 14564368595) (lf 7896134305132256542774) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537923154006) (lf 945866983227408458) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 936836693155233932) (lf 963857187447529502) (lf 135247849472022) (lf 936836693155233932)) (node (lf 12819325083) (lf 8043681221830785957916) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 9298276023513268551766) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609204125884) (lf 78072573444104) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414157133615939724) (lf 5829855753602429288464) (lf 9002920919765170602010) (lf 8117414157133615939724)) (node (lf 1515681) (lf 7896134291938117009438) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 1157515273717448718) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 1126010965704917000) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663461) (lf 7379409281792660979736) (lf 127554489745446) (lf 26940786663461)) (node (lf 14027432139) (lf 9372026945722454507560) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579048063144) (lf 141298250432548) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162443) (lf 945832893065084940) (lf 3162443) (lf 3162443)))) (node (node (node (lf 15944059559947) (lf 3441021) (lf 891790798793261070) (lf 15944059559947)) (node (lf 1499191) (lf 9150548914451132366872) (lf 1107996566927278154) (lf 1499191)) (node (lf 52232641470535) (lf 7822320309438543102010) (lf 52232641470535) (lf 52232641470535)) (node (lf 9150697582724241866934) (lf 1108000967859552338) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447049751) (lf 1134999473396146216) (lf 1126010965704917014) (lf 47832447049751)) (node (lf 12685107381) (lf 6862945487022662680606) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 17247158280) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 137447140933640) (lf 1056889) (lf 1056889))) (node (node (lf 855771900802187406) (lf 6641539514444890226704) (lf 135250265948186) (lf 855771900802187406)) (node (lf 15302557896) (lf 7379481348182792060968) (lf 15302557896) (lf 15302557896)) (node (lf 1810649) (lf 88521021014038) (lf 1810649) (lf 1810649)) (node (lf 3195173) (lf 16375513096) (lf 3195173) (lf 3195173))) (node (node (lf 828759099802173604) (lf 7527028270378879615000) (lf 1126008766681628722) (lf 828759099802173604)) (node (lf 114912858300559) (lf 9150548925446248644652) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 1157533967026012198) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342675) (lf 111060070252556) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112161729937549) (lf 819734300642795536) (lf 127552879132686) (lf 112161729937549)) (node (lf 135252279746726) (lf 9150296715071022415900) (lf 1099005860212736104) (lf 135252279746726)) (node (lf 999917878962176198) (lf 9372026955618059157562) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302006923448) (lf 141303753916524) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738724379) (lf 1080963973643788342) (lf 1126035154961088534) (lf 50031738724379)) (node (lf 4228309023) (lf 6715425577628246376478) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 2105352) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 11006148616) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 7896026197850478526480) (lf 7453376408669798318116) (lf 417827)) (node (lf 1035945575865450695) (lf 7822239234749645635624) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16242229476) (lf 141302814277654) (lf 16242229476) (lf 16242229476)) (node (lf 3391789) (lf 738667307118805004) (lf 3391789) (lf 3391789))) (node (node (lf 11879686309) (lf 7379481339386699038744) (lf 1126027458379579442) (lf 11879686309)) (node (lf 7583965201) (lf 9150485876150976970798) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 111055640870945) (lf 16846348531) (lf 16846348531)) (node (lf 3162467) (lf 738668406630432782) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13892722831) (lf 1143993478645571600) (lf 1044919782924828694) (lf 13892722831)) (node (lf 12416622761) (lf 6862972507520915324956) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 9372081008709192351820) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513306) (lf 909804095508938760) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119859250970779) (lf 1080977167783411779) (lf 1044919782925025306) (lf 119859250970779)) (node (lf 516153) (lf 7822257243650597011486) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 891801246301208588) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 135247849472008) (lf 3211535) (lf 3211535))) (node (node (lf 30239724216359) (lf 5829873772398985314328) (lf 135250937036836) (lf 30239724216359)) (node (lf 58829174300683) (lf 8043681228427855724584) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642281) (lf 891797393312587802) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 9076491715581447454732) (lf 3506491) (lf 3506491))) (node (node (lf 7583703087) (lf 7600878297068635340824) (lf 9224281872839343685702) (lf 7583703087)) (node (lf 1522266157846519874) (lf 7822320306140008218676) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104933028021) (lf 1157536168196784198) (lf 139104933028021) (lf 139104933028021)) (node (lf 3408241) (lf 7748326143371455447054) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p34180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c3bd87c7108e1cbc08885250a52137427184e709d21ab40028001087a0d241fe829501da1c9497f872687fb16a41fe844d0e190ff600283fd0cee1ee440b8830887b00043c887930d9a1b443f9872501da4c4c14a410782464c44080801b003a022c007800125fa092c6ce9315055e0af4083929b01da10f4251c05b03ca456221ec01d00364bf41258003030a003c0458d9d003602440a880010e921d343a786cd0daa1b643f987010e2601ec061850926320dec2d4843d07721ebc3d886ed0dc61f443e585330876128a21ec445087a128c29987c910921f4298cd31900b94c6e1b6835ea5370074001929b0e494c661cb85c29b3b367498bc1e500b54c5600e801b02464bf4128824b262204040478151001a000c98787830f0a1bb4371877b0e5e044426e84e709d24c540c252ff8da21b5438787b925fe030a386c5c301861fcc416870ca62b022c00280010e921d2c36686d10fe61c943d080ed052a4c4c98491c50b5a0e22989c5a90b854c46080808b03aa016a987c24504a20c22986c5690abd1ef6299844d0fa221243e346dd8f7a17dc36e880ea61720b43f95309874a0172983c6cd0fe6170a982c23b02f54c0e96e8184a6031f842ab52ff87fa1132296c7770ef21b8c37287850e620c242968110a5fb000c0c080c125f71d3c5f8c7fb0e252f8636486c50d862fd45f885b717c14be62a68327064a015c05052d18bc24b4297bc7cf0f2d1b4e369800a8dc31d4c1ff86e10f7d4bd695d8748a5cf1b2436392e6a5e7002c36dc6dd0db54bc63708752a5df1b843cc52ed865e4b2237fc82f0dfd237619583b511b94b360ae92cd03114bae2228d6ea5d31e5c3e787509aa7111c6a952cba5961e4a61ac6c90d8e16042c18c34a5c70cbc97152e78b02160c64d52e388864b261a683ff25831e4c41787b691bb16ac94f47a3902e1e8a208c6c50d861044341867f0516156c2ae85db0bbe178c46e46cb8d96002a947c1e502f538ae0ae92c0996309546a74c9382862be246ec17d06260c8412d815d1be238e47318e67049a08a43b687730da21b7440987bd11ba30262238d6691bb38e41978e670d921b1c36285490a76188c1fd86470bd23924618859d0edf0db422e47478db24afa2e3c6e10e8d16ce1d283408b630cbc1fe4411882237c22c2c00b251e05aa208ce2b0926198c0ae86c50d8623742ac855d0d020a2c20886c70d8a38e4731832f0c12182c207822b25cd10462a1853b09960a2c2ae849302ba1b1c3618e39065e363c208855725a64aac3f28e67047e1b6431e87bb086e0ffa208ccb1051638e42ac815d0d7216c42d98c09081e10442098e5906820cfc1d283611a1e00cc352822925aa1dac3b7850b0d9a1b543f5872701da0b9c35588470dda1f4429985851c9215b42b78e670886384a2c2c5c70b093026197855902ba0ff43da87bd0d9a1b743f5880b0ee617d42f88229256e3964115824d1b5e16bc733856d02f239240ce85868b670cbc0ae85b307fa1ef436e877304521a961258d668b6732c4197855d0ab2057436386c30d72103c2f682270eda1dbc3b98341067e1b4436a86dd074a0d843c987270f7a343c1ff8033086e142c30b80ed1cce1a9417385730c7a213c709823f0dd20d24222873b259201d409b45b1851638e42f3817d02ba1b2436286c306420c6c18992e325d232ac2d885ed1cb230242d9823d178e072c0b68bf5174a05fc2bf8c3d1c9215b412d45b18d861b243628cab065e05741fe8c930f7a1b743b98e59045216c41268c7f1cce0cc42b68c750afa3922974c32f0bd617a4973c22725620ff2972c7cf0f794b8e36486c70d8a1b0c6548cad0b5e396296fd2df0aad4b862ab83fd25bf1f94967c7fb0f75237671588dd0bb6177c33e8e391cc64b6c0be83130642096c0ae8493259e1b643a781d303d60622967c32f0d8e1b143b887bb044a4b3c1fe52dd8aae1d2c41787e091bb38ac24986c50d861a0414588dca5ab0cbc1ff822925631ef43e7877291bb05f40ae86c70d86152429d83210626096431d92db08c2237411487730dba1ef471c83ff1ace239e2238e6691bb1b1c361832f11c6239c46e86171c8138ae0be815d0d8a1b0c2f184c10d020a2c95892d11be24b6c96a92dd1c560cb495552dda5a60cb471352db849a4b0a96cc82f0ed94b5696a8e26a5af068c0c352d58b563962969c15d049a4aae2ab92ab04514b4636386c306420c4c12c863aa563130495852cf8bda17bc61c52cd8e964b2e368876d04514b260ae822303124b1e93f876ca58b08943b686d10e96061a961c24b1add4b061268228a57f1f942ab52bd8ed64aee416873ca5734adc9558556a56f08b411352b18926057495b92b08def20b437b52b7872e363c713803b2566396295ac427016d4ace19685ab25394ac62ac92a2a55f1b1c36284290c114ab611392ab8fca4aa63fd8770a54f0e2400587a3254b205c36952a3884e0d02950c56d1ccd2fce30e8bf2991b186c646529fa5320e2a3d2c7cf0f494a7694c8388a5371b443a58184a5334a143d15297a5121e8294ac6c70d86116431c5293865a155a948c00b251f1cf441686caa51b155c1a6928b8fc24a264178792a50f363c713849d1c714a1636a92838fc6155a940c45f0c7149fe417874a9bff0cac1968dfea4fb05740c4527b82be08921fcc32f07f1) (ReplayFast.packedGroup 6 0x23c00e801f01aa041c529813f12fe3e344cf8993015a26949b7899503ba1d823b2c4df0b761d929b8c35100311d8600d801f003a264c4bf82c902aa0ca4107800f001a267c056936f039d077636286c70d9226bc4d689ab09c20aec2f484750b72106c0ee87c3104a1d829b7c215267a05b402c81c926c3164c1a04f8d8246006c007800d02a20244047801d003e03540838a53027e26644cf899312fe4d841548317059a0b4408d8995135e1eb44d08331066626940bd85ef03923e342cd86128f5b13942de876583ba0e743b287db0f594d860a8808f0036048c083800f001a024400e801f01aa294c09f899926c225fc0aa899f13260ca410a821d041e26544d5915905661b0403789a30eba4d9408f84d509ee13ec27e89a5134226bc2f785bd03ba1a543b1880510814d960aa811d26c91d7636082b3001a003c00084ff0a26147c28c89a91362269c172936d01821c3c368872501d219d40ec86ab26ce1d729b6c2670c3a4dae18486cd26d31e0c9b3c849108d4d961f1855126c7121c05a5361801e000435c86c30d8a1b1c4d889af135a0adc2f5826f04661ddc371878506120b6c17080e901824d7e392935d905e1c3a9adc6b90d861b1436389b1135e26b41729357856e09bc98cc5eb269904fe007800d02a20244047801d0036007c06a8123020e294c0328153027e050417682f305ee0bec98c82d3061614d42908983023e4d3c9a886bb2692262c9ac9357136a01bc4e0535993be01bc50c5357815a0c3c9a981c90b260d0402c81cca6ab186430e8a3ea6a705b40e653498556099c1108309269208ba9a8c9ef00de28da9a7c9db00de27fa58ccad3161b071c00b837295a706dc1b680189317276403789f49307260c037898a94a701940ab87c708d214dc29f85490916123c248848502822b045898b11162e294c35f80a715c617b413793290892137c2708b0d16320b44194811f05a6016456982b3269b08cc18493498eee20f43c244498d7e106c3e086e30fa6208429984490c954ca610a8ad3056608cc3bc86e50ec2076298fc1cb13294c1e0e58ab68e4f205c3934f8186620172567c1c90a5b158c19f4107820e048c06a801b003a023c0a88065001a003c983931f061a4c74080932906420c540808281050a09ec144852d157e2b3455e8abb016e3e040ba8433086a3e342f5869f159d3e069a28f8103963e0c0cd824f0aea3e3a9a2c56b02f14cee4d583ef264716642eb531f801e00340a88091011e007400d801f260e4c7c99183130616048c99d899f268a040405780b126924d2e21a823ca693265411d9347857210cc19889a109ce044439986e70ec607742de869f135d4d1600d931f02460074007800d02a2024400f9307011e4c8c99d899302024d14058843526554d1600d931f0246003c00681510122007400f9307011e4c8c99d8101015d4cee08087c708d2122c2478491090a02dc5608b1316222c5c27186bf268a2b4c15c933aa68b0c3c185934382da07a2991c12326454d0639986e70ec6076299fc59b0cc14c8e080932313264cfc4ca82b9133e040405881d90ec61b9c399811109ce0cc44d0533f815e4cf610a82c702da33e667c8cf706514c8e08087c7264611a4245848f092212145698b1316222c5c15c84e30d7e4cee088872f0e621b8c37287d30f8610ec20a533985d2074a99bc5930abd4cd60ab87c70a920ca2998c11104661cc44128778a60f040409180d5003e006c00e808f01160194006805d260e0c3498e933126514cce2ef855ea6630404140828515824cb619880b6a60f0404045805b03ca079c0f0805d01aa0544032931f260e0b4c189932d1326267c0df81c90b26166c0c88193135a266c135874d266226ba996c10100b607940f087c7265a122c24780b715824cac0df81c90ac2064c2af530782024c1c0df81c90ae24c8c4cf85930b3606440c689ad1336456413582dd0e9a26bc362933189f24c3c34e932f8bb6157a98fc0d500ca054c09f80d52632037c98f532d8ab61f1c245848f067d4cae0b682c704794ca64c9932784fe02ba296c2af04ca0a04142827b15762af411082d50a5a08ba992c5710abd4c8e0ab87c70a92122c24780b715824c86163821506514c7e188806502820bdc29b85170a421f1c4f4806f14614c760a9813ea6330c44032814105da0bdc29b85210f8e4c56508806f13b94c4e55f828513394c4639a83090dd21e2a987c4f90d3d2e0e4e687cb17054c1e97f813f0652264c2a487c6a5ff054c0ab8992a5fb08d40da8178a53702bc3f980b6a2b32b643e58996a2ab16ac8bc4d9d8666157a3f9c48b0f8d1f2e0ab848f01a51f1e0ab80d28f6315d42b98018887b1a2c21e479f8f461ee221ec00101da19e439587cf1069041e083801d0036048c21e800d1f4910f6001843c8e9b0af4251443b888210ec299471388b21032386c8490ef51ab635d850d0d591b3635d86ac89471af4274830902221e14226c83d0e5d0ff636085cb03db0c2440188050f11041e091801b003a023c0019311020e07b403783fd087b092c21e43fd8202007c00d801d02a2022c1fe82bd001e022c251844d0b560014000805d072e0e1c983879e8a4b109c205444d80b601740f283a522a90ff600781010946367400183fd087b030438986d90e9e061a1fec00d04aa4c3c3c187850dda)) (q (ReplayFast.packedGroup 6 0xafc34d4a73801e0034047801b020e04fc5328a7300ca4c740a981470a2e03f253dc171068129e62cd933f06e6197c2fc8a778ae6190a539c06502a6051c290853b02a20afc1948215041e260c5348a6b85724d040844a6993a201bc4ea4a458d761afc5224a678dd61f72532c13f015d1d962fe869a83b31aec0ec475f831609620ecc9fb13e613f4507413f82a60484083801f003a023c048815100ca0034007813f04ca0c3418a832105020a1413d8289263a051c27f85350a2e147429085230ebe076407780a90eca299427e8b6316c20ff45af4a6596e62dd41fe8b708ecb2d4c5a783fd16a1076600e875f03b203f23afc6bb0d7e2e8a0ecc28b020e006c00e808f01220544006800f03b21d7c3b2810914e629a45358a7708de0c1c2f585e714f20a9434d4765801e000c39787310dc61b943c2877906121d941178249018208a496c870e8ecb2d641708b488ebf1d7c53482b3039629923b0c6e510451d7e15a8b5316ae2d4426e846f0e67042c299872f107a1f4a0ecc15103b21ccc15a81090e5e1cc437186e50f0a1de4184822f04922dac1728b3c8e6729c40378a6683b32cec0378b4c827f054c3e384690a6e122c2478491090a05040a382d305da0bcc17d81d901e2029c399875d027e1aec35f8c72827f1d7c26b813f18024d24608475f98064d24609475d98ce2ffc60786bf26911cce62286bf187e310462183fd89ae04fa0ecc2d303b22db45c08b5b14de0abc35f826b06074c4408441d9816e0c3c1698303150a2a8c5508a8d0d7609ac567816d14f60ab418481d90f0a20f43af4303861e0c0c084872f0e621ccc37186e50dce1f4c3e18763159e05b41fe84e3082a07645da8bb70d7e10ea1fec1d917650c0e1858303055e0ae461f8c41188a2ebc271844902da0fde2f3823c8737135427884f71352269409fc50107ed041e0a88091011e007400d8123020e04fc03280d5061a4c741cd8993050e26b4000800f04fe266413c899b0d7e13f407487250da21c3c061846f12fe0c8418a826507fa0c1c2f385ed0bd626944d784f70d3d13f616a934887fb0544048808f003a006c00f8123020e04fc03280d5061a4c741cd8993050e26b413f8999133e25fc18a826500020acc1558995262603a420c872513421b4438780c308de06e44d285ed09be11220dcc065090e072c4cb806f13460f8c1a8937103720dca1cdc31504ca0354007800105020a1413d828914922af455d8acd01522b1c2f68475060e0acc1558ab701d210643928ac30da2137c387844901850c1e35f82330eee1b8c3c288210612094c325413f87361d84189830f0616048c00d800f001a0544048808f003a007c06a810714a604fc4bf8155133e264c05689a50eba265418389a10eca0aec1fe89af09fa047a3b2c76526750ff60458307001e003400d801f02a20244047801d01aa048c0838a53027e25fc4c9876106160c3c1cd875d00bd0c1e091801b001e00340a88091011e007400f80d5020e294c09f897f13261d841cd80ad134a267c03283e9060e0ff44d1835126e206440c68f8d05160bf428f83d09f1b00044ce80e905de1c944d886d10d761c3c061850b26460fa41e843fd861e0b4c4cf815100de4564178818d1336071c2bd85990b3626ac4d6826b07f90c1e007800d02a20244047801d0036007c06a8123020e294c09f897f07361d84185815509f6047c4c9830f0eba265405689a5133e01940008307055a267407482ef05d61c944d891590da201bc38789a301860d442858f8d2647144c4d484d707ed3e361f483a507991d760568123133e03540b681c90b260d0420cc15509f6016408f439b801e00340a88091011e007400d801f01aa048c0838a53027e267c3b0899926e6456403789a307c60c4c187830b12fe05544c9839b132a0acc99189ab0eba4d9408f84f709f626943b289a087371d8418581230036003c00681510122023c00e801f01aa041c529813f12fe05547c689a526f6047c26a84f109f613f44d489a1135e4ddc35e85ef26f219bc348883f10821b9437387c30f56106424e839aa6f7048c00d813f001e00340a88091011e007400f80d5020e294c7c689a5133e1d849b9915900de268c1f1831312fe0554000811d00b2268426f937726f20a2c9bd89b105fa1aec11f80c10e1e1b4439280eb0a0a0fdc4d384810a3215421fbc46b07ee14cc20a937f8fa64df641e87c0a6f70f8c18982d305ea147c4cd85512692123435f89aca6f30b4c000899d01d20ba41778725133626c436882670d761c3c18480c30f1611ac28587d98dd21f64299537385d64dcc4ce537789be1d84169813f001e00340a88091011e007400d801f01aa048c0838a5300020c1c155899d01d20ba41778725133626c4368870f018611ac285861d26eb14cc3e886ed108e1b327c6c7610626048c00d800f001a0544048808f003a007c06a810714a604fc4bf8155133e264c03284f7090e3e34145937322b201bc4d183e326e215440c8851f05f94dce16982f105f2266c4d891758d764d227c6c00f001a0544048808f003a006c00f80d50246041c529813f133e121c3b0899300ca00044ce80e905d20bbc1758725133626c48ac86d100de1c3c4d180c307c60d449b884370c3a0dcc0c9859b036e109c3209169088a45d23b0c1230036003c00681510122) (ReplayFast.packedGroup 6 0x121c4c9835101f24dc40ca85131372109c05f845f1389042e6788cf51ee233cc2b5817902ee285c11c820d138e0ca47ba84dd05f20bac178810b139e26ec4dc872d0cea093c37688470d5103c63e589da800703bc083801f0036023c0a8808b001a003c0788003139a267c035812f13be26240578a6513a60c2c18982f905d60bc455b49d394d64cf44e94a6580b6072c07b4a278a2615423c1c78302e1285e1f185130e1e262c2a8838d090e0d024e6c9cd000603c4077801f0036019450b8a0f841e283c0c681be942f1e0c0b880f70162019450b4a1f8a7614f41944a1787c6121c07c84eb0a26285c19183250aa1285e15f83e3090e10d458c823c93c70e341e745d78d92175a3c1c06f00da4562387c4eb09da0d0212bc3e906a2144c0ecc38d0799060617c82eb05e207620b8c9a300d6278a060c7850611000e07880ef020e007c00d808f02a20034007817105a60c2c1898003133e01ac4ef82f905d60bc455b81d880072734115817106260c44078810700360074045800d001e02c4243878307c6276c7b8823b0866109c99f8f750aa23de428f8519000618f45618f7e8007000c11f82250eda1b44387874b018a0304223806b1efe060412b8f7293b73e04058478381e202c44e68171061e03bc083801b011e0194006800f13b63dc40b6823b0f06283e5698983831a071a3c1c313061605444c18a69268e01ac3c149db8162022c7c049cd81e202ba121c0bf13fd05c60788107003e006c0478151001a003c1218989015e29ac4e9816d1aee05c2121c0f101de041c00d800d001e090c057498b87c62a142a84243811602c41218cf119ea3dc411c83291eea083c0d98f7304b2092c3d4c99b094f01ac4ed42438486129c6bb424382e2090a3c1c06d13c5129e0b682438662018a0b8c16d1aea4c82078c7c70916123c078830f0a5a0cfc2b581c8827f101c20485e3099d03c63e3848f091615242a3853f02ae03bc083801f0116003400780f1016e4c8402d813f041e04ec07c833b071a0eb209fc7c7091602dc09f933481e31f1c247848b0a92055c04580f0827f0afc07b413b827601bc0368ad882772c3c0358bd481e302dc990805b1ee205c419f40ef820e006c00e808f01220544032800d001e054c09f80f104ca0c3498e814709fe145c28e85210a4604ec0778243139e271c4e289bb0d760b6c33a84a704fa09dc4e589b70c2e0aac3b2c6a909b34da418444a7939e1aec4e283fd138626e427e80ad136d090e18e830d00ca09fc13c8287148a090c21dc18d03f5090e0a8898b269e13f498a413b80ca054c18681470a46147428b853509fe0c8418a8151264e26044e789c7138a1aec26e83fd0216270c396872f0dda1b8c3e487d30a6610ec23784a71396198c3338765139903c609f801f003600740328a7305ee03c44de89b500de270429087b081e3090c53982fb05e60bb4189830f05a604fc0a9801f0036023c048815100ca0034007813b0a42050407887b1144e283c4fd81d9143e1aec33a8505022e13642a884690f52288c30c826b0d52211c3768783103e0c2432582ad0bce4cac4e947a98912120c50d83fd1439136628286bb07ca0f845108a1709b21aac42386ed0f521ff41ce85cb0b7615ec4e9816d03911ec61f1829786a20f4209dca7305f60bdc17982ed06260c3c09f8107003e006c047815100ca003c9a7935926a24c5435d84fd13160a5c29b85390a3a04ec53c93550c7a1dee58c90ec852f006c09f8a7305ee003c0a8808f05da4c54179934f05f64d4435d84fd1316007c9ac830f04860c4c0a98065001a05040788297090212349aa863d02264d4c7c74297a6a24d3c03282970ef62a343d883e90c3229923d8c63d0f6218ec2f0835508bd2996056811314f63e3a3bdc1170aa10a5e2cd933f038e197c30085f90aea190c1aa840b08bd090e53982fb05ee0bcc176831305a604fc0a98107003e006c00e808f02a2003453289bd1302273c4dd89b9136a1aec157806f02122704396872f0a420f8c37686e30ef61e14184826b0486272c14b848d0cea19a42a889c709de2732532ca7305f60bcc176831306160b4c09f8153020e007c00d808f02a201940068a65156e2a842908aa302812a8617d82f705e60bb4189830f05a62a8255bc989144e283c4fd86bb055e0424396872f0dda1b8c3bd8785061209ac1218a23052e198c33a8669143e28942ff84ef0d352a8e55b8aa29587111c1278a02956f121c0584aa387c6154407e84eb01612a860a8934f26b24d4498a89830d760abc084872f0dc61e14184826b151a166c0e4848d04764cfa546ca3300de27aa0ecc1d9144d2a161b583cc94e704fc0a9801f00360074047809102a20194007931d028e14dc29c853b0a2e1474290852314e603bc5428a8d139e271c4e286bb07fa02b44e14a8d85920ca4990820f039918f631e855d0c812a160a88a85136e273c4e089bb0d7601bc27e89b51372065412c4a85951a1aec5228a85144d2a360a88a8d041e262c98a84fd269e064412c4a8d822a0ca2542c59b267e0dcc32f85d90ae6190c00b825894e701940a981470a46147428b853b0a6a13fc09f8107003600740488151001a29945398981139e271c4e286bb09ba0ff408589c30e5a1cbc37686e30f921f4c299843b08de129c4e586630cea199c30089bb139a))) (q (q (ReplayFast.packedGroup 6 0x6443d4424380da04c4097815100ca211c12186b90d8a1b1c05686ad132e28cc51a8a2d0ef711d44d046ad841e274436386c30c7a1ab45018a4126aa282a356c6c70d86153405f8a0d1412185c4f7877a8737280405f8a388487083c164815506520be417582f1073629141218997146e28444ff8a330c3202b451684750fa228c427885110aa20fa43568a2884870b240aa820f06520be417582f10736291412183e304ce02b43d88a03147e29045098a39147611d49aa87d08f6302fc50083fd14090e6e2cd933f0c020e6c32f85e70bfe265c30a8a35146e284451686bd0f61211e098806b02a201943c186d513ce02b44f2846b108e1ae436286c713da27ac4d0c5e909c2262e299937f0835211e1f1826713d20ff435e86bf13da27ac2ff933e83bb019450781dc8fa31aec26b86750bf314cc2fc86a88f630ac433484e1108d1ab626f93748bf34d9c3e8439b841e166c99f85f90cbe071c0c7864283bb0544032878303ba14dc3d841dd87c61b544d3839b135a1afc05689a507fa26a4133831303ba4dbc4ca419186a2064400c439b87c61b1c99f860104ce17fc4d289a9135e1af41fe426782aa2772085c00f001a0244047801d0036007c077800301e2041c0a88065073604bc098806d0d5a262c23485490902123424389d30486274410781551342280c51f8a3904ce1afc2f684fd060e284c154810a934302fc5048a010d7e09bc2f683fd0892281426f825713f9090e51789d10485262e10789d913420f8c4c5899713a205544ed8a03147e1afc27e8a1305860bac19486c30c7a290430c8a0a93b702fc50489db13c21b0c506863d0c2e282e6cb89ef822634524f0c15506520be41758a0d13f2185c3888a0513bb13c451349db84de1afc15482d10612282c3c285eb0dc627363bb82329343083c0aa89d113fe099c4ed89a114661afc27e8a1105860ca436289cd1469276e17c82eb146e45d450849d993ea265c4e9c9f7017e27c44e8c2f113a5265e1f18519069e117c23283730bc215b499b498b87c6083c363859b267e26844dd865f06e6176417c82f114ed1ab6035815502a201943c189d90d5a11a429b853f0a921204246848713ce27ac4f286bf04de17b41fe844913d2137c4f08765871a262a356c3e300d604c4097815100ca1ab44f586bf04de1b544f380bf0f52265c3b286c513da273615b93188ecb05543b28550932f13c427b89e907fa27923b2c26f0d7e144c28f89e913de185c38889dd13b608544e689d08e2309bc35f87648dab0f8c28c834f07a11ab60358131025e05540a880650d8e166c99f89bb0cbe179c4f386150ace02fc50b87a913d218ac4f786bb07fa27942fe899713d90e6e007800d0122023c00e801b003e03bc00180f1020e05440328999073607ac107937313a6266c35689ad091a2682356c00302aa03bc00d808f02a2003c00086bf04de13f4356899d00f60b0c38083290daa1b1438889af01860adc2f5846f060d274e107818b03f51ab613786bf02aa13f44ce82c306521b0c36289b1135e0b8430c82b709b21ab24d0c1550d8e166c99f8329039215a4166817a873705440328783073645624cbc2b709b6199c423c6a90d22211c424883887374d8c1cd475d883226821cdc15513324d6c3ae89ad0d7e0f8c4dd89a7132e274c1cd855093a709bc35f84ff0a26147c4d489b10c2e0b944e989db133a1d9615586750ec9276e0aa82c305d20ca24e9c2e504de1afc10a8995139b0acc9b549bb87c6055428c834f0aa20dcc27b84fb26c1265e4cc815526b61d744d686bf04de0f8c4d3846f132e26942f6844907fa135451389a8932f26b44cd89a70c360b7435f83e31332055427b855109fe147c4d8863d132e08544ca82b326d9265e3bd811316323e3a3aec48d267e04fe21a80b481e305443e387cb014e02a423485370a7e151c248848501e201ac097813f041e27344dd89970eba099c1378c1693770bc43af475d932e26ec3ae86bf18d602fc60b49cd85860bac99a475da6921d741558c170bda4d324ddcc0b017e31024cbcbf7017e300209fc15102762f5c5ec8bc917be17b413786bf08920ff426f8bdb17a60e3408481130759042609f84ca81e31f1c24284910152029c3e5810116262c445298ae3162e17b408a826f0d7e4ca41fe9335162a0b4c0798afb05564d32001c0ef020e007c00d801d011e0544006800304ca03c408489bd158229bc1408289025e2d2c4cb8b808213099413f8285050e27cc4cf8989139a288a078c00304ca03bc083801b003a023c0a8800d001e03c40848993130201ac097806d136a27042ea8303055e0ae44dd81cb136517561f18321063a1afc36089cb139208be2ca85d482130c8418f826502a2022c032848f050209ec1448109025e01b411783e313a60d4407c83730ac6285a4e9c9d3268a3dc24e9d32d00b909262b28178845f2d345c8899714e104265248abb159a2af415a86bf02121cbc39886e30dca1e143bc8309049208ba4e6c12f132f0ad435f83028e6701bc036899681e3000c1429326800703bc083801f003600740488151001a000c07889bd158229bc3e3813108d2122c2488b7b1702138c35f873281e3000c0778107003600740a8808b00ca003400787cb132601ac097813100da26d407889c082170bac19440f18f962604078810b0162) (ReplayFast.packedGroup 6 0xcc4614410f8d8a1b0c61e82bd09d21b2461b83df041605443638c3b0d720c9c327882110461b8c372872f0e0e1f5408780930a660354095806501162be227ec6c30d8a30f427e86c718761ae41988c290bd211d427085d50af6193c41086e30f82106a2eac6c50d8630f41988c290d8e30ec2f483330d9230dc2dc8bad064a0c840e4816d0c26398a224c6c30d8e30ec3648c370d8a30f41928321089215ec2bf8b6b19b607242dc85b70ad62eb460e816d06622fec30985eb19c511a604b87070dca1c7406741338d8a1b0c61e86b90a760c9c18984e9057a14cc087830902660354649444989fa112423444fd8d861b1c61d8549064209d426ac7c7141911a636186c7187630a423a86c5187a17a43648c3719b616dc60e85b9175a1ae4192831b0c9e208c372870719b20a2467189630ac2082c3098609073615740f4816d0b3d0e6e01e805712c605441cd44498d861b2461b86c5187a0cc460e83fd8b6e336a1cdc3df012d0cd615b8694860f0af4274864f0d2a0b7641082a9907a20ea144c54d064e0c9402b80a484f717a423a84e10c9e099e20b937d10410996375872284af13a40884243905a1f7a0eec31b0626104415341318bc604c20dcc32d00720e1a0cac3ff0323002c3dd87fb0dad060641686ee82631b14361867f098a1042085c753020f4bbc1a540f184964b32077c6c30a3e1542048c21502da06fa047c46f0d7e09ac16e861b061219343b0878681170c4c29d81448007007c00d801d011e02440a88065001a003c08380ef000603c413283210216022c4c989bd00d601b44da89c10baa04c44e186ad08d2120424689c5139602fc1fe89b9138e09dc4db85ed0892137c12b89be82630f8c190815509ee121c2a885190329022e08581510116019413c8181037204bc098806d032227ec1218a1883230a1c13c827f064209940c881dd04ce09ec1cd8a0313ee28fc23a85ed060e0acc4eb82ab0396284a13dc481132d099e143827904fe09944fa89ff146628b435f84750bda13f41838a110566072c4ea41dd82aa10dc05f839b13fe27c450484750bda112435f84d509be1ec44fe85130ec90646143827904fe0c840aa84f7090e099c0ee83e3132e154450189f7147e147c35f863d148213f430c8191142507760ee8a2e84cf121c27b828704f209fc1908155086e02fc4ff89f114120f8c1338551140a147c31e8a0d0c2e1c444fc81918322044c7c78351036a00620dcc28704f209fc1328151133e26644cd89ad0d7e13f498981b9134a11d42f6830705664c7a0dcc287135a01940dc846f134e07761aa81dc837313dc14389ad04f2266c13f899906420c541328151011606440dc899505660a9418385e70bd61a6c4d7419189ee0c540aa811f0662072c02f418184f2042c03287330f5205c40c0806b017e277c36a89e68303042c399817104f21ea4143827f06420c541328151133e26644d686bf09fa4c4c0c089a508ea17b418382b3132a064424089a707fa11244d484df01e61d720c8c3e31376099c4d383fd13510606399817107c609e43d482870642055403284f7090e15444dd851f134e26c431e861d0302044c7c7835115a60dca0c0c27f21da0cd40dc817a82170c84132815105020a1413d828902160604098806d03222d2c5ad8b810d7e13f45b680a916f611d42f683070566072c59b4191851209ec14282810642099424780a903220f8c133877b05522d445cc8b93172a1afc23a85ed09ae262a3bdc0bf16c62d245af8b6709ae11d42f68448832309945c88b4d16ba2e2c35f84750bda13f41838b6f0566072c59c4181851209ec142828104ca2aec55e8acd0d7e13f40549313158e11d42f6830705664c1a085c10b158201ac59f410b8216054424780a9030201ac59e80bf05522d0a0c0c3e304ce2b345638acb05521afc1fe8ac88217042c035806d1681042e55c806f158903c600180ef020e007c00d801d011e02440a88065001a003c078810b132626f4035812f026201b44da89c10302064435c86c50d8e2e0c4e580ad0ef6270a0c8c191015a1ab42408195938a02fc4dc819526e106064db81810d721b143638b8326ae272a0c0c9b7137a05540c8818113861ab423485370a7e120424689c513960ff413785ed138e112426f8765137d1ab64e183e304ce0aa44e383fd138906064de84870301064635f819113950aa61f181550a320d3c2a8837309f608be2b1834083230f8c36089c9042608ba0c0c9b7137a0f8c0aa84f70aa2147c28c89cf138a1aec05f89b905e20604194820d02ea26cc1598191139609bc30b936a832306440898435084e19847c3836d088a3e120c8c427086a438c330844506da43820c0c9bd05520b3416889b317061eb419889be8217054403287c70f96029c05484690a6e151c248848515822d2c5bd8b8116fa01b42f686bf04de0ff45bc844916fe137c4f18b7681e3000c0aa80ef003e006c00e808f01220544032800d001e03c4085899f00d604bc098806d13be286410781810592064419482f113f6090e05f8a1d06b607760c6801883231ae436286c7144a288c056877b14350606107815513e606040c883290d721b143638a2526ae288a0c8c2c3059a0742085c00f001a0244047801d0036007c077800301e2041c032810b03ba090c2408a0f00d601943c189e7017e)) (q (ReplayFast.packedGroup 6 0x2ee40bb85b90aca391212bc3452516155a031c1e500c508ce2ae860a844b018c36186c718fa1b1463f82250bd617a46028c7702da02b4030422580c600f40b086c70d8631f43628c7f044a25bc1198aa700c213a415e816d180a09bc0a693308467018c36186c518fe1b2463d805307b5089636186c518fe1b2463d822502da2ee42dc823b1cb5089636486c318f60f7c105815100c600f40b086c718fa1b1463f86b9180a0adc1378225145608cc3bb87790dc61b9438287850e62024c18485a704ae2a9a2d3c0650d8e1b143618327022602a40458173163a04a46c942258d8e1b0c63e847d04de1b1463f82b70d9231ec1ef820b02a2018c01e81610d7214ec193831304661ddc37187050e361e1404980cb0612019409781471639018e36386c318fa1b2463d82250afe2e2403185a702de0d0421a8e628bab15342a4832506422c322d3c0630d861b2463d86c518fe0f6e5dc85b91cb60d9e2b4930480c71b0c3638c7d0d9231ec112857f171208c44b786c518fe17ac2f48c0518ee05b45dc806306cd08c62a68327064a0292112c6c70d8631f43628c7f0d9231ec1188c050baa08940b685a717722a9c2dc8e5b015a17a463b422587b6169436182310aca23d447b86c718fa1b1463f86c918f6167c2ae856d0c1a17a463b83210626096c087869b044a372c1268e5e844b17a42d7868b0aae1f9436c86131bae109c1128dc48c271b14361824d0c2639c234dc6c50d8637b46dd868b1bf6184e34082a5082118361ed86c90aca1b1c2cf85d50c1a37d22eac6c3046208ec60245a78d8608c460286c518fe1b2463d854d064e0c940b68bb9014a018c4b745a58aca1b243638571036e167a118c3db0aca1b1c3618c7d0d8a31fc3648321062608ac2f582311cb6182c6f6855d0bb2167c72f81b70baa372a118c6c70d861b1463f822b07b6159447a88f70d9231ec2a68327064a0c8418985af0462182c2ae85d90bba167c2ce81b7014a096c4b7810f02a2082c2ab822b0d8a1b1c0b986c30d9231ec63f85b917720adc47b8c7d0a9214ec3f286d90f7616941108c4903962f84047876f18f116962078df90b4e379a118c6c30d9231ec3628c7f0b5e1b1c63e826f056e17ac11583db0aca058447a88f70d72184c11887770dc62084327847918c2155c0bc85910b49184e1ed86c70d8631f43628c7f0bd61b2463d85af11ea23dc30685a50aad183619083130ae215b46e98e6d0bab096c126810e8b4b1f8436887930e961b1c3618c7d0d8a31fc2f58cb3056e0f6c2b288f511ee1b2463d854d064e0c942cf859d033a06dc1b080a51ba625bc0c281870416023c1a5836d1c2d0f6e36186c918f61b1463f8e450b5e23d447b86c718fa0f6c72685eb0d1617a472a85a50bc6177c7188deb1ca21d1c112c7710f7608942d3c61b07f5169636286c30d020a2c2ab92ad1bd50ff63ef855687b71b14363823b073710d40b94367815a2a9a183c6e710050a2600980a280c704040ea85b9008e018c68542058b4e15642d241738c26156c3064133864a04ae19081c6821f1b2436386c50d861ae461e8c37187604ac60c83db08f215f40878a0d029e09d40b98bad040a16e42e688010dca1c740678133007a1b0c0878a0d025630642a68327064a009c052896282671b0c3648c37025630641ed86c7187615f43628c3d02e62eb42dc86b9040a173440186e70fae1e2440086e50e3a1ffc371872f0d36396c2f58bfb021e283413a814f0baa11e405680cb02662a2a0b9c6c3021e28342ea86c9186e1b1c61d812b183215f43628c3d0a9a0c9c192832106360c1c2f58bfb051230742db8e4502e607a4056836700ba00ac0518b6b002602420b9c6c90d8e05cc0b685a686cf1b0c3648c370d8a0ff461e42898d861b1c61d810f141a09d40a7812b183211e43648c3707b60a241b3803d00b2015c545896304160e6c38287070e121b8c37286e70e5e1c743c487d7026603321b3c2890d861b1c61d86c5187a0c1c2f58bfb021e283413a86c9186e04ac60c857d08f20f6c192831b03d205840b6836716d61e7410481b10dd61d6a183c6c30d8e30ec0878a0d04ea1a6c3648c37025630642be847907b61b1461e86b91cb6193c2db8827183a1b9c3cd836705131b0c0878a0d02563064013828912c5043e2ea86c30d9230dc3638c3b025630642be84790d8a30f435c832506361ab418380ab01522fec54582b704de193c087882103d21b8c0b089cc860f175436186c718761b141838c3c8d5b1a6c2ea86c30d9230dc3638c3b0d8a30f45d685b91cb60c1e2f586ac821f00f436186c9186e1b1c61d812b183215f423c86c5187a1ae4183810f0b6e258c02b8c1c8d5b02ac5fd469b886a175636186c9186e1b1c61d812b183215f43628c3d185217a419f852d0ace393227ec6c90d8e1b142b0860909ab15742ce44498ace0d02095c6c30d9230dc3628c3d025630742db8e5882570cc436186c9186e04ac5b584490d8a30f42a4832109fa16e45d6828912c6009426a44fd8d8a1b0c61e86c7187630a42f486c9186e04ac5b5857f1c8a396c2b085d482571b1c3628325064213f40958e5b0d3615ec0e48331066608ec309469b89fa04ac72d8e450b260cc42eac6c30d8e1b142a4853b0c1217642ee8e5f1c6a0db4705845d088630ca095c6c30d8e30ec3628c3d0bd2) (q (ReplayFast.packedGroup 6 0x245c48a86c719521ae42a68327064a02846768d1f12f200441ea800b0a660eec36f846f08f2041a19ac6c30d92014c3628cab0d8e32a4192831b066a07a45e1860b07ee301c2f58db303ae3442305c2bd09d21ae42a1853b0bce159c305872287ef0c8418d823c866b1b1436186c919560af427486c719521ae4190831b066a1a541fb8c068e371c6c371872f0ede358c36186c900a60c6c192877703d22f0c0eb8d448ef315ac19f47778e361b8c39786c50d861b2465584e9029a014c3638ca90a9a0c9c19280a512f21ddc64887790bd6301c3828047178605b43c180ab07b51e0e02986c30d9215341928327014a25e43628cab09d2053438d86e30e5e1c1402482470eee0cc464847798d921b0c38d86e30eee324441d872f0d8a32ac15e84e90d721de4348477b804a2e7a3bcc6630d861b243628cab057a13a40a685430a76043406a8435084e133471e849f19491dde36186c90f821b1465584e90d8e32a42f4847508351dbe36186c90d8a32ac15e875789d21d4e0a681108e371b0c364814d0d8e32a438d8449148611f413a80ca8e9720143ab474783ca05da38ec6c50d861b2465584e909c22ad40568c908c171b1c36284250bba1822295c8250e3913963c3830887b3158c2ce430583ca073a15dc325062610ea119c6c90d861b1c29d8327064a0c841898015002e051c0e381bf166615bc2b287530b3a32741a880bb191601b468c41af840e009436186c70d9232a413a847d029e1ae42a685490e3a1d5441180cd025e0dcc2bd81af0c9a05f430a875a825f1b24361853b064e0c4c1a88015191632ec0a3806d1665014e36186c70d9232a42248a4304ea11f401e86c519560c6c0978305057a0adc15d8ab5180e2f0c08980ad0832014c031897907b211a4013802518de2e7c11785d4825f1b0c36386c919521124521827508fa00f43628cab0d720c9c305852b09d213842728ab51922018c08980ad00b201546038bc312f217ac101823301162ccc097864f0af611a4013802518de17545cf4469829e11a2383c71d104a1c1a097c14f104620a437286e90e0e1e1c3908093061204bc06542338d8a1b0c3648cab0d8e32a40568c070bd6290c00a801306621d746378233004e338a305c6c30d8e1b246548449148609d423e86b90e8e0054009875d0af6182c326864f0c2a179c3ad874a8c171b0c36386c919521124521827508fa053c01e86c5195614ec19383210626208441486e30dd21cbc390870501962ad40898143166602e43054765992202b4603475d8a9a15241928321038e0dcc1ed475b8d921b0c2a4853b06420c4c2328261193a02f408747478d861b242248a430a9214ec1938313028e2ccc3a3875b017632743a9845f08ca17843ae842708921b1436186c919561b1c6548c91016217a40898d93024634e23aec567255d1d6e36186c70d9232a42248a4304ea11f40a7803d0d8a32ac35c85430a76355c065874b0e36179c371872f10761c143488ab50cc6044c2678d41094232923a3c3a50e8d1d4e36486c30a9a0c9c192835b06aa322c0518c6f12f2009c0368cba8e8f1b0c364853b06260c9c0a38b330892290c137874b017632741c8835b0e8e0e4a3a5c6c30d8e1b246548449148609d423e814f007a1b146558d6b019617a42f5871b1922301c37180ad0e5e1c1455a47478d861b2429d8313064e051c59986c519561b1c654854908be10042618c910bd2364c69c81231ad51ce636286c30d9232ac3638ca90bd217ac64880ab180d1c8e26686630d211c462228c9c8e131f6c39045a78b02169a382c2bd02210cd62f58334844b37d46e98321062608946b545bd8dd2053c39080ce844b096411240a98d921b0c054857d0b7902a636486c3015231ba377c54d064e0c9403f80a08dd71c7441287d48dcf1b9c38446d590921ce2368c76d0d5b20bc409469b85264aaa309c15b02be367a306c6d7001513f60ae92c484f71b2436286c304f613f465545bd8b062e7a2ddc56902f102a62bf8b84814f1b1c36280a9014e05ca2d3c02919b113f62dd8bc684f71b24361827a88930c94190831b06264cd21edc6c90d8e08143618ca914862e7c637858300563362181cdf92586375a13dc5b70b7a2f0a031c26f00c508ce2b086c90d8e1b1427e859d015a08ca137c4350891082615381d280c71b0c3628c7f041215ec03186c718fa1ae4190831b047a3014137830307ea09ec2138c7686071b1c3618c7d0d8a31fc0318321063608f460285eb041238f41818c790ac60cf41b68e17088a35aa181c2090a9214ec2b1833d06da117a144c32106364d2a123c0630d921b0c63d86c518fe0c6c19281e9177216e4118896f1a1636a41908cdb011a34cc00981bf1b9606845c442258496043a104c063044a1b0c18d832503d21b1c63e86c918f60f6c5c4857f195e0824139803d0d8a31fc35c854d064e169c06a8113154e017415e8303051237ac19083131b92091c305c259021d169e36386c318fa1b2463d83db171215fc6f58d890b4e372420881dd1caa0a4c62445a78d8e1b0c63e86c918f60f6c5c4857f1b1214ec19383130026357c0a18d2f02462c721edc063068b0c9419081c8844b018c36186c718fa1b1463f86c918f60c941908bb90b7239142bf81c91711018e36186c718fa1b1463f86c918f608945c4857f00c6) (ReplayFast.packedGroup 6 0x2d945b3857d16b51b6696e81868d2b30b45b0857f185d1a4e5c78b910afa2de2337c6c70d8602a45d1443b8d8e1b0c21d866f0c32185c5e6466f8d861b1c21d810f0c362fb231bc57d1731182e64b8669193117ee3f485568bab329c5ce858318d917362a6854906e5169e33a866f01a516462ac833c89cf2ec43348bc089531f8c949447982ba4c0a03dc12300f6002c952870088df053413880ce889317ec301855e88772f3c5f98bea83b30f840ec441787d213b42a843f78d82172a1edc6c5050617fc32e43d9857a1a4a1ddc5350a720eb21cec4810a320f8c2a8439b87ae0e72088c1510092139c08843358bba10a4205429784ea11f429986eb019507b62ef86808217042c0c340d38d861b14193832103da15240698a4700260cd414b857b0d8e32b429d831304b230f41cd80bd1946117c232856d25a10e6e23e8275029e1ae40658d4f1a921c8412687db1052193219ac6c50d861b1c65680530a9a152419a839b066a07b436286c3064e15342a483250642004c66c8373038e034c63a8ba50056291a1cdc57d06e631d219ac01503d90b760fb81d2852f1b24363856f05130db41ec42478ae6091a139c2730361091e2f0929483db1b14361824718ea0c9c2a685490a760c941908313014625f40f6801701a6051c5238b35004e32ec03581fb17e907b602986c50d861b1c656824718ea15f42a6853b051234bc70381ed1c420f341da8c8e85131b0c362854d064a0c9c051897d048e1b24363853b062608141e8843b052d07b636186c50a9a0c9419380a312fa014c3638cad048e31d42be8d2f19b207b4046856b067a0e946844247848e0a2214bc6c50d86323c5fa806f1a6d0a2636286c3191e08cc4be83270a760c4c0a38b3500da34da13dc7db0e15091e2a6853b052d08ce193854d064a028a049c20b07be024a112c5d90ac215b42af42238b22157a0f6c0530d8a1b0c2a68549064a0c840e48373174a169c63a41af8fb61cd2097c5d90abd029e2b3855e80c7018c5598a9b01ca298a031c0631616036c62e40a18afe09cc0f685cc80c7037c06c8b3080a702840298063035e3442031c6c50d8e0e6c36186c900c62ad405382230d861b24521854d064a0c9c02980a512f208cc5cf83db004a04ba111c6c90d86018c55a80ad19221c743638ca9014e290c13a847d01421ae42a685490ace106c19f87c106e61b8c2bd88210c9d06be36186c90a9a0c941938053014a25e40508ce3011a34e405080130449028636186c900c62ad43628cab0d8e32a42f485eb0ec9018e02986c50d861b2465586c719521534193832506420c6c18980a5266a25e452180a100c6012465b8025173e09bc68885eb180e06bc13d8d0a835f0c9418d93428143153402980a10a860eb2050c6c90d86028438d81af194a130c14486c90d86028406a82dd1922091c36486c30142035416e8c9104461b1c654832506260c6c1909335148609d423e854d064e014c0528979035e329426184c70d8a32ac15e84e9029a1ae4012810d173e1cbc37188210baa15ec327864d0bce18542f242dd8d861b1c3648ca9064a0c4c18d8321266a290c23e86c519560af4274814d0bd2043439886e50f86106a111c6c30d920c94189831b06421c6c99a8a430a9a0c9c02980a512f202840d78ca50986152429d8289048e00945cf85d50466164422f8223193a02ec59942478d861b242a68325064e014c0528979196e0124198824685131b0c364832506260c6c1909335148615341938053014a25e42a4853b18de0f6c013823319aa117c3888cce835f124c0d742238a760c4c19381470d921b1c3618549089200540098a4308be18e43ad41af8142040429d832706260e5407c8083028d041e190831304b215d412e40a186ea1b2436180a1194a1b0c36483130a760c9c0a18b330a0e036c3628cab057a13a40a6831b021a1cb437687c90952198c33782a718bd028636286c30d9232ac15e84e9029a02840838a430e7204346c987350dd2210c305410781421b0c36483130a761c6c193814316661b1465586c7195215242a180bb0172327408781af020e324420084cd08c218c4340410784ea11f415e84e9029a1ae419083130bd20434397810704b906be38d86c30d920c4c29d832702862ccc05c80bb0d8e32a423e80a109261b1465582bd09d2053448a828b035e32442f4810d0e6235f437292d50f86105a0d7c6c30d920c4c29d871b064e050c59986c519561b1c65486b90a92150c23e8275017602e464e810f0802118426686150c6e18c4331855f035e17ac603856b051106be15e84e90d220b7432541078dc61854410864a81431b0c36483130a761c6c19381431666048c029832506420c6c050810700c60e443778979009233b40099335196e06fc3bd8a42820f0dd436486c3071a041c64540a18e36152419081af0f8e1b243618917122a1c6c06b854d064a0c9c02980a112f2048c676804300161b5c36c877101b2040452180af017208ac1118d24835f1b24361832506420c6c189801500264cd4521875d017602e43ad8565193a043c2b686310abd041e36186c9062614ec38d832702862ccc06b81270246014c2a6832506420c6c19a8839107620fc37686e30dca1ebc3e981070026029499a81bf12f2290c5cf81af07b5041e36286c30d9232ac274814d00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x22c36386c30a9214ec190831304b2064a083c5490a76156c0834637854a1a0a0eecdd702be36fc19586c50d86152429d845d1b8a1cf41a68793105e1db43db83ff07f6124c0ee82270516169c3418dda83bb103c36386c5045605cc6e986470bde327a0cbc6c50d860a9439786828327117c320417f8f021c0a095c44b06990286195832f1c05022e05083210aee022c1928636814302840c9808a81eb1d946ed40a181ea0284032854d0a760c9418983d103f6074c09587111b9e1ffc0ee412b81420194189853b0a9a0f4407a832702561f843ff8dff1c264a840a380a106260c842b6825b00ca0c940fd808b033a1b1c36183270a9a1f8c054834d0f2e1f3c3a880a3032e05fc30c88d9030e373a3f0c3130142019419281fb0fc2074a385caf100da257a31bc56f038d04ae192812b0115065e591806b12e905fe590806b12e5041e232840c81531b1c36180a9191a043a054c6170c3a3092045c1070aea399c08385711c92041c40085770a7615d42a480a90116065c371861d08ca18da045c3270142019407a81070aee14ec2a683d102fe1c443ff808b07221b240e7870b25f201bc03a894f128a160449e48018aee15c42e6410781420194192831303f6041a380caf700da2582377c6470c451a4e34585f082ff1b24349817f0b0615fc631417f8d921b1c644858118c9041e38081070ae6399a083cdcf020e1c040e980f5014201942a6853b03ba0f443ff87110dde4a8472441079b9e1c040e981cf2542041c6f88e13065615e40ee815d05161b1c361817f0c7a0d8421b834b0d4a4b2a3ffc4c307291f8e5e586c70d862fa430c8be68e03074c3ff8dcf0c2a0c4c190825b0d8e1b2410283610ade0a2c0ee8e131be20cac1268701086e1f8c1a54701821e03d429d854d014201941e886c70e021c4460f861718491ffe3ff8dcf0c2a0c4c190825b1c9237c412683570dc51ffe30a85788fd31b1436187e5898219fa3f1c793105e1db471547c986560d3431187950f5f1fec40c47398ff620ca377c6c90d8e2d045f3857f17c903d607a86ef0ae6399c6048e388e5f131c20846ef81ea15dc192856f0642071c07a85730a9214ec23080f50aee0c4c2b9856f0642399c6e78e4904b637c4126869481eb152429d872f0aea117405080650aba1b1436183270a8603d4340867f054a132c045871b0a761534050806507a20e442ba85710ab21ce40cb818f0396392434a86ef074a05dc3638e671cb2343c6d7861903ae2efa3d4ce670f5e37c239cc0a100ca073c3e492f90f522c7c035897081eb1cbc07a819903a51cb63968c8681eb1cbc2ba871b0e5e066418d8313054e0a2c2a4853b0e5e15d422e854d014201941e881cf0e721c441c8839525f203d43e487a980de01d44a547398d8e1b143618c8711f6320c6428e671be238e473586190e711d6e30b8e668e5f1cbc3ad470b8d8e1c2a0bfc53b0a9a028403283d10ada3924371817f0d261c44037807507220e5497c80f512791a4e36486c70d251d6e3d4875a8fc307746e7475b8a76152422e875b1c251a5636486c70d291cf639e8dd68f930194193854d064a2f8c56d806d01462562388c7c91c251c2e3858711168e15f459f473d9b7e110c6e246378d8e18dc39e47df92be01ac57847d58a76153403283d11cd6384c713866f0e3b0ed43ce466f8e3a384a31bc6c70cde4b9c31b47d1962e2f7c035896c8f930ed4713422982be08a23e0c76d0f6320bc3c9834986560d223d7c24f1acd028669b801301411cf63378c6b0afe2df2121c55704861cf23b7c3130642096c181876e8f5b0f1469b40a18142005469b40a181421ea6361855d0d8a1a0415284111b9d1e7636286c3190a321c3338c808c171b14361860b0b4e31543338c528f3738e42228d668f0b109c204460b8d8a1b0c3058c508ee34a1441840a18ee202823c1c15f25551dee71c8e5907fe16a496f4777875e0e52397c6c70d86152429d872e8ee315b409985cd020e1a943b7470b8d921b1c38546a59b9e1a946f8476f8dc639220c4c1890db7002c36d87508ecb37ec1258d728d37057c34d40a19a6e152429d8e1301421d7622e875b86260c8412d86c51cd6373c7338df11c7205741268443021e30c433487398cce4b52050ce130a9214ec05081eb08ca1cd6189832104b60c0c08786c51cd6373c6f882e5186219a4966423183d608c2390c55700161b6c3f342319cd6373c7338df11b1e093414992cc81430c4c190825b0aba15342a4853b064a0c6c0e781d3054e11941818701081a0f2c07a80f3011208c40f28057037e028470982e59cce112c6b340a1821e1b2436386c50d7230c460f8bcd185e30b45788a8718362d841e982e503fe052c15e85b701411c6e38d87211c351c6e38e871a8e6307ac966472f820e117c31e472d983e186464147238d921b1c64d861918591c866a98e028e3b110c2258d5a8cdf1b2433746e58c324b52181c6e51a920c0c1278dba8bab1b2436386c50ba91c6e9758e408cdf2e5c9738c6881531b1c3618053015219bc2c08c728e2315fc2c08bde8e172fbc5a2858317b91c062ae84c308191bbe36386c300a632842bf8b9a8ddb10dc94646eb86560d34339c00b0f2620bc367466d8cda19cc06946e9a5be0ffa371c6c90d8e1b8c61a8c150afe305a372c303049a32c2371c6c90d8e) (ReplayFast.packedGroup 6 0x1b1c99f464f8d7e193a326c6bf0c9904360a6810c8d531aec35446ab8d761aaa353c6bb0d4d192e35f864a8d1f1af4347416782b6059a1a3c32b068d0d2e195834a82d7056c0b5416982b605a20b2c15b02c9025e0a88096819f053c06740cb829e032a066c14f01991a4635e8690870f0cb41c34389865a0e221c2c32d07090e0e196838287170cb41c545c98d82172239ac78f0e6d1cb63ed873a80171e04005472b8f021dd238bc7810e2d1bf63c086fc8deb1e0437a47298f9e1caa38ac7cf0e291bee3e786fa8de71f3c3794725900a1eca391c8050f551c7640287688e3720143b14711904a1f0a381c7fb10191be63fd87288ddb205c3fa46df902e1be236bc82f0fd91b3e416880a8d7320b43f545578fce155a299c7dd0a651ade3eb85328d6b1f4c29943098f160c22359c7890611002e36f800a8d471b3c00543fb865e0fea1ffc32f07fd04d60a58134812b054404a469f82be4ada113c15f044d061e0ae8186830705740c1418582ba06121a6c32b069904de0a5813683b3144c0ec409382a2024a048c27f01211a76362930e8d3309fc99540a582b2029204fc159013d02760ac809c81470564051411f82aa047a0a3c153028d050e0a981428ba71b242e945d18d9217422e7c6c90b9d1a5e362869e8cc31b1c33046718d861ada32fc6c70cbd1976363865c8cb71b1c32d46598d8e19620a0c153028105160a981448cdf1b0c35a466b8d861aca309c6c50d39182e362869888331b1434b42cd859a10622e5c3090f0e1696412875484630c242998a670f19077608980fc82630c243c7878c820f057496b40d38656110c0ee407b806e01ea050c0a1020e022c2f0819301a5041e050810702621b0c36285e30cfe13046e7853b0a920c84189846504ba004c11842e580722372083ce1305ca028429d854d020e0f441958e6b1be21ea433842e586420c4c12e853b020e152423282318a7615341e8860a820f004c70985a501420c6c189810709860a9c11841079b9e0574181832b0142034c04586c90d8e041c2ce859f06c20674172810a8b4f0cac2d345a58a9a14ec1e5832b0142034c04585a51a6e1c4473587970b9619ac21b8403069a157c3c98565105e184c980466b8a9a14ec1e583130642169412d860b9a6e1c440548e668b970c4c190825b06061b140878c270cce30822d2c54d0a760f2c069857b0a9211947138e671cd60c4c190825b1b9e1c0c08786a300ca1ae4054873505ca0ec439181ff0b9607bc3fe88490ecd064e2b1855e8143022c36386c30a9214ec0c9866b1c26182c0c980d30cde169430980a10a9a14ec71c871b1b5e004c1e88d37072a124c26383ff1b1e1eec01b87fb0dae002c0078cde8dcb4a2439f460b8cde182c0c9466f9c26064c33180a101a6022c36486c70d8a1b0c6e7815d10020a94340855b0b3a167c1b0819d0e360c0c08541938326384a2d3c15d0215064e2a6853b0b4e064c00983d10cde0e4406985a501161b2436386c30a9214ec192832106360c4c22f86390c7a156c2cf875f074a07a40e7466f8a8614ec2648193002639ac2a4853b08be15341e88e271a6e1e6c38e41938326169e33785a70dca39ac06985a50a7615341e883950926190430980a11c721c6c37446e58a8614ec264854908ba399c3ea8d368cdf004c2d3c5490a761d72069c0d31c2507b6145813383aa0742069c0d302661b1c361808b0bc218e421b86c50b4e07b433f92d105160a9424984c100260cac6b38d8f1c4e00ec69b871102460d340768793105e1c922d3c1330116034c96885e10abe1b1c361863b047e0cac2a6853b1cd637c433782dd07a234dc2d3867182be1ffc6c782930ec9169e0af832b1c4e1e5c388803925561dec2d3838a8cdf39ac6f8815f06560c6c189828b054e4aac3cb866d89861f82069c13301161b1c36185490a76034c335c5df25010c9e0af92d481a714ec099854908be034a0eec49b2591034e6f88e3902be39ac19586c70d8618f411f80d30f36169c33686e881a70cac7358df11c721e6c0af92d5255619c433580d282671b14361866f026607742f187e483bb0c9c73541338cde04cc1ca84930656392471c871b07fe1edc417879306960d9466f41338a7615341e883af002604cc6e481dd1b7519be09983271b9e1b143618e6b1c4e37c40af860b0bc619fc24984c51b1e00ec0098d3711ba3962305ce6706561b14361866f1c72004c69b87112592124c31b9286815302a436386c30e590c9e2a4853b08ca04cc6e7860b0dca198c18d83130dda0a9c0e981f703a214ec2a683d107224be419381451a6e37c46c7829305ca2c04625806d12c91bb62a6853b0ffe004c1e846e59c4e1e5c2a6853b079637c40af832b002634dc38880390dda0b94372477b86564a62372c32b0f3a0d3424992970715182e2a4853b08ba0cac0998dcf1c7237c4733871b02be1b94409860b09261dea409c28b1be2057c2a6853b00260f441ca84930f524b52372c15f1c72198c36386c30a8614ec2648e270c16126c1458c950dca3262208c08b0abd065e0cb841090070a940e94801882239aa3f1c1fb039d1f862ad8393066e102a3cbc5ad1c4d04ce0be808b02664b440c947658c824aaa39ec4110b9b0a940f6c6c50d8607b2099c17d026617343b742318462074a381d2db1be119062d48e588327)) (q (ReplayFast.packedGroup 6 0x271c72880a904aa043c38586170e0103d600a817d1c4e050c371824713be10dc07a8d2f1c8a38c439e80390b56395424d83ff0f721e8c3ae838881eb05f437189df064a0c840e38143011618c40be89df086e091c0ae8e2701161b1c361823f0c76177c07a85ad13d91b8e192832102fa071c713831304c2277418186e293bb05f40ae832d064a0c8418d83131c8a271c72885ab04aa4c0493f89dd030d278e125927a93bf1b1c36183210626096431e48bb98b6036455847b18dfe01e21a2c7a50e89050e1a285650286279c050424382b6090c0b443458ad60d140a1472f80760e2a33fd2990705173695f8587a55249ea2a1c8bb0f61050e2b58daf0b0e399c2a18e6b02b61b1c04586c30ab618e421b8e590286389c2d5832d0142278c50d45438d86156c0a186c50a8619fa2c3c5631c9239640a18e270b560cb42b585671b5e398c0ad864707fa1ae42e6872f0b6e277c2c3472f8ac639242b58daf0ace398c32386c70d8a277c5d045cd8ac639240a18e27065a39642d5856b1b5e056c94187a30ace398c32386c70d8a1cbc1998a2b1cd61a2c2e68c70945739640a18e270b56156c36286c30cfe1a042498389054a00ec6c7472f8ac639242b38e630c8e15ac6d786c713be2e1a0a1c5630ad636bc0ad8a2b02861cbc7358e590b5207541978e4907fa4aec3cd8cde93cf0c9419089e68e5f02842ad86c50d8619fc3978a31802e373a3d6cd371cce359c3d484470f59050e0a18e38945b07ac0e74a058456276e08980b6906b08ac20781728f5b048c01b80ed26be031a374c4470dd1050e0a187ad140a28b424989db14521fa472c8d671cd6363c2d48037024603b439488350cf21a2c2b38e62940b0a2c0508a0503a51eb63d680a0945b276c1c94a2989860e4a4edc0a102860e342ad835b0819050e1fa853b064a0c8418d83130ffe050c51480a1048e0e4451581cb0ad607a402b8d671b1e286c0448d37002e048c13081bf13b6373c12a8abc9457028450281ce94530c9418d856b1446289e0f481d094470e941c84a1b9cce091c71c42578c2e095a318c6310dc528660458a138bc6157a3bdc24f0ef528462ef84608c6318c42af483d907a170a2eac1a3030917361b086c70d8a17542c0857d1741150e05082470a8614ec26485cd099527964f28226941f4bd40c247f1a5e21fc2505c32d253926860ce89a08feb1fd41ca47e98bc61fa2503d2f7069128161928313002a280600b81fa93f31dcc11449f5806e4bca4f9c2a90d6927be24d83fe93db389c7358e39065a278e24d86e88c6318c44f149eb940e02ec57a404f8062013a4f4c0310f19279e00b81be93cb4ac42d849e386420c4c12e49e18e7e49fc0c347b1a6021b5c2c546db8db6061a1c3c3870f621e822dec5bd0611277e0d58cde93bb337c72481a91b9d276e6d78cdf0342373a4ecc27d0cbd275e08f82c90169275627b82c3023d274e27584ce8427084c2e949d1890e11fc1af49cf86d60cfa4e6c5e3098a102a4e5c6730691272697283fe938f357c6ae832893871a4415480c0938309340c349bf84aa061a4ddc4c5106526de1278228936b0b1c106832893671a1c34084ef12c526c66828d03065126be126927a935b05dc0ce8184934b08642e949a1845605e2417c24d030e067441749978f5e1d3a417c82f02f1206622388188d57110c1a544d989b21aaa4cac40f092616c24bec017002a402a4bcc017002a406a4bac4370f0925ce18781c892e34aa4306496f8bc6102c204844f096d25b6948816692cb1a1c33f82c50d2d258e165869692c309f432e47638bc61022131c3b50ec5097e131830d04bd1d8e3b1834892b30a2c715494f8352061a49ec56306da0cf248ac423081523ee2b38425068123de2f184270812102c19d844f06d212da47ac255049a3f8a46ec4270a592366127878a909b0a1c32e48498902119225bc4ad096e1542423c6850d2e0c2c338483f84aa041a41ed30b07f920ee95d87969073109420448338bc6103204cc09900b520c697b834c905f08ac93d44a9870e1e8c254482d87d6174a413c3e50ba520963cf85b0840b197410248238bb615842af4793893a1e4a410c24f0fd9206e1a0840f0b61206612a80c68f2f06843cb481787c20cf2409c00f25e5203612a927c90174d74063477fa52e0e2a3b2c76510351d863b0884c8e5b1cb43bf47258e4a1ada402c3971003103c1a047fd8ac614b419e847f09e615423fdc4830cb91fd624983fe8fdb08b493d47eb86c21f9e207833e8fcb068423c461f8c46187c35d82e10eea1aaa3f0c36506951f763b285568fb70ed41c3929706991f5e97987d58ee649ea3e9c56b02f51f3e1f680a28f87124405a47bb847205ea3d9d27b0bea1b3c3b547ab87560d02179c2f3028d013e046804e8f3b08ac307479b83561e5e00781668f270e2c3cf87328f1f0fec958927a8f1b023400686d30dbe013a3c5c22d0f1349ec3c3d2bd02d51e060088166814f176c053477ba6021ab431147758fb2213a38ec71d0d651da608980608ecf15ac1a04765a5ca0fea3b1c3870ebf0d843aec39706791d562ed930c8e9b0e641c34733893a0ffa370c3b5069917262e483070d6d0a5e19786e0829f053c14b44a3829a128a0b8c73302e11cee0a6874c88df11dc237439b89be0e6a1ecc6bd07b11c160a687048e6f) (ReplayFast.packedGroup 6 0x28d60f28a3494cb1594531c56d266528d60e781d1084628d2522c4f91489294e17c82ef03a50bc6178933894970be428f4a498d06291e34385db0d2d28ce2b58a32948b15441628612948728ec1c84a418a220284240847f0ef128fe07a85190ef211fc0504a3b8ad61d9c1c9833d090e144c27583e30141277628889dc912701bc0368892946b07943a38a31146a05ea4f9c9f30d2128de24d85b0946707440e7817702f628cc15f8a36946b0afc51a4a39854a03f251bc2eb146b083c0454a3382f609fc0bb4a3183ca1d1c13f817a945f20cc205847f08c9260e41d81e30f7620ec2b28315062e078c4ef81d1057e260c0ba4a2b89e6028250dc1b702ed1df60f181d0858b0b140e8471b8e361df250cc15f02ba461a28fc51f0ce1285e24287c68db3191c36c858a9387126c4e14a118a26146420649ed8ae2208a4f3c4c11065277e0e982c1039d172e0f88219039d0fce28f866e835b056c0ae802504e2172c0d6421f87e6087c2e949dd8902043a4e1c38b0f3e0ffa4dac29d03a1264e1d1836b014123de47b81d2931b14740a3496f85da051a47bc1cf11cf0854160808a9077057c0ad915a906b06dc2b885a28ffb057c81847f183be073a3d4c34f0799155639b84270aaa1ea40af8de502ba36e42a5853d02b2004c00b8d231a9a377422f87f119951556213831f06320c8c188815b1b4a155467c815b1b4a05746cc854b0a7a056400980171a3a350c6d0845f198e1fc6222808d10d915560ad815d1b3205640aa80070aaa017498483971b46004c00b8d1d1a86368422287da8f5305640aa815f262e33f23c6c78d1a4605640aa80391bc200c49848cfc8f1b05640a981550f5202243c68015075e353498b8ddd19fa00cc01a8d7b1bc203e424984c30fd237923d4c15902a605540e580f70f5235ec98b803319f91fa622292ec8f1b07540ac815301120ebc3c647a983aa366c0ac81530f520ebc00980891b7207ac66587ad834206143a4c83b0e911ea60ea878d9b360c7c1918015002635346ee8ccb037e36e43b7c1a10eba1cfc3cb475d82a6055c944927f069a061c05e80bf13251cde0aa815701611b6e0ac815302ae28bc494806d134d042e195810a8db34bdc3f741418a3a0502364c0c7069a1c5c3cc46c788fe1b1628c80a08d8716b4250838a8d4b0cb494f4641a4fe4a241a5861b030d18de0ae824b0db517d60528211039d164e241865e8a6314a429785310cd20b6c4e1458d850e1cda2a8c2cf0c2515360d4858b0fe2061a111c593044515262eb86130b1a208c34b453b86e2168a25bc4c10725108e0e782eb03a1105e27684f308150e76030805d042e028a194c53f023a0c86211831b816e02c4189c2810f8d014e02989b48607014c47b419780a61ff20a2c05312dd050e02984b6821f014c20b40f580a60e72054c053142d0286029855081170ca4029c0a9021e1fa471c810f0116050c2af85df1cce043c04581430abe176c7318df1065e0c0c054810f032e050c0af80a1051607440ea8053081e373c6c782dd0b661d7469b8d0f19be0e5c01b878c80a71b1408786c301420a2c34184930116050c054855f0b624b3c0e9815f065e0c0c2ef81970fd214ec1898e591b9e363c16e92bf028a34dc02980f5031615246b3854d0c6d014e2d887bf0e561ed4367927b0eb617d42d7861900a50286054810f0116050c2af831b0cfa02841ca83c5064118de091824f15e10c8618983030a760514087808b028602a42af85df0fd20c846c78d370a9209746b387a902461534578431b8606043c04581430152157c2ef81970d8a1b0c34184931b9e363c16e87ac8607043c05486c50d86131c31b425ba5521a7a123c397075e0e42087c31b07ea091c35285e5064220d4189825b1be2057c1978e6b0c821b1c3628e670606373c08792d30bf6155c334872b25ca30e430b86d88d4b0c6c6f8832f106a091c2ec8e630d4a20d46e7815f1cd619043c193010bf60a2c93f872b03a649ec0f580f5033a060a192c28b03a50c6e0508015106a028405482470286022c36486c7064a0c8418d831303f6074c1538e390bc21ffc1a8859d038e1dba41ac0170141203e45d8b2e8fbf036c54c47b980624bca3aec14310011d6e2fb85b10e7b4b9440746e3833a05e236cc6c70d8a0fec41a927a8bf3143c17385f88a9b239c71c45498286022c2a4853b0a9a28442af469594b202e44c64631949e02ec4c2454d828628622a1caa516360364623443b898a03e2208ca4b15aa037c56842bb854a0742086c843035e0432123c143082108ce0ae86d881eb08ac0a1822d02f236ba054c0a11462050c04586c90d8e05f407a859f0b3a028400a835106aa08cc15d89df1cce0c84189817d13be098429d8147015210ec6b38d3704aa18c43ef410b82ba112c12a810a81eb02840be8e270a9a152429d832506420c4c00a87c7028e028c0e380f506c20d441aa89df04c2091c2a18d19197634f40d482550c772af45b080bb1371150e190831302fa277c13085430d2a18ec0d48ce704aa32fa31dcac9171a01b44aa454386420c4c0be82610a921f1c19686c70c761b8c6b18cbf1ade16ac0d4861b0a851b8e12a80bf017a339c0d489928c771b24363863118462d742bf8c248c63043c363875b0e01091e190831302fa277c130853b028e1b1c192831b1a5e))) (q (q (ReplayFast.packedGroup 6 0x93c38548a3912a33ac6918d3b07ea152c29e831f02b2055418884611a2e0974223824f114523362b7931a852f004c00a808903d623344658311063e09841fa854b0a7a117414b83ff0f6e4a2493f88cf1baa344c6b6889f24f9233e0ac81570696233c65e8029005624a2467c159101a33ec664889f0052257a466c311063e09841fa854b0a7a11740ac815519fe38646a88dbd088e0954451429787ea152c29e845d119a38646a88dbd088e0a5c0c248cd86220c7c130815911960ffc3db928926ba49fc0c28cfb1a8e332444f834b12be009c06248cb888611146b640678ada064c24988950a8a14f41fa85df099a1e84033475b8d161d6a033c0670ada054c0aa8015114e232c67788cf01ee0a2c4668326919f092c00b8cfa919700c468b88cb0496005c69048cb9196233621b931a9197054c0aa800700e64b52033c3f50a9614f40a9815500ce004c453878d08be23340188d17088a0ffc3df872b1196227e0ac815302aa055c44f48cd8f1a33ac67783f50a9614f40ac815302ae111422f83ff0db61efc39588cd0e0e02e40348b1e919b054c0aa88cb80e608a23c6ccff0062349a033c15902a605540338cff1b7a37740188d27011207ac07b8d5101e30a2c078406787ea152c29e815902a605540ab806719f636e407b845f1a8e0a2c222889f064d019e0a981550f1a019c039c28b01ed019e45388cb00ce345c038c44504960c9a033c15902a601c403980671291232e45392cd049633bc0188d16914f33f40188d228f1b0fd42a5853d02b2054c0aa8157011207ac07b845f0f1a359422283ff0f6e49fc93e889f8d2a00fc3834895912a229c0e5889f1c6d22ce66983651c5d22ae0198cfb19fe341c2a5831f02a605542a78323196a071c1b981a906ca29bc06b8ac0914f00cc68648a392be00fc543470b8e16307a44fc4c31b1922560e587a182b205549844345a5ea059a0e5c1cb02b2054c0aa83451a5200c401b8d011b064c5c6d180f7051637840ac815502ae016c0ea8383045602ba1c1c00107051dbe0ac815500b90e0e3c38226868b072c01c8d348397072c29e815902a605542a780150796022400981eb00ba0e0c6e08d01068a35521c1c15302aa00d401d8cf10f1a03da1a2c0331b0603dc145889e83970e5c0ac81550002124c0098015068a072c0e881d303aa07ac1c18d831b8233440198d01262e368c0d08a0f02cd0e0e01d8d8c83970c7c0ac815302aa0c8c3b78035007634fc6788d791986360402d9317039606fc6ba8d8b011206842d583af0eba1e841c1476f82b2054c0aa8d830066340402d931703aa072c04483af0edd1e36145815902aa07ac0e5805b11290d161a2878c913f03c46f0489599de33ec0788cfc8f1b153c2a283ac8edf0c7c19181bf1b8233446fe8d551b46227c44a4345802600540aa815301ee056402d81d505160e5c24993170f1a0a940e58089075e1dbc70e8dfd1b4236f466685ad0f2e0d141c1476f80121dbc6e08d551c4638b412585a90f051dbe18f8323037e1dbc33f8dd88edf19fc6b88db70ede33a244fc1a10eba1cfa33fc007001216b433f489b8d1620f244acdc119a21e5c6d14893819614ac2724891857a1a42447c971045122360128cb49113103c059488382a6055c56080b9137921ee0ac815716b627ec012895a8f77078c3dd4707929602e44944467876a1baa066c20b07be0fda04ac27508fa0334383809488c7119c29b846280d701ac171813690ef09e4107818b038d21ce13a864a8b230e942c8486d89e21332433c3c50721218e2ba933290bf120c32c485d830200b242bc44507f520ee20780b08efb044c07b421387d6084a0b7c83b0ad605ba248c1e503a105be41d8a19092207c42aa81f502de1df442ad2fd01151ff6818865ba38e0ed48dd449182de074a1f7c40f016905be50c855502de07c40fa81cb07de260c04543ef907628640da81ad846a05d20b7c1ad02dd07fe2b592fc835b286441d81b503fe06b40cd41ff907628640da8277268906b62ac92fc82df073c1f78a19107615540f181df03ca022c16982e905420bb414f801702de1244009809d0ba21ff442a81ff07a214d429b85190c26047c3e38373035907fe42a8a19033615d400980170a8214e42a383e30c26047c3e38465035b07fc0a888570d82082c0d6865b00d6225444888ab111a227c2bf82bd011d06b60a888cf1166223c44182bd0359215e466806b1145124641d8a190aaa078c0ef808b002e0bb40f28013013a12442a3853707a21ff442ac8551136224c42b485590aa217403a886690ab01ac44988ca8923155441d81e303be022c0f2816d053e1f1c248465b82be21dc45388e1111201ac05c8fe2892302d44ea80ae83ff21cc42e885f10aa218c43d887710da07fc0a682bd0afa023a0b7ca191076078c1f78a6b02de05b432d855f0922197c2ec8660892320ec0f281e30a7e1244244811f0165196e2ae85750cbe196c29f84890c261842535ca1910760fbc0cd85590aea05e411d865a87df286441d85550aca06dc2b883ef0b3e29a42e58a6b039e299e0ef8a6694d7072c50d45cb83a2074c0f181df03ea022a1f7c555107628642e585651436078c53381d303ea022c534821307de20d2534c1b70aca0a0c0bc4a6783c615c40db85650396066c174817904ee022a50dc5651435) (ReplayFast.packedGroup 6 0x11141ff428d82aa0c642a2815708ea2ac434b828d0bfe17f405942d9804a081c2de428d8a8a0c640aa84751562184c34b85db02a6296c16c83d50a9e0c8c55786270bae2ab4347864f055a0aac1468a7d150218142af86a714ea15fc6f446a7863e0c8c0b681c1031e074a327c15502b224ec105847d04ea1afc2f3853d02920c44098882b0c9d1a3e0aa84751562151418c866b948e184a313c5450632184c34b85db0d0e136629e8311044a19c223ac15302aa296c16c815912760f542a782b10c4e2abc13a847d08ea19ac2bd86a70d121a0c23e82750d7a14f40a48311026220ac26c466b8d1209d423e84750d061af40aa8159127614f40a4854f06460c442eb8aad041604c4184882b0e1219ac26cc4d90c9919ae42286890d06095c335868f0c8e39743efc5df0d0919ae0aa83230a9e175c556882b02b224ec1ef847d04ea1af40a98a5b029219ac299868d824e032a335c47d0a7a0c44346864f90e6136630a867088eb1af40aa81591276054c52d82570a7a05242a783230622398423a866b00c6143c327857b0bae2ab410584d88c9f054c0aa8a5b0a1e1af40ac893b02921dd4556820b07be04c4118882b0d1a193a3bac54f0646174a23ac6bd02aa056449d81490a9e185423a857b0c9a20ac09886a78406082c53e89a5155911d630a82571cc21af40aa81591276054c0a4854f0646175c7298aad041615f42db8131153e150c415847506622aa2313c2b10d7a1a240a9815514b60b640ac893b07aa095c2a5831f0292153c19186270d06018c3ba85d70cbe198455686150bce082c353884b10a20aa4098869104da1384540860115511dd612b815502b224ec6748027004a2a7c2cd8a748c4f1a242a5853d063e0c44313866b0cba176c34246278d12054c0aa8a5b07aa095c313862b151202e43428d7084af14f418886630cde095a373c15902a6250c1058b048d9b054c0aa8b0701b62a5a334c15302aa1f7a332c15302aa055c4c380db1339139e06c84e9165d0f560a9815502ae26a406c898e84af151418c86630c2605640a981550a9e018c3348a7312ce095c101820b09ce269462b425782aa2a4c2a283190cc6184c62d84e9057a054c581850f05ce055c50a815912ce1aec0a4854f06461b9c184813110a220ac36686150eea315c2eb857b04ae31642ca8c4307ba11ec118425782aa2a4c2a283190cc6184c62d84e90cca054c581850f02ae28540ac896711d21aec2aa81490c2e11f462887d90c9e0f741ea868b1886095c626834f1c111dd60a481311012055c50a815912ce152c18f83df019a08c42bd847d0cbe3162373c1531606143c1738157142a05644b386bb0a960c7c0a4827104d209d41368b75181a31645fe859718ae0f7c373865f143218543168c4f0d9a314423587748dcf15ec2cd83f71886201c23d87d88b2f153c19185970bad1ace37386b28cd3054c0aa86750cd2203a539c15302aa199c3efc7df161129c60ac815506320c8c02e81e890cf0e94511839310ce02a419e4a6f85f207ec2ba867094d708340f44a3d8e4e03aa23ac4750bd2192a51dc4f1023d286614186010cc127f610b80a493ab00dc0054431885610c405049bd82ba002a3c9c03b0f25268e1c983e10729261627683ac930715ac951495d8f4e0e2a291c5230cd52526276877907d22902470c1f903e6022a455c3a5071d22560b5888d83da089a419c38d14751b1e1f085e3082e178c41986c708151cb620e852c852f15b40c941cb86160a845298a48826b0cbc970407185b20a64396813480cf15bc1b685630b41001e00381ca80830a9407b4007808222542498067075e2234207838d02aa056402e88ab00e211140198007001216c496792bf052e3582455c40f075e33bc2228070914f1cac4b8488d80ce0e3402083430a96153c19d83410f43158c1b9478183ae1e02038c34d25820fe2020c04100e2004c00b878c80e3019c1c6876e8083019c1c6815902aa1e84433807100ce0e344338323062207ec44a831f02b2054c0aa8157000e124c3b781d3114e0a2c12c88e119d6345c12592d5111a18c405d8041007e251a446c15502ae27f402089848f43019c1c6876f1b7a019c1c68895063e05640a981550622055c003849319fe00cc6c08ddd01ee0a2c12c8d5104964b543188041007e2572078c0f1006200dc67840f199d600cc68d40719a4200c402e8cfa80cf05640aa930901e2260c2a5889507ea252400a853d08be0c8c033831f0026071c2a78373115622340388cc90f42351a446ccc31a7e1e861b28445111901c64a4806702a6004c00a80f11306152c44a83f50a7a117c191831f038e153c1b98155092603dc1458d65088a01c44468365199503c64a4815902a6004c04481eb002a019c0aa8dbd1aa21e844558d8101ee03c46ee488d82b205540ab896b143a2a745be803f1119260e4a48159063e019c18c83110646271c0098dc7002a381444a81550926260c6c393091155260e0a9815501ee37a414580709293252469a4971a4fa08a4192c1eb064925260ac8155261223860188d0c852f16a46c684c71cd1019e0ac815500ce4c2414b48cf82a6055c6168b29017228f2451c447064d1c2e0a98157134602f458f4297912a05640a98493052e22541fa854b0a7a0c7c0ac81530622228c0188d1319fa118412e8cef088e)) (q (ReplayFast.packedGroup 6 0x55452880470cca152c18f847708e211ec57f8b0115f6044403180cb0dce012404b865f0cc2286431685fd15c22bac33482b704da0b84251409781961b9c0a98b05019a05644a1857b0b362afc012809704f6201c1fb404982a605644a1815514a201241988afc8197153c19180ca819b054c0ac89430a9e0c8c1ef83dd160a2bec065c5950bad0306023815302aa01ac52884dd02b2250c33281490a9e0c8c3ec86b50a66210c3ac844d26fa09940608b050bae165c2ca8abf15f609c42a140c1808e054c0aa806b14a213740ac89430cca095c2a5831f063215142e2820b0182179c34b86610cba19a42bd856d07b216dc2dc8afd0822032c57f80cd15c209b42a1833115f503360a9815514a20af4066803d0ead033618c832303d215940b683310b41032e0a98159128605545288319064617bc3828ae1007a07a40b0816d157e009413881b08183054c0aa8a51063215144488b090d2e17f420d8afe80d701ac2a283190cd601ac12b80958d0639a2035c155008e036c2a7832300d6174c54a406b808e036c0aa809514fe056449c85070cca14f418c8545062219c433780cb0c2a177c366847d019a136c54c86970bce030443986330c6a207c5488a830daa02fc0354095812a011c28380db0cca14f40aa83190a8a0c8c18886710cde18542ef80cb0d9a11f406684db15321a5c2f380c110e618cc5378635103e2a440328a830daa02fc09b40cd808e199423e827502b2055406d893907be1b042838149063215143ec88290c96179c34b86848197055406d866505ae2a0c05c8d648183055418c854509b6135c54c8a8f08921a5a04ac15902aa011c06d89390cca054c18082e70252049417182df00c629fc541877505ae2a5436683df012a00940c58a6c808f011c2a78323019a055c0238a150182316423e827501b20554549815912ce054c581831f02920c642a2832304160f7c09688bb0c261a5c2ed812701960ad415c810317fa2ec42348605004a2dd40b68091264a0722093c157142a05644b38153160605541738129024a0b8c16f8063012a2f4460684d9004a21dc5ba40cb824e0f7c10582310612041413d87090126048c06541278416049a096c20b08fa09d415e8131024f04b40938892829f1c240654131857a13a41ef820b08fa09d41188125029d030606c804702ae28540aa8a9302b2259c0a98b0304ae152c18f81490632151410380c104e209a41368b75181a2ff42cb82d718ae018c1ef850f02621a5c32e858d1176185462184e908f617e2098c157142a05545498153160605242f386010bfe313c45d84e308ee27ca06cc0470a9e0c8c36080cd8ba6315a060c04704e6081c0668157142a0554549815912ce054c58182570a960c7c0a483190a8a0c8c18480c109ca09ec38481310552169462181af16ea00942378c4f01b21a5c33088bb0af6165427483d90362315c0b083df0b72025c5d8803d03d106be0238273040e03340ac896704ae165c0d783df18ad09ce0a98b0302aa0b9c16f806305ae3032103c155008e2a4c0a98b030632151415a82bd17fa0c1c45d41af82ae28540aa8a9302b2259c0a98b030a96052418480c10e120aa40988c430b1a036462784e308ee1a3411841318e1211ec2a140d98bce17f445d84e90d2103360ac8967040e082c5ba859718ad011e12b815902a605240aa83d5051a0364157894d008e149c297852908ee11c423d847d164a2c9c58a8b2d019a044403181af04e604c4103820b1596152459542738a96054c138826d15962ba4300858c835f152c18f815310a2211435486150cba179c2fe85bc822314f418886290ce103360a9815505aa0b6c57982d700c5011e0a9828d01b205644a682af07aa05240aa80cd1596009410382710222018c3ba8b2b0d820f7c0d782d515e60b5c596857f08d209c4103802502a6055418c8323007a011c20880cf03d21c7c0b0874b04e506be13882d882230f54138815902a603644a682af02921aec16d82d8819b054c14680d902b225341ea82570292055418c8545035e044417f826904ea09b45798b2d15d2165c59583df05ae018c06686150c5a2c9c28586a9109e1f6427383078bfe1a5a066c15301b205644a682af0a960c7c1ed865f12c2139c597857b0bce1a44420830701990b5e29e83110c5619c2088c28d01b2054c0aa811105ae0b5416d8add15e6018c0c5c18b0a5714f4188852a8317062c29e831f0632151419183110c261a5c26c81c10ce218d43aa452b8ce21f7c3374111851a03640ac8153129a153c19181110416174c5954111851a03640d7815902a6253415783d504ae152c0a4813109ca21142958543162a04445748599165a16342f385ff09ce16f63488b2e8b330a3406c815302222ba41ea8159129a05240d782af09ca14ac2a18b150a922cac09887c5108a0c642a285990d2e179c3038b2509c6106a088c149051a03640d782af09ca14ac1ea8111019d166614682af01b2095c0a9815509ce2cbc1ec86910bd616e42f38ae90d3210422a4c54f064616642eb4543804e033a0d7c1530d821afc5958597165904460a9828d01b205644a683d50632153c2a28323004e2c5408886c10d7a2cac2a48b2e82230a340a980d907aa05644a68027162a08ac157814902aa0c240d781110a8616f41988b248b7b05540ab888888eb) (q (ReplayFast.packedGroup 6 0x1f763a881868b930a2c24845bd8b7a12ec25885c881db1be40764731839e0a2c3984765888e093c3b286ee8b7b0e542de83928e4b4bc413443b98e4a0ee23edc0e307fd0fce0f6822885eb18fc17a83f28fb3075c4f445238076148a3e7c56722711f2601d83b50cd2257213ec27d0cc11f060d1896c8eff0ed43bf86e086fb111419587210aae4bdc972860506fa0ffa3c9c1eb06091dee15081d284b70a2c12d47758ace40823b8c5670ac6497a0a3c537028d1a3634682288eb71114399475987fe031c07282288eaf0ed43c947558ace158c91a4673865619cc300474b888a057c195824b0e821c143df871525e60ffc07180c68e834bc445346c782461b1a396c0371ef11ca62b3856324990d160d183450ba906460af832b03211c7e0af849f052616a43b885948e271a3c384c24b0e0b1d443b98970843308642eb46ed88224b1c13446e78dfe01da36ec0ed0e521dca36ac6470896093c3e446cd89820e52364c44b049e1b22363c44b018d0c2618485fa8d8b131c1ca46c39dbe092c4a746bf84961ad60d089e102d11a6e2d4869a8d4f0cac4fa469983461d143a8869182ce11bc2ea44a389461d42134c1a304d11a3e22292f725ca11dc302466b849619aa346c80b0ed91a1e97d88188cff1814063807524f919ae0638bf126ba1e543db84988cd30cac4ea466589262792327c1e5057509a61258186819f030c0638269019d19063cc87bf093118d612685a68c5f171c39588948b83455c0d491488b0f45e42d4918083ef07dc0e743278b0e1702070c7b7064e4d7407080c68b7f1bb42df462d852616a415a462b8e5620da26ec44506561372301c3970c050b6e24e803b05b518a60d181ab1dc5189e2d492508c0f16a49084605888a0d32301c361067512de2228a23074a0ebc25b83928323064442b43f9893a136c3df83f88c0311141a545ff8a6a14fc22f45fd83c207422fcc08b143e152c22f45f58346068474e45cd822602c22e4c2e701420ef41c845bd87860b9a030c05b0f9e0182164c23d059202c22dcc281142d16de1e883908b4b05540ac805a8a870b241638543062e0b2416380a300b504ce95d828b026605aa2ccc49b0eb5165e16382bf03a1165634586788b1b05ac2e185878dda1d022b2c6e50691155695883fa8aa31e641a545498f82089a2a1c06107da016a1d0c2e901150b9e1d082e68a770e544d186c48a672fe456f80bb13e114c62988ae7017227da298c0bf017a2662297c2f7028d14ae0ab8155015d084610880a28a5305a42c387428a4f13bc20c4523893a0e2228fc5072099143e0ad85fb0b8e06843cb846f08f1142e83985a920cd141e2d590668a0312c41c944e789d613cc1c944e58346136226ec4db0f7e1cca26dc03b0015136612a8187132e1bba269c22d135d13462d59068896f124c97644a3a5ee4b9424cc34d08ef0ebc3fa447183421e5c0c2846f83aa28b2234c4c1096e1b1c1ca446788b21022226d35d0189112624e803b254d104611689e287ef0a9434343dd83460f6e116816886f309b42fd437786ee0de416d43d987b216b42d4904a87b3414c2d5906c87ab126c2d6813486134bc43c18307864a49f2180c1d105ff108c15342fb83ce26d2173c3a701410b8e266804685bf1f1c3e5848506bd0b6e0c885b084c700e413142d982be173216bc15f0ef50ae619787dc80d70544035419582be065215bc03908cd0ad60ad92b88563005451742a982be2752146c369132509ee0ad881284e700e43ed42718bba20e2136c32b1379013e006804e84cf27f42fa42658ac614ea12bc1f10fe104ae195812a840f13a444841c58ace10d419f41c3838a0c740e141b186e21cb20d7c03b0d85062e2b2883482930bec2914137891a1632098c4f90aa104b62b5833c825319042c54127892610dc206412589a614d4268411188960d2a081c559073e0cf406dc3e3072103669638186819b08b436e83fa819715d42af40c18d0a1a0c2ef851e812f07ac04440958bc21c4a035c20b07be1722031c67f141501262d4889a808f054c0aa80fb1b1a054c0aa80470092039406f815712fe14f41888063012e19c4319863514b2293c05e8d6480c7095c18c854500c61a5c04a854506321a5c295406380d60554023804901ca05640a980df126a1dd452e83df04161b040ab897f04ae05242f380c114c2136c158869110861f6423b847108fa295c52c8a5f0c020444526806304da14c2060c3190a8a184c2ed80c10c0a157a060c15502ae1124059406b808e0124072815502a6037c0ab853d0632151418885010a0a296403186710cde18bc319855f0d0a1a5c3018605016501260ac81530a9e0c8c035894300920f7c2e98b048093012404bc2570632151433580948093011c33280490d9a11f413a809702a605540358a5101ba13740ac89431132095c2aa853d02920c642a7854506460c4406087d90a6620a442185d30ce22c1430a80cb0c96006c2f386970cd20f642d787208197099406740c1808e0124366815302aa01ac52884dd0cca140424c8b0108fa054c29e83190a8a0c44338866f0c2a18cc31786850abe1a5c2f3860310e6099c57f4049812e054c035804702aa033402480c10a021414580811100c5025e0a9806b02aa0c642a7854506461b0435d86bd160a018c58485d709b21a5a024c15300d6) (ReplayFast.packedGroup 6 0x15423eaca510fa92a760aa8157084e02c254dc42512c92a662b88192952f0d946e34a95801e0684546c9f502d120ee18f83190a5615ac11e48298d3e003c546464b82aa055c115883b13c911f699982e284eb20ec2d8414f88fa09d4325814f10512a4e1b6852c95230034528466581ee03e41458664951f002c3df4a8d94a21dca171c53d05c51546005855095170e645264a1d82a6055c54489fb133e02fc50e4a899512304405d8aec951302f405c8b12950b11142258e3e95071e8c3694a818a7a153c1e6815314f21b6c60f80b9163d28365048a030c2e283253fc24b04aa37da010c15902ae00744a9801b137100760ac8157004200744914a7d8c8e153253dc6ef0f5f1ebc52e4a799c1e0ed47124a77849637da53ac15302aa03e2539c34900161e623d9ce3b1c5e38fc6ac8de50c8e1eca385c1530e162bba537c3b5069129b629e815302aa151407c80f7054a1322530c32f065a387a52fc32b065a37f24faca510e8905be0b789f48f7305bc3dc49f182de27c24c7c16f131d1f6e0b787da86f305bc1bc43d582de0f52374c16f0dd120e60b788388f9305bc3e447c182de1f021bec16f06f927560b789d48b0b05bc2c246a782de1a9a334c16f0cd119ce0b786728d8305bc360444982de11221fcc16f07f10b6e0b782da89b705bc26d44dd82de1372024c16f00910dde0b78376907b05bc41e472182de1c8215bc16f056d04d60b781348d4b05bc35242b982de0ae2505c16f141512a60b784a88d4705bc35146cb82de1b2a369c16f0da518360b7860c8bf705bc2fd4a5d82de4afa1fec16f07f9296e0b792828aaf05bc2ab4a5782de4c02528c16f25e5002e0b7800a80f705bc03d46eb82de1baa172c16f05c929360b792b293d305bc69089e919f503b60b780ec949709343c54a47835606a46cc4a3582de27a2517c23b0a55255e4ab8075128928b6249828b008d28ae21684330141018e0b785ad00c5034606880b4943f0a1c50cc215038d28562b185a291cf4d14473817a891712142458408814b086c0524a0f87c60d3c1b949fd893a126c88c405587da015427d83ac81d7127407549f783ca07324fac7b90fb927ce0d4836502150e8613b83a093e30cbc97949e3815e02d427b811e8c6b110c31a45338ade157a298c5310a65278600781a1141e05a23d9c24b0f6526f68c090e9094245ba02bc05713f9264e2738992824b26f409249cb8e1e13324dec4cd09da0e424d4c5dd0812159c4b6499da4f61db494481109333123432c43e780ba0f9c03f839c932f15741c9840b081a13cc4c9c47f0a75263e1b289ca930f13ac23f8511014125b64b6833e8f871f0c307497193ba0e8c07a839492db0d044ee840a92cf0cfc19e847f145525861d2833c908b083442243f787ee1b122ddc23b0b75257608980608fb3419c0188fd282b7056c3ec471f865e1c7a3bfc0390efd1b0619592f289b70cb426d4195865e0652035c6c100d50ac62f182b0929325243b3484581fe0bdc0fd474986c20d7a0c1c1a108de08a414581d303a207ac0ea874903051a36140823c89fb0314417927a87df03241f7418982f613f40bb415f82be0622073c24b01cd0fce0d1884a81cf09a40d1874f10964aa41f940e5845602d2071c03720990386222824b01ca038407380e30d190396125844502be18340ca80e50f8920be11580c901691dae0af884488df06843b6876b24fe4aec0c1846f0f2d20364068325136d201e3e3853f023d1f5e0af87d68cf308ac05b462b8c5619e23a0c7950f324aa4371d2f1105d155622185548703110c12687410c810dfe22286e306fe0e043f446e382be1bac1bd819481cb2fc407280c681c3111407083fe8da31b44311415d82ba201a2aac55507f61edc3df927f0e5626bc11582210dc5155622185551c5525361f5821c9287168c10ec21d0ba524ee22183fa927335c451a8f6e91d300ec24e81948b2b16a42ca40cb8bb2032a451c24f11451a469788690917700c47ae48a7899a0e4a1fbc3f71005226e93f92bb0d211f6e3ed92f2913316b48a04895807200c47ce48938b5a47aa397c49d0e5d028e10d80a291230754398c73103a113f6115819d09f90c1e1838e2a8fb7111c38a92e50fb5223e223824f02be18340ca8bf12552031c07289b68f1f093c223878e90ab1eec42a4843888e0fec125884291134b944f74877807600dc8234873a47616b49374825893a209429147c582be1f12428d11f0072401a171c3110a8a0c6415382e2909f43642d690b8909727840b34327864e059a1a2c1d503d60d12348c1a30d21206612692569017093c40547db8fb6206241cc037024620e43064845893e0a4c076c037024603b430642f585ea18e2421c7b70f7e49fc3958187134226ba420c6450f3920e65f880c68ca317643284837806600dc7ac46518ca2183a41ac5a924890c260ae8308905712841c4481f81162384409c29f03991b8e37181868c23057c96e861085df0bbc33845a5946a07942d2461184960b644d081868b27184430482830b25203e27384049017421c12590f88313092c0c44809851608a2403d2f30e111f5e12587d68feb079439884908f8b092c44747538ee6104239ac5ab23350f263a987350f890f061e483c101411b7636e82288fe3131c1c9462f845a18ba1fbca4b098e0fda3efc0331ea5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1baa459c49301f1225e2d689c291072a0c1c4464b81ee03e414584930c951f8e00885848f67124c53a4701898629d22a6c437056d11be1b0877880830c7c048836106320c8c18880410e021f8c3d989c71ad235b423786470a9a32f23d9c0410eba1ecc2b580dc8f671c0453f831f062209642a5866102a6055c3d98de91be637dc323887b15ed1ece3808a7f00820c7c18882590a96198429e81530f662bc457b88830c2e19c457c488382aa054c52781591282225c98b8d130062010c0ae47b38e0201043ae8091063e055419181570246220c0e3856b268a284c11580b1081e0cc43d98391108629b46ca488386a2024243dca09017630ba380c041063e0c4412c854b0cc202440ac815302ae351c6e38dd11b721f8c6ea824f0c8e1c045048af7184a02ec1a78c2e8fc71d74298c56b2665010618f831104b2024400e815902a60c641918157047a01046a38dd11b3236e41168531069e220c6bc812315ca24fc03781fb15ad010618f832303820c6411e831104b2152c330875d012205640a98041138e35346b48d43034608b455d8951169201b42378b4d069e1f8a020c31100821d7406e8091064600740fd887b039d220e00e8323062207ec4014041863e0c8c0e08319047a0c4412c854b0cc21d740a9815502ae14c43f1804114fe152c18f866102a622cc465822d1bd2220c6bd48cb82a636d46ba8da70c8e048c57b48b382a6392c6d88d911107068c0918abc90f70ccc53847e38bbe18fa3aec3570121025e6648dc3065e27a2048c0970ade208c2a5831f0eba197404b856f002e007418f815506460c442b185a3253602443f1475d812e15bc3a6c5df032518ce0ac815302ae2514011891e812f005c04b40dd8a9614f499980dc812f1d3404b8ccb197a332466b8cc70dda07146704097863e0c4412c874d0c66007418c8323148e21ec04b875d1a8e271c6a1846f001e1a644418d59065e29440038037008e0a9469f48838ae614f42a7845906be279c1e740978c66291c18f831104b21d744418def063e0c4412c8a470a960c642a78323012e371c6cc824f1baa15cc05386611ba208f42eb822d16aa15f45ab475d82b2055c3ae409782b2054c1258097157a254c0368b5c90f7291c00e831f02b20c440ab8d211a2e0964691824b0ebb21ec4a9802713711d36319801d063e05640aa854f0a8a0c4498b875d025a0e5c1d6856b087605dc07881d504b222cc3a68d171a5a33ac69181a9001a092c45a86368e9b054c3a68cef1a0e33c467e81a90246092c55e48b399f61d34690475d8646153c2eb8cd7025a00740ac8cb9199232f40aa9317063e054c2a7854506220eb421d8cc304b2332c091824b15ea2af42c08aec8e9b05640ab8a35011a219442d802b10a518ce18f8323038d10ee15284c7008d0ac61168528803b005400e40dd9426118206bd27f14ad025e18f815902a60c440ab824b04b226e455e89530176009c5b0834f10f5009601a85ab0e9900766b280250bbe0a5c66e801d11960d9401285df0656054c009854b0a7a0c7c0aa8323038e2a5c4ac89370562369c007863308be10ec6c380970d46001c06b80dd1595025e0ac815324fe1d740c283af012d18ce31984450f0a22ca319c15902ae2552158c5df056205640ab87790ad64ccc3198427116611144aac955004e2712319c5df0a9614f42a2863292b3177c158854b0a7a05640aa854f0a8a00a40158a47262e1de4096856b26660eb44ac863388be10043198a9a92b305640ab8929088a279c45948cb804a177c158801d19ba004c18f83111196256412c8a1c92b3177c158854b0a7a0c7c0a98155062210dc22f843b04b20c7c19181c702b2055454f8883148e4c5c4ac824b035237a24accd7919f60034019855091970094406c5df052d0ac62a5854f052e0dca012ccdd003a004c2a5853d08ca0ac43a88773101a009453f8db904c3093c6ea4025901a004c012828b03a607ac93e8dcc804b0c7c1888261004a08a46fb402582b2055c22589b712be280c6dc8025030d20360098d6d1a8e203493e81eb03a625646a6480d802611ba158c01319ba4bdc158880d069611bc195831f02b2054c0aa832302ae1c1c34a801f004e00a44d389c5037e294498b8007007e035c53a8cf0901b11bc2258a771ba911be6b68d47049a3532158d2f700260c7c1888261056205640ab895f1406009c1a542b1953a232c5428d58804334fc2258d94803b3374009853d063e0c446de8d5104b23774125846f008e0a2c1528d81004238644db876d0ee649fc0c382b1003a38043edc32f0fb500866a88dbd0496177c406802113f120360ac8155007600cc6fe930919fd00866de831f06460a5c0e38e05004206a445a8a5088df3374237874f255235440098dbd1bba092c18f815524f608ac94d446f800e35440098dbd1bba092c18f831104b2152c29e894f1c0a11bc2328e19101a061c3b9801d14a20cbc52f89e71c0111be6a8824b14ca2ac42378da09563354453282251b42104470a4aaf8a7a151454e84ca930316ac43941658346059249bc15902aa055c49b802713012ab60c086ca948f2ab45238dc6952f36f454b8cc8955b06840d48da695470cbc5514aa9a59e2972553d28914ad2a9619880b095472a3c1ff4aa18a564d2c0584a9f8a960c7c2a7832306e6071c43d45518656) (ReplayFast.packedGroup 6 0x1514188801d007e133c01040418d2a2a1a01fca9d01c205540ac9309008e344c0208e191b2a0074737854b0a7a11940228545099a38fc4538395093e00fa023c04701ba01040c540dd9b1a01040aa81592612011c67f8033008a2944020801d008e38741928e08808f3594022844b008e1bac1d7801d0a7a0e5454e8124808f007418c8311000e00861538046803b0384020804502b2055406e930908fa00746c0802101be232c36640df81ba038400e80411b020084195815502b24c2423e80451b0a033e0058640803b00740aa815901ba4c2423e80e10a9614f4020846501be03c406780e903170cbc54e8e0081d303842a5853d0082119406e815502b24c2423e80df01e2033c6b2804513aa1efc54e8e01088e25141fd40cf9aca048c33180450656112c07486a30dd6154441c935d075e094c1278395092603b4157815302b2252c0ab89a7004e11ec6b280cf0e321c3414a40f19aca037c091815502b2037498480e10a9614f4020846502a638646898a9d150a252c0468ce481bf35940aa815901ba4c2423e80e1008201146938d3b0656112c00586eb075e1b343208d2a81bb01040228a5f01ba1dbc1cb801d01e2037c6948d31007616ac39040df81e2010452f80e1008a27543d380df1c52386472e83b50b5606e206fc0451aca010452f80f1006e1a8c9ae8a510ee603a44ea87a70f3214f42a783cd01c2152c232818b1bfa38242d5838901be26dc6ee418b9aca01140ac815302ae1b1c22581110e0e0adc36d802719a103c602080e11aca36546c08d831b16346c22585ab04e5037654e847d01ba103c0208a5f01c201146b280f11c3238046c08dfd088e0fe2078c0e11aca2a140208a5f008a1a8c3069289259e03c41fd86e1003a34aa078c3fb1c3d0376070854b0a7a01042328aaf01220c7c188801d04ba03c40c580dc8123178c202404186320c441718047054e01041b6809080830c6418882e3008e0a9c070831f064607240208017038d037607080451aca348c69d8d1b1a560cbc44740418ad60074188831f04ba153c19185d7002e1d7405380dd0082181469182610c65072618f832303920c44070825d0a9614f400b864b01722a7423042619aca29fc13040b9817218ea171c2e30eba0b8c332867d002a0c441918a0103a5199617180a71076157a32fc35f1b3a0e4205cc0b91ac9192e5238cd7198e068c664463b9aca054c0ab863a817302e405f80bd25fd02e66b2815302ae271405c8ac88c67152c18f865f0c6630bc5b0857f1c8d18ce2a5831f0cbe0c4429e867102a618cc57c8af70c2e3992319c54b063e197c6b28157017621ec50689b90afe393a302cd6502a6055c30289eb119d18166b2815302ae233c05f80bd135514ae2b7819288fb007407843cf954e1812171ca9d05c5038618f80e10ad60c642b3823d0a55038654e80e105c6177c0aa815926120c7c18883cf04b2152c29e83190a9e0c8c2af801d052e15cc1e881fb08be0e540e981cf03d219ec31e8a2f0cc1038618f8311079e09640228d650a9614f454e8a6105c60074999857308be062c6908d1b1a4e34ac0708d22879f15d454e847c831729e429e854f079e35940ab870b150202fc0c54045808a0c7c0aa831902ae2a820c5c0bb13fd03de54e8a6c808b05540ac9317008a03dc0c5801112b1062e07b89c319ed03de2b1831f02a6055418c83230622055c54e80f719fa26c431981c5031615b423e864b015d062e3bc840f0ac635942a5831f1a261974421818b19f518ce188831f153a0c6419180f7136235941b68cff06c205540ab895481ef2a742b18d650a9614f40068cd30c6615b407b847d06da24d4666845f0e6e111433287648c6700346698ccb1aca152c29e831f062209742308ce5088e093c3b240f78ef2103c54e856302a605540ab856d08fa02bc11580f6808b25dc0228d0d1aca152c29e831f02b2054c0aa831102ae2a74319825d08c2251a319ca9d0ad635942a5853d063e05640a981550622055c319847d0aea15cc12c845f128f19943b280bb0c62010c491493582ae0554058840f015e08ac54e823f19a6332c93d877325ca1ecc2d8463382ae055405780b1081e08ac54e800d02a603de53a80f709260a2c319476582b20554543804312bd19966b2815902a605540ab80bf0d2a010c383463399a62794665404592ee01143198779081e15ac6b2815302aa055c65a8cd7153a10d46698ccb19c21d946728737199a15cc23e80af0456199239bcd650a9614f41a1844508be254a319c15302ae18cc00d801f133d01164bb856b1aca0c7c18c83230622271c022873706622a744d88445088e33fc689857308fa012e1a8839114d9011602283310e6d01160ac815302aa012c49a804514a9012e0ac81530096010c4a349c7938e27a44a949c7938e27a618f831906460c4454e83550bf1271e0ac815302ae252c4d3801b196925de4bb80111387003c65a4977863e0c64191831119f225660068cc692ab18043ca92cf0162103c42b495382b2054c0aa894b008629623eec2550fb925461e88394807f3594222815902aa0e345518aab007e25da192c5a90aad03a66b2860d0df203a203dc0ed064a01ea074c12301d228b449b4945881e1cda441c49b1105250625080ec927f111455148a78a7a15144534937824628f436948cb875e)) (q (ReplayFast.packedGroup 6 0xe64027447385ee2632168c1c5067613e44b182d10d390e6e26f84730d6e1c8c1cd454f8e7a153c774473d8342068c79745f187f61cf42f849a7815e12ec1dd445f8a72151c22f499f806a282a4ccc39f00e519664cc8659083a0cfa42aca2312c216cc1f18854933b0cbc1fe43cf865e0f3a4cbc32b0aad00fe1de803e932708ec1b385bb143e183a4c3c563000d25de206840b12e311544b6c42100e5259e3b3877907d20eb24acc567000d25562ac855d0c1d254e1df83909297158c43345218a42021c297494987d60c624a3c5e3000d25162b38425067d24d619f814d8ab61022075c14d029603aa47bc39f0621239e354839091c306749a248cf89e601ca1a3c5ad076a0d1a377c1230dde031c465c717103922ce2a1823c9157144426748a7849e267244fc7c7016911861da803908c20d02131d2f70f4a098a373c031011a1b9c3514275857e09d244bc1df14a60112447c48d0cb921ee107831d061e043a433c5190631094e1b6856f0ac611642f0835f1526094c20644fd97e24aa427e4861951e0fea42ac18b066212ec1c945958b52297439c859488df103c23748438bc2102c20484ab08a201ca336c4270a4a156c1c9833f06620984203429589860a54336884306620d542034843873e0e8c19f841d00e611541e1835e907716b42508a0a8437086c04e4833849a253a40fc285038d18ce97e87bb0c6515961b285650f350d1615d83451005205e19e833f07c20c423fbc0b504ee0b2616480b48fcf075c2c640fd81f225bc07e41f183aa07c23d9c24d14f91e360ea83f283e307440e7829f053607c23b7c317063a08f2313c62724b11d962638a388ec3495411691728ebb458411692068137026c02e41f183e2011239bc3971415119e21384668e33109c4e6470da17a1164851470b93ae02c2383c5b901611aa608983e6879b144c0ec833b06820f8c2ad83cd0c9b102425580a88c330ebc51142d185a202da305c05f023d14162408a0e85c3141417086190d521d8432642c5858a182a380c4210e020d02025c32b00951c062ad89148db70ce42ad840a8d9b29ac40142c185821b1e15080448d2b0dc429642c5859e0b1233ec3150f9519ee1f4807280af0fb402b4665857e0bac022464b8936282a31dc6c5098e0a94060463384ae011414f81568c0b16cc14688aa8bf30e4405083928baf0e9407445cb86562a9c355448b883a123c245855b067d170612a844b01890b8e21282e28b7b12341f180728b6f469c11691868a9f467c0d5914e8a973b84775822d1da914f676f853d1df5151685d908d045a424a29ec22d1e7d14ee30e8ebc88fb17040d081ab230511a60d18ed688c30e5c254443b865a1c82218c45500e5001e213800684a7144c275841d04a601cc0508816880b157420443f9849649f497d80c6878307840f881cc87430f841b7833c86bb1774212800681bf158c19e83a901bd0d3618a827f13c50d1e24d86a4864700e41da8896800f001c204431fa5d20d32003c00712d90c6600389668623001c5154303800e264a173c0070a750b8e00389a8852b001c4cb428d800e261a13ac007074109ce00388e684c3001c4b8425d800e215212cc007103d094e00383c08393001c2de41b9800e11a20cbc00705cd062e003843082b3001c4334157800e172a0aac00711c1054e0038832828b001c4ee4143800e2522092c00714cd043e00388f681ef001c52040f5800e28fa078c007146503be003828c81d3001c5214053800e014a070c0070605037e003819681bb001c0a240cf800e050a057c007021d02a600380f48143001c054408b800e03ba039c00701410116003808a8043001c01f8021119900fe1cf83908043261c1ca401d8fce0ae2003c01d01ee00740a9815500e600743808d65007e001c022832b004202bc6e187c51bc902be01f8d65088a033a010c021003a1c046b2803f000e01141958a510ee60e5c057809701ba37944db8e3e81bb00743808d65150a033e022800701730cac06740af803a10ec3808045000e0cac52887f70ee6054c0aa80b9116602ba05ccde51c66390c71d85a90d161a7c11385c31b4a08ac0ea87d2812f159c065403f807e1ecc00e4021803a00843d9803e804300840098a9d000e01146b2832b0172124c04b80af02ba370a05cca75003902be6b28445000e01140ca8096804300740a98155004222cc01f4021868614f42a785b70041025e0038d651bca1114070404b80161e641a3403f800e011401f804b0316002c01f804b0f7e05540ab8a9d04ea3802025c01500420074380815502b24c2421b8d65063e054c2a783230622005c07c825901ba071c05c864b0ad605dc2eb81d50c0a012c2b9835d0c660e4453f8397012d012e18f8311002e09640ab832301ba071c05c864b0ad600743808155015e2a9402540dd8ac615bc1b680af86be0e3419e40478ad605da01fc01d00421c040aa81592612011418f831102ae037400a8007008e00fc070819501be340c04680af002e08ac12c88610fa903860228aa31bc9037e00e80210e02037400380451aca065412580171b85001e00e800714e90376010801d0e0205540ac93091aca0c7c18c8323062217e467f80dd113e001c3c6801304b230aa06ec0451c0206546ee4047808a332c0ca8cd2807f01145518d2a804303dc00ec53d0632) (ReplayFast.packedGroup 6 0x1a2c016890300da22b222dc4210f55037e465845501bd0bbe013887e81bf0db406f42e78b4a0eb20a1c143065e0cb41739228857f0afc48988ef0b0222f215fc2bf116e15f445c42bf8b0615fc47641438bc612b40a14283850601b443c85e910f90a0e45485e9115909de1b4833e84c30a0c3fd414392b2115422c85e304c20bbc20082770ce20c2c18682bf028608f215fc95904ee115422c867104c20c342f182ef0802113c44f427784c2178c4ac845508b20bbc22d86810a562564227843704c20b9c22c84010286217c22a807306d2282413b87c7098a02d41b48a090bc60afc08f870684ef0cb418e83150ba207a42f785eb04ee09fc00b8665216a48dc423919704aa2302332c32d116223148b8914d211a199476d48c5918a075c91f919909ca42da462cf671f8613947c948b1918a231c2bf88b08bdf0cb492045eb865a17ac2f788470c8e48fc8b881d71f85211e918916d03ae3eea2f7c90711a617bc48c445b84c2178c4ac845508b20bbc227807312b210041b482d085cf25641308a6705ce178c22a845909820bbe4b282ef108d0b9e4ac8a67002a116c01f845304c20b9c536832f24ae4954323924a88b7256453382e7065e00fc22d80730a32147436288a920b24314091912688b70cbc4ac803f04c2299c1738a6d08a6495c21b848108fe1de41979255249643148b984e5002e4672229c45b08a529b62b7836d0ac6250a173c03f090601cc28882e694cf0e8c2804a6186560cbc9024a558682051419f445f8152117c19d495992b20cbc1958a0f837248124acc32b065a47e217cc2f903a5232e196832f245121561b681c484c309842ed89588d1329ac0e9445d8ace2152130c32d065e0cac52a91f30ace2154196832b065e29548f981c504c207142ed8a55065a0cac19791f3014e3eb434488cb08ba089450783908d130cac1978567240600142a98481090611fc19c860912aa1de41cb868904561f9c8b04a5f865a0cbc1ca922894b315bc41149998746266252ac0a706a60712258c39109620e4a529c39107260ef442b49158bc612b625689149197144428c838e81b7036c19c40c5818a232c3114a4fa45a11548fe42b985721fac2e54a478ad6251a521c56b000d10ee2d5843a948317840034a3f888a1dfa4fac00f13e9284678085a91df1271e08d82fe85bf02dc16f80b090e7103c27e4857896a271a41ac171072919960d484d88b1306a42c442df85020b7a0d9c1b3036a0112059c27f050a02ca326c6010fd6215a273c4430dc10f2e2d58fbe83f3260441a887283e7156c0fc83cb03e6193420541f98ab628420f9c4e7090e01ca029c1f303f2014c33281d0947b00ec01c8f48947316b42fd46e5931e1b943f04a33865a00e45284a2f91220fca516c039076a24da069c3b501a528ae221864088c3109c2304a1f898e03fa50ec5ad24cd28363a2875108e127d64fa879694130ea419d4485890a05c2167c2cf14d51ebe02b80888c43191c3d78620940f09343824a0389ce121c500c3c700e50c1e12683068eb31c54972872b0eb11bbe22386ee8bdb2ab401745eb940217ac5dd85ef178917ae2f685eb177928065d58ba90bd22e9a4ffc00f002239ea4fccff9007640624f5c5a924cd27a64f491d5094247024f4c49d093e472a4f2c4470e65038e01d80e28da3191c223824f0da220824eec3ab06751f8e01987e281b3093406c472f8b561cba4ebc447049e031a4eac98f04f61d12348c5c70d21036606c87ec934b093435a494d865a16ac2fd47e383ae1f8a2d1c49b134902ae2b580ab046a1f2c19f459d8b4625342ce4943928616724e6c31d062a07a418047078e0e02da4e3c4ab00e51b5e116898e82530d940d486d702511ad600786b48f5314643d4498f835625060078168926f0cac5394927806e24da3e1c32b131d10be21787c29017202c493454f82c2153a41dc03b10751b9e00686e6912f078c44b464b8b5a192a474c32d12811dae19688e8857b0cbc3b5410d857a04324e2c32b1521252e1d0894a81d700ec075482b807620aa068c23501a109ce2b582729387130c33643a18ac60e824c0c375130119462b0865086ef0cb41bb437986560de2224c32d08910b6e19682da84bb095c12e43f187e2028a430c32f10c1117e22f828c93574a244d5834a937343fc12590f09363120c03949aba4fe4d74062802b030d26a60eb879691070cbc2d48399006a220a4d2caa907fd26361da923a923f1a5c48f497f87c20f44229c45300e524864908ea092c706a48bb420787d20712086c20709d20432493d079049a421a490c1a1203d247e17c82eb0d010bbe28d82ee8e771a1428a86808c6312ec1ca420b84161cea0b8c4ed0a2201ca05fc171124e247c03a89208083010431880bf017a25fa374c32f0dd112c628984b1077a01ca407c57308b20d7a3c3c22d03ae1a7c008878681ef12e403940f581d20e7c1d180f701ea0e52383c707081112262b985e108b2279c17a84890956203a244c3c3077a01cc24488428d730fac4d2440d8bc21032359c341067a0f8c18842b386ca281c4cb425189121a52122c56b0c21016e089805a840715bc1b685630b3a12245494093801e06a41b284450c02169c3c88251048a060495d86b9005a1e6c0b485890406024c15986b28e470f0c1de8311102e03bc1a046b783ae))) (q (q (ReplayFast.packedGroup 6 0xe341f0818f074a03bc4cc8017043a09943bc852d065e492c0e1809f065e3c948ce8fcb20b202340d4885a84cb0f0c47b421f9236243430e88e2843b10742034219882a1c443e641c1824622b20c7c39f0746009c054814507290636013848106e605c6013810f866212041a9834f021e11542f78072821f009c1a7814514bd03160a583b8804f01bc196832f021e11fc2798073004e05c41d280c512e2005c2299225232a48b485982550b9e0afc4ec88df11ae160445a40c5865a0cbc19591f3128a115c27a4027821e13cc23f80730a360cdc433828d072e01bc0a18437031a25c400b856f00ce114c50a85c5043e1914010832d065e154c9179227232a3c4c91690b304aa0314311802705de205433385be831b043c196832f065605c41d2842723e505c608784f3066e219c14683950759043e296810f02e226141dd88cb0816156c18c4171831a005c087877902860cb4197843707560cfc229855b0ace05c4205916b244a4654916922b216618a426c41718a2213242278170831b043c196832f065647cc19f855b0ace102c27a845102e1043e08783a5074606341ca84c3090a1c2a0c6c52d021e20d4241806f065e173c15f924a821f1de4197832b021e06340c7835b22c1063e28c89990906063c1d2839700de07041ad832f065600142a98fad2402075c15f85c504320c9c4618583118d0706241806f065e0cac13283592409063e197832b06b6480a0c6c1c5065a043c195832f23e60d649138143245e1de48b5851900de48ac345818d00e610642418265117e23c448c8583244906361cb832d065e00142a984fb07563ee40eb86790b19043e28c810f05be105a087c51900e6113c228810f12960cfc2b384f4821f14641c6835480df01bc10e810f0a3206340c781c107460e34054835588160b7e2ad8816838308740878519031a063c037833b090202a442b8700831f11fc4b6418d821e0f8c1f0833b021e0f84037821d08020e4a087c14300de087416f848108fe0e540c78a230ac6130c3bc89cd021e083c0c681c0821f043c0e789df061e07a20c7c21d00de0b7c2a3848108fe0e5420184c30ef2050c302855f06aa070c0c789cd12e6043a1aac2df08fe01bc10e854709020e5420184c30c0a1de40a18a99139a06fc187820f021d0b7e03782df073e20d2013c871004e23aa177c2ef11e50b7e1c8806e8507113c22a8999050611542278999077a0d3c4b888570db50a0e01f8857071d0876037828301ea00fc10e82df07220e5400b81710406070a16fc28300de1c8c141806f01ea158c23942c786d204b2141c06f01ea0cac19790a508c6480c037819d22c20a0c8da82d11f5a1e1c1639207044a4802168c5ff074a288c22f8392858f0cbc19587810f0e1cfc903927f0ace032c134919085070cac1979161033a001414581d103a607540f581670e7e49fc0c2818d232109fe82c808d1e4904de12f80df8d162392052c827105a0e42037c8cb00de113c228847f09021a54168406f919601bc21080df067e01bc46580a508420d4c1a785ef119601bc210834101bf0294465806f084215042ac855b12ee13c406f834f05bd037e03788cb0ab6105c210833a814b232c03784210a8214d42e88143065a0cac8ff91f71e06119409b85e1014a29042b38563081647ec06f83730a4e1a2c282406f8ba201bc465832d065e0cac1aa801521460a0c13f856b0ef21d9c1d491b3026e0dcc22b8a4f036e093c8c7818902da02d213fc8cb06aa174416380b504fe0b22163c56714aa0cd2141c32d0656232c0378355002a428c8fb85d102863eac4b3915f03ae19942328283065a0cac7d591f712ce457c0eb91ff083247ec34588c9042a07a416380b48ccb0cb4197832b000a115c2888a4f066a46cc46c91fa8bd715ac52045d1850a285a1dcc32d06560ee2037c8cb084e01ba282c88b004e23c2256c32d02863c7c78b868b1e3a217c2568f1480df232c0378455089e17441b6850506d20d4c03985eb0bdf13ec16f45eb80de17441b688cb08aa113c1b4807306a614141a0855b0816164e27882de89df159c2ee859309de0cd22e8c5d100dd17a691c92310d1648d22e8c7790a5a11ce00b81c284370eec424406f86aa0cb4195806f1f5640e48fb814323fe232c781821b011a11cc43e868b0aff0b8c8fd44739196050c17180df0832156c27c834087e3023443e4355884e232a141c5671481037e196832b23ee47fc8fd868b10fa149c205406f9196050c196832b01be116422b845123fe47dc81c835523f61a2c21381370a821064037413780e6116c3d085ea80df2424504836f0a0a0fc409b890310fa0a0c037847311a10d562b3842511f6116c33d833e81bf037c465832d06563c0c1aa85e881bf232c06f857f0ba217a22f5c42113b917a62278455084e0ca450480728ba3037c1aa857f9196050c196832b23fe47dc8fe91f505a212041b98541075223ec42f91fb083215fa168c2d1119513d6195832d23ea47f48fb814323fe217c8fd868b0c8e2464293841909ea13e436d42d186560cb48fa91fd23ee050c8ff8427038a0b4442f91fb0aff1a2c256c6471231037e465819d065a0cac06f91fd0ac6116c46e832b065a06c481c8143086e0d841b787a900e6144428e90a3084e0cb419591f723fe00148d9824f066a13f420c91fb0de2) (ReplayFast.packedGroup 6 0x3c116824f0896208445385290eda00ac226432b845a1ad218fc00505b10c6627884ce8607178414b42f388b211542278567084a13bc13b807285bf116413842cb86da2372162c00f0d7d0afe2b08532851b111483b427f800a16ac52e427d87c2233a132d05f24660ed49054261849a092c85e421f8a2226c210ec5ad0936267a10cc00508f1083e778824b1d5d07ce125831f030d07664188996838340241da91208363126c25090fc831f17842058303081905065498397081e0e243cf8a36800b0504196832b000a47e20c6c63904fa190a002c18d000a01d20c6c141119505c695d8151a5e211c20a4c567085616ca0a0c14106560cbc90280050722052400283510675053610781c6829300141c883c3077a0c420a2c31703f5050e2f08843096a102a0a0c005072612ac09bc0a90721043e14982268153033c21380a90675042619d834107c607ca07bc3bf1401037e243837280eb033c03a842708aa0cec1a08369069e0d4c2ad89770b2601ca067c427029a0d02062c07514a502ee2fc833c812312ac3804075883a0dac19d406f84aa29f2013c56b0b4900262b58746800b0314196832f24520024002802707d20db40c68074804f009c0028091018a0cb404f806f08b205c41d483eb07da019c067904f1f82217c05d40cf8ace109413b40bba46a3c6c0468264804f0014004802700ea027a013c06f004d01d610383e906620dac07b8406804f179c00280c5065a050c22c8171004e0fa41f5806710be0afc2f4406d840e101c20484b90ab609dc4e78072804f179c00280c508b205c42a083e907d60fb420c88f100ce21f40c784ac800b0314196832b23660314195832d004e01bc002833523f601b4062832d065608ac116934522bd01b6062832b065a009c0a191ff0012001419a91fb23ee1a2c06f80d5065e109c29285e1058a47f448888d51206242426b82610a06246425286490431009e1778005818a0cb419591b3018a0cb4195857f018a0cac1968009098a47fc1cb80050aa601b40a2840123ee009c3bc868b0752457c7d5822d0fcd01b6036832b018a0cb421384090bc247f412790a280db01d403685e10f0901d6062832d065600140a2840123ee009c3bc83a922be3eac0eb878b038a47ea036c0c5065a0cac8fe8009098a01b40a4809f00120cb4062832b04e247ec25c8091015e06c424691f50c8e0bcc10f406d865a0314195800904e247ec25c809103b240e4036809f015e06c4246848f23ea01d432380ba80db0cb4062832b2145002604880c5065a0cac0679039221601b4084833323660bbc4a38a41092647fc8fe829321460024091824f0db90426036809f884e24d2036c0c5065a024419580cf2072050c06f91f723fe027c01385410a720fb42678335083247ec345887d120601b40a088ac813f031419580cf065a050c8ff91f72216024481c83e909020514781833523f61a2c08483ab09f23eac04f83f082130cac196814323fe47dc8fd868b00e6106428e88ad0246428a067c0cf02120fa4087410981220314067814108b201bc0a1832d004e15041f58067128a217c20c82bf2092446c85a85e90381037e04880c507c21ea401340cf818a033c177842709da144c08440bb81762432067c0cf084e0e3203ac091110e22040a8807510a6052c44240cf919a005c1b08331018a09c420485e1065a490c19692331e32471c92087b3233502ee05d88a881230314196832f0656024400a91f28123109c06f8935018a0cac00a832d01be0fa410e8371012247fc85191b323ee0bbc00982e30812463c8fd85270bc2092c09b4091819e024210ec0c506560cb400a80df043a09c48fd421d802a0314196832b23ea0d848d980df065a0cac00984091e06463c2f087b323f908462ae895506b21822103c4ed0519037e06f80c5065a471a06fc01502860314196832f065647dc8ff8427040e009c10e801305c614d422b918f04be47ec20c8a4f049a037a103c207018a0cb4195854107d20fb41088f02843b0514240840b0bc21192108c32b065a050c8ff806f23ee47ec20c868b10fa23c40c7c029117d0546440806d110d052e1f68210818b08741d2839f06aa031400a8395013e052c21689990a2e12f41978fcb20b2449c862827f05bd052e20e885681df04c430982cb0fa503161aa818f043a03bc29b84ff073e0cbc46685cf074a0e541ad85150a2e12ec5228267002a0e3c1e2814b0c2a15cc32f85d9018a415c82e868b20b5031635d83b902a221ac434887510b2138423583d30189054635d832f0656054418c88ff11f20f7c270846b0f79052e197814b20b10f16197887d04fe3f2a0a5c3b9029623e418c886a82970ee4270846b02950c660a8806d113a2294270846b06310ee643788fd00da22820a5c14b11fe21a40a883b882970f1443a885902960c621e2c15100da22941dcc32f24ae0c6447e861d0c2e236c4ec890086331aec1e98318871f2474485890f120a245c457887f0d7a11ac27083df01890e361af8559067d03be4cc80ef06be15644e7435b896a03bc202835e86b30b2c3094355831e087453087ff07460e7c1d282ef084e215c245870a864f123c38543198a1a0ee210ec18f065e0cac1c6821d240a0bbe213840685bf048c42c428d89e6101a132c87510ca15f443c425184a229b210ec3c50786)) (q (ReplayFast.packedGroup 6 0x17dc87480a7020e447488185810a2a004c2bf85ef005608b401c84fb1da23aa43688ec68a2b440c05380130bde08b42e785ab005600e42fd8515227d17ee0078eca805740247ee8ffd00563a3a2e7c5ef045a158c2e790091da200e400784d703db07b424245cf8b9e3ffc0fe8ffc8b9f00e420b85cf04c644322f7d143225244548038ecf088617ea2c0d11d020e17dc88185e31426064c00985810b5644443e7912f2276400c1da86d52101160688e810721d217dc88180130bc6064c053857f0b4608b42c085ee8bff00e427d4581845a113418f85c7049e16022bfd1350afe443a2fdc00f056d17de00b81068bdf402401c84fb1da1168e42885a287db11141f643878ace10d40e2834106c20e5c1c3412f825e1a922f6c443154516562ca83fe8bd327f437445d1888e27ba2e7c3e3001e07f476245c5904208b4754898f20fd16fe00783e28b47105c13d8ece864711141914595a59e10aa2c9d11d2012070401c838a8b1b07542054585881a1dca2c1c03907c5160636b8ea88aff44cc83f90ff00563b222abc22d0aad158601c827a8aaf00e427042bf8bba0afa28ad1030a2a420a2a0c541132d145612784e0825f124c2924107a1ea018e88e806321d2090420a927f220609a48414063820e018c88e90e5226643fc897822d0b560c7c4dc907e820f041c2b3812e8317062c3044503893628fa1c7c49305c90c662f084270a4a1024383845706310cae36b85c7089909062d5913684634a2420a419f85e611642f08095081210744e9808f8a2a0632031c5570ac6041c88e874d0afe0894195838f0ac216b44ce83d508561b3c20792a9259e27bc2358581045a0ad420987ed051e0a44120808f087e018c1cb834080c716b44ce92bb0936192c0318001076205a40d0819f198a3304118408f88564aa43f6822d0ac615ec6bf8ec52222023c2814581a22a1114842438b87161e8c237456186560e3c8a2822d11320c7c1259088871f442487d85ad1d86003c1be907a865715842c0824b071e45141958ed28b030e3c884457f8aae4474083874d21de0e3c146d0e121ce0c94972828d13dd15861c790888aaf041c18191268aab06844a045538b5a0f8a2a4c24b06b50d1e01c83468a8300e43604533881a1d42296c22b0a9114a62d58527882a226c1fe451d898607b428e4005800a28e228ec00513e9146e00285ec8a1f00145464505800a1882281c0050fc913fe00287e281af001406b44fb800a275227ac00514f513ce002862c848b001412244ef800a1652276c0050dcd138600287d480f7001403d4325800a0c9226cc005124d135e002882882df00140b744cf800a1ee2076c00501d90576002815c82bf00140af437f800a0dfa262c0050fad0c260028308898700143e244ad800a1842255c0051071056e002815a894b00143e04487800a1a6a242c0050b090aa600282a8809300140244481800a20f223fc0050c6d0b5e00282d684f7001413d4479800a1a8a239c0050d9511be00286d288bf0014306444d800a17ea215c00514b90ff600283fc8843001452d4417800a155a20ac00514ad10360028a5080170014005440b800a28d2202c0050f050f8e0028720871f0f541c6c40f1525041e87a838f020e43b488e838d1da10f862078134871b441c8a385ad10160d6a158c435045d090e00281a1001e090a083c38f223a43a4083838d11320ac400285fb0e563b3c2698ec285630f8c158438da23a0f8488e84051d923b4c1c68ec2880b447420285ad07c60d6a202d11d2212093444c835a87c321541f0840b08861012205c0050b5a168a202cec50b5a07141b0835b0b96093487d43e1a2323b4c88481a10c6a0b661b081c482e31e440b8879882a3171c0a84107a1d20e3c16c83e1223a22640028a5724fe0f8c08380050bf61cac87f87ed22650ac615885ad06b50f861c790e905b24474171912d224643f41c6c5ad03460e3216cc005223a0f84202912d225243f42d682d8880b001488e84051da628e43958ec31d9e20847544405800a068400788dd084e0d841588a390dea171c017882f02d10ac600781a122120ac48a243e1a23a0efc89690fd0b5a0f82144c24d040706a4119406780ce0a24101884c878b1094138833509de22aa1dfc5dd130d0e3e874838f077e44d40539143220e1bb484343bf871e43a488e80a7080a068c1df80d9078910168998005225e43fc2d582d8877f44cc89c83bf22090e3e874838f1046450c7689107045a0b1484343ab800a2a521c7d0e9223a208c1c783ab0342036488085ab08050eae76583ab1d850e3e89c8ecf220a16ac1c74403800a143a200c22d13490fc62b1894685e70bcc13843ed9112265a15ac00505690f8e126825520f50dee1bd89c88563093415843ab849a0eac13f43e1849a08cc0d08ec687bf001416cc22d049a0b621e9c24d0b5608ca1e2d0ff220241ec0d185ab04aa08ca1dfc24d0b560ef60d182328773093411681a30a510eae95487ec871f06841c6c24d04650d6e0d082328573103c27e879483fb110c15c408f8d16089c1ad85f3051e07f4047435b800a01243458397100217da1acc56b0bb208ec21a865113250d56222824b0b4d0d4e11682c4869f11142d3432f8ad61d04197433388860d9436c87e0865f15ac2aa846f0d5508ce0028232865b0934448884a8057) (q (ReplayFast.packedGroup 6 0xb3c1fa8f5d04960b44398878d1ef50fd616783f51fba0b441258a2f20010fd6167803106460b440ae907e85a3094425842cf9eee3ff40088031077e07b41919117222a0894887417182e205663f883a3098e200c15d81cb02b105c60a4910282b30b3c31d414987ea126426b81970a6e151c29f817101be0e9400a8a2302b205241888393075e0214359833b09260b442ad8361091e16f405a87f70c7e08ac0e9828b044e1db43b9928925ca0d241ff908b088e45a22c4c3650b1113ee126830889af135c0b880df0b2213ec7af459181be164c0b884d70e96164226bc49901be00548b34499893205c426b80df0e263f7a26bc49909ae05c22f4c1d303a208340fd830b0d11135e06f84d7211d12660b8849901be03948b3449981be12647c58593801a3b7a24cc0df09320574847459181be423a280c5732665126601980371e950cf64cb82b1a5ca4bdc221849882e3456c06fc1b90b260ac42f481970b22037c19e8501074a288c21683af06760d840b845019e423acc0a486ed1e4d065e2808391072a12ec0cb4501878e03dc0cb85008bdf431c11290c88b2716440dc91d08b230ac406f85e90b2616441d28a2312a60ebc1e3831106760d8475c817182e20d222f4c0df0b9f0d0c2e2c17d0031164e1d28a2307260ebc24987e9213516463a5824b088a1904978872b030e058c93d42b1856216440dc8fca8b230ac406f8fa50b223f342518f688b23158c2c98a631fb113ee12584450e121d6432042b181be00cc27d801103720c8c20687450b2207b41df87290562057486042b18562298c92d44fb8066004406f832309f647643a590cc8b47075c24241c99f8e178c0e444a3888a128c1344593940e4bdc97281268b23473c4d48ef489f700cc008826d145613ec3a581ed0b0300442b18a6321b60ac621a82b1038a1a541b089a70eee24da0f6c40d0ee608b40f6869e89f700cc008826d145610343a2856314c6478c4d48efe89af1114091866a898310343a241c99f8e1304292412792761fac35540df81be049c072c0e50391049e06f8015024e037c258c3c3133212c2093c0df024e135c27ac011001e3a1a26bc25109ae20dc252432d83420cb226bc037025e27c43b984f50ae6029c39e8f2f23b2498c28784d704421fb227ad1d904824992128c54704a1129619189f1141a3a721f0c33b09260f82072c3a506d610b419d40218ac62a4c391802081bf037c0728011001e39f477880a7074a288c786839309761acc2b18f0707071bb475740e581aa13d427d84a505f60e9451191bb0a02254c1f383c7010a01fc07b83110c16074c905833b03aa0a2c191848f01ca0e0a2bbc3a5144616cc4b089531405129627a84a489f713d406f8127014e15dc27d457f845a0eaa2bbc577006e40f481386ed1fc915de19189f1214e1d4c8db44fba08604bc90644f589f6028419ec3a50ac613d2050c3a514460e4c2b180a1067913ee40680df10463ec490c921b237648440eb8a4a81bf037c27d851580223ec2281c24b061112967d8920b242200cc0eb84a489f7037c7d880332376057485544f592a60e4c280833d09760dc403941598ab216442d98a230206280a06fc55901be05642ac85910b66288c1d08a0282b315640ac4241806e0efa0acc591074a17e2093c1270372283c2b7815904821186008800f1d0109067e5824124950f0e1e1863082b315640ac40df8b2216cc08180de877f1034503424180660c8a093c127104606e4902801524aa416401b91d1045a0eac7924127824e283c00a81b920b204bc0078f24825f00dc19141278372492a083c1c1005644740938107224e090420a9289070e43d42ba913f088604ba1c3d0f50aee444a191c40d0d310a3601a8f7e84f706844df41c1805615742ac8006824f049c898412f8fc23b32093c02b0ae243d4083d0e9223a09042018ecc81a706844e0402b820e004c069802b223a226420b812f2009034e2fb80d30056070488e40d3820e034c009802b002e178488e8899082e4bdc889900500720ed437081270d490706877828d21c5034e0158107223a034c2fb8322825f00e413d8ecc81a7041c015910301a6004c2fb911d070e04bc88b9135201207047688039001e1f0a097d11d11320f140974387a1de43b48708ff720ee16b401c83b5049e0e1c27a412f8b460ff421592bb25521712069c02b223a17dc09783bf01a613ec88e9117228e44ac76885ad0936003c2c943bf825e00ac88e8503077e451c8048ed10b5a00e42df43bf8a0604bc2fb91030056158c1df911d113210ac954846120fa208488a446188c24012281c12f0bee158c015911d21de43847fb85ad08c10c8e00984fb222e451c843912b0646402227dc89909f641f42f4910c89eb43b4870907721ca43ac22584f489f722648a091272106140c80240d3a1de43b48708ff701a6438a097c013020d00ae083802b0bbe0a5c00985f721d2029c88e8515025e13ec2d585fb210244941bf911089f744742d1822d0afe00e42c083b50b9e13ec76383cf1d51173e116858122460f3c83f412f820e00ac88e85f70026177c14b851521d2029c09785ab0bf63b2c897900322220d94516412fa23a168c116857f007216041da8039025d160688784fb1d8915fe800832b1d1d145687d8ffb21fe44042d58415251229bc1b28ec28057) (ReplayFast.packedGroup 6 0x10ec4f88a0d1df114ce849856314c63bcc8e481a10fb61f72297c9f114190ade22282b689cb068c1258232855b16ac1e742998ac6298c78741db855a076c38d8298821b298c7a0405188e61bdc00587f90b560e640eb85c3090a0144116810c85ef0a9440181dd0efa12fc297400780b2001c083817d054a200c15d85e9041a07ec17b877c89af0a944018845057508c611884e682c7058c18f43838d0e26fa003c5cf000d04be22584e481c33a8c06c8ea4818f16ac4cb400781c2031c2f180590706003c26b85330a7a00ec00384670ace04ba29ecfe7209240a437682e3209d14ce063805901c20e0c2c884d7a07200ec00783e30b5640fa1c1c0e1018e0e0c0088e97067239ca1c1c0e1018e016474c8e97007616442fa8e8d08fe3a52097c383025e103423f87730346104483043839fc63fac7f983b91fe104be81a902d1fc6068c29989be81c3031c2f18059025e003c0708383084e14942048493086e1dfc1cdc5ab1e6d0e0e2f18ef3000e261c2b3839a81c304bc00780c70bc60fc4003856701ba3c1c78683831de103762f180070ace109c07080dd075211c44ff4339884e03841d480dc825f00dc063805900161e6409783f106721b84537843706c2027a1d5c1ed1e7104be0978037018e164c2de83ab0b0211e493f81a1138210343a2845f2552135c13486d707c616ac93684590a79135e9328459219a09c42089262875711e493f81a11382016426b83ab045a17dc134870d04e215122fbd23705be48d226bc05909ad16f601b847924fe3cbc1348eb88b270fc4063412f818e0fc409791d88b23178c295458fa5e21cac1834581806e11e493f858104d2482a2c0c12f214d14f613890d489af428c13491f485cb124c03d4171862e1dbc4f140c7818e0b940b8433b88860f5c39942e5801e3a82063c171001e01640be80c705ca3c4c19d801886af093411985ab1e450cee759824b06763c843768f27014e0d5c0e2433b94b23c9c116833b1e45134e2d59250894b048c3644499929a480a19dc5ab063d0b968e880c78676031c24e8499093a0b9486744a386c2071478d40c78676128c02c90b90246111412583f9018e07ac9ae81d30eda2022251c059238d12661da87e888e3003c0088e831cea1bb4744443f8ef601121ebc7bf0e561edc93f89c102c626ba1e9c5ab059d0e6e78a8f1b0dda3ac219dc171001e0cec1cd83d307ae15cc0538f2f1df63cfc3768eb887af482c8dd90ab04d24bc44a6921087a7003c1cd833b02fa3d042a78efb07a63cda1cdc00f00b23c6219dc00f0ac6298c7858a9314b23d0477d840f1d7214f43c74263872e206a0cbc263082d05c60b88059032e48a443b833a86ef25348e7433b84da25349284339881a11c20cbc17100b2065c19c850700760de219cd0290e963f9a0cbc171006e19a422f87a70df20ce424c82b7076a28b424e80eb032e10fc397838506ee0f5c01b833b1cae0e6a24cc6a700b211c634c9232867301640b880370cd21e9c23883b5145a12740cb8361070a0e5c1bb840f0ac60ce2238d1c7058b1d2c85c4197893a1f220b8c05902e221dc0cb903b058a0c8c82a42c590ee296482d902b0afe3a6a0cbc05902e221dc1628059032e28cc09787510ee648048e681ed060e493c2b9872926650b1643b82c508e229645198a0d1dea07b47934471a36a07b451992070ea21dcc2ed8307052e4822162d1f3238229640f6922a832f0c8c912417180b205c40cb82c500761292162d04901c60c8a0cbc17100b20b140cb9040871b07b482142c5a0722964814904f1d3208b41628fe682e3016401b89f102e204bc919847124b905c602c838d032e05c2238c5ab082d05c62b7803713e21dcc02c856326664cbc5068170871b00dc4f887510e8a158c8fc82db081e0d041cb84490b5611c4784433b829227c434c925c832f0e3416d41719de63c6c2698f1c81a746f490f80d31e1905261cc85ab089103ee01d80370fbd01660dc805881bf00343e14087801a02341b281a900bf2174239405980b2017c8b94059810e03ec26387f10d8a01640ac40878372017c06f808702fa0524893408782b2037c02f808703723de47ff8011006207b41df8323225244ac112912281f7037c02f81b9224d021e06f910280bf05c402f87f10d8a131c0cb8059854a200c15d808700b203ea0cbc17d02931fc41d384c7054a200c0e585fd03f501fe3f8876500b20aea02fc49902e205241d28a2307260ebc25d84a309ae065c359842d0ac60cec03f8361091e017c1a480b503aa1e4411592bb0f2e059476444d7829205c42e784a381ca444a0b8c15902e212660a490e887eb191431e43f384961904382871725e24bdc33f417182b205c2167c31f02c608ca0b8c14902e20fd4008817102920b3c2ef829707e6075c88184990342212c125908289333b242518ea887e744bc88084a321010b3e1678a0d056244fa167cec307023b420b8c171002a05247bb8011222241f40eb90fb04960fcc3c58789221e445411585631046176c0e284350b1e183a0b8c159059e05c40a483f59eea0e047bf85df052e3dec2518f5c859f0564167817102920fd4018900487eb0044191815d20fe00440f6815d07021602167c159002205c40a48ffb0062002c19190ff0ac6298c515910682e305240b88159059e00440078e76859f))))) (q (q (q (ReplayFast.packedGroup 6 0x17742f382771fde113408b817d06ea092c1f184db06b60c7c01a8063045639cc21489da8573045c15c857b00720dfc1a283e285730f940d185dd0bce160c13bc5ab0ee2157a0d1c11704ee15cc2b781a31126113497883b9206a40b415c900c877300140d1c2770ae615bc08b83b907be0f7480892f10b8e045c0d18169045a270483a43dfa0c6403c8308a1d07bd0ee62b983e50772160c1f8c5ad23010ee601c83e30b5a49e41dc927687cb15bc50e858287bb1134162c5ad20e50ae641f8fe284ef09dc15c909b022e0dd40fc83fd2576160c7f58ff107ba3f7a15cc25304ee426c1ba811703f209dc2c1837503f23fcc7ef824d06b63a32128c2c500ce094415c88cc87af16ac2d69272868b16ac2d690d284ef0d1413b437f80720f8c51985ab0b5a1d441bf826924c109de1eb811704ee092c12a915d23ba14a48f14277822e0f5c1f283d3007209da1f2c37504ee00e41ec8233089a17d42c7900c84ef05f413b815d0b5a08cc23e84691ded0ae61f282b887af0db4162825100ce24f41af83eb05710f4e81a90751d4a0d4c809427786fe10ec13b437f887645ea13bd1e524e215fc79e40dd884e01d406e89cf04ee10c4036437b849e12aa08bc017022d001601c800b087600120a6c039087600e40a64005800a47920a6c00b000a49ba08bc3d3029a17ac08b414d86f6409480b81170b5a0b2c2b59023000a0f8c395803506fe26dc7a6828b001227dc518814c822f045c1e9c37b07a6002c4a6901c87a70dd438c89f886f700e41bd4117868a46842d581170b063f8208bd1a10b56045c2c19022822f0f4c2f385dd04e210a421b8117082e093c16b8a33063e19143ba879c87a70f4c08bd017022e46321e9c24f07a645448128557235d0f4e12785ad000a105c3958a3320161fb4810437f80723f821bdc43b2341037629f80dc810f00c404342118ab208421abc51912fd0b8613582e0869b0a141a640678ade019a06dc39f01b503be27c80ee868b178423340918746024219dc03514790c8e2d6882a852b0a54514400782c2001a15ac569132504ce11683fd02660ad2190c03903d90b16129856f05c6019c22a836d0ac6252449e42b98ade019c5368827063a197213dc5ad2355045e01c855281bb045c19040d380e612bc20384f701f9024e2d581f2800f01640698007001e024c78a8093000e003c06e80d30645039e0898435038a02dc05882370f95024e003800f01ba024c75c800f0dda0b8c79f4093800e003c0498f24800f001c069805901ce024c91280dd128e159c85a824b0b79039e073871901ce001c04980d30576200c0ea81eb0f5a3c82073c00701a6433406980dd00b2041c01d817d0a9e11fa003c05901ce09ec15c80070bc61a443cc83451d61001e13d80e7000e016400a90a2857309ec073809300b242ca073c0e701bb14f415c80dd06760b142f1869925ee0d164ba87e0858b0cec02c827b1de50ae604982b9001e3bd215cc0d30126473402c827b2381037616280d30572003c06e8ef08573001c00a82b900b209ec8d942c58126001c00a91b48573034c8db8015000d083e24e81f3826a2014505409381260ae410782c5034609ec0078eb90496111413481f304650b1615c809301a60b1400783239d6a092c1e98f2c858b083c15c809301a6058c866420f8572001c04982c5001e005410782cf0b563c22162c2c504f60ae2162c00701a6005490542b981260164191835703460b1400782b8858b024c191835700b20d14162810686af0c8c04980d300b23c540078a0d25ee42d4125860105b216f2191c00700b20c8c00785448647016400380d301260c8c00a80e721450c8e00a91f485733ac412584450dda128c2d341f383e60dec3a8427b80b20c8a049c53d000e0ae4069805904f6024c19d832386460d1401d81068677034c8ec409380ca377c6f18093238509ee069803d04f600d420683230e8a3bdc4d491d681273bcc049832d802a46ca183c449100a0b6a15cc307065a0ae4756432d80b2424a183c0d3212d09ee4ff80d300b2470c7ce827b1de50ae60078059068a041c01d852e84f701641a28107006614ba136c24b059d07be38e81ee81a7001c06982a510060aec38c81eb03aa09b413d82b901021df418387ad1d723a1c0088162860f1eb479242b9800e034c15d81d5100607ac00a87ad1e1509ee0698803057607540f580590b2509b606982bb03aa200c0f587ad1df5058e1bf837c81a70164069826d07e2003c2b18a631e263bd4794824d1e4616ac0b1835684db0fc40698059020e158c531826d007610343a8877304f607b41838f290a3a17ba13dcef523a609ec84a426da38248b41968f12821b16ac90840d380b2041c003853301a6003c136856305720cec08642b9802a003c757829907ae2792136c0d30a6601640038563001e15145318f1d1d620f5c126844312760ae409340d38a660164083858104da127401d80d30bda158c53181ed24e9034e003803b0ac627c43a8801503da298c069426d80b2041c2c0849d0076158c2e1826d0bda2534936856d265d170e02c81070b0214cc01d8563001627c43a8877314b2298c183894d242916f639881d50f16212c0d08f1a8b271eb478c458180b2041c29982c500b2001c00a91f88a8b005478145338a6614f60078efa8a67016408385330076) (ReplayFast.packedGroup 6 0x126c1c188a322623d5c090828b0ef90ae621b837e81c3038400b82b90b56468a15cc2b901c2005c00784171466005481142b981c20ae21bfc3af1199038600a8017203e005c070800f052a00e4127909081c30a5400b80151d263aac01c837f1dca03843688eef1dd616b424d856703e50dfe1b68a93038a103c2a5878e81c3111c3688eeb0bb6159c21a8ee70b5603821b4c0351eb10d7e01d89f0852b0bd414a4339838a179217fc22524ad0bd600282ff05ea001c12a840285ff001417f803912f10bfe17a800f05fd0c8e14d81cc85ff001426983e285eb001479242f38ee6223424242d7807200d47a7424f849e111c22f887310c10b3e2d59179000e2602165c039058b0b3c1f1402b870e00aa15fc3990c950a56002917282df05bc4d084e0851b16a491c4289a45e16a4913428384a6015213bc5ab23c109b639586e284ab16b492c425390324672128c4ad1fd1045e01d824f022d09067a1840124ed08ce2d591a0800b005400241c392c608ca0c6c1a90431057601d828c829b1cd48d0414587e245ba070c24f063e210416b40dda34216a48d54005800a095407840d9801a133a069c1cf03a20bac0a282fe818b00340d1409580620f8a03ac3cb1f79001603a80050506031404a83a50746005c12f89e701ba09440e182710832407c80880d311ea0f4c7f940d38bea08cc4258b690b6a419a002c075000a413203ac07501a6036414a80c5074a423c02c90e92302456c7c58edf001a038206cc18d01a701d412982950506031404a83a504a209c406991e921ae11c4125815d145e00dc89840d3818a0e94141829504e2034c84d84710482420a069c0d313fe053488140d388e2034c070873d01b244f2069c00701a64502129c2cb00ea001417990b9238e48cc3769240833f472c376924680eb01d416f418d800a45ba03ac075031a005c04a91a880eb063414a8283018a0e944f3801721ea46ac8c38f952122004403a418d800a005c8cd414d806e10343a889bf03423bea03ac037052601d2070c0370526130a069c03708f249fc22f92a904d2104493382bf24ed02be954842a812b15cc22c85e1012a122420484b507220d7c4e880ae80eb16144db406f83d60a2c4fb4005800a01bc2f189150e32109c29287630e0e1c2c2278a3b062a1f1a037c339000b0dd4002857304a6067c2b9845904e2094c2f08095081212e420e80d3031a0da4407866f05ea0c34330406d849a015611989a1063d001602a80051fea16b400b825105123f82002c06d00aa0014162825100de40d413b8e9480df0b141224005802e0014036806f04a2015400090252046405c80e824f090e0dfa037c055000a005c749800d1e9901b602a800506ea0374037842700ea01b4549839703820f140a6800f0bea038474a414d90764052037c06f0009037606e800f002239ca06ece91001a3d2a037c01712fa003c7494055800a053402a806f21423ab40068f63130601b41cb883b20f501be0a6802700aa0534002856b002e01bc4c180dd04aa0e5c0c4824d101620ec86f42558ad60ee2037ceab001a3d8202ac26d029a00141ba805523e23c040068fa9084e01b400b8a930ef20f148c691df06c201bc8f74055829a009c02a826d029a001416583df04aa3bfc0068fa684ab15ac12a8323130603741cb883b1d850c8e2b5800d129e1d444c180dd0f4a0e5c1918f7480ab09b40a6800507ba15ac22d825105c6106432c83e5080e005c1ba8ee1230a4624001868b04fe191c381897b0be6109c4c180550cf1101e00b918a87cb005c8c143dd800a005c1ee43df9dee00347d043dd9dc200347c8426d84da0534125856b03120ee6213898301ba0b3495a80ab016109b60a6826d0772005c8d891a5049e16ac2e484048773001400b8eef001a3e62136c14d000a09b412880170b5a0dd41dc91a300da43e41e281230526128421e91ac87730004127811706ff16b41ba806d21e243cc1e2898321ee101428283970cea2932128c2e304a109b600b800504da3bb40068f9684db0014000824f022e09b4760800d1ee509b62b580dc829b00140a6826c859f0934167426da11e003c75c414d800a0534136915b0a7a09b613683f123020004125811706fe43a2036c42700ea276c2e685b900d90dfe213807500da10dc27e842a84db2604136414d829a456c002853d029b053416fc017229d05360a68005001e005c777414d800a003c0a68005001e0ae600b8eec829b16b4127801705c6152c18f411782460a4c25086dc800b00142f582df006a0ae40a68005022e0d6e7f98f471fc60794126873085bf0ae40a6843b1fd90a267f18ff31fd60a2474642b98572053416f902f087600ec38c8ffa85bf0ae408b824b029a141c00283e30e321cc40f2833a8573045c0a68005058a09148184277a05a0954101414d829a09dc2b985310009068e23f81a3098909de08b85830b56478413b926c849305e450c817a834708ac4704063846a0922002c117000a001c8088117000a001c0d1908f000e28cc3a8915b0496094c03141a3822e00140d18007211d068e003917f0b22001c0d142779466281a0d1c25514661d44031cedf129e45da002c1a305be018c818800500c70ae4031856f2022045c7f782770e4a0f7213bca1d09f6418a031c2b90346404408b806307ba4bc41348fee80c7)) (q (ReplayFast.packedGroup 6 0x28ac320844521ad01c61da81ae80a3058c1239242805700ac00b805100e101ee2e6868d13b500ae00b91bb002e41040158095002e0f040d283790716003c03d819503810e2e00b8f0a86f316b41bc41a5878200ac04a801700a23c440078a330ee60e347db90b1032a0b8c18c92211042488a0cac11305c6069203dc29311d242aa015c01700f6014400b921d07820f2490285ad0072025400b849b1466002c0ca838b1c1a38443df87a707660edc01585b1071208b423584df13150f2690285151f62220c90843c1802e02548fc43a1938e0182015c7730e8a05f4087816b044e00ac0ea828b078225721c6c039001e11cc37b86b7242d0256028801706ae02521bdc62b0d3d0d5e1d2811d14520ce208ec3a514461aa41d2811d1445022e2b180bb074607bc20f83a106ae022c31e42f3881a0bca04ac051002e487428a80951f610c9e2478372812b181c04a43078356093e018824e85cb003c01881d706e10abe2d48fda851f16a47a1424f811a017a028c051002e46ea123c44706f5066601880371eed0146028801722cd041676e800d1f1103b6018872c81d7029c0cc880281271a240e84051802e01441c680eb012640ec7a88e9720860bdc007856708ba40fc7fe90390b560c1a049c09300fe041422e80ed001e3c32082c1031f6503b622e8a23074a445485683af05ca0e4a049c0ed0126003c28a8f051e063c3417b8567086a3c2408383410b56127439b40ed807200dc7d582f7020d024e00581050126091c17b810705b61dac24e846b2156136407684e3055e0a3a123cf651f66093c04b8fb4820b12648f940eba082041403f9113006e03aa082c1051f563c0c17b800f020e00dc0f64105807203ae0f6807b801e3c2a028c017002200f41c683cd00a201ec0f680eb2072410c03f810281d7004403d81ed007a024c03f810301d64452081c0a70ace10d40e289ed020602ec1b983a3064d03ae78690ad2426048c0ad824709d9024e85191fb049e025c8fe407b806200cc1e4903880a30e341e680110cc600d40f6807b00a240fa03dc37500f6041c4018199014e486203dc03508de1c9c24e82db0ed603ac049846b093a01ec26c844107660414708898a812742b42b3809321510f36008903b00623c141e691f32406075c2058485072e1d742b380ba879b00c4008846f0dbe1adc90143c980fe3ff21c7c7190372041a1c6c38d000a06e48fc438d871e0dd40028719020e0e3475782e3001e07b4856438d8bc6109c29282e309260e3c2f180050e0e0404785800f09b20e321c7c005007200ec38c8ffc86f314542c1407180e2459a0a4c00322bd01460a4805086e313043cd43518022003c73f431f89a648a2189d2430b5649b2086c10d23f10b161cd8f18855b00ec10742ab807607ca148c49b03e50a3e1e4841a8513110c2228f6c845309541444203a136471c26e910283df158c2b8842903b3151c32a83711285070e125820283270d441f0400383b2453c8ad800300e2178c0c9916f1dbe423c1258987059e070a0ecc00300e2178c0c9916f00264044292838f22f1057e125908e80e346048ad815f21d20a4c0c989bd00060b8c038415f82be000c76f800d1f16069e0898427256a0c4c2e641a5884e0f9495a415f832645bc0af9011076a00e40018edf211e11e43e1928922ee04ac2b1841882bf064c0a2916f02be43a401d801306f1057e76f806522b646040c9814522de36ac6d680030026453c847824b02be00d47c5831f084e28120afc15f098611fc1478291034a069c0f74193800606e4001807722fa46048ad9179079a270c14990e880ef0b1403b41838bc2109c204843703b105fe1a1833880ef0d0c2b384250bba0cd413880910abe12d42328483042101c68bc84ef22f9000e8b9800322de423c0389011076a0ab48bc4071a11e11148ad80651dbe004c8a7824b13561db43db822924f61d6c4f783ff055643a48c0849700e2200c0f583f8800745cc8ad84592022423c222800307e6453a001c44520223b7c22a807f21d200dc091846722fe177c2ba819322ee19040c183c502fe000c7c5861900ed119e515871713ad116e2b180ba88b345cc8478013229e016422a40d381a629ac0f481d3061e0a9a22ac455075e161c1e74455888a0e5424985870b29113e2b685a088930aec401820d03f60c2c366443d8a7e14dc264431786160c5c0fd89de87bb00c41ee43f587ea17ca0c5c5670bb2194c0c544318062271203fc07f02b104761c983e70a2604742664429953215c41dc85e4883f0e441ca84bd13310de61bc914e883b0e647c5431389160c4a20cca4122fd101e22287568597075416543f1807607021f2c5cd050222ca1eec00d011a1ec423c43d3806a0a521e6c4ef092619b21e5c0f70c610f1600681828773159c2a383710cae250a1c3c3a511cd0e0e0d48332824f1efc093437f882e4b942228477079d0ce6213866d01220f3425a8a2307221c2c24589988287215c20f814285970e5c0244109874a109c0848a22858b10942b380db02850a5600683e283070d942a84121886e2332070c12106da03840038005067214aa090c0e1000e04841eb85ab0b5a09340c180071e7904860708121002a0a542df803920c613947f942959e66139475e412181c2001c14a824d0596005416283bd0bea41947f5803b006a) (q (ReplayFast.packedGroup 6 0x65427a403d805600f4014804d001e0e6c27a83b500021a942548493072e044c07e8539073900f6015804d005200f40078069001e3c64007801106860d5c230837f1ce900f603f82f706a100a6014803d2061012e22280b8807b00ac01e802904ee150201ec03d05c600f4014804d0056012c02840958f32049a028c0971df6179c02883e3006202548e080c1239102561a183571f3e0cf47d34051868607e43138357012a00c4050805123b20ebc2b883b9083d02561578fa280a31bac22191e8809700f4075804c807b012c01e80290056224c2a0403d809600f4026802b0a9a26ea025c029007a01344e191c6807b00ac014803d009601448ea85ad0a810146025802b007a00a401c91eb093624fc84d404b80524744014802b007a01341da82bb03aa09dc1188efb0aca0df484f90970ac6218a01ec02923a200a48f0803d005601340148efb06860144025865b03f20f3c849404b86860d5c8ec8fa50ac607bc20f83af213600c4222804b0ebe056a028c343238e0d5c0508fa4807b00a4026808b238d00a601e856706ba00ac014805120b2058c7f74051807a0b8c0268029007a00ac07580970a16105c97b844d0b8e07141b084350bce01441a483af083e123c05a822b046e07c40b540519d32411c0609050805300f41718028805b0d949194029805200ac01c804d007a03ac016825507c500b601c84792512139c1f1809707ad00a6015803d0052014491481f90bce3c64060924307c600b4112834304ca0f3c85a402d882e4bdc379802c80a300f4015805107c600c404a80c306860d5c7e540c38062030c1128343082e0dfc15883571ed9030e0188343082e4bdc37982b1005a025c06140959e4a105c1bf82b1012e3af2028c02b007a0144018809481870d5c7e7409586860d5c03cc2af1fa501a61478f3680a30144112862700160252028c6270016179c515806900a227ac3b880cb24c901a6147800b022d00a6015803d00520132016c1ab06ca00b40348348805301fc014803105ee3efa014c07f0051014623c92890d821fbc06140298bb60aec40181d503d62a64360874502ce0d0c014826506e23c62014c4790dfe24dc03c80291e3100f6066803d00a20134837904d026616b483980d5071d0336066832100560334026803d01aa0e3c51992770b5a265a066c0cd03da00c401e80511f7e065402640cd80a2490201ec03d20b200f47f7803d005601440b1904c807b053c01e8101045a013406a80cd007228cc242850f09c2160c3b982010b5a16ac34f82d503b503360a7804d0202014417b9229247600ac0fc804d1e320cac1a190b9088a05fc13292450ac61a2c066840f00f6173433e833e82ff0f3c015414f8202014419081ed028700c47df4101805601449209255056e4352060c5cb03fa0d943aa408b82b21fc41d386c5098e0bec15281cb0d2e0302028c04d1386040482c810120ce00ac026805100fe0404837822d00560d0c1ab862f0286204451581d720e641c43c585a90d1608fc19585f320be191404541018056013403f8101029e08b41a183570fb20bca0a7c101009a0e1c116810300fe050e31782af0899040e01885a2820300ac026926b00a204041c38fd6820302840ad839707220e4c93185130ac61aca028c07f00a23a8c74f8ea70b5204ca028c34300fe0404793835700a23a02080c38702020f8c0188e86820304042d481170206002a08bc641088a3ada081c0311d0904067458f4500a300c40f6404d80a214f402640e38286063a063c0311ee901360289103009a0144818404d809a038c028803700561a9c77d91c7076a1f0c06385e31126265a063ca99018e475a071c051005619a407183772381038e0288203005501de0dc8076809b040c028804d23c102861b28306809b00ac0288efb006e11cc37b80a1009a3e7c0eb804f05ca0e5c22d91cc809b19a43df804d1f49028601b8a23074a02841d7839307ce1f0c249810109b2425a026c03708e61bdc04681d7009e13fc0268397045604041c98995016d030e1b281ab0d560d942c5851b0ce6053a028c051001e3a84028800f1d7200ac02880c3020e038c0078f1907360ed425281831e81038e01580c3020e070402840c380560d0c19c8051001e004475c802b1e4a12dc743405180a2401402880c3022e05fc07181ec82ff0b8c83741178186040e0bf802a81870144015824700a200ac1a1810320b23fbc061803320de18bc3df847509260e4c1d28f58818707b48374071845a043a028c02b068601440838339020601c4018913d045a449c76690831efa111405086e5226101c60f6913c80a300ac1a1805106720b8c15487a70f3200dc06181ed248201c493b40c385c6109c2f1876303da2a6421b8f3f0fc2498a028c02b018606440e28567086a0d041f4836105520d0c0288117044a17641b9853f0a6e10bc0c583ad0a86184a08bc1a524ae49648628117245106961548799006e06bc0d24051838a0d842b38863089a28b418f80512171064601b81ed006e49040d79254818700dc015834303da030c081c1c5086a159c2fc85b30746040c091c9cd0f961c2a061c03708be2fc4179822b0ec24354091844503220fbc06142479fde416426e904c8383003c78c8f251d720b1420341af876a19a43d382db093a103c1c28603145906963559242812b) (ReplayFast.packedGroup 6 0x42e20a0c01507aa103c3b3877907d20dcc1ea840f0ece1de41f4856b0a7e0b9a084c10903f2064a084c5ab002a07b2037c3d902be05042b5806f052200d408484ad1fe1042624d856b04fe091402a87030e7206541ad406f893640b48198e95031613bc0c6806f1e9d02b608480ad031206ac2b587bb00c605542d481c103de08040c885a50349064624d85a90ad60644122871f0b4a3d720f7c49b0b5215ac0f782ab21f507062b587bb00c605542d481c10402080c10881a587da3dac0d28eba84231d1c0f281bb04b1080e24d85a9032213bc122828b13ee3da2100d1e7093615ac192819109de4bdc972828b0c9a27dc7b141c1893607040f7c1ef215a3c3412581a50fea3eca0f7c5a9032213bc122828b13ee3d920c4c109015a17120a0c189205102b62b5836d002a15bc549893d081e10b405683bb04fa23342ce84370c8a050434585f0828300548278f5b006a05020cac23f064a4b9434585a909de0ffc33b8221086e1a841fa410983de15ac0ca85ab109e47fc08491ca832b07bc2b58195032615ac2d284150856105c94492cf0c9a3afc7b781f1806a27120f7c01502bf0f640af413f882a04fc21541ed8ad61054215819525124b3c32690d883af475412290ca838346f477881a51f36044c94d822b0156166420785cc834746cc12290a2832b42c425691be831309147f3415fa06e09147fa41298252031a09fd2cf25121932094c01500b102862bc855e811b46f48ed91ed02523bf2033c08d00ce019402c817d01b204fc07480f1072e0e940ea818901d20e941ba80a124f20654503413f83f2057c2b5813f034600e42b58415052249fc925925710663c920d1c42b259e47a48e885d1213504fe20a844d24fe47ac09f927910663d0a09fc26d24d104861a6824881b30d9c2dd813f042a207a046c06700ca0164046812101b205f41ac81a2835716a40eb91c68347068c07480f1072e0e940ea8188834716a420b92331e3206343c981da8243036492280e901e20e5c1d281d50242068c03c828f010e4872090cf3508163f4206cc0d90ad616ac01c81970522481206cc5ab0ad6065c8df824521610236032805900ce048404685a901b205f41ac856b23ce12b486a40d983da009c19285a90ad606ac2568eb101b23d9a0d5cef31f3a225414a408d804e15ac2b981a313d601e414781f9006206a4006808d00be1c8c07a87488347105c0cacf4301b23f6a090c06500b204840e091d10b56068a090c56b024200e42d5824507c615ac0ca4121807216ac78085a5052a3ea2033c06500b204840334189809207c2033c17d00ca019c00c40a1814206aa0afc56b089a490c13691c680cf03bc0318a93127a019c216839f0cba29b2033c0ef0ad62a4c49e806708660fac05683ac8243019402c81210312057c032805901de019402c856b03de169492080e901e20e5c0ea81f19e7e102c7eb41ef8ad60c942d281db03db03a416580f083b73c648fc84311f7d07662d491c723ce03a4078868b072e0754240415f83120484077856d00ca15ac1b68a93127a057c207859d0c8a02b41dd8817119a10dc0ec83fb245107663da86cf0d264902056c747251e07940dd80ad00c1075e12290b88313062409041cb83a6077c14f8044831316a42b58189032e00e42d4856b03823c1420a927f07c600347d681e5060a07ac4d641c1807216a40dec56b052106960068882831300e42d481890282068e12290c4831300e48e8893d072e126c526412182420624050856b0b4a068c07480f1072e075403c840b1e85068e78f8fc5006200340d1884e831304840c481a51e8615ac2d2841708623f6a0d5c56b23963c0407480f10b4a10841cb81d51f521b7c02741a5a3fe3c4407480f1072e0e940ea840b1f6d06262b5893d02be0e5c8e590bf1e3e092c3fa81890b1a3f120cacebf001a24e2090c0390b5615ac09081950ad6065c25690b0832b16ac0cb91be824316ac2b5893d072e065449e83971526103c2b5842b095a12a496790cb075e04841fd419586da16ac8ea801d057212a2077c435038a16ec137823b0b3603bc0b94193a396091485f415f952610cc01f872302bd064601a8a8a831f15b40ec418b806a0afa0bfc127124103064ff80c082d7003412741678ad60b3a070c16101c104fe11d813e80c706f4031412782c200a2065c0130051016680880cb00b245ca069c56704de10d44e780d280b300a402c914e820f13ec8b440d380520c5c39183a5083e034a082c49b00161efc3d38263071101660019167024e01648b79155020903060608ed6820b049c02c8167007210841f187a3020a05ac083841d0a4505ae014844882cf049c02c8167089a4bc484791770d86456a0b3c93d15260e5c20782f7104a041a0afc453119905062d6849b028224f20adc93d1526019c1dd83eb0621049e093915a829f0e945118193072504ce1cb858c824f161c0af8308822f0ed41ee410984961c1497b92e50c9904061cf83a301fb0c4434a807281d717742b38425066a157c06d80910422087c13840cd93860ce2065c005018f000c8b340c3800a004400781091cf900ae01b88ba805300ac0148002818300347c140a9874a288c19480a88173134482740a18b5247aa04ac037018d01460058094809b09dc8e3403d86be105a014c029001e3a84026803d0052)))) (q (q (ReplayFast.packedGroup 6 0x18c07483a301e202ec0ef889709760b0452440018032009c0004071930615ac0bd82cd256900060008019005f109c3bc89830ad629040028071043600ba038c4270122270c38580670f9500be04f80cf07d200ba033c3150e16047c14080b6805f033c4c282ee80330004017805900ce0c5418e8005003201c42c3841524fe000c8a98ed922d220cc8b14071884e178420485250e0e114422b84f100e6022418c811301e6289a017c01900020b8c213802f00ce0c3418a80a1082a10ac226927f255205440c885270baa03040f5807b0411019e17184270592122c3e3402f8002006403382e3005e000400282e3138601c404680c30326042c2d491b8811b024c20a844d011a054477b8eff025e3ab2049ca1123b2426c4f991e880e3024c1fe842b089a140c95d92a902a23aec75480710315024e0c0816880cf000421385e10a4a019c1ba87070632044c08a80f3012502862d585ad112605c41a240678002109c2f0840908ae1144292801905c6019c38384f100e60224017c02f015902264cc895280cf000400280cd05c6006401780670306105493f82650ffa09a485c4067834a47d2017c84f005e068c2d4819e805f0a3491840198002109c00288dd0ac6290400c80ab005e000c0a2810722a500be000802f0ac6290417180a10002001400c802f084e237405583610112105421b928906960322017c001084e237400c80ab000a0524000856314820b8c03380ad0b5200ba056c42b089a4aa40a881c11d6102ae11785630aee0402050c8930b5a09041eb4019800205f400c4089884e08bc1cb88dd06de081c17780fd092612e41f88a0a80cf492478f91cb0802491a017d1c5247a3c5c200923e8033001400c400182fa00040568001005e0584033856b02fa02c404480d303f204f400a80a101b646e428190a88143471478b923123ee42dc0d4836506a902262b580e90aee0e7c0508235268a0a1405a831101120422050c0f103be03a41d1856b0aee005407a87bb02aa092444b804503a602ac13a80a1053e10b438540b1800200bc2b587bb02c2019c031806f008a02c407792272186473c791824b0fea03147e440ef83f200542b5814101de3c248dc90a904961fd40628fae81df49bc06dc3ed219d02c62b587bb00c6055407480f101de057a017c00102c2019c2b5802f0162034e91392530b5a473c25690c2816300040b0806720ce00bc0fc800102c2019c91d926f007206f2037c1df037605da017c00101d20e9407881d5072e0584033802f1fa615ac037840b205e12b47f6406f9d6e12b477c402f80f2142c2058f3680030004037802f0ace10d40e2826f0b66036c1b08a4501a600540808373091e12340b9822b0b2e08dc02981d3039e0a2c0ea81e9061e0a9c05880f3072a0ebc08e921d0a2a065208ec3490f221e5495d92a902ca089c8ec410187460404044812281a705f40698018805f000408e802f074a288c1c983e711ce0f1c436402f80020474037817d005e03040c641958c0e042a0c6c18d030205a48f041818b5207b20b8c19524c105a679b816924d500be2b1802f011204043598390811314dc1e3841e805f158c4e6802f073e04041338537078e1f1c1ca851701120b240b88213066206fc22782048143198431e85e501410476000806f023a171401080c10302063622684030e561a440c841818a1601e40188011081a2834508828f075505fe0198ffc821711340a886911e0d02ee2b18101017500be1c98391078e272a000c1ab00de06340008229038a0d8479291d1218a068417a824b240a0ef408582ff249500060e28361086a00bc00085ad04de0e5c20b883b043a4b944f780c9088a420c0738f68819346ec7858549215500061378397038a0d8421a8015000100be8f58f4321b2092c0d0802f069e4872017ca9303ae499a000c5ad133a20ec325821d0302000401c8ea102fe3d64802802f019217320c6c18d035706ac03741c19de6104478d41ab83b23c620c6c06f031a08a42018f24831b01bc0f685ad031a06ac00a842b25524b3c4f78445243210448dd41aba1363ae486a822d048506360c681ef03820d1c0d541c1893616b40e041efa06241bc1a98ea08383105420b813524fe103c54981c104d23bec2b09030831b426c75c8fef031a43520c5d0dd2142062c75f41eda4ee47ac7a1835321b107660fc840283af26041de41c19e5e068400781d720c240b40e0844c83af00e4931857f23b107062e383da835746ec7859219031a41020d2d1fb23661bb485141a3a38a213c376923c832b1bb49384193a37e483c91086ed2161030623880c083233cc477b84111d6905a611681a1001e27840b481eb0e86096c0e9418d807215fa0c5c22d0aa905060a091f683133df40068ecc82df473c09f909882bf0404096876706de0c420a0c13f216d04f686984ad23c904a61258121801a05ba084c56b021101be0338059002a000c8b2406782fa019c09480ad00de0dd4090801501d203c41cb81d5027a16a402481d90a06435209ed1eb21b2140c12586270e0a1a3c90e412182fa02b403780f103aa03a41cb9073009241ba084c121268903be1e3813d0f5d02b607780d880df01bc05685a90ad6474425690c4818b00d406240ada45e16ac0eb406f815a01bc08485a90ad600540a081a3082a10ac94492cf0c9a) (ReplayFast.packedGroup 6 0x3c8c0248f2a80c700e41b4405580aa016a00cc01913c5017e0f2811301321eec518825880ab052c0e7405381f60cec88e40518a6e1444047404d8396073a00cc8072535000600080070032251c2b58005009a000c8a9404d8002001c00c89470ad6178c4c381b9000a01342b5800302ce458c84581c31db10136003814880330004003801900b200540008007018e006600c80010ad60154012c0530961006600c856b004a1694028804d065a00547cd83d31de101460288055003209dc00c91d10ad6014c00085a505ae05f4156910309ae124c25984bf141601cc1cb82c680ab006401291ba80a3471c00cc0010ad6006402984b100a1014e21689ce80a3006400a806b049a0064000817d00be0154031856b00a2200c15d81eb041a49f43a792a924f608ac124830d03f50146028806b00a616ac000817d00be015400c8063049a01b474f8f2d1e723b2c79186ef1d6d01b6126856b0b4a0cec2d5850702423f4a029c00102fa017c02a801900c60144035824d0ad6169488e80fb00a601b47898e991e361bbc758406d90661d44206800d00e90146028806b80aa15ac2d2806b00da16ac8358fd51e76434401c812880db15ac8288fc31e3a00c4130812080d701542b585a50a0602547f98f6d00d63af2031c56b0b4a0b440ad4053a0923c540908fba80a315ac0364019800215ac012801900c6014c02840638002018c2eb802502fa015407480f101620e5c0ea8f0b2436281c37d8fb1001a013c0bf83be80c7009402a856b021a1134256826d215d006602a80010ad6009403180190ad61694086856b00da47f482282991f6a01ae01c829480ab05f4000805f0ad601542808a6300a6021c0594055800215ac9998573004a014608684ad215500960008007000615ac2d2806b02fa000402f856b00aa01441a1866300c6014c01291d080a703a41d1839f01e201bc0ef83110ef20c9c05a823500a60b040e940258ad6024c0b7813f082a105c7b19093213e352c84e90970d5a1e941cc899f004a110c2e58647092e12541d883630c3d01be29b83ca80d701ac02a91d080d700042b585df02fa017c1a1806b01d2030c1cf8a6306221de419380ad016901ae2b58055009a04fc84d40558002001c001802700a9015e1d4809a80ab0004003817d00aa017c00140558002001c001805100aa00042b58057054a200c3dd81eb0102055407f823509264d140ce8285030a02d43a8840f25ca16c418f821880af15ac26387f10d8a268c1d183af078e020c07b8817062203fc1b080d105160a8c296827280ab00040038003068605f42b587bb011a118c12f806f01d203c434e82cd0d72015c04f82530e0a4bdc38a805524ae163c40e90c50896044409585c118622a1c616895f0c4a143423d84e90b5e01aa02ac17d04a615ac02a409f865e1c4c86b406f8ad605f40498283065e15ac04a815d095a083c84340638f76018c0378155087d025612290bc811b0004532856b0bbe05f4056810880a305f4000800700b2017c028856b011a1eec15d80b103be025404f902b205e40a481a85ab03f9027e0be8001000e01642b5805100be02c404691c704ee065a02fc5db0156017a046c0510002001c02c856b02fa1eec15d81df012a02c4050809f017216ac0468250817341ac19790568163131c26b40a182fa000400380590ad601443dd82bb03be025404980b10175025640185df09ae07ec387891e811b000400380590ad60cbc2568ff2810f1fc41cf80c307a21b1202fc43505690146000800700b215ac2d2805f0002001c02c8087011a15ac0be80d90166014481590331d2a02848164051812a014477d81a923d2479c19991d0810f02e4000800700b20304000800700b2023402f80b9018a021c0678fca810f00040038059065e3f640438f40818b03c40ea80e9072e031420581c9065e3f3a062cf3307023c82061c5df0a6a12ec357896481730004003805902fa023402f80b386b2177c2b580e901e203d41cf82cd015a4d14124828704f202cc31e86af062102b611a80ac81430e0c81a4051a39a47741ef805080bf02340508001000e01640be80d9018603142d5833b200a417c05c8ea120b23d640d483c5001a27141b280df0a1210e416d805f0fde104c0358588818b0284061808d076a0cec06480c51f96492c067c0871e4903260c48ecd0f8644c2062c5ab035e031416280871fa50316797800d1f99030e826808d014248cc162808700e9030682c832f20e102c600080070162016205dc001000e01642b580bb00da48b205dc32f248502c62b5819681430284826833b01623d5414a8e9a8163028482680b1093a4012058c001000e01642b580a1209a0cec0f940ad815a05dc43d81c6815b077c44b82c113650286000800700b215ac0cb834303b6105a04fd047065e4142046c001000e0164031856b0f76006405680a106de02343b384330622001c02c856b00de01143588a65111e0dbc150869714921cec28b855d0ba6024c2cf819d01ae027a046c001015a0dbc2b5808c8143000400380590ad61eec03180ad00de01141508a6500321de4096842d086619741dd83ad0d3a132c05040ad8bb602ae0e282230b75028634283eb09a9027e0c38185047e07ac17e4093863e01341978312811b1eec031806f008a0a844c2869d05f21a0a00cc56b0f76)) (q (ReplayFast.packedGroup 6 0xe5c00b90410066025c83780771fea01247f640338026005c820807700ea3fca012c025019500c60208033006215ac07885a503aa464c00a8f95203e102c774404180620e5c074403380ee4242018c00b0007016400a8002805702443368427138612d4385848b133204da00fc01f0099008e0ab80ca803f078c191401d888a127c045401b809603c42b58257014a006c2b881b70b3e04945348156803715ac0328031002e015402b853706e6071401880e9002e15ac2d2806500aa015c29b83730ef2095c05280f1059a4bf412e866102ae225c16982f103ea0a2c1768033003a006c01b401d81da0664039802a803703d431e8779081e03a40788131002e07541cb85a504ae019404e805b02a6006c011801d1336129c491401d8c7a00744958929125a24bc499893108da15f433382e0803b007c035801d00ba010c020853b132101761448e7c80471f444c48a21124a28944fd826b0086082a00dc05d001a008c00d87d1151225ac4ad861b1ed90176035801d00ba01e405e8eaf01123af202ecef100e63ab202dc39500b602fc2498023010601aa02dc13b12ae25a202bc9cb12a1015600b8065019900ce01987f2807b01c41134009834e044c1c3805700aa10cc01e877d01f20a9400484c8807b015c1c381a702260bdc01e896f001314e402d93170146002202dc05700b2000400540558b9a276c14080550f96016c073877903ce01ea02ac5cd13b60a0402b877d05360a7c022805d03c2015202bc05f070e069c040803d0536039c0898057027201f4188931700f5017e0d38081070e004c0008113002a03e421e831b00be0794034405f8026000400a8769066e017c034408190060a94040877c80b7044c02d807d00c21f1c187814680bb044c02e82170ed100f608981dd0efa145c264853f09d60c6a010c0210079022e0108594811300840fe408780420aca00ec02100390216010837c8107008409a407f80421a9203cc021080901de010837e80eb008419e4073804204fa038c021015d01be010844c80d3002c001c003229500a62b5802880a3003401b40478042105a01fd005008e00a401f40478042011c839903101aa10ac954810f045601c2023c03f148e00a201fc001203d00de01083e2806b1694065403385020a140bc40318a8e14e44cc80e8805b15ac12e40218042032c2b58021019600b4012d2fd007500860168025004200c40008015232643d4019800b000500ce01f8025006200040168015232606e48ce85d71f2a003401940318002009401f800b00b2175c07880e91f2a07541cb840b203d00b600080dd0196009401f856b01d203c42d2839703aa01e420580130a150096000814d004a004c28f4025805a009418f81f90bc6290c0284025804a011c0188069021a00d401b4047806a014401f800d001201d201bc673217100c601a805103f200dc018911d0c9e01d2016c025006a014401f8361001204b4023813300e90096034810d00a200040a68257006a07e401f819d036a06dc012849100ea00b40b540698002005c0a6403583f201440348035039e07444da82eb0366011a01ac05100d216ac01f81e51fa600d416e81d30a0e07ac00b8117021900d602880690b5607947e98035007e0494009925d002e141c086898d01bd01a6000814c80a30004065814c807f01a401f80510195019e0f281ac80a300fc025c1ff0077095c01d403f80023ba201dc157004b0a743634007a29e001c00540218d8a0a944018521143d002e0058013024d002e8c3802500423ba48cd800b0ae600ec2ef80a7002a14ac2db901f0bfe467a01dcee9001e468439a919b000a46748d58015203e00e401d81048043002c0128573002a407c0b08021266601fc87a8ee9006e003c01dc2f30ace16da010c025002a407c8d08005233a46ac010919f1dd24244172800f057a3e541c390f4804b00ec012919b037246748c991a102c200fc2db808b21ea13fc0288f94807f058422e803f0095014651183a5075e0e4c24987e92121012e8c981b9233a11747ca8159006643d201dd1a123560374012919b001600ec14b82250ac617842db91a7031e4674345805121ea0e1c20f8f9500221e1c081828b00ce407a01dc0dd232600ec8ce837f212100ce019804b2121019e04281d280a30a4c24f837a807703ac2f08a410a4a0334071855900a2151c0444025a32600948d0803b233a4244033816280771c6487a803b0876019e0078ee8804b464c84891ab04f6002c01283ed2339009613d8303233e0b8c774832b234d002e0b080cb230e002c0b080cb004a1cd48cc8161019608cc012403f80223e52012c00b02c2032c01280e1233500960b080cb235205840659193082e4bdc226872b2122208408882d9234d002e0b080cb230e002c0b080cb004a46840028161019646740108015233e407c0a78f9505ca3ba2012c00b02c2032c8c991a923420cf48ce81b900ee46ac8d384f3138643d2005c1610196002c06e81b92339002e01281610196002c8c98a23074a0ebc1c9849325c646a2005c02502c2032c0b080dd02b243d48c98f95002200cc0058a2b235100960b080cb004a039406e402582c2032c012806f07860fdc00a803f09620c5c29f836b023e071418880b700ce08f2037c16101960372012c1610196156c01280dc80db156c2d2406b9e4e) (q (ReplayFast.packedGroup 4 0xa005c003000e002c00881b526890046001800b2536006416180228017000c0098007001608d4001803b04ae08e402281f5002e001400d8015003e004200ac007000608d41158023051600f2008c7fd00fe06c44f491088017001c001802d0006001c185830d03ea002c00f80188017000c0fa81cf000e05b4003800303ea074c174819b0aba290a003c0cb0005001600180cb0006006c12b80050016004c003802300a607941d0400b800600ec003c003036a001400d801300ce014a002c00304ae001c0fb800500c204640058045005228c2007c06f0e56089c3fe91b31de6021c8e1400b83ea204a002c003000e07dc00240078006004c0f280058036018c0a1904c8007001400380030ad6002c0399090800f00540078011000e002473c4007802a003c00590f5000e46ac00e8eaa800f058400340158036466c00a8025008e008487a800b0036466c0f880091ec1009675580158036466c042800ba326005400582de800b00148ce4015a326009c00a901f0036466c01c8f9500a23ba2002c00500d2290c036802e8037006c01580a90037006c8ce802500aa004c4e1803e804b032c01280351e4a3f2c03786fd01d203c41cb81d50026013c82c40258ad6032a00dc031019615ac06580250c66006a012c0cb0026009407881d501d2) (ReplayFast.packedGroup 2 0x100060024002801b1e3200dc0068fbe80070024003800304ae006c0f280171436004c030811b002208ac11a804503ea0734145800e8013001c001825700160794004801300c2046c008823500760c02008c00703ca000c0ba84230365002e00180130006001c00586330052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34180 : (runProg 6 (evenMask 217) (s34180,get4 s34180 0) p34180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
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
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s34180 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,Z7076,(R u1 Z4 1)⟩,⟨(R u32 Z1212 32),Z4995,Z7776,(R u32 Z1212 32)⟩,⟨Z2110,Z5611,Z2110,Z2110⟩,⟨Z2988,Z6574,Z2988,Z2988⟩⟩,⟨⟨(R u67 Z343 67),Z4055,(R (R Z7302 u75 75) u118 118),(R u67 Z343 67)⟩,⟨(R u96 Z1451 96),Z5122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z5823,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u117 117),(R Z6724 u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z671,Z4639,(R (R Z7439 u89 89) u118 118),Z671⟩,⟨(R u32 Z1629 32),Z5262,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z6070,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,(R (R Z6838 u68 68) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z957 u3 3),Z4905,(R (R Z7563 u55 55) u119 119),(R Z957 u3 3)⟩,⟨Z1891,Z5379,Z1891,Z1891⟩,⟨Z2647,Z6314,Z2647,Z2647⟩,⟨Z3613,Z6946,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z155,Z3859,Z7104,Z155⟩,⟨Z1255,Z5017,Z7795,Z1255⟩,⟨(R u98 Z2167 98),Z5682,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6608,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4231,(R (R Z7352 u75 75) u89 89),Z403⟩,⟨(R u85 Z1507 85),Z5154,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2315,Z5861,Z2315,Z2315⟩,⟨Z3211,(R (R (R Z6744 u55 55) u68 68) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4737,Z7466,Z724⟩,⟨(R u96 Z1654 96),Z5289,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6118,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R Z6863 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z992,Z4928,(R (R (R Z7623 u55 55) u118 118) u119 119),Z992⟩,⟨Z1954,Z5415,Z1954,Z1954⟩,⟨Z2677,Z6366,Z2677,Z2677⟩,⟨Z3663,(R Z6986 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z256,Z3877,(R (R Z7141 u55 55) u119 119),Z256⟩,⟨Z1362,Z5046,(R (R Z7812 u55 55) u119 119),Z1362⟩,⟨Z2202,Z5711,Z2202,Z2202⟩,⟨Z3050,Z6648,Z3050,Z3050⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4323,(R Z7377 u75 75),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5198,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,(R Z5969 u68 68),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6780 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z772 u75 75),Z4772,(R (R Z7485 u55 55) u119 119),(R Z772 u75 75)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5332,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u112 Z2478 112),(R Z6236 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3491,(R (R (R Z6879 u55 55) u68 68) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z1037,Z4944,(R Z7705 u89 89),Z1037⟩,⟨Z2010,Z5501,Z2010,Z2010⟩,⟨(R Z2757 u50 50),Z6418,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3708,Z7013,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4003,Z7160,(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1411 u75 75),Z5071,(R Z7836 u118 118),(R Z1411 u75 75)⟩,⟨(R Z2238 u75 75),Z5760,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3104,(R Z6686 u118 118),Z3104,Z3104⟩⟩,⟨⟨Z632,Z4501,Z7402,Z632⟩,⟨(R u32 Z1579 32),Z5236,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z6018 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R (R Z6807 u68 68) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z883,Z4846,Z7532,Z883⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z6274 u75 75) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3530,(R Z6919 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u85 Z1124 85),Z4970,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R u85 Z1124 85)⟩,⟨(R u112 Z2058 112),Z5558,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R Z6502 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3767,(R Z7055 u75 75),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,Z7080,(R u1 Z14 1)⟩,⟨(R u32 Z1219 32),Z4999,Z7780,(R u32 Z1219 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5652,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2993,(R Z6582 u118 118),Z2993,Z2993⟩⟩,⟨⟨(R Z350 u69 69),Z4109,(R Z7306 u75 75),(R Z350 u69 69)⟩,⟨(R u96 Z1458 96),Z5133,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z5832,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R Z6728 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R Z692 u10 10),Z4667,(R Z7443 u89 89),(R Z692 u10 10)⟩,⟨(R u32 Z1642 32),Z5266,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z6080,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3395,(R (R Z6851 u68 68) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4911,(R Z7585 u89 89),(R (R Z962 u3 3) u51 51)⟩,⟨Z1896,Z5389,Z1896,Z1896⟩,⟨(R (R Z2651 u50 50) u51 51),Z6328,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3617,(R Z6954 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3863,(R Z7120 u89 89),Z160⟩,⟨(R (R Z1280 u9 9) u57 57),Z5021,(R (R Z7799 u55 55) u119 119),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u74 Z2172 74),Z5692,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3031,Z6622,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z498 74),Z4243,(R (R Z7365 u75 75) u118 118),(R u74 Z498 74)⟩,⟨Z1519,Z5173,Z1519,Z1519⟩,⟨Z2319,Z5870,Z2319,Z2319⟩,⟨Z3234,(R (R Z6764 u68 68) u75 75),Z3234,Z3234⟩⟩,⟨⟨Z738,Z4745,Z7471,Z738⟩,⟨(R u96 Z1658 96),Z5299,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),Z6138,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3446,(R Z6867 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z999,Z4932,(R (R Z7628 u55 55) u119 119),Z999⟩,⟨(R u98 Z1963 98),Z5440,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u49 Z2686 49),(R Z6384 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3671,(R Z6991 u89 89),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z262,Z3881,Z7146,Z262⟩,⟨Z1372,Z5057,Z7817,Z1372⟩,⟨Z2208,Z5724,Z2208,Z2208⟩,⟨Z3055,(R (R Z6660 u55 55) u119 119),Z3055,Z3055⟩⟩,⟨⟨Z565,Z4363,(R Z7381 u75 75),Z565⟩,⟨(R u96 Z1557 96),Z5202,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,(R Z5978 u68 68),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6787 u68 68),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z4776,(R Z7490 u89 89),Z777⟩,⟨(R (R Z1788 u3 3) u51 51),Z5340,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6244 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3498,Z6886,Z3498,Z3498⟩⟩,⟨⟨(R Z1041 u68 68),Z4948,(R Z7710 u89 89),(R Z1041 u68 68)⟩,⟨Z2021,Z5511,Z2021,Z2021⟩,⟨(R Z2864 u55 55),Z6428,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3733,(R Z7017 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z304,Z4019,(R Z7164 u118 118),Z304⟩,⟨(R u32 Z1419 32),Z5075,Z7842,(R u32 Z1419 32)⟩,⟨Z2242,Z5775,Z2242,Z2242⟩,⟨Z3109,(R (R Z6698 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R Z639 u9 9),Z4535,(R (R Z7407 u55 55) u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1599 96),Z5242,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R Z6026 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R (R (R Z6814 u55 55) u68 68) u119 119),Z3337,Z3337⟩⟩,⟨⟨(R Z907 u50 50),Z4860,Z7537,(R Z907 u50 50)⟩,⟨(R u98 Z1845 98),Z5361,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2557 113),(R Z6282 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,(R (R (R Z6928 u55 55) u75 75) u119 119),Z3540,Z3540⟩⟩,⟨⟨(R Z1147 u118 118),Z4974,(R (R (R Z7728 u55 55) u89 89) u119 119),(R Z1147 u118 118)⟩,⟨(R u112 Z2067 112),Z5565,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,(R Z6510 u89 89),Z2958,Z2958⟩,⟨Z3774,(R Z7061 u75 75),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3849,(R (R Z7091 u55 55) u119 119),(R u1 Z41 1)⟩,⟨(R u96 Z1235 96),Z5004,(R (R (R Z7787 u55 55) u118 118) u119 119),(R u96 Z1235 96)⟩,⟨Z2139,Z5666,Z2139,Z2139⟩,⟨Z2997,(R (R Z6587 u55 55) u119 119),Z2997,Z2997⟩⟩,⟨⟨Z360,Z4189,(R (R (R Z7328 u55 55) u75 75) u119 119),Z360⟩,⟨Z1479,Z5142,Z1479,Z1479⟩,⟨(R u112 Z2287 112),Z5849,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R Z6734 u68 68),Z3181,Z3181⟩⟩,⟨⟨(R Z697 u10 10),Z4703,(R Z7456 u118 118),(R Z697 u10 10)⟩,⟨(R u96 Z1646 96),Z5270,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z6092,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3425,(R Z6855 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u67 Z970 67),Z4920,Z7598,(R u67 Z970 67)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5394,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2664,Z6338,Z2664,Z2664⟩,⟨Z3642,(R Z6960 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3869,(R (R (R Z7124 u55 55) u89 89) u119 119),(R u1 Z195 1)⟩,⟨Z1329,Z5031,(R Z7803 u118 118),Z1329⟩,⟨(R u98 Z2179 98),Z5696,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3041,Z6632,Z3041,Z3041⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4255,(R Z7369 u75 75),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5185,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,(R (R Z5938 u55 55) u119 119),Z2329,Z2329⟩,⟨Z3253,(R (R Z6771 u68 68) u75 75),Z3253,Z3253⟩⟩,⟨⟨Z742,Z4749,(R (R Z7475 u55 55) u119 119),Z742⟩,⟨(R u98 Z1749 98),Z5306,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2467 48),(R Z6150 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,(R Z6871 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z1015,Z4936,Z7632,Z1015⟩,⟨Z1978,Z5459,Z1978,Z1978⟩,⟨Z2737,Z6390,Z2737,Z2737⟩,⟨Z3682,(R (R Z7005 u55 55) u119 119),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z272,Z3886,Z7150,Z272⟩,⟨Z1377,Z5062,(R (R (R Z7823 u55 55) u118 118) u119 119),Z1377⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨Z3080,Z6668,Z3080,Z3080⟩⟩,⟨⟨(R u74 Z607 74),Z4415,(R (R Z7390 u75 75) u118 118),(R u74 Z607 74)⟩,⟨(R u96 Z1561 96),Z5211,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,(R Z5998 u68 68),Z2346,Z2346⟩,⟨Z3320,(R Z6791 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4786,Z7500,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u67 Z1798 67),Z5346,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2487 112),(R Z6258 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4952,(R (R (R Z7714 u55 55) u89 89) u119 119),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2028 u119 119),Z5537,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6438,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3758,Z7026,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z314,Z4031,(R (R Z7168 u55 55) u119 119),Z314⟩,⟨(R u32 Z1430 32),Z5080,(R Z7847 u118 118),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z5786,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3119,Z6712,Z3119,Z3119⟩⟩,⟨⟨Z648,Z4583,Z7417,Z648⟩,⟨(R u96 Z1603 96),Z5252,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z6042,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3355,(R (R Z6830 u68 68) u89 89),Z3355,Z3355⟩⟩,⟨⟨Z924,Z4877,Z7544,Z924⟩,⟨(R u98 Z1858 98),Z5366,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2605 113),(R Z6290 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3559,Z6932,Z3559,Z3559⟩⟩,⟨⟨(R u85 Z1175 85),Z4979,(R Z7732 u89 89),(R u85 Z1175 85)⟩,⟨(R u112 Z2074 112),Z5583,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6520 u55 55) u89 89) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3800,(R Z7065 u75 75),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u75 75),Z3855,Z7099,(R (R (R u67 Z139 67) u68 68) u75 75)⟩,⟨(R u96 Z1242 96),Z5013,(R (R Z7791 u55 55) u119 119),(R u96 Z1242 96)⟩,⟨(R (R Z2161 u10 10) u34 34),Z5671,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3006,Z6594,Z3006,Z3006⟩⟩,⟨⟨Z382,Z4211,(R (R (R Z7348 u75 75) u89 89) u118 118),Z382⟩,⟨(R Z1490 u21 21),Z5146,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2308,Z5856,Z2308,Z2308⟩,⟨(R Z3206 u118 118),(R Z6740 u68 68),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z705,Z4723,Z7460,Z705⟩,⟨(R u96 Z1650 96),Z5275,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R Z6108 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3432,(R (R (R Z6859 u55 55) u68 68) u119 119),Z3432,Z3432⟩⟩,⟨⟨(R u67 Z981 67),Z4924,(R Z7607 u118 118),(R u67 Z981 67)⟩,⟨Z1934,Z5405,Z1934,Z1934⟩,⟨Z2673,Z6350,Z2673,Z2673⟩,⟨Z3651,Z6970,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,Z7137,(R u1 Z207 1)⟩,⟨(R u74 Z1350 74),Z5036,Z7807,(R u74 Z1350 74)⟩,⟨Z2191,Z5705,Z2191,Z2191⟩,⟨Z3046,(R (R Z6640 u55 55) u119 119),Z3046,Z3046⟩⟩,⟨⟨Z518,Z4299,(R (R (R Z7373 u55 55) u75 75) u119 119),Z518⟩,⟨(R u32 Z1533 32),Z5194,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,(R Z5958 u68 68),Z2334,Z2334⟩,⟨Z3264,(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z765,Z4757,(R Z7480 u118 118),Z765⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5319,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2474 112),Z6160,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R (R Z6875 u68 68) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1024,Z4940,(R (R Z7700 u89 89) u118 118),Z1024⟩,⟨(R Z1998 u55 55),Z5480,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2749,(R Z6406 u89 89),Z2749,Z2749⟩,⟨Z3701,Z7009,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z293,Z3983,(R (R Z7154 u55 55) u119 119),Z293⟩,⟨(R (R Z1407 u75 75) u89 89),Z5067,(R (R Z7829 u55 55) u119 119),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2229,Z5744,Z2229,Z2229⟩,⟨Z3099,(R (R (R Z6676 u55 55) u118 118) u119 119),Z3099,Z3099⟩⟩,⟨⟨Z621,Z4481,(R (R (R Z7394 u55 55) u75 75) u119 119),Z621⟩,⟨(R u32 Z1575 32),Z5225,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6008 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,(R Z6797 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4820,(R (R Z7517 u89 89) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z5351,Z1808,Z1808⟩,⟨(R u113 Z2506 113),(R Z6266 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3514,(R (R Z6897 u55 55) u119 119),Z3514,Z3514⟩⟩,⟨⟨(R Z1116 u21 21),Z4966,(R (R (R Z7719 u55 55) u89 89) u119 119),(R Z1116 u21 21)⟩,⟨(R u48 Z2045 48),Z5545,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),Z6446,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3762,(R (R Z7032 u55 55) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4039,(R Z7294 u75 75),(R Z323 u3 3)⟩,⟨(R u96 Z1444 96),Z5086,(R (R Z7851 u55 55) u119 119),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z5806,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3130 u57 57),(R Z6718 u68 68),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4623,Z7421,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5257,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z6048,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,(R (R (R Z6834 u68 68) u89 89) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4900,(R (R (R Z7557 u55 55) u118 118) u119 119),(R (R Z933 u66 66) u81 81)⟩,⟨Z1881,Z5374,Z1881,Z1881⟩,⟨(R Z2626 u119 119),Z6298,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3566,Z6939,Z3566,Z3566⟩⟩,⟨⟨(R u85 Z1188 85),Z4991,(R (R Z7772 u55 55) u119 119),(R u85 Z1188 85)⟩,⟨(R Z2105 u9 9),Z5592,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2976,(R Z6528 u89 89),Z2976,Z2976⟩,⟨Z3817,Z7069,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z7077 u118 118),(R u1 Z6 1)⟩,⟨(R u32 Z1215 32),Z4996,(R Z7777 u118 118),(R u32 Z1215 32)⟩,⟨Z2121,Z5612,Z2121,Z2121⟩,⟨Z2989,Z6576,Z2989,Z2989⟩⟩,⟨⟨(R u67 Z344 67),Z4065,(R (R (R Z7303 u55 55) u75 75) u119 119),(R u67 Z344 67)⟩,⟨(R u96 Z1452 96),Z5127,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z5825,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),(R Z6725 u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z679,Z4643,(R (R (R Z7440 u55 55) u89 89) u119 119),Z679⟩,⟨(R u32 Z1632 32),Z5263,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z6074,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3390,(R Z6848 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z958 u51 51),Z4907,(R Z7582 u89 89),(R Z958 u51 51)⟩,⟨Z1892,Z5380,Z1892,Z1892⟩,⟨Z2648,Z6318,Z2648,Z2648⟩,⟨Z3614,(R Z6948 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z156,Z3860,Z7105,Z156⟩,⟨(R Z1275 u9 9),Z5018,Z7796,(R Z1275 u9 9)⟩,⟨(R u74 Z2169 74),Z5683,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6610 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z404 u68 68),Z4237,(R Z7362 u75 75),(R Z404 u68 68)⟩,⟨Z1508,Z5156,Z1508,Z1508⟩,⟨Z2316,Z5862,Z2316,Z2316⟩,⟨Z3224,(R Z6745 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z735,Z4739,Z7468,Z735⟩,⟨(R u96 Z1655 96),Z5291,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R Z6126 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,(R (R Z6864 u68 68) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z993,Z4929,(R Z7625 u118 118),Z993⟩,⟨(R u98 Z1955 98),Z5416,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2678,Z6370,Z2678,Z2678⟩,⟨Z3665,(R (R Z6987 u89 89) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z258,Z3878,Z7142,Z258⟩,⟨Z1363,Z5053,(R (R Z7813 u55 55) u119 119),Z1363⟩,⟨Z2203,Z5712,Z2203,Z2203⟩,⟨Z3051,Z6650,Z3051,Z3051⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4331,(R (R Z7378 u75 75) u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5199,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,(R Z5970 u68 68),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6782 u68 68) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z773 u75 75),Z4773,Z7486,(R Z773 u75 75)⟩,⟨Z1765,Z5334,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R Z6238 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3493,(R (R (R Z6880 u55 55) u68 68) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R Z1038 u68 68),Z4945,(R Z7706 u89 89),(R Z1038 u68 68)⟩,⟨Z2014,Z5505,Z2014,Z2014⟩,⟨(R Z2759 u50 50),Z6422,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3710,Z7014,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4009,Z7161,(R Z299 u66 66)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5072,(R (R Z7837 u55 55) u119 119),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),Z5764,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3105,(R (R Z6692 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z633,Z4503,Z7404,Z633⟩,⟨(R u32 Z1580 32),Z5237,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z6020 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,(R Z6811 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z897,Z4848,Z7533,Z897⟩,⟨Z1826,Z5358,Z1826,Z1826⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z6276 u75 75) u118 118),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3531,(R (R Z6921 u75 75) u89 89),Z3531,Z3531⟩⟩,⟨⟨(R u85 Z1126 85),Z4971,(R (R Z7725 u89 89) u118 118),(R u85 Z1126 85)⟩,⟨(R u112 Z2061 112),Z5560,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),(R Z6503 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3769,(R (R Z7057 u75 75) u89 89),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3842,Z7082,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1221 32),Z5000,(R (R Z7783 u55 55) u119 119),(R u32 Z1221 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5653,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2994,(R Z6584 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z353,Z4115,(R Z7311 u75 75),Z353⟩,⟨Z1466,Z5137,Z1466,Z1466⟩,⟨(R u112 Z2281 112),Z5834,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R Z6730 u68 68),Z3163,Z3163⟩⟩,⟨⟨(R Z693 u10 10),Z4671,Z7453,(R Z693 u10 10)⟩,⟨(R u96 Z1643 96),Z5267,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R Z6084 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,(R (R (R Z6852 u55 55) u68 68) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z967,Z4913,(R Z7586 u89 89),Z967⟩,⟨Z1897,Z5390,Z1897,Z1897⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6330 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3618,(R (R Z6955 u55 55) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3864,(R Z7121 u89 89),Z161⟩,⟨Z1307,Z5028,Z7800,Z1307⟩,⟨(R u98 Z2176 98),Z5693,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3032,Z6624,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z501 74),Z4245,(R (R (R Z7366 u55 55) u75 75) u119 119),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),Z5178,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z5871,Z2326,Z2326⟩,⟨(R Z3235 u55 55),(R (R Z6766 u68 68) u75 75),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z739,Z4746,Z7472,Z739⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2462 48),Z6142,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3447,(R Z6868 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z1005,Z4933,(R (R Z7629 u55 55) u119 119),Z1005⟩,⟨(R u98 Z1968 98),Z5441,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2687 49),(R (R Z6385 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3675,Z7001,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z265,Z3882,(R Z7147 u118 118),Z265⟩,⟨Z1374,Z5058,(R (R Z7819 u55 55) u119 119),Z1374⟩,⟨Z2209,Z5726,Z2209,Z2209⟩,⟨Z3075,Z6662,Z3075,Z3075⟩⟩,⟨⟨(R Z588 u10 10),Z4389,(R Z7382 u75 75),(R Z588 u10 10)⟩,⟨(R u96 Z1558 96),Z5203,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,(R (R Z5986 u68 68) u89 89),Z2343,Z2343⟩,⟨Z3317,(R (R Z6788 u68 68) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4778,Z7492,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5342,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z6249 u75 75) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩,⟨⟨(R u85 Z1070 85),Z4949,(R Z7711 u89 89),(R u85 Z1070 85)⟩,⟨(R Z2024 u119 119),Z5524,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2865 u55 55),(R Z6432 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3735,(R (R Z7018 u55 55) u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z308,Z4023,(R Z7165 u118 118),Z308⟩,⟨(R u32 Z1420 32),Z5076,(R (R (R Z7843 u55 55) u118 118) u119 119),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z5776,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3113,(R (R Z6700 u55 55) u119 119),Z3113,Z3113⟩⟩,⟨⟨(R Z640 u9 9),Z4571,Z7408,(R Z640 u9 9)⟩,⟨(R u96 Z1600 96),Z5247,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z6030,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z6815 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z908 u50 50),Z4862,Z7539,(R Z908 u50 50)⟩,⟨(R u98 Z1846 98),Z5362,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6284 u75 75),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3553,(R Z6929 u75 75),Z3553,Z3553⟩⟩,⟨⟨Z1148,Z4976,(R (R (R Z7729 u55 55) u89 89) u119 119),Z1148⟩,⟨(R u112 Z2070 112),Z5574,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R Z6512 u89 89),Z2959,Z2959⟩,⟨Z3793,(R Z7062 u75 75),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3852,Z7093,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1236 96),Z5006,(R Z7788 u118 118),(R u96 Z1236 96)⟩,⟨Z2142,Z5667,Z2142,Z2142⟩,⟨Z2998,(R (R Z6588 u55 55) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z377,Z4197,(R (R Z7345 u75 75) u89 89),Z377⟩,⟨Z1485,Z5143,Z1485,Z1485⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨Z3182,(R Z6735 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z702 74),Z4711,(R (R Z7457 u55 55) u119 119),(R u74 Z702 74)⟩,⟨(R u96 Z1647 96),Z5271,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z6094,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,(R Z6856 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u67 Z972 67),Z4921,(R (R Z7601 u55 55) u119 119),(R u67 Z972 67)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5397,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2670,Z6340,Z2670,Z2670⟩,⟨Z3644,Z6963,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3870,(R Z7125 u89 89),(R u1 Z199 1)⟩,⟨(R Z1333 u10 10),Z5033,(R (R Z7804 u55 55) u119 119),(R Z1333 u10 10)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5697,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3042,(R Z6634 u118 118),Z3042,Z3042⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4257,(R Z7370 u75 75),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5186,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2331,Z5942,Z2331,Z2331⟩,⟨Z3260,(R (R Z6772 u68 68) u75 75),Z3260,Z3260⟩⟩,⟨⟨Z743,Z4750,Z7476,Z743⟩,⟨(R u98 Z1750 98),Z5309,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u48 Z2471 48),(R Z6152 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R Z6872 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z1016,Z4937,(R Z7697 u89 89),Z1016⟩,⟨Z1981,Z5466,Z1981,Z1981⟩,⟨Z2738,Z6392,Z2738,Z2738⟩,⟨Z3684,Z7006,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z287,Z3975,Z7151,Z287⟩,⟨Z1379,Z5063,(R Z7826 u118 118),Z1379⟩,⟨Z2223,Z5741,Z2223,Z2223⟩,⟨Z3081,Z6670,Z3081,Z3081⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4459,(R (R Z7391 u75 75) u118 118),(R (R Z616 u68 68) u75 75)⟩,⟨Z1572,Z5212,Z1572,Z1572⟩,⟨Z2347,(R Z6002 u68 68),Z2347,Z2347⟩,⟨Z3321,(R Z6792 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4787,(R Z7513 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,Z5347,Z1799,Z1799⟩,⟨(R u49 Z2500 49),(R Z6260 u75 75),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3506,Z6893,Z3506,Z3506⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4956,(R Z7716 u89 89),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2038 48),Z5542,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6440,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3759,(R (R (R Z7027 u55 55) u118 118) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z316,Z4033,(R (R Z7169 u55 55) u119 119),Z316⟩,⟨(R u32 Z1431 32),Z5082,(R Z7848 u118 118),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z5787,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3120,(R Z6713 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z654,Z4587,(R Z7418 u118 118),Z654⟩,⟨(R u96 Z1604 96),Z5253,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z6043,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,(R (R Z6831 u68 68) u89 89),Z3357,Z3357⟩⟩,⟨⟨Z927,Z4880,(R (R Z7548 u55 55) u119 119),Z927⟩,⟨(R Z1869 u68 68),Z5367,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2615 113),(R Z6292 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3560,Z6933,Z3560,Z3560⟩⟩,⟨⟨(R u85 Z1177 85),Z4981,Z7769,(R u85 Z1177 85)⟩,⟨(R u112 Z2076 112),Z5585,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6522 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3810,(R Z7066 u75 75),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3856,Z7100,Z152⟩,⟨(R u96 Z1244 96),Z5014,(R (R Z7792 u55 55) u119 119),(R u96 Z1244 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5674,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3009,Z6596,Z3009,Z3009⟩⟩,⟨⟨Z383,Z4221,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z383⟩,⟨(R u85 Z1500 85),Z5147,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2312,Z5857,Z2312,Z2312⟩,⟨Z3207,(R Z6741 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R u74 Z714 74),Z4727,Z7462,(R u74 Z714 74)⟩,⟨(R u96 Z1651 96),Z5280,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z6110,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z6860 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R Z984 u81 81),Z4925,(R (R Z7608 u55 55) u119 119),(R Z984 u81 81)⟩,⟨(R Z1946 u34 34),Z5407,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2674,(R Z6358 u89 89),Z2674,Z2674⟩,⟨Z3656,(R Z6983 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3874,Z7138,(R u1 Z212 1)⟩,⟨(R u74 Z1353 74),Z5042,(R (R (R Z7808 u55 55) u118 118) u119 119),(R u74 Z1353 74)⟩,⟨Z2193,Z5706,Z2193,Z2193⟩,⟨Z3047,Z6642,Z3047,Z3047⟩⟩,⟨⟨Z519,Z4301,(R Z7374 u75 75),Z519⟩,⟨(R u32 Z1534 32),Z5195,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R Z5960 u68 68),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6776 u68 68) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z766,Z4763,(R Z7481 u118 118),Z766⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5327,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2475 112),Z6162,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3465,(R (R Z6876 u68 68) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1028,Z4941,(R (R (R Z7701 u55 55) u89 89) u119 119),Z1028⟩,⟨Z1999,Z5491,Z1999,Z1999⟩,⟨Z2750,(R Z6408 u89 89),Z2750,Z2750⟩,⟨Z3703,Z7010,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3987,Z7155,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1408 u89 89),Z5068,Z7830,(R Z1408 u89 89)⟩,⟨Z2232,Z5745,Z2232,Z2232⟩,⟨Z3100,(R Z6680 u118 118),Z3100,Z3100⟩⟩,⟨⟨Z622,Z4483,(R Z7395 u75 75),Z622⟩,⟨(R u32 Z1576 32),Z5229,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R (R Z6012 u68 68) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z6798 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4839,(R (R (R Z7518 u55 55) u89 89) u119 119),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u67 Z1809 67),Z5353,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2508 113),(R Z6268 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3515,Z6898,Z3515,Z3515⟩⟩,⟨⟨(R Z1119 u21 21),Z4967,(R Z7720 u89 89),(R Z1119 u21 21)⟩,⟨(R u48 Z2047 48),Z5546,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),Z6448,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3763,(R (R Z7033 u55 55) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4041,(R (R Z7296 u75 75) u89 89),(R Z326 u3 3)⟩,⟨(R u96 Z1445 96),Z5092,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z5813,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,(R (R Z6720 u68 68) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z668 u69 69),Z4625,(R Z7435 u89 89),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),Z5258,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z6050,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3378,(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4901,(R Z7560 u118 118),(R (R Z934 u66 66) u81 81)⟩,⟨Z1885,Z5375,Z1885,Z1885⟩,⟨Z2628,(R Z6306 u89 89),Z2628,Z2628⟩,⟨Z3589,Z6940,Z3589,Z3589⟩⟩,⟨⟨(R Z1199 u119 119),Z4992,Z7773,(R Z1199 u119 119)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5597,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2978,(R Z6532 u89 89),Z2978,Z2978⟩,⟨Z3823,(R Z7071 u89 89),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R (R Z7078 u55 55) u119 119),(R u1 Z7 1)⟩,⟨(R u32 Z1216 32),Z4997,(R (R Z7778 u55 55) u119 119),(R u32 Z1216 32)⟩,⟨(R Z2130 u97 97),Z5624,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2990,Z6578,Z2990,Z2990⟩⟩,⟨⟨(R u67 Z345 67),Z4067,(R Z7304 u75 75),(R u67 Z345 67)⟩,⟨(R u96 Z1456 96),Z5128,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z5826,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u117 117),(R (R Z6726 u68 68) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z680,Z4647,(R Z7441 u89 89),Z680⟩,⟨(R u32 Z1633 32),Z5264,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z6076,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,(R Z6849 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4909,(R (R Z7583 u89 89) u118 118),(R (R Z959 u3 3) u51 51)⟩,⟨Z1893,Z5381,Z1893,Z1893⟩,⟨(R (R Z2649 u50 50) u51 51),Z6322,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3615,Z6950,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z158,Z3861,Z7106,Z158⟩,⟨(R (R Z1278 u9 9) u57 57),Z5019,Z7797,(R (R Z1278 u9 9) u57 57)⟩,⟨(R u98 Z2170 98),Z5684,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6614 u55 55) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z405 u68 68),Z4239,(R Z7363 u75 75),(R Z405 u68 68)⟩,⟨(R u85 Z1512 85),Z5160,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2317,Z5865,Z2317,Z2317⟩,⟨(R Z3232 u55 55),(R Z6746 u68 68),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z736,Z4741,(R Z7469 u118 118),Z736⟩,⟨(R u96 Z1656 96),Z5293,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R Z6128 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3443,(R (R (R Z6865 u55 55) u68 68) u119 119),Z3443,Z3443⟩⟩,⟨⟨Z995,Z4930,(R Z7626 u118 118),Z995⟩,⟨(R u98 Z1957 98),Z5417,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2679,Z6374,Z2679,Z2679⟩,⟨Z3668,(R (R (R Z6988 u55 55) u89 89) u119 119),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z260,Z3879,Z7143,Z260⟩,⟨Z1368,Z5055,(R (R Z7814 u55 55) u119 119),Z1368⟩,⟨Z2204,Z5714,Z2204,Z2204⟩,⟨Z3052,(R Z6656 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4355,(R (R (R Z7379 u55 55) u75 75) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5200,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R Z5971 u68 68),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6784 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z774,Z4774,Z7487,Z774⟩,⟨(R Z1786 u51 51),Z5336,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2480 112),(R Z6240 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3495,(R Z6882 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R Z1039 u68 68),Z4946,(R (R Z7707 u89 89) u118 118),(R Z1039 u68 68)⟩,⟨Z2016,Z5506,Z2016,Z2016⟩,⟨Z2840,Z6424,Z2840,Z2840⟩,⟨Z3715,Z7015,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z300,Z4011,Z7162,Z300⟩,⟨Z1413,Z5073,(R (R Z7838 u55 55) u119 119),Z1413⟩,⟨(R Z2240 u75 75),Z5765,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3107,(R (R Z6694 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z634,Z4507,Z7405,Z634⟩,⟨(R u32 Z1581 32),Z5239,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z6022 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,(R Z6812 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R Z905 u50 50),Z4853,(R Z7534 u118 118),(R Z905 u50 50)⟩,⟨Z1828,Z5359,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3533,(R Z6923 u75 75),Z3533,Z3533⟩⟩,⟨⟨(R u85 Z1127 85),Z4972,(R (R Z7726 u89 89) u118 118),(R u85 Z1127 85)⟩,⟨(R u112 Z2064 112),Z5562,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2942 u89 89),(R Z6506 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3771,(R Z7059 u75 75),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3847,(R Z7084 u89 89),(R u1 Z36 1)⟩,⟨(R u96 Z1229 96),Z5001,Z7784,(R u96 Z1229 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5658,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2995,(R (R Z6585 u55 55) u119 119),Z2995,Z2995⟩⟩,⟨⟨Z354,Z4121,(R Z7312 u75 75),Z354⟩,⟨Z1472,Z5138,Z1472,Z1472⟩,⟨(R u112 Z2285 112),Z5836,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R (R Z6732 u68 68) u75 75),Z3175,Z3175⟩⟩,⟨⟨(R Z694 u10 10),Z4683,Z7454,(R Z694 u10 10)⟩,⟨(R u96 Z1644 96),Z5268,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R (R Z6086 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3422,(R Z6853 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u67 Z968 67),Z4915,(R Z7587 u89 89),(R u67 Z968 67)⟩,⟨Z1899,Z5391,Z1899,Z1899⟩,⟨Z2660,(R (R Z6334 u55 55) u119 119),Z2660,Z2660⟩,⟨Z3619,Z6956,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3866,(R Z7122 u89 89),(R Z164 u3 3)⟩,⟨Z1316,Z5029,Z7801,Z1316⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5694,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3035,Z6626,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z504 74),Z4247,(R Z7367 u75 75),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z5183,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,Z5872,Z2327,Z2327⟩,⟨(R Z3236 u55 55),(R (R (R Z6768 u68 68) u75 75) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z740,Z4747,Z7473,Z740⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5304,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2463 48),Z6146,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3451,(R (R Z6869 u68 68) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z1010,Z4934,Z7630,Z1010⟩,⟨(R Z1974 u118 118),Z5453,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2698 49),(R (R Z6387 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3677,Z7002,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z268,Z3883,(R (R Z7148 u55 55) u119 119),Z268⟩,⟨Z1375,Z5060,Z7820,Z1375⟩,⟨Z2210,Z5727,Z2210,Z2210⟩,⟨Z3077,Z6664,Z3077,Z3077⟩⟩,⟨⟨Z590,Z4405,(R (R (R Z7384 u55 55) u75 75) u119 119),Z590⟩,⟨(R u96 Z1559 96),Z5205,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,(R Z5994 u68 68),Z2344,Z2344⟩,⟨Z3318,(R (R (R Z6789 u55 55) u68 68) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4779,Z7493,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5344,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z6250 u75 75) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4950,(R Z7712 u89 89),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2025,Z5526,Z2025,Z2025⟩,⟨Z2866,(R (R Z6434 u55 55) u119 119),Z2866,Z2866⟩,⟨Z3737,(R (R Z7023 u55 55) u119 119),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z309,Z4025,(R Z7166 u118 118),Z309⟩,⟨(R u32 Z1425 32),Z5077,(R (R (R Z7844 u55 55) u118 118) u119 119),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z5784,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3114,Z6704,Z3114,Z3114⟩⟩,⟨⟨(R Z644 u9 9),Z4575,Z7409,(R Z644 u9 9)⟩,⟨(R u96 Z1601 96),Z5248,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z6032,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,(R Z6816 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z920,Z4865,Z7540,Z920⟩,⟨(R u98 Z1847 98),Z5363,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2603 113),(R Z6286 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3555,(R Z6930 u75 75),Z3555,Z3555⟩⟩,⟨⟨Z1165,Z4977,(R Z7730 u89 89),Z1165⟩,⟨(R u112 Z2071 112),Z5576,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R (R Z6516 u89 89) u118 118),Z2962,Z2962⟩,⟨Z3794,(R (R Z7063 u75 75) u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3853,Z7094,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1238 96),Z5007,(R Z7789 u118 118),(R u96 Z1238 96)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5668,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2999,Z6590,Z2999,Z2999⟩⟩,⟨⟨Z378,Z4205,(R (R Z7346 u75 75) u89 89),Z378⟩,⟨(R Z1488 u21 21),Z5144,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2300,Z5854,Z2300,Z2300⟩,⟨Z3184,(R (R Z6737 u68 68) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z703 74),Z4717,Z7458,(R u74 Z703 74)⟩,⟨(R u96 Z1648 96),Z5272,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z6096,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,(R Z6857 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u67 Z979 67),Z4922,Z7605,(R u67 Z979 67)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5403,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2671,Z6342,Z2671,Z2671⟩,⟨Z3647,(R (R Z6967 u55 55) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3871,(R Z7126 u89 89),(R u1 Z201 1)⟩,⟨(R u74 Z1347 74),Z5034,Z7805,(R u74 Z1347 74)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5702,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3043,(R Z6636 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4267,(R Z7371 u75 75),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5189,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,(R Z5954 u68 68),Z2332,Z2332⟩,⟨(R Z3261 u119 119),(R (R Z6773 u68 68) u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z748,Z4751,Z7477,Z748⟩,⟨(R u98 Z1752 98),Z5312,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2472 112),(R (R Z6154 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,(R Z6873 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z1017,Z4938,(R Z7698 u89 89),Z1017⟩,⟨Z1990,Z5467,Z1990,Z1990⟩,⟨Z2743,Z6394,Z2743,Z2743⟩,⟨Z3697,Z7007,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z288,Z3977,Z7152,Z288⟩,⟨Z1380,Z5064,(R (R Z7827 u55 55) u119 119),Z1380⟩,⟨Z2226,Z5742,Z2226,Z2226⟩,⟨Z3086,Z6672,Z3086,Z3086⟩⟩,⟨⟨Z618,Z4463,(R (R (R Z7392 u55 55) u75 75) u119 119),Z618⟩,⟨(R u32 Z1573 32),Z5217,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R Z6004 u68 68),Z2348,Z2348⟩,⟨Z3322,(R Z6793 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4793,(R Z7514 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u67 Z1800 67),Z5348,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u49 Z2501 49),(R Z6262 u75 75),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3510,Z6894,Z3510,Z3510⟩⟩,⟨⟨Z1095,Z4958,(R Z7717 u89 89),Z1095⟩,⟨(R u48 Z2039 48),Z5543,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2891 u119 119),Z6442,(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3760,(R Z7029 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z320,Z4035,Z7170,Z320⟩,⟨(R u32 Z1432 32),Z5083,(R (R Z7849 u55 55) u119 119),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z5788,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R (R Z6715 u68 68) u75 75),Z3121,Z3121⟩⟩,⟨⟨Z660,Z4617,(R (R Z7419 u55 55) u119 119),Z660⟩,⟨(R u96 Z1605 96),Z5254,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z6044,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3359,(R (R Z6832 u68 68) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4882,Z7550,(R (R Z930 u66 66) u81 81)⟩,⟨Z1871,Z5368,Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6294,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3561,(R Z6935 u89 89),Z3561,Z3561⟩⟩,⟨⟨(R u85 Z1185 85),Z4983,Z7770,(R u85 Z1185 85)⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6524 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3813,(R Z7067 u75 75),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3857,(R Z7102 u118 118),Z153⟩,⟨(R u96 Z1245 96),Z5015,(R (R Z7793 u55 55) u119 119),(R u96 Z1245 96)⟩,⟨(R u98 Z2164 98),Z5679,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3018,Z6598,Z3018,Z3018⟩⟩,⟨⟨(R Z400 u68 68),Z4227,(R (R Z7350 u75 75) u89 89),(R Z400 u68 68)⟩,⟨(R u85 Z1501 85),Z5151,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2313,Z5859,Z2313,Z2313⟩,⟨(R Z3208 u118 118),(R Z6742 u68 68),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u74 Z715 74),Z4731,(R (R Z7464 u55 55) u119 119),(R u74 Z715 74)⟩,⟨(R u96 Z1652 96),Z5284,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z6114,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R Z6861 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z989,Z4926,(R (R Z7614 u55 55) u119 119),Z989⟩,⟨(R Z1950 u34 34),Z5413,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2675,(R Z6359 u89 89),Z2675,Z2675⟩,⟨Z3660,(R Z6984 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z247,Z3875,Z7139,Z247⟩,⟨(R Z1355 u89 89),Z5043,(R Z7809 u118 118),(R Z1355 u89 89)⟩,⟨Z2198,Z5707,Z2198,Z2198⟩,⟨Z3048,Z6644,Z3048,Z3048⟩⟩,⟨⟨Z522,Z4303,(R Z7375 u75 75),Z522⟩,⟨(R u32 Z1535 32),Z5196,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,(R (R Z5966 u68 68) u75 75),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6777 u68 68) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z770,Z4768,(R (R Z7483 u55 55) u119 119),Z770⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5328,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u112 Z2476 112),Z6164,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3488,(R (R Z6877 u68 68) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z1030,Z4942,(R Z7702 u89 89),Z1030⟩,⟨Z2004,Z5492,Z2004,Z2004⟩,⟨Z2754,Z6414,Z2754,Z2754⟩,⟨Z3704,(R Z7011 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3993,Z7157,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5069,(R (R (R Z7833 u55 55) u118 118) u119 119),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2236,Z5746,Z2236,Z2236⟩,⟨Z3101,(R Z6682 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z627,Z4491,(R Z7396 u75 75),Z627⟩,⟨(R u32 Z1577 32),Z5230,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z6014 u55 55) u68 68) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R (R Z6801 u68 68) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4840,(R Z7520 u89 89),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u67 Z1810 67),Z5355,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2512 113),(R Z6270 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3527,(R Z6917 u75 75),Z3527,Z3527⟩⟩,⟨⟨Z1121,Z4968,(R Z7721 u89 89),Z1121⟩,⟨(R u48 Z2048 48),Z5547,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),(R Z6498 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3764,(R Z7053 u75 75),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4043,(R Z7298 u75 75),(R u67 Z331 67)⟩,⟨(R u96 Z1446 96),Z5097,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z5815,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3150,(R Z6722 u68 68),Z3150,Z3150⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4627,(R Z7437 u89 89),(R (R Z669 u69 69) u73 73)⟩,⟨Z1624,Z5259,Z1624,Z1624⟩,⟨(R u112 Z2390 112),(R Z6058 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3380,(R (R Z6836 u68 68) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z936,Z4903,(R (R Z7561 u55 55) u119 119),Z936⟩,⟨Z1886,Z5376,Z1886,Z1886⟩,⟨Z2645,(R Z6308 u89 89),Z2645,Z2645⟩,⟨Z3594,(R (R Z6942 u55 55) u119 119),Z3594,Z3594⟩⟩,⟨⟨(R u32 Z1203 32),Z4993,Z7774,(R u32 Z1203 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5603,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2984,Z6570,Z2984,Z2984⟩,⟨Z3826,Z7073,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3831,Z7079,(R u1 Z13 1)⟩,⟨(R u32 Z1218 32),Z4998,Z7779,(R u32 Z1218 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5649,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2991,Z6580,Z2991,Z2991⟩⟩,⟨⟨Z346,Z4091,(R Z7305 u75 75),Z346⟩,⟨(R u96 Z1457 96),Z5132,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z5827,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3157 u117 117),(R (R (R Z6727 u55 55) u68 68) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z681,Z4663,(R Z7442 u89 89),Z681⟩,⟨(R u32 Z1635 32),Z5265,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2405 48),Z6078,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,(R Z6850 u68 68),Z3394,Z3394⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4910,(R (R (R Z7584 u55 55) u89 89) u119 119),(R (R Z960 u3 3) u51 51)⟩,⟨Z1894,Z5387,Z1894,Z1894⟩,⟨(R (R Z2650 u50 50) u51 51),Z6326,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3616,Z6952,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3862,(R Z7119 u89 89),Z159⟩,⟨(R (R Z1279 u9 9) u57 57),Z5020,(R Z7798 u118 118),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5685,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3026,(R (R Z6616 u55 55) u119 119),Z3026,Z3026⟩⟩,⟨⟨(R u74 Z497 74),Z4241,(R Z7364 u75 75),(R u74 Z497 74)⟩,⟨(R Z1515 u89 89),Z5164,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2318,Z5869,Z2318,Z2318⟩,⟨(R Z3233 u55 55),(R Z6747 u68 68),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z737,Z4743,(R (R Z7470 u55 55) u119 119),Z737⟩,⟨(R u96 Z1657 96),Z5298,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6134,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,(R Z6866 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z997,Z4931,(R (R Z7627 u55 55) u119 119),Z997⟩,⟨Z1959,Z5436,Z1959,Z1959⟩,⟨Z2680,Z6378,Z2680,Z2680⟩,⟨Z3670,(R Z6990 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z261,Z3880,Z7145,Z261⟩,⟨Z1371,Z5056,Z7816,Z1371⟩,⟨Z2205,Z5720,Z2205,Z2205⟩,⟨Z3054,(R (R Z6658 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4359,(R Z7380 u75 75),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5201,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,(R Z5974 u68 68),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6786 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z775 u75 75),Z4775,Z7488,(R Z775 u75 75)⟩,⟨(R Z1787 u3 3),Z5337,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2481 112),(R Z6242 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3496,(R Z6885 u75 75),Z3496,Z3496⟩⟩,⟨⟨(R Z1040 u68 68),Z4947,(R (R (R Z7708 u55 55) u89 89) u119 119),(R Z1040 u68 68)⟩,⟨Z2018,Z5508,Z2018,Z2018⟩,⟨Z2852,Z6426,Z2852,Z2852⟩,⟨Z3716,Z7016,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z303,Z4017,(R (R (R Z7163 u55 55) u118 118) u119 119),Z303⟩,⟨(R u32 Z1414 32),Z5074,(R (R Z7839 u55 55) u119 119),(R u32 Z1414 32)⟩,⟨(R Z2241 u75 75),Z5771,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3108,(R (R Z6696 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z638,Z4511,(R Z7406 u118 118),Z638⟩,⟨(R u32 Z1582 32),Z5241,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R Z6024 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R (R Z6813 u68 68) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z906 u50 50),Z4854,(R (R Z7535 u55 55) u119 119),(R Z906 u50 50)⟩,⟨(R Z1844 u34 34),Z5360,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3536,(R Z6924 u75 75),Z3536,Z3536⟩⟩,⟨⟨(R u85 Z1129 85),Z4973,(R (R (R Z7727 u55 55) u89 89) u119 119),(R u85 Z1129 85)⟩,⟨(R u112 Z2065 112),Z5563,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R Z6508 u89 89),Z2946,Z2946⟩,⟨Z3773,(R Z7060 u75 75),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3848,Z7089,(R u1 Z38 1)⟩,⟨(R u96 Z1232 96),Z5002,Z7786,(R u96 Z1232 96)⟩,⟨Z2136,Z5665,Z2136,Z2136⟩,⟨Z2996,(R (R Z6586 u55 55) u119 119),Z2996,Z2996⟩⟩,⟨⟨Z359,Z4133,(R (R (R Z7316 u55 55) u75 75) u119 119),Z359⟩,⟨Z1473,Z5141,Z1473,Z1473⟩,⟨(R u112 Z2286 112),Z5837,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3180,(R Z6733 u68 68),Z3180,Z3180⟩⟩,⟨⟨Z695,Z4691,Z7455,Z695⟩,⟨(R u96 Z1645 96),Z5269,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R (R Z6088 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3424,(R Z6854 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z969,Z4916,Z7597,Z969⟩,⟨(R (R Z1919 u69 69) u97 97),Z5393,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2662,(R (R Z6336 u55 55) u119 119),Z2662,Z2662⟩,⟨Z3620,Z6957,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3868,(R (R Z7123 u89 89) u118 118),(R Z165 u3 3)⟩,⟨(R Z1328 u10 10),Z5030,Z7802,(R Z1328 u10 10)⟩,⟨(R u74 Z2178 74),Z5695,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3037,Z6630,Z3037,Z3037⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4251,(R Z7368 u75 75),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5184,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,Z5930,Z2328,Z2328⟩,⟨Z3249,(R (R Z6770 u68 68) u75 75),Z3249,Z3249⟩⟩,⟨⟨Z741,Z4748,(R Z7474 u118 118),Z741⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5305,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2466 48),Z6148,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,(R (R (R Z6870 u55 55) u68 68) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1014,Z4935,Z7631,Z1014⟩,⟨Z1977,Z5454,Z1977,Z1977⟩,⟨Z2736,(R (R Z6388 u55 55) u119 119),Z2736,Z2736⟩,⟨Z3680,(R Z7004 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z270,Z3885,Z7149,Z270⟩,⟨Z1376,Z5061,Z7821,Z1376⟩,⟨Z2217,Z5733,Z2217,Z2217⟩,⟨Z3078,Z6666,Z3078,Z3078⟩⟩,⟨⟨(R Z591 u10 10),Z4413,(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),(R Z591 u10 10)⟩,⟨(R u96 Z1560 96),Z5206,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,(R Z5996 u68 68),Z2345,Z2345⟩,⟨Z3319,(R Z6790 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4780,(R (R Z7497 u55 55) u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5345,Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R Z6252 u75 75) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R Z6890 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4951,(R (R Z7713 u89 89) u118 118),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2027 u119 119),Z5529,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6436 u55 55) u119 119),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3756,Z7025,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z310,Z4027,(R (R Z7167 u55 55) u119 119),Z310⟩,⟨(R u32 Z1426 32),Z5078,(R (R (R Z7845 u55 55) u118 118) u119 119),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z5785,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z6710,Z3115,Z3115⟩⟩,⟨⟨Z647,Z4579,Z7410,Z647⟩,⟨(R u96 Z1602 96),Z5250,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R Z6038 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,(R Z6817 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z922,Z4875,(R (R Z7542 u55 55) u119 119),Z922⟩,⟨(R u98 Z1856 98),Z5365,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2604 113),(R Z6288 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3557,(R Z6931 u75 75),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z4978,(R Z7731 u89 89),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2073 112),Z5581,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,(R (R (R Z6518 u55 55) u89 89) u119 119),Z2965,Z2965⟩,⟨Z3799,(R (R (R Z7064 u55 55) u75 75) u119 119),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3854,(R Z7096 u89 89),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1241 96),Z5012,(R Z7790 u118 118),(R u96 Z1241 96)⟩,⟨(R Z2159 u10 10),Z5669,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3005,Z6592,Z3005,Z3005⟩⟩,⟨⟨Z379,Z4207,(R (R Z7347 u75 75) u89 89),Z379⟩,⟨Z1489,Z5145,Z1489,Z1489⟩,⟨Z2306,Z5855,Z2306,Z2306⟩,⟨(R Z3205 u118 118),(R Z6739 u68 68),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u74 Z704 74),Z4719,Z7459,(R u74 Z704 74)⟩,⟨(R u96 Z1649 96),Z5274,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z6106 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,(R (R Z6858 u68 68) u118 118),Z3430,Z3430⟩⟩,⟨⟨Z980,Z4923,Z7606,Z980⟩,⟨Z1924,Z5404,Z1924,Z1924⟩,⟨Z2672,Z6344,Z2672,Z2672⟩,⟨Z3649,Z6969,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3872,(R Z7127 u89 89),(R u1 Z205 1)⟩,⟨(R u74 Z1349 74),Z5035,Z7806,(R u74 Z1349 74)⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨Z3045,(R (R Z6638 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4275,(R (R Z7372 u75 75) u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5193,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R Z5956 u68 68),Z2333,Z2333⟩,⟨(R Z3262 u119 119),(R (R (R Z6774 u68 68) u75 75) u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z749,Z4752,(R (R (R Z7479 u55 55) u118 118) u119 119),Z749⟩,⟨(R u98 Z1755 98),Z5317,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2473 112),(R (R Z6156 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,(R (R (R (R Z6874 u55 55) u68 68) u118 118) u119 119),Z3458,Z3458⟩⟩,⟨⟨Z1019,Z4939,(R Z7699 u89 89),Z1019⟩,⟨Z1992,Z5470,Z1992,Z1992⟩,⟨Z2748,Z6398,Z2748,Z2748⟩,⟨Z3699,Z7008,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z289,Z3981,(R Z7153 u118 118),Z289⟩,⟨Z1404,Z5066,(R (R Z7828 u55 55) u119 119),Z1404⟩,⟨Z2227,Z5743,Z2227,Z2227⟩,⟨Z3092,(R (R (R Z6675 u55 55) u118 118) u119 119),Z3092,Z3092⟩⟩,⟨⟨Z620,Z4475,(R (R (R Z7393 u55 55) u75 75) u119 119),Z620⟩,⟨(R u32 Z1574 32),Z5222,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6006 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,(R (R Z6795 u68 68) u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4816,(R Z7516 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u67 Z1801 67),Z5349,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6264 u75 75),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3512,Z6895,Z3512,Z3512⟩⟩,⟨⟨Z1114,Z4960,(R (R Z7718 u89 89) u118 118),Z1114⟩,⟨(R u48 Z2041 48),Z5544,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2892 u118 118),Z6444,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3761,(R (R Z7031 u55 55) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4037,(R Z7293 u75 75),(R Z322 u3 3)⟩,⟨(R u96 Z1440 96),Z5085,(R (R Z7850 u55 55) u119 119),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z5801,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3126 u57 57),(R Z6716 u68 68),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4619,Z7420,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z5255,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z6046,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,(R (R Z6833 u68 68) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4889,(R (R Z7553 u55 55) u119 119),(R (R Z932 u66 66) u81 81)⟩,⟨Z1879,Z5373,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6296,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3564,Z6937,Z3564,Z3564⟩⟩,⟨⟨(R u85 Z1186 85),Z4985,(R Z7771 u118 118),(R u85 Z1186 85)⟩,⟨Z2084,Z5588,Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6526 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3816,Z7068,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3858,(R (R Z7103 u55 55) u119 119),Z154⟩,⟨(R u96 Z1247 96),Z5016,Z7794,(R u96 Z1247 96)⟩,⟨(R u74 Z2166 74),Z5681,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6602,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z401 u68 68),Z4229,(R (R Z7351 u75 75) u89 89),(R Z401 u68 68)⟩,⟨(R u85 Z1506 85),Z5152,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2314,Z5860,Z2314,Z2314⟩,⟨(R Z3210 u118 118),(R (R Z6743 u68 68) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z721,Z4734,Z7465,Z721⟩,⟨(R u96 Z1653 96),Z5286,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6116,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,(R Z6862 u68 68),Z3436,Z3436⟩⟩,⟨⟨Z990,Z4927,(R (R Z7619 u55 55) u119 119),Z990⟩,⟨(R u98 Z1951 98),Z5414,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2676,(R Z6360 u89 89),Z2676,Z2676⟩,⟨Z3661,(R Z6985 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z249,Z3876,(R Z7140 u118 118),Z249⟩,⟨Z1360,Z5044,(R Z7810 u118 118),Z1360⟩,⟨Z2200,Z5710,Z2200,Z2200⟩,⟨Z3049,Z6646,Z3049,Z3049⟩⟩,⟨⟨Z531,Z4307,(R Z7376 u75 75),Z531⟩,⟨(R u96 Z1546 96),Z5197,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,(R (R Z5968 u68 68) u75 75),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6778 u68 68) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z771 u75 75),Z4771,(R (R Z7484 u55 55) u119 119),(R Z771 u75 75)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5330,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u112 Z2477 112),(R Z6234 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3489,(R (R (R Z6878 u55 55) u68 68) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R Z1036 u68 68),Z4943,(R Z7704 u89 89),(R Z1036 u68 68)⟩,⟨Z2007,Z5496,Z2007,Z2007⟩,⟨(R Z2755 u50 50),Z6416,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3706,(R (R Z7012 u55 55) u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4001,(R (R Z7159 u55 55) u119 119),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5070,(R Z7834 u118 118),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2237 u75 75),Z5749,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3103,(R Z6684 u118 118),Z3103,Z3103⟩⟩,⟨⟨Z628,Z4499,(R Z7397 u75 75),Z628⟩,⟨(R u32 Z1578 32),Z5235,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6016 u55 55) u68 68) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,(R (R (R Z6802 u55 55) u68 68) u119 119),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4843,Z7531,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u97 97),Z5356,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6272 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3528,(R Z6918 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u85 Z1122 85),Z4969,(R Z7722 u89 89),(R u85 Z1122 85)⟩,⟨(R u48 Z2050 48),Z5548,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R Z6501 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3765,(R Z7054 u75 75),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4047,(R Z7301 u75 75),(R u67 Z333 67)⟩,⟨(R u96 Z1450 96),Z5104,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z5816,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u117 117),(R Z6723 u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4635,(R Z7438 u89 89),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z5261,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z6066,Z2401,Z2401⟩,⟨Z3384,(R (R Z6837 u68 68) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z941,Z4904,(R (R Z7562 u55 55) u119 119),Z941⟩,⟨Z1887,Z5377,Z1887,Z1887⟩,⟨Z2646,Z6313,Z2646,Z2646⟩,⟨Z3595,Z6944,Z3595,Z3595⟩⟩,⟨⟨(R u32 Z1210 32),Z4994,Z7775,(R u32 Z1210 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5610,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2985,Z6572,Z2985,Z2985⟩,⟨Z3827,Z7075,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34180 ok34180)
