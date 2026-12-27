import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s14089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11946262578) (lf 57349) (lf 57349)) (lf 16980091067) (lf 2105593) (lf 8855419042361449857082)) (node (lf 82209907429036952849055752) (lf 119860593524939) (lf 3178821) (lf 17248436274)) (node (lf 1302559) (lf 67626341195803) (lf 3506559) (lf 91268860657676)) (node (lf 7583703057) (lf 1657395039200477232) (lf 8043600157037493141532) (lf 97866601611286))) (node (node (node (lf 4765048839) (lf 115462277578826) (lf 4765048839) (lf 4765048839)) (lf 12819292319) (lf 3178765) (lf 747686058225090572)) (node (lf 14228553884) (lf 13893197967) (lf 3277139) (lf 17248993398)) (node (lf 270367) (lf 6241820749) (lf 8043492064049366286352) (lf 675618014128947214)) (node (lf 103366442524850) (lf 140204310192311) (lf 6862945487022662680606) (lf 97866870046746))) (node (node (node (lf 1663117) (lf 1107983372787744818) (lf 1663117) (lf 1663117)) (lf 1515681) (lf 3162395) (lf 141296774512654)) (node (lf 963870386419859607) (lf 14631485651) (lf 3539297) (lf 630578719320277000)) (node (lf 3691307015) (lf 1056857) (lf 7822131139562495524888) (lf 1107963581577854990)) (node (lf 135802505322663) (lf 1702429936701104218) (lf 9297996769550045495326) (lf 557092))) (node (node (lf 918828892453732493) (lf 5302181895) (lf 3506479) (lf 2105380)) (node (lf 1270064576834273307) (lf 135254427492502) (lf 3449251) (lf 801715505026449416)) (node (lf 59926403915789) (lf 16174882985) (lf 7895918118056491204636) (lf 78072573902862)) (node (lf 138001394393267) (lf 114852675792886373586534460) (lf 9297996777246626889772) (lf 135247849947172)))) (node (node (node (node (lf 4630585349) (lf 573508) (lf 4630585349) (lf 4630585349)) (lf 4228341815) (lf 3227907) (lf 9371900864724097204300)) (node (lf 114908697043081) (lf 59928551710733) (lf 3342661) (lf 573473)) (node (lf 34636696870927) (lf 67626072629275) (lf 6641512492847125954576) (lf 115458116829196)) (node (lf 168228903354419) (lf 68727597867061) (lf 8855274910680699322396) (lf 10067214358))) (node (node (node (lf 22541666230281) (lf 137452510462026) (lf 22541666230281) (lf 22541666230281)) (lf 17114325151) (lf 3244303) (lf 88520081833996)) (node (lf 47832447000599) (lf 5436416017) (lf 3490133) (lf 17247862852)) (node (lf 1319071) (lf 8389369885) (lf 7527055287578597376016) (lf 675618017215954958)) (node (lf 93696104730989123407855638) (lf 139654554370230) (lf 8043555122140730982430) (lf 115459056353306))) (node (node (node (lf 111061010333836) (lf 7785513028) (lf 111061010333836) (lf 111061010333836)) (lf 2105505) (lf 3293467) (lf 10066599958)) (node (lf 84628054252200188107210760) (lf 14564368595) (lf 3408241) (lf 5682272789415183171592)) (node (lf 11678318759) (lf 1777825) (lf 7527046284777389129752) (lf 9530032142)) (node (lf 3825541145) (lf 139654890217658) (lf 9371864810638310735902) (lf 884772))) (node (node (lf 43433863553039) (lf 40136939708425) (lf 3277107) (lf 141304022384676)) (node (lf 12550643867) (lf 5973385289) (lf 3187075) (lf 9224173752363426136072)) (node (lf 103365905588364) (lf 68727060930605) (lf 9297870667660967264284) (lf 9076707889463073259534)) (node (lf 138001260109979) (lf 115457138711704186634616894) (lf 9372026947921477763116) (lf 11140628518)))) (node (node (node (node (lf 1006706695) (lf 16509747268) (lf 1006706695) (lf 1006706695)) (lf 4228309023) (lf 3326211) (lf 9372081008709192351820)) (node (lf 12147990681) (lf 114362968260748) (lf 3244363) (lf 13557309514)) (node (lf 86441664369572614550798358) (lf 138003407855771) (lf 6420169578360718196752) (lf 801717706734059532)) (node (lf 102266796671155) (lf 1675407238955171892) (lf 8043681221830785957916) (lf 801723204292198422))) (node (node (node (lf 92919001391241) (lf 137453047332946) (lf 92919001391241) (lf 92919001391241)) (lf 96718788214909369626001440) (lf 3522833) (lf 1107974028415385612)) (node (lf 10256777044239291973655) (lf 50033618231379) (lf 3539291) (lf 1107996569813041226)) (node (lf 24741763391493) (lf 6376087583) (lf 5829873772398985314328) (lf 84671925010446)) (node (lf 101717107859607) (lf 13872528070710259286072) (lf 8043600158137004769310) (lf 909811792090791962))) (node (node (node (lf 42334217707533) (lf 7785513030) (lf 42334217707533) (lf 42334217707533)) (lf 1459212463588810756) (lf 3522847) (lf 88520753315862)) (node (lf 1269787) (lf 47834326425623) (lf 3506545) (lf 74771354386440)) (node (lf 22542605918217) (lf 974919) (lf 6198817663272125448220) (lf 9530408974)) (node (lf 16711622839) (lf 2072701) (lf 9150566932148176764958) (lf 4698177572))) (node (node (lf 9961593105864873598982) (lf 1663051) (lf 3350935) (lf 91270270205990)) (node (lf 120409073901723) (lf 16711885015) (lf 3342715) (lf 84671790792716)) (node (lf 97318524477583) (lf 17114734799) (lf 6862963500321660567580) (lf 1125977980356362254)) (node (lf 1126003273486450842) (lf 1153061709118619838) (lf 9371783754641110941742) (lf 11140956198)))) (node (node (node (node (lf 2617368583) (lf 884806) (lf 2617368583) (lf 2617368583)) (lf 12819325111) (lf 3514795) (lf 9127075848)) (node (lf 12080873624) (lf 43435743043599) (lf 3539279) (lf 1319020)) (node (lf 855771900802187414) (lf 137453651968154) (lf 9371648630159615164432) (lf 1125976880844406796)) (node (lf 1482805) (lf 8523800631) (lf 8855419025868775440412) (lf 945840589646364698))) (node (node (node (lf 109962438312073) (lf 137455463252086) (lf 109962438312073) (lf 109962438312073)) (lf 1548465) (lf 3424537) (lf 9529729038)) (node (lf 118209782210711) (lf 185823505596499) (lf 3440993) (lf 141304022384748)) (node (lf 1315079681447600132) (lf 6375989279) (lf 8043483061248158040088) (lf 9529753614)) (node (lf 100617327796375) (lf 69827377979483) (lf 7896044219945569435678) (lf 945840589646643226))) (node (node (lf 9887797121270329483268) (lf 47833655336967) (lf 3309861) (lf 17248239642)) (node (lf 50031738740763) (lf 135804250415315) (lf 3342709) (lf 9127378952)) (node (lf 12416524455) (lf 2039977) (lf 6862900449926877265948) (lf 7453286324582622838798)) (node (lf 67624059232283) (lf 68727329366109) (lf 9371864816135868874792) (lf 111058459639844))) (node (node (lf 9346855575561) (lf 181425459019851) (lf 3473729) (lf 1107976778603741222)) (node (lf 10478164998020239958028) (lf 1794139) (lf 3359103) (lf 909804095509135372)) (node (lf 855780697969049742) (lf 17047617742) (lf 7527055294175667142684) (lf 82471157006358)) (node (lf 8389107765) (lf 1056889) (lf 8043699252721969889338) (lf 11945934898))))) (node (node (node (node (node (lf 17314136068) (lf 11946328114) (lf 17314136068) (lf 17314136068)) (lf 12685058205) (lf 2105585) (lf 9150566947541339553850)) (node (lf 79724190736521) (lf 1679437) (lf 3227973) (lf 557089)) (node (lf 17044242358287) (lf 67626072694859) (lf 3539327) (lf 97865930522636)) (node (lf 11879702701) (lf 13577380161132188794928) (lf 7600896313666168111132) (lf 10066886678))) (node (node (node (lf 1122313) (lf 13556875338) (lf 1122313) (lf 1122313)) (lf 17114325175) (lf 3244301) (lf 9395511308)) (node (lf 1237015) (lf 114363102478478) (lf 3293523) (lf 16778215457)) (node (lf 270365) (lf 8389369941) (lf 6420241635954756255760) (lf 7453160223793056235534)) (node (lf 1499191) (lf 139654621749462) (lf 8043537107742221467678) (lf 10335322138))) (node (node (node (lf 1269903) (lf 945866977925742660) (lf 1269903) (lf 1269903)) (lf 2105529) (lf 3195163) (lf 88520216444942)) (node (lf 117659959279767) (lf 1744981) (lf 3178861) (lf 5682236760618164142088)) (node (lf 10846928735012546469894) (lf 106390194915959185433296928) (lf 8043492068447412797464) (lf 91268994875406)) (node (lf 135801968320663) (lf 1702428837122097210) (lf 9371783745845017919518) (lf 573476))) (node (node (lf 1171471) (lf 5839052807) (lf 3162419) (lf 17247862820)) (node (lf 1270064576834289691) (lf 5973401685) (lf 3473785) (lf 7748434226463977652232)) (node (lf 103365905588364) (lf 16711753897) (lf 8043492070646436053020) (lf 78073110773774)) (node (lf 138001394393243) (lf 140754468946108) (lf 9150503889449974857772) (lf 137447141703716)))) (node (node (node (node (lf 2483134469) (lf 13556596804) (lf 2483134469) (lf 2483134469)) (lf 4228341807) (lf 3260675) (lf 9298140910026889052236)) (node (lf 114910844559497) (lf 44535388872717) (lf 3342663) (lf 1056838)) (node (lf 52231030431771) (lf 104576584825608357357961242) (lf 7526956208386795044880) (lf 9396191244)) (node (lf 168229171789875) (lf 68727329169461) (lf 9150422815860589019164) (lf 10067279894))) (node (node (node (lf 40133852274697) (lf 14093746258) (lf 40133852274697) (lf 40133852274697)) (lf 516153) (lf 3440913) (lf 141296639967244)) (node (lf 47830836371463) (lf 7583965201) (lf 3359063) (lf 17247928388)) (node (lf 1319069) (lf 6376087639) (lf 8043618164838932889616) (lf 9076473702282449567758)) (node (lf 101717107957927) (lf 2039929) (lf 6862972508620426952734) (lf 10335649818))) (node (node (node (lf 1155085) (lf 945866977925742662) (lf 1155085) (lf 1155085)) (lf 9445588753034933305504) (lf 3391773) (lf 10805755926)) (node (lf 10330573028833030774792) (lf 14497259730) (lf 3441009) (lf 675614713312362504)) (node (lf 12215189671) (lf 2105553) (lf 8043618169236979400728) (lf 111060204470286)) (node (lf 8120639513) (lf 1144052860663316666) (lf 8043708244528061857822) (lf 950308))) (node (node (lf 43433863667727) (lf 12101460473106039095304) (lf 3309875) (lf 11140382753)) (node (lf 14698127515) (lf 5973286937) (lf 3219847) (lf 74771488866312)) (node (lf 1433647) (lf 62129722466349) (lf 9371657643955939688476) (lf 945833994321805326)) (node (lf 855787295844221082) (lf 14093889002893577273406) (lf 9372080991117006307372) (lf 11140644902)))) (node (node (node (node (lf 2617319431) (lf 16778215492) (lf 2617319431) (lf 2617319431)) (lf 4228243487) (lf 3350935) (lf 9372081028500401651824)) (node (lf 14295474329) (lf 13960323212) (lf 3260747) (lf 17248632906)) (node (lf 86441664369572614550765582) (lf 137453652033738) (lf 6862891436130552741904) (lf 76970512121868)) (node (lf 12215287987) (lf 2023543) (lf 9371864809538799108124) (lf 909809593067536406))) (node (node (node (lf 92369178460297) (lf 950380) (lf 92369178460297) (lf 92369178460297)) (lf 1564861) (lf 3211543) (lf 1157562552583929868)) (node (lf 10256777044238889312262) (lf 1522266157846528083) (lf 3318163) (lf 1108000967859552338)) (node (lf 1315079681447624741) (lf 8523604055) (lf 6862891440528599253016) (lf 693632412638461966)) (node (lf 135802102669479) (lf 13872528070710125068344) (lf 7379535385880762466334) (lf 945840589646626842))) (node (node (lf 24740957888517) (lf 1459212463857246212) (lf 3178789) (lf 1125988427595989014)) (node (lf 32437673631771) (lf 65426781003799) (lf 3539313) (lf 909801896485879816)) (node (lf 97318121824393) (lf 974887) (lf 6346391615862070296604) (lf 135249460641806)) (node (lf 12416622761) (lf 68727732084845) (lf 9298140884738121613342) (lf 111055641018404))) (node (node (lf 10671497359) (lf 1486237360290627659) (lf 3375425) (lf 909818394999078950)) (node (lf 14698373275) (lf 14564384921) (lf 3391869) (lf 9395535884)) (node (lf 11879702695) (lf 17114734767) (lf 9371720694350722990108) (lf 84672461881366)) (node (lf 1126004372998078618) (lf 2105473) (lf 9371864822732938641460) (lf 11141021734)))) (node (node (node (node (lf 4764852231) (lf 950342) (lf 4764852231) (lf 4764852231)) (lf 12819325103) (lf 3547567) (lf 141296371859464)) (node (lf 14228357272) (lf 52232104534031) (lf 3162451) (lf 2105452)) (node (lf 855771900802187406) (lf 1126020317460381850) (lf 6346391609265000529936) (lf 5682272792713718054926)) (node (lf 64324987412517) (lf 140204444672215) (lf 9150566931048665137180) (lf 84670180261914))) (node (node (node (lf 900812294652559497) (lf 97863783186482) (lf 900812294652559497) (lf 900812294652559497)) (lf 1548449) (lf 3473689) (lf 10805690382)) (node (lf 100066162573463) (lf 119861130461395) (lf 3473761) (lf 630578717038575624)) (node (lf 1368103) (lf 8523603999) (lf 9297861658262689251352) (lf 909805195020763150)) (node (lf 135801968418983) (lf 69827377979451) (lf 8043618172535514284062) (lf 1125984577425817626))) (node (node (lf 9887797121271134789636) (lf 4899528711) (lf 3326245) (lf 88521021685786)) (node (lf 1270046982769180699) (lf 119311441748119) (lf 3252619) (lf 9127755784)) (node (lf 11342766217) (lf 1646761) (lf 7379409283991684235292) (lf 801718806245687310)) (node (lf 67624193450011) (lf 68727329366077) (lf 7527055302971760164908) (lf 1107996566926999588))) (node (node (lf 44533509398537) (lf 13893214411) (lf 3506497) (lf 1125991177113255974)) (node (lf 10537361549) (lf 51133398278171) (lf 3383707) (lf 76973061996556)) (node (lf 3288719377) (lf 17047617710) (lf 7600842270470639566876) (lf 1107967979624366102)) (node (lf 8389107741) (lf 1056881) (lf 9298077849736501100602) (lf 11945951282))))) (node (node (node (node (node (lf 872488965) (lf 135251876560946) (lf 872488965) (lf 872488965)) (lf 16980091061) (lf 3162371) (lf 9298140900131284402234)) (node (lf 97316511015049) (lf 59928551710789) (lf 3260741) (lf 1318980)) (node (lf 34636696870935) (lf 50033349713947) (lf 5756068777307456864272) (lf 9395798028)) (node (lf 11879653521) (lf 1974449) (lf 7896044218846057807900) (lf 10066903062))) (node (node (node (lf 13745036271623) (lf 13556940874) (lf 13745036271623) (lf 13745036271623)) (lf 12819226783) (lf 3326221) (lf 10805673996)) (node (lf 17044108140551) (lf 5436465169) (lf 3342675) (lf 16778535034)) (node (lf 270361) (lf 6241820701) (lf 7600833256674315042832) (lf 7748308128972945932302)) (node (lf 30239992635415) (lf 139654621749430) (lf 6862963501421172195358) (lf 10335338522))) (node (node (node (lf 1663119) (lf 1126010965704917060) (lf 1663119) (lf 1663119)) (lf 1450145) (lf 3244315) (lf 1107974028549603342)) (node (lf 1253401) (lf 64327135158341) (lf 3244397) (lf 78074452492296)) (node (lf 100617059377319) (lf 1777873) (lf 9150296712871999160344) (lf 97866064740366)) (node (lf 9076653869361651826838) (lf 1702429936633724986) (lf 8043681222930297585694) (lf 13556596772))) (node (node (lf 25840603766799) (lf 12027664488512367419398) (lf 3195187) (lf 17247928356)) (node (lf 10671595675) (lf 5973401673) (lf 3506553) (lf 801715507710803976)) (node (lf 12617908397) (lf 136355549610152) (lf 8855148809891132719132) (lf 7748542316153569624078)) (node (lf 138001528610995) (lf 17181941948) (lf 9298077842039919706156) (lf 1126035154961088548)))) (node (node (node (node (lf 4630618117) (lf 14093533252) (lf 4630618117) (lf 4630618117)) (lf 4228341791) (lf 3293443) (lf 9372026965513663807564)) (node (lf 7674638256168252850316) (lf 59928551661581) (lf 3457353) (lf 2105414)) (node (lf 34636696838159) (lf 138003407855819) (lf 7895891089861657165840) (lf 137448349712396)) (node (lf 168229171806259) (lf 1675407239156768852) (lf 9297996768450533867548) (lf 135249997512726))) (node (node (node (lf 79791760533807327459983364) (lf 14093811794) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 516145) (lf 3457297) (lf 141296640294924)) (node (lf 47832447049751) (lf 14027399313) (lf 3424599) (lf 7248330785)) (node (lf 1319065) (lf 6376087631) (lf 7600977371862391160848) (lf 9224047654872394416142)) (node (lf 101717107957911) (lf 66528440393817) (lf 8043564129339985739806) (lf 10335715354))) (node (node (node (lf 24740957921293) (lf 1126010965704917062) (lf 24740957921293) (lf 24740957921293)) (lf 46734412161093) (lf 3490077) (lf 88520753250326)) (node (lf 10268893321) (lf 1761367) (lf 3457393) (lf 9224047651573859532808)) (node (lf 12215238823) (lf 1712289) (lf 9371864807339775852568) (lf 115458251046926)) (node (lf 12416639157) (lf 138555311210682) (lf 8043744273325080887326) (lf 16509747236))) (node (node (lf 9961448981879765196806) (lf 14027399305) (lf 3326259) (lf 11141390374)) (node (lf 12550660251) (lf 8120901657) (lf 3244411) (lf 78074720927756)) (node (lf 11142112670088899641358) (lf 68726792233005) (lf 6862945485923151052828) (lf 78073111085070)) (node (lf 1126004373065261234) (lf 14093889002893308837950) (lf 8043618181331607306286) (lf 111061815083046)))) (node (node (node (node (lf 4764803079) (lf 13556596806) (lf 4764803079) (lf 4764803079)) (lf 8523341871) (lf 3449251) (lf 88520216551438)) (node (lf 14295670937) (lf 1695823) (lf 3293515) (lf 14093533217)) (node (lf 87421577519247) (lf 120410617757850) (lf 7600761199080276983824) (lf 909804095509397516)) (node (lf 12483723443) (lf 8523817079) (lf 8043708243428550230044) (lf 10335059994))) (node (node (node (lf 109961364504713) (lf 16509747308) (lf 109961364504713) (lf 109961364504713)) (lf 1564833) (lf 3277079) (lf 88520215789582)) (node (lf 10256777044239291965446) (lf 185823237144659) (lf 3375457) (lf 17247928428)) (node (lf 1315075283132653572) (lf 6376054815) (lf 7526974227183351070744) (lf 693632415188598798)) (node (lf 105015642841255) (lf 1153058410315055288) (lf 7527109338470707314718) (lf 1125984577425801242))) (node (node (lf 42334217805837) (lf 5302198343) (lf 3227941) (lf 10335035418)) (node (lf 50029859676187) (lf 65426780905495) (lf 3178869) (lf 97865662087176)) (node (lf 11879653543) (lf 581671) (lf 6420178592157042720796) (lf 137448483930126)) (node (lf 12416524441) (lf 68727732019293) (lf 9371927861033094037534) (lf 135247849619492))) (node (node (lf 13892968591) (lf 181424653697099) (lf 3408193) (lf 945847192018108454)) (node (lf 981886983952629915) (lf 14564368585) (lf 3416479) (lf 76970377641996)) (node (lf 12819226791) (lf 16174932143) (lf 6715398554930970476572) (lf 10066624534)) (node (lf 4094124061) (lf 1056895) (lf 8043618185729653817398) (lf 135251071254566)))) (node (node (node (node (lf 2617434119) (lf 16509747270) (lf 2617434119) (lf 2617434119)) (lf 12819325087) (lf 3178761) (lf 1125988426656464904)) (node (lf 116560313417880) (lf 12322848423588720590862) (lf 3195219) (lf 950305)) (node (lf 855771900802154638) (lf 8389369947) (lf 6862900443329807499280) (lf 82472901722126)) (node (lf 12416622771) (lf 140204444672183) (lf 9298140883638609985564) (lf 1125984577425539098))) (node (node (node (lf 1171597) (lf 909824988512075826) (lf 1171597) (lf 1171597)) (lf 2105533) (lf 3490073) (lf 88520216068110)) (node (lf 117658348617879) (lf 14363033811) (lf 3490145) (lf 6567671468958578475016)) (node (lf 3691323431) (lf 778329) (lf 6641539518842936737816) (lf 945833992576598030)) (node (lf 135801968418967) (lf 68727731871803) (lf 8855274911780210950174) (lf 11140382756))) (node (node (lf 10537279629) (lf 5839118407) (lf 3309863) (lf 294945)) (node (lf 1270064574955225115) (lf 135804116164759) (lf 3375481) (lf 135249057988616)) (node (lf 11879653513) (lf 16712081609) (lf 7526983236581629083676) (lf 78070023749646)) (node (lf 67623924949019) (lf 68727329235005) (lf 7527109346167288709164) (lf 1126010965704917028))) (node (node (lf 82209907429036952849072140) (lf 14698520779) (lf 3522881) (lf 11945787425)) (node (lf 12684861581) (lf 67626206978075) (lf 3441023) (lf 76973598867468)) (node (lf 3288703017) (lf 16107815086) (lf 8043564128240474112028) (lf 1125982378402283542)) (node (lf 12685107381) (lf 2105599) (lf 8043708259921224646714) (lf 111062620389426))))) (node (node (node (node (node (lf 2483101701) (lf 137450899849266) (lf 2483101701) (lf 2483101701)) (lf 16980091037) (lf 3195139) (lf 9371927876426256826426)) (node (lf 97316510998665) (lf 42336231399437) (lf 3293509) (lf 2105412)) (node (lf 52228882915351) (lf 67626072694811) (lf 5829855753602429288464) (lf 9395814412)) (node (lf 1466419) (lf 68727597867093) (lf 8043618171436002656284) (lf 111060741341206))) (node (node (node (lf 13745036271621) (lf 135253487173706) (lf 13745036271621) (lf 13745036271621)) (lf 17114325167) (lf 3211535) (lf 17248124940)) (node (lf 30238650343447) (lf 5436448841) (lf 3391829) (lf 17249026170)) (node (lf 270353) (lf 8389369933) (lf 9371720687753653223440) (lf 675618016679084046)) (node (lf 65424633258007) (lf 136356019486902) (lf 7527046288075924013086) (lf 111061009776666))) (node (node (node (lf 1663131) (lf 1126015363751493700) (lf 1663131) (lf 1663131)) (lf 2105521) (lf 3277083) (lf 1125988427059118094)) (node (lf 10330573028833030774806) (lf 12544308438262711230532) (lf 3285391) (lf 639585918575034376)) (node (lf 100067236446375) (lf 2105561) (lf 9297870665461944008728) (lf 9530015758)) (node (lf 3825655833) (lf 139654890217690) (lf 7600977379558972555294) (lf 14093533220))) (node (node (lf 43432789811215) (lf 1646665) (lf 3227955) (lf 137449758998564)) (node (lf 102815008792731) (lf 5973401625) (lf 3539321) (lf 801715508247674888)) (node (lf 103365905588364) (lf 68727060930637) (lf 9150296715071022415900) (lf 909805197839646734)) (node (lf 138001528610971) (lf 14093889002893577470014) (lf 9371864818334892130348) (lf 97867675353126)))) (node (node (node (node (lf 4630814725) (lf 950340) (lf 4630814725) (lf 4630814725)) (lf 8523341883) (lf 3318163) (lf 9372062994310682837068)) (node (lf 7674638256168252850312) (lf 13960323274) (lf 3162443) (lf 13556596769)) (node (lf 52228882882575) (lf 120410684874907) (lf 5829873768000938803216) (lf 801717704049704972)) (node (lf 102816619602099) (lf 1675405039931916340) (lf 9371783744745506291740) (lf 137449020801046))) (node (node (node (lf 79791760605869319544422404) (lf 135254024044626) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 466993) (lf 3490065) (lf 141296640360460)) (node (lf 10256632915856673923078) (lf 1728595) (lf 3539287) (lf 135250735710278)) (node (lf 1319057) (lf 8523604059) (lf 9371864802941729341456) (lf 693632410356760590)) (node (lf 135802102669491) (lf 66528440393785) (lf 6863008537417445982238) (lf 135250265948186))) (node (node (node (lf 42333143965709) (lf 1126015363751493702) (lf 42333143965709) (lf 42333143965709)) (lf 1459208065542299652) (lf 3490079) (lf 141297311383574)) (node (lf 7969822190145161576584) (lf 65426781003847) (lf 3482023) (lf 9127100424)) (node (lf 1384489) (lf 140751985574048) (lf 7896161310237346398232) (lf 9530343438)) (node (lf 12416639145) (lf 139654822838458) (lf 8855419026968287068190) (lf 16778215460))) (node (node (lf 9961593097067841052678) (lf 14564270217) (lf 3359031) (lf 17248337958)) (node (lf 14698143899) (lf 14564384981) (lf 3309947) (lf 82472767504396)) (node (lf 1360121175480778766) (lf 1639378441399271468) (lf 8043537106642709839900) (lf 1107963581578444814)) (node (lf 1126004373065261210) (lf 17114816759) (lf 9297996778346138517550) (lf 115459861659686)))) (node (node (node (node (lf 1543626759) (lf 14093533254) (lf 1543626759) (lf 1543626759)) (lf 8523341855) (lf 3482023) (lf 17247862817)) (node (lf 14295670941) (lf 44535523139599) (lf 3342667) (lf 14094180434)) (node (lf 105014031999119) (lf 137453652033690) (lf 8043483056850111528976) (lf 1107962482066489356)) (node (lf 12483739827) (lf 8523800663) (lf 8043744272225569259548) (lf 909811792090529818))) (node (node (node (lf 109962438246537) (lf 16509747316) (lf 109962438246537) (lf 109962438246537)) (lf 2105535) (lf 3408153) (lf 747686058359308302)) (node (lf 118209782161559) (lf 185823505580115) (lf 3408225) (lf 137449758998636)) (node (lf 1315079681179164676) (lf 8523604047) (lf 7895909108658213191704) (lf 693632415725469710)) (node (lf 105015642841239) (lf 2056315) (lf 7600896314765679738910) (lf 909811792090808346))) (node (node (lf 9887797112474236461060) (lf 5839069255) (lf 3260709) (lf 10805788698)) (node (lf 50031738724379) (lf 103367511432038939215151126) (lf 3309941) (lf 9127362568)) (node (lf 101716168335497) (lf 1974441) (lf 6641539521041959993372) (lf 801718803695550478)) (node (lf 1531963) (lf 68727732019261) (lf 8043618178033072422952) (lf 945866977925742628))) (node (node (lf 927837191354318991) (lf 181425459003467) (lf 3440961) (lf 141298385125414)) (node (lf 1286173) (lf 14564368537) (lf 3506557) (lf 76970511859724)) (node (lf 11745419407) (lf 17114456239) (lf 6862972507520915324956) (lf 909809593067274262)) (node (lf 8389107771) (lf 1056893) (lf 8043681238323460374586) (lf 137450094542886)))) (node (node (node (node (lf 4764917767) (lf 16778215494) (lf 4764917767) (lf 4764917767)) (lf 12819292335) (lf 3211529) (lf 88520081571852)) (node (lf 14228553880) (lf 14027448523) (lf 3227987) (lf 16509747233)) (node (lf 1318945) (lf 6241869853) (lf 7526983229984559317008) (lf 6567716508253387145230)) (node (lf 12685058227) (lf 136905775308983) (lf 9371927859933582409756) (lf 91269800181786))) (node (node (node (lf 1269901) (lf 945853785531105330) (lf 1269901) (lf 1269901)) (lf 1515697) (lf 3522841) (lf 88520216379406)) (node (lf 117659959230615) (lf 14631469267) (lf 3514795) (lf 630578719186059272)) (node (lf 2751782919) (lf 778321) (lf 6862900447727854010392) (lf 78072573624334)) (node (lf 105015642742935) (lf 69827243499579) (lf 9150422816960100646942) (lf 11945787428))) (node (node (lf 11611021453) (lf 47834057990151) (lf 3359023) (lf 1318948)) (node (lf 10404369013426501156891) (lf 118761685926038) (lf 3424633) (lf 137448081276936)) (node (lf 828759099802173576) (lf 16712081577) (lf 7600770212876601507868) (lf 909805195021041678)) (node (lf 103916399648923) (lf 114852675792889672121417788) (lf 8043618180232095678508) (lf 1126015363751493668))) (node (node (lf 82209907429036952849072136) (lf 14698537163) (lf 3547567) (lf 11946696754)) (node (lf 846764701413228684) (lf 52232909905947) (lf 3473791) (lf 1107962482066227212)) (node (lf 3288670225) (lf 17047339182) (lf 6863008536317934354460) (lf 91269531746326)) (node (lf 12685107357) (lf 2105597) (lf 8043744288718243676218) (lf 115460666966066))))))
set_option maxRecDepth 524288 in
private def p14089 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xafa26fc16b09bd184e2488274884b109424b4611850a094c13b860f85860be415f460d8346052a304c3110581181e205844701b917262e483c88bf7000c24085ea8bf322041f545f3892209da2f5c28504a517a60c685e788d2102a2ecc3cf078e175610083e48b9308141f241d183a20ed22e1c1a70319167e17c82bf0586164e29382528b1f21d415c45738a4e093a2a6c1590362052a297c1730a5b05540a444db860a136a294c41d0569138642c827482a3054427045278902000a28cc0b309f710d420544f580221032275c40d08d60622274c407092e09d20f0c1e103291236267830a83cf078c0f3426b88fa123413541e783ce092a23fc38f08fe118a03cc46d0311016603c805889c3001c09a44df8346053226dc27910e611c226ac177029113360088079000a102421180588997066c263c189098b218c09c44c1801604d225fc2c5056912ee066809a897312f428044b783d2065225ac28904e912ce0c684b188da125a238c30505710446090811086d704941b5424987ee09221d9c3f907650ec61fc83b087d30fd41f443eb87ea0faa1f3c3f507cd0206093808080fb049c03e40cb824a032a063c125018d032609280c8889f12fc227440788e2101a236c47108d910962388424889312cc22444ad89c212b2223c4c7088d12a626d84c48847136c211441f89d6107a23fc4e909a90d0e260834288fb12ec1a1447b89720d0a23cc4b70685104625a8342846311ec118440588f208c2001c4050005101e20880028647101c001407f824e01fa089c12102250ab609782ac83f307e419140eb825603aa046c12f011903fe09580fe823b04a408e4119825204621f2c3ff07c90ed620083b4823704a408d43f187fa0fc21f1c3ff07c511de118834310ca11f2239c473046111be118847f08f9117e27d845e82bf0e940e1815e8817102c0014133833604ca228c3ff07fa0c341e34429861209e208ac11501850f861ff80230bf60ee42fc43df8a5214b4035851e8717019c03485ac80e3040c00b8071000621742144381836e065c10e80ba86170fec1c042ad855a0232124c1fb07bd0446088830b04921142191c3f706460e2c1f0440f8006103c06d436b83960bb41a1836b018d10be25f842e889b12fc226444b8896167c2c780d90ad5112e22585c301aa181a0b3c6590d4e0774340408f8046023c0b3444b81ae034c2ea443d83ba219a21cc40307fa0de20b3c3fd048e08f431681670872146402a85268873013c028857281f30ca409180f88747049419483a2886f10041fe81bb074910b62708438885711dc118441b824a032c0408419887213842154417883212a220ac4fb08dd0fce25f843c87bb100c1fe817706f50e8e0fd80f88707100c200814f06c90dae21c84e109710b7e161809a84b3105c2164249883612c205fc0cd017d043e12c8250811f100c1ff83fd011e043c309415f85be0e8a087c36b0bd5023e20183fd06ce0db42f4402387fa0ffc30884030c1a008c1b488990bcd008e20083fd0c1e0ffc3088243047a008c0d0844b0d69008e2c9804b011e008c21b86b4821b094c44a8136811f164c124810d011e06e444c803f007a13d444580bb0122064a047c593007a023a086c61b0cc60ff4123824302bd023e20183fd0c1a0d2c1238249011e14bc0c083f305560e0c2668417097611e4265841509be190430b84010c1e0ffc3088243047a08dc327887d023a15342e482ed0396043c08683b306860f74118415f82be19dc0a885d88863106c2184593848e0ff41ff86110806183411e81690bce0da434d44f5869609241238061007a023a225c3890be510de20083fd0c1e0ffc3088389070e17cc3048097012a164c2a68123065207ec07c82ed0396032c22584f5086d133e20b84cc891b133c2464899848e08f40b2489780820a4a279c4f509e5225622c84878966121a21fc41b087d224e0f4819689430ae420ec0030942131c205402f800600bc20284e90839224618182b681d703ac07f488f84620ec44428476911b0ff41bd488b846e046a441c34311060b1a443c343110e0fa2444c34307da221e27c84b48c5704ac0ff82190495060e0c181668c5318a4315824a88eb11d41184881910208c20e2c1550389219620d84c0886721942194885882a137a441c4b7094f13d425344bd883212f41a1488188e613e627d84f890ff110c3efc4eb08651f763ef83050fb9111626d844483cb07940da81968cd3151c1c485448ccf199c334824a90fb04b40678347049519be340867f049519b6336866f049521ee10c81ea90f3026405082f7019f04b40674877856e21d613b88738922127a1d4c3ef07510fb61fa83ec90e313d4225486f87f60e0411884cd099e11e2276c4db09d912ae27d84aa898713a42614435898e10d203ac13b08060ff4123823706f20dec03a817890bf217c13c44098812000a207c85d08891036001840f0819109e275842690db0d2c18682a28923136c248445b801e04e2209c41308b521ae240849a90a7000c4298138894712cc2514869898e1282433c2b9031a128c259846a90cb13ac232486388c6114e274845290c3066c0c5442189d21082234c4c708d1217e001849110bb136c204485990b2093a24ac4b30929216e142827690b3123c240c4e90901215e09b88558006214e22984e90809) (q (ReplayFast.packedGroup 6 0x4a408f83930762137427384f908de05ec0c0857d0b320dcc1f3844a811f0f4412c808f079601ec095812f0a2e032430e802b005216441b1856e819304bc09680c906c600ca064c12f025a00d2056c03b00521872047c3d1046a023c054c3cd07e1023e094812b0ac6096403d812d073a0e6c2c080c1014e0fbc329407b825204ac11a812d076e08bc1f881a9073a0e6c060807b011e096405480d30b2e1604056864a815304a409680c10b621734054864a811f04a409680c104760edc1f185bb0c0a17fc2fa80ad0c9a0f4c328407b876e08d41f8839304760f8c094811f025a0bf41838301046e090c11e83f700f603541dc808f0b720b9c23d84ad05ad01ee1fb8129025a0304097811f02561564289857f0b0a029c0e3821105ce0b5c32684af09560f5c21f8473082201ec0644237825204ac20241a9845e08ec1db83e3025204ac0d48237080b036406b83bd0ad108de1db823507e20e4c097812b07aa08dc1dc80d50a260aac152858906e2160a11bc23704850fb609781290a3a06042de43d5825204ac2df80d50b1508f6094812b04790ee609781290a3a0aac15285bd06e216da121c129025604b429980d50a7d08de18082fd023e090a0d4c3b7046a08bc1f8839304760f8c094812b046e07740ec81db077206a42cd80d30ba106a612c8393025e047c09583f903960bb41d884dd09c6139c20a84cf08de0f5412183ed01a60ce419a81070a2e16542cb81a902f60ddc1d0857487db04bc0948521087205ec2e783730b590f560978129077e034c2908439054a173c1b885ca877f04bc095851708720a942cc83710b290ee611d83b707c604a4095827b0b3a0f5434c427b81a60ca42e94259825204ac096854301a614e2121c3f903960bb413d83b0846f04bc094811f025604b42dd852b0c0a161c2a5860307ee0ca40e582ed0762138c27284cf087218041b885fd06720a9425e422f84760edc1f1812f025204ac096844b07ea090c1dc85bb0a5618142c3854b06760ca412c818102fe05ec30085d7046e0d7c1b083750c0617dc2fe82ed00560aa4033822e84b304ac2c3823b076e0f8c302832903f604a42dd833b042e04b42a5812f0a560fd408f825908de140c1f683bf0c020e54301835d0bee0aa41758476877f047c23784d3025e10e42954259825216ec19d812d0a9604bc29583f5023e07240e585d70c060d7c30082ab06c60c2c2fb84d105d612f203fc07f04b21012121c12902560efc1dd8242877304a409583b9047b08f42e045f18376052c0dd83ef0bdf0d641d245e583be065208cc0b90231178e0e183dc8bc300042eec103015d16be24b82788b530b0c05045a582c213022b8c5710d5e0d4c338457186aa0d4433c4469885a10aa20fc41f064507360e981cd02950ae618382b888a3006c21ec29909d110e60c082ab061510660e582ed0192106403f421d8872065c10e811a8873088408d4437860e0ada201c2b510d60942102c20507c510061b9814687ff06fc0a643fd85a20ad2114c22902350f8617782e087bb05dc0a641d583aa02ea1bcc30306f10f2618682c08707056c0a4437984f221cc15c411d844202e408e434f825204b421b434b825604b404d42a1843a03c408c4291873e0742139c2dd0579088e11183a107e1092e07e809883cf0c3415f415982b206cc0a540238046079a123c0230c5508ce011834e83e7008c12541f183e208cc0f9424380ea174a11ec0d50b1908de2f785f1077217b20b3c48709ad04d619d8217110d02362a985a901ae169203ac60501a61672011c08d0d2604d401f8167011a0d2c11e823700ea1964353831903de0c2414783ff0046182c1dd83e082cf1a6c1428686826b1a6c3138289046e0ff42018379052a04d411e8243048e0ffc1e4807503d219bc1e381d705f202341a582910802008c139849308d206340d18399074a1a8203ac3fd07fe0f1c2018379011a091c121823d046e01d418a866d07ba21b209ac439047a091c0b4808d06960a441fe840306f20a5420083ff048608dc09a82a10d72199c319800b02c209d42f285e302ce123a150c2a107a61a6a150c08d06960a4411e824702d20ffc33085e4826b0ff42018379052a1ad433286ab0c5e002c0b08275091e114c24081350542099c1c14439848e090c11e823708720a24314828508731aa4143862c886f06e405d434788a604da193c305056d0a86007824e84f7221423d41ed858a09420afc46903110236046840307fa0dec34682a102be0d44350418390d20aca0b3c38908a604e20afc40107fa0d1c0af4111860e10f2051c103002e038c43f80b4811b10e413f8111008e02342288347047a08dc02082c103de0b84051869b0d4e189c1f0828d0d0d044613d84388147100c1fe8167086e218a047c5b90b5e02a429f408d8872028c22882af08060ffc1a58247047a08dc42e81ed008e0114020827b04fe059c446811b011a060c07f808f0cc217742f085710bbe1694193832f0772035410b811090c70a841bd485d88a208f411b885d0372065c02381ee90bb100c150888c8d030f6c23b46618d3619840b086268cef003c1294663801e2162150c40307fa091c11b817905420de2327c19b001e04322c7c2cd097d11f6181858e845f049c23e847b04b210b403f822f019519060ff80fe8c37089408d46178622) (ReplayFast.packedGroup 6 0x1dc01383d5039601f419f82ab054a16f42db837106ea0f9422585ab047a08540bd81fb0bf101f603a8243004e0f5417681cb00ee04a409580250ab20c7c097851d023e01f4225832f068610fc03f8237014e16cc01483610b4101f603b80750486009c1ea82ed025204ac0128559063e047c0468343086204bc28e80810b6e02a41b985ab02f601a4056807c815304a4012807700ea090c01383d505da04ac2ac831f023e023425e84d10b7a0fb418540a7887e032a046c025025201d419685b701030dc403fc025025216f403a812b0ab20c7c097851d00f6032421c823d09a2132422684f304920da403f808c804f01dc094802500ea04ac0548027014e0cac19785b90352112a03bc129004a08ec1fb8076804f04a4012807504860bac2d980ad06ba0fb409485bd015204bc28e83630b4200a4040842f004d02b6094812f0a3a04ac2ac834d0096013c14985b4815304a4097851d05560aa42de835d0b65029e03a8129025600942ac831f025e1474121811f097a11e41a184f710e210fc05385bd06be0d742d085b3039208da053c075025204ac0128559063e090c03d823b069a0f9411e824906ce16d41d1804b052501fe094812b0ab207ec03f804b01f101fe11d824502d101de1f285c0804b04bc095807501aa144c03f858905560604094807708960094198807b011f0fac24684fe80ff04a4095807708960fd4012812f00ea03542898331048601ec09680c907d608f41e584fd0a02140c18e86b7110a01fc1ea835f06ba02b42b6407f825e04ac289811f03960bb41d984bd07b60a94237858302f60dd42bb4077804a04bc095807501aa144c198807b06920904094811f00fe16241b98371019215dc2c18077011e08f40bd8065054a18fc32383f707de19141da864307aa0eb41d7868080ff04ac03a80d5048601ec1a48241025204b403f83d5041a06a42bf80c1014e194c1f783b480ff04bc09580d50a260aac0c083fb0662090c08f82ed00fe023e095823b063a0f942c6407f897a009e268830a804b04bc095807501aa144c121807b025208b410b8109020a084c108844b0aee15fc1b9820d0b120f541558419004a00a4013840d0ada11740648145028619ec1f780a880eb04a4095807f0b76031c3008075042e084c22583730bd901d6095807f0b0e04a42dd80c70c02032403a81fb065204b42a5808f0c060bb40e580d3025e14ac03d811f020e112c19d83eb0a02140c25e846f054a05ec2fe83750bd9041e097852b025216ec08f837306e217b42fe817b06720a9423b40c7825a01fc2a5808f0c06034c0958587025e14ac09485bb023e08ec0bf818105da072c0fd81350216041c11883f3018d04d60fd83290556060417681cb08ee04141b5408f81a601fc096854b0256161c097852b025216ec03d83490482047c11d808f0392071c2eb85f506be0834300844b05560f941da836300ea0e4c2fb832905d604d2069c07f025216ec095823b07ee05fa047c07f03ea0744047812d0a9604ac2c3812f0a5604a42dd807b023e08ec122823108ea10bc06984f30bee05b42eb802907ca01d41ae83290492180415583690102177c025816882db01fc0fa81d1011e05b20fac1290b7604ac10b8211089608342fa41d1825601fc2c381290b7608ec0fd817f87ca01d20b6c12d0a9604bc295811f0462034c1b185f681a70fcc1758236811f04bc295817f0302175c1af860080ff01ec0978129023e04ac12c808f01a607d4290807f067a0d0417382eb05da17342e285d102da06a422581d1041211bc0bf81810b460d842e74209825207241b185a283a30d24120850307d20e4c1da41a9869209041cd83b482db04a40958209041e16c4106844a80ff04a404780d3025e14840fa8259025606a42d1802902fe07240b6844b00fe173c155841b025204ac11d8245009601340b4808c80ff04bc0948521023e0dc41b985cb00ee16b4152838b0416185403f416d84b20724097812901a614840fa811f07ea083c0b641a98252023c069812f0a42096403d811f025608ec11781a90456071c0e585b10ba20d7c2e782ab041a112c0e88393073e173419983e90a0212f41f2827a83a30d240e8420d86920e740e841a9811e034c094825902560834105820f0b5a112c1b985cf053a06a2054c23501510a7609781290a420a7421d84cf08710a760978129046e1482106c08f01a608bc09781290a4201ec08f812b047608340bd81810b5a173c1b0837506e617142e5844b079e0aa419b83e307d609ec25c420d823e023c069822f03ea10ac2168259041a032a11bc02b019508be09483fb07f2173c1af85d0841b023c09480d304b204bc290802b03530d6c2e2409d825604b4161809c82db00a40bf84690195023e095808f0b3a032611d83e4811f04a40958563041a04bc28b825907a207dc047859b03960bb406483cb02da05ec0c0857d06e616620b6c3d10796072c1fb812b025e145c0948563023e11bc239849909a6117c1df886f0b320dc41b985950afa0ce4033829d06aa05b2064c12b025201ec11a86b701920fc422581290256158c19d83f7025e145c08f81a90b320604155846f08ee139c1ec83b2835304a4095856306760fdc0978517023e0fac27e85010a06221423783b302f60f642be84bd06ea0a942ca40c987ee04ac097851700f6))) (q (ReplayFast.packedGroup 6 0x201218ec351104d0c2e1aa87bc86030d443e642fd858a206a178c121024a02ba176c01f080d0bae1a8883885cf0d543f342e1801a101a16dc30710990b660ee82d78b86005c2f342ad802e040c156840a8523005c081829108150ab621a80b4855707740c642a9801a0842152c30904ed0a8e0ee85e8853b07743e74293803208420d8c1b102f5009e1c8838f07ee009a0d4c1a9031902a605482528523111c071427b83ba207a133c017080d098e146816109990986182885a84bf107410a422d850a08b212cc299021216ba12bc29904f109261aa877e84870d543f8423d85a211c211bc25f08e108c62518142845f0b1403f422d860a21d4115c2c5064d089e007800d0df1087e0b0885284330a340b0805a842b0b141fe4211851a164a106c26304b6100a105c6f3001a1f02104c033055a00e2100c2d10ee907ee0cd814283ab1fc40b087008353038c224846a83030d543cf417f8036051620681428233006c206410b85a2007c25041098036101a083c15b01f3070c0a540cf82b61832060c46d09e102de00f82d101a5029e182885e813b0b4426d4079813a023c3a481cd008200fc053807905860af405b80c10342080c04d80cf04e60722060c2bf057a067c084834b018102de053807905861ce400781cd057a0b340ad81490296087c0d180f90342080c04d80c5016e075438e40f9833e06ec0a240c1863207940f985f102e60e14170837d068a0a8a03cc7490ea20d440208199007e042c39c80c1039201e407c40c1801e041c3b8875b0e6a01e40ee814b10c2053c060410b839a06640cf8119021607942f8814582fe06a2085c52f020e18fc0858180820f041c3aa41198c6a1d04297810b837607ec0f94107801e0f4c1c8874b09ae121c2f540d5803e1032053c74d014e1d24020819904120354084874f0e8a041c3a541098a9a067c0dc834f032e05340a5821b02aa07ca06ac00f0216003c06a87670eda1ca408485ea81ab003c06a8145023103561a8800f01aa1c9c391872b0bd606ec2f88483032e1cb427681d706060802104c73d0e761cfc142803f0e5e0c1443b410b8ed61c943b2801f0bf503561a8800f07fa035424d845909ae120409b838f04a2042c0a783ab04ce06ec1d2840106c908061e983c2827304e4056c36f0952115204ec08f015a02741618201057a028404f80fd05e608cc01b80cf0a9a02dc0a5814d02aa05d40f940cf85e60b840ac80ce8403029c3a641fb82ea053201bc15b011209b401b41f787420f3c1e3820110f507d60ad814a839708640e541d5803e14620e8c1b103aa052a0e5c21b029905ee0ab814a828f04b4095809882171dbc2f58768815b1ce400780ad0ec61db4020817b0ecd02b6047810b015a1ce2064c14f028d02b60e480410396056403c814b029a05541ac815b074e0e9416e82d9044e033c1258099025607ca03cc00f034607440cd80ad072201e4007825103120324235876104b610320e8c7570eb605ec3ac41cb820a07263a481c786a21d4a064c00f0312131c235836d0191057e09b815f08ad01e603c8488815b135c26c848708da19dc0c480ac835314bc0f941818ec20d443b7417f8c8a0d4431e417b850a17ac2fd848304c2184a086c41308da04d2083c00f0bd60a142448107021905b60cd813482d3070c0a58359074d041e236810682171d3404787390082003c085875f0ec20a142f58483092200fc399830504ed042e007810b0ece1db42f5848510d20adc182803f0e6d042e007835102161d140cd814581aa050e22c846b026b041c09b4119815a1c7c0848676821704140c9876f0ed206e42f5872b0213121443483fc81ab121c25180d4820f053c3068188820b06ec0c940f987de17bc0a540d98372064a06bc4a50912035615a825704a1034e20384a508e1032e16d82bc8193121c33b408f811e1d22063c2f9058103061a38462815b1d64142875a815317cc24140a7858a1d42047c3550e85023616881108103101c252843680ff007c1688528804f04940134059800a016203ec221023101ee178829080ef05cc0a640758386053201dc1bd032500ae006859280530fbc1e74025825204ac07a80250cad009e0e582ed111d00960978129025601ec03a802501b2035c28780270aca060415580290056112c107808e805700a40958075004a0364097812901ae143c013856505560fec08f823b007610e426884bd063a00aa01dc12b025204b429882e705da15840d48566805304ac03a802501ae0364094823b005207dc015c3e50ad100a6012807501b2035c094812b065e112c196855f06ee1554105812d0a620cac2b081a90ace072c097850f004e15941558181023e21ba013c075004a035c06c81290256009c197832d08960dc42af402780ea009406c80d700ee009c094812b019215a418e83f7025e143c096853100f60d24120811f068610fc014855b005601f42b3835f076a00ec30e83ef079501f6094812d025614c40e580ca805301dc094812b025e143c096853106ba0d842b38551039600a40654077825204b4095853105d60bb42ad835d0acd009e012812900ea036406b812b019215a40fb83f7025e143c096853100f6047c19f82a50552157c2ad837106ea0d7422585550ace083c0bd81cb0bf1009603a807b025e04a408f812b0476090c01285590a3a) (q (ReplayFast.packedGroup 6 0x1ac0518041048a08ec0b18095048a08d41a781790146019c31b862104fe09f4032406786a602e2032c12f025204ac03383df00ca176c026857880cb019403485c6817302541a7867906aa1aba051c095069e0be40948245046a04b403e80a3062a0c4c4498043007e06f405e8179059a02e41a582c301b60d4c35986450c62031c0c18492818f0be406340db848a08d40bc86750c6e1884159849f0922031e13b8279052a019a05cc6b106a619ca058c2c30ced028e04a812906520d3c2b84099801e04da049c30d01260092030c07d00c1025e0c38095848208ec0d08146812708ec11a804703d501ae094812d0129019e09781290126019c04b80550a3601ac2914097825e04a4095851100d6143a033c12902560144033804f0aa5024e04b804f0125025e097812b0a4a015428a4095837a02ea049c129025615ec032855e812308ec11a81ef06320092045c01302a101f611d824502c901ee03b814d044a07ca039c287015101be16083e1057d01b60dd807680bf0bcc17b82bc80bb00fc020831880af015c3db82db1095015e02b884f06121ee202bc30506061eea018c69d00621a5403d80570c9200c434a81250246048402e81bd0d3e01bc036805f00e602e42a080970a6101ce09281230d120b3c29b80970a9d01be02b8649019a015c324805d037a1a7c0188695024a049c090850701720244286406d80ae192402e81b7035a047c02f809f013201b40f9808b030a08f401c406d8472091c0ca405f80ae0334324405d8d3a19f402f80570c92068c33e80310d2a033402e866b031211ac25182b5056e0b3405e81a30cfa06242328427024a048c093812100fa14140398639003201b4037816b052a1a2414c868f008e08a41bf407d80fa039417c8655060e1a8c1e6820707c901f607381ff10f5017602b864900621a540d181b903861a7c33e869d00fa0174048c2cf0d11017602e82b480fb1a7403dc2c50d050176252846d00be062202bc0310d2a068c341805700ba003c32e40578246049c00080170c72011401e80430d1e188c32a8287060a09dc212805680bb13ec178403180ba00c433e869d00bf066c32e405d834600c433e805f024604840c4846b0892017435180910c9201f403d4091824a048c09080cd013214f4072807b8caa077406d405d834600c433e805f024a049c090807b0c92033404c853d0a1201cc02e80b901ca0f24024407b831211ac22484650fbe0494091812100fa02c432a82cd00f5017e0cc80310cfa049409181210346017c0488093012e14c403e8649017203b407786090a6614e43518205077a14ea049c1a3006219f402f80910c2e026c35182030136185c07d8125024203a407280eb0a7e150c1de83e30a8d01f6092812100f902460cc812502420334324807d866e005c021863880bf0664018867d024604840d1865500be025415f82f901ba1114233818880bf00c433e86550332049409181210346017c298807d031211ac224807b818e037202fc097040603fc02f807d0579017e09281270242037a018c1a301e6195403d819d033e00c402f80ff024a048c08f8127024214c42828221043a02140f9405f824a048c0908095019a0af415f8649059a0be4058887f01b900c632e8655024a048c0938121007a18e410e80910a62143c04a80cd00620af43248551059a0ab402f81310aa5024609281270242024406f407b81e619540d1819503ae01ec15e82bf0142027c16682f903fe03fc066803d0c92028c31c407b81e603d40ca81a30d3a024c160807b0baa047206fc05d0a0d024e341819503ae1954092812302420be406f844308821f7c21082230c720c440498099054203342f0864881270b24092811f024e04840498507011208ca150c19503ae0a82188c6550d060484091819503ae037c2208421044618e43118641001a0a8604c80cd05221922111c123024e00f43118045001a015c19c868e81eb065403e821d058200f41508641019a0262079c0f5032a179425b80f305820afc34e807b07c603b408ec1230242047404985570ad20e242b3411d824a0484334853c81eb0494090819f031e1a7407a831107c61a8c077811d012e024415e85410a8e01ec1c38544823b049409181210a6215642b4809507760af4111856a81eb063c16082bf012e03d4021811c86730a1c34141af835e06740c9417582ea0ffa19bc189086602ba198c0ff01310cbe1978331060a0c1c4224331908e0c24421432f8f6a1ecc18187b0865b0cb43ce879906061e5a196c7dd06120c1c3eb432985ba06f40614327850e09da17ac303078108f617a8232845f011c3cf40b5808e1e92059c2f90521027614c809c81070d443ed407f845e002400786cf065208bc007800d00fe0c9c00f82d102b607d40d18083047a1f12041c49d0fbe02d405980c500661bcc04181030e710ca6117800d001e0104379422f845e0c9c05b8328845f0c9c197822f0db6007c1688269080e12842b9848b05f20a0c1968264865f01fc19381f5034608bc16882ad008a1d42196c29505010cae1a887f480ff0c9c03f8355001e1ef203fc327016e01fc194c22f104901fe03f82c505a201143f981a5055a1d420a8c85502a10c9e193881b045a2062193c815103601143e182c5001e20643a480170422010438340c1831603041e1431f86a2) (ReplayFast.packedGroup 6 0x5541aa80d18336206a044c199013e03343c2403586aa1fec1aa808b006a03e40f484b70b920fbc090403586aa06bc0458089006a1d7c003801303821d7201ac0350112003c3ae403581121b1c0d78089011603443af875d006a1c8400e81c1826e1d8206cc00f000e1b5a044c355031e0222065c23901b20cc2044c08b035e20540e08808806b032c024807d04da022401a41c1803206fe09b8818835f0d540d741bb811620520d7c18f06aa06ba0dbc30504b106be40b87490116205400c8407092e20641308808835b101c0db40b5858a193a045c355016a0d5404541a18faa003437f408b8f860d54045818f801e20220abc00b0e0d022e020818f008a02e4045881b10121c1c16281a1094a122426c84bf056e19dc0f6815705fe0bec145828d05ca1ab413541a185c200643a4419d801e002c382418f902e01143a4804103ce0b0c40c87071012002c14940f98f461e5400787a5035a06740c780f9001e178c0bb81bb0706007c0d740f981f206840dd40f981f2056c0dd801500361b0a0ddc40701ae0b143d64179850a05e20dbc497064d067e1a887ae82e305c429640e984d203a2096c19b000e04b20c8c19f032106b60d687a883670a1421e41ad835a1e8a0d7c0150d9106b60ce818f0f4e01743ca87a5001e1dcc00f81370f55069e0cd81448343007c00d871a81b70d5c06d417f833605fa0cec19d0f5d04a60d38128833b0d443d24167814a059c1c8418f831e1e7a056c161015a13020aac0190279050609f814102bd04f60078857027a13aa05dc2dd033902ce142805080570a1c01540558c3602ea01dc0f900ea00ec02a81550165067616081bd07520c620a9c1c500e1021e04381530065047e227811e831f0d543d241898006214c0cc805a8183066c060418585020a7c03e41838ff609ec3d240a984e60b7416180a9058105e624b848904ea09541274131892e04c2045c007011505ae0cb81fd032500160b5800b000a1b420b5c6f5000e1afa017c011005d05a6142836e80bf005c02f416581f614bc038405f858a0b4c294403980be09bc01c4163833e17920abc3f707f20e320a8c0e9049a035a0a3c0f710f104e600781378812101c248813189121842059c1d30165025e04b8148825f03ec038819d035a064a060c1dd07a60c24060412d80220512095c1a7055901ae0b0806a8253005c27541278386030a06fc00d01bd047e10b811e8163003c058402d805a1a22092c3551011048e1aa812186a6207208fc33b022504760cd816110c2002c26240e9880e122c24b80e901ad046e0e081b300e1043e1428068820b0b14106840701ad00d6066803480b71084240805b04a603dc2d4405982c20a2402c410186660fd444440bd854e0c8405e40ff8f8e1f2c16287c080ef06e4018c193032e07f40e58077006103ee0cf81e081eb0a14331827680630734038402d805a186401880f4805b00b4341400984d2002400a826504f20b3417c825105860aea07ac1f501e900b60048125024e0054134841f005903d61aa866a81e7002400786ce81e3070c1d440ef86a220ba076c819102a205c3d2881b045a2022075c101059a030a074c265056209e2036c1af020a06ec036819701660532073c3551031032e16480ca81cb0ffc0df82250175037e1468161027102a617c80a881b308e411f81a0804b033401280d881bb026c10e832881b70fbc1bd40c7807e00f408d40bd85d2093444140b98f8620640b08706816707f410d8070804b07340dc819f004a02ea058c009001a1aea052c00f0bd5028e41d82871079026e19482dd00aa03c4160409782a6055c038409386021f0a048c001021d01ee14c8378804b009403d4023804a008a03ec025046501c601281f280d30b1443b40658f7a01861aa87c280bb0b740b44055837a065a028c29904e9013e03884df055900960278025069a225a027c34d051e0092026c19b00d500963428025001e003430f812f02560182012c06904760914028804b00aa00940818163009d009602a8051004a0134023805d03ce0b0c03480170422196a02ec12b025a017202ac051004a0134095812d008a015402ec09b06920b2a02ac0650126079c1618055061a17c4037405580d218dc00e82a90c7d01463128041009b0174034807d009e024402680a5025604b416f8592809f0144027404d825604b429a812f025a1524026850a80a304bc094812b00a21574026851e80a304bc094812b00aa01442874091850e1a42012c02500bb04bc09580610c490096012805d01210256184829080bb012c012805d0d221a14143800d012a0be402180250d221a141438277092e003403482670c75025604a82bf0c760b0c03480170b25017634886a50d2e0c0c04b4025808e011432b8685001a0174034823b046a07bc31d80b30049013e09781290256169c2a9804f0a35025611d8235004a010c0f7405d83ae009417c805d012a011c04bc12b025a1a143128691050e09dc2478481013602c432f4095812a075c04b802500ba065c0d1819503320be403483190d0a011432b86250c76003400b8267055a028c24482cd057a0b0c32f885300aa19da051c0170206181a04bc025062e011c189405380a61032035c00b10a501a6032864a80cf066c0af4065825204b405d8065004a025c33f818f028d01960518045012a)))) (q (q (ReplayFast.packedGroup 6 0xb614c80e880231f0c3fd8749017600b440a8011007e055c01f87071036066c0868809092e122414383270c1e19da008c02d002200cc05d8815016a060c07c8049031e0c2404a878500ba0334025881d01fa092c25d881b03320b0c08680e509e20712008c087002200fc02b40118176205436c801100061084043881900b2024a043c033017600b440f8815030603e40468309012a1b6427a846b09de06341e28399103a049c3c24073896a109402c402d902e00b405a818f017620544048073010e1c1a039c303064e01cc24b82c3080e043400b8088805b205c05a80bb102a023436c8011080e12944488303092e09dc19084a105c6217c14d829709ea13bc016868b08f213cc25380cb064213d42358459025a04d405e82c701ea07e2065c30305ea0f0c1078397020102ee02080bb02ae07d40d180bf903602e426540bb8e0e1b644048263103102d6019881e8133077418382b9031a03ac0714097850e0a1437d403380661fea046c00f000e1baa019c7c300662024383808d102e021e02088151036021c115803f0f49021e0cd800f0461012e06681b1010d00ce3a480330db204b440d4033811a205c4048033008e1e9403f878510360334005804b0336032c104814f0132057c22c81a30946163c05f40338e92002c40a8287012e1e1400b8032812f2054143804b019a05d40d88097047208240a780b51035023604680bb0e0e031e020881481770234404881503ce0b0c40d819b001604342448677051a2062046c08d101202de40c800b0262104c236816d10350236049808d024e1e144048749014f003c00b81be812700fc383408d811a202438387490f0a05d406381d1103205d400781390262004408686d9033203341258096811b20744048749001e04a400b819b026e214201ac093006a00f4381403580a601d402e80930f02007c02287fd011a002c01a409380ea029c04940ab80160482053c17701b61352049c1770706024c03a808d00a6017402283dd034613540a781e1014e007c02182a301f1029e0af819b0f15024e0bb838300a601d4046805d03d60114414803d0126204c097870c8127003c0058718811b05dc1c1807503c21f043e485e3039a023409b8052811b01143e2407580ea1fec18f807582ee0e0c26a814f07ba068c03a81e10f8603440af407582ee0e0c02984d5029e0f740d1807503c20c040af819b10661b6c4078015026d01d60228067904e0d4440a40578016001c360405380a6015c1ee81b500ee17c426a80fb0175015e02b87ff09aa053c1ee81a300ae1f1c406800f00ce20b202bc057008a010c076402383c6008c08d817a80af015c022805302ee135406d8177008603e418e838306a21b74003801501a609740534063800e01d202bc05309aa05dc1a880db0f99014e02b804300a6011407c806300da03bc40b4063863607c401e83dd034605dc031813b10621ffc40b8709104207740b4800b061206342f6846b08ce084c06a84ed02de0f1408f846080af1f1c029c0530086011402b806d07ba03e40dc808d007a024c40f8785102a207410287068127003c0498307021607ca049c00f105202dc3c7408d81f20cb43e1803d011a0d443bd81a1016d02360c4810b0eed015e021804500a60f740d1808d00ae060c01e88150ff61c1c0c684b1064d0236029808d008a010c07c83dd0346024c05585e3060e003c085878103ba063423581ff0f0d02ae00780ab06a207fc23582ab100902ae3fe81fd104d024e029808d008a010c07c82eb0bc620a4049807f0f1d024e00780b70f0101d600a840c80a7014c021804500ea03e41ee832f101201b401e81b9012602ac005812481570d4438b40938312042c3c9407580a601b404940539026010c04680450636018c09d81f1007a05dc1ee84d501f2068c0a780530ff61ff4381800b016e1e0403a831e80a70c1c0ee818d022206a42f6846b08c60cd4109816f0892128c229846101c210dc2278417064a0b8c08982c705a202ac09980530e0d02360218093008a03e404687c2840b0b4c143847c84070d4440841ff892a128c2068237085102363e787bf07ba178c0d1808d0ee907f6167811083e70d443c641eb802a007c366402f84d200ba0f4c4070013122c24b84890011078601e800483a70c3c037412785ba01d430d8126839f0b7416040eb834603aa0e6c015003e1b2a0e5c03d0ded06b600681ac81cb11fc0c5408781ca021c03841c5872a0f120e0c00d0381070e006812e80e7003403941c1850e216419341bb808202c20d7c00f101506760cd83d301bd0626113871500161f4a0b4c1dd061206a20b3c3d302d1025e0388173012d057614284e082a7003410c40bb839e054a058c19d0415026e04d80ba800b02c4002405b801a016a0aac1dd096610a20a0c30910bd02161e98166806b04bc3fc4013806a010c009403385fa164a009c0350026002c0078355007a1c4a009c355006606ec04288090db220640098138810b021440b4033901206ec0198085006a205c01e8819103602e4098819b0826116a019c1bb010a00d40a0801d006505060df881680671fec0198784825f101c24b82870b3e0c9a042c3550109022e0cd8140810b022c15780ec806703341c0812f02ba02140194125816e1e0a090c161051a062201ac03506aa1d2201ac125006a) (q (ReplayFast.packedGroup 6 0x460028009002e006c00883510053204409c8834802300440334025855a068c0c9819702d606640f788570436032200bc017005a001200bc009002e029c40440238272206200bc809102a206400b804101561c1a008c077061a01ba004c005001200440048351102d0046036882e80130014011800906a201b43a94009804600a4008800f000a00bc01c8351004a00dc004806d0f190096162801b00b2020413486df004a1e3a01cc3510f1600ec41b40378ee600ec3d7402f8046006c008800f04be008c002806d06a220da011c74900220014011802d80ee1e12011c00500da207400780228053004400285f10052071c2f8800f00ee07cc0848351094a085441b40298e92003c2f88077103a1e14011c05f10350046002806d04062022004c1b902ea1534297807103be0642003c1e5006206ac0b24005800a1efc002873900460044002800700121f0407987cf0f8a02c414c803f00c603e2011c005001200443e0801b0f8a101c24b80b30f91002602381bb0022001400480070046049c3ca811908d60a7400d818d03161dd40d1819902b2040c0fa8147081d008e00287c10f2a0014003801102320a74235818d034605340a581f5029e008c02a80c5005e1b3a011c29d00461df416b87e480471f3416c8774801300143e38005000e008c016800901e6004418081070f8a1f3c100807a804706ec004c02d000a004401187c700121f12011c011000a00b400387c70046011c00d84070232102c252846b088e04143cd877901321f8a011c04700fe1e52003c011000a001c011802d005200dc01f80b0806f00b40088005000e008c01480f302b600e4024803700f900a600d8407092e00a400a82f904ae1f12014c01b010604dc1a887e080470044002800700821f0405883c903ce0bbc161830d0036164c1418184800f00143e38011000a001c016802901e60034297804b009e0fbc01183cf05f200fc0c486fd012e01a2027c011000a0c02025c011000a03e403f8301020e1dd2014c02d00220014003806b01f2013c0fa852f0096041c08d802905f20414085877880d700b40088005000e01fc025804f020e00243bb404f80360024369806b0fb1012e0048082805b00143e040078f82006c02086f301fe0aa43e44005800a001c0078746800b0014016804f0095018e0678154809f056c01b803900f9012e0588006805b012c003800f000a0044016880d001e06bc409807b05a2080c0838782805b0044003804b035e02c4007804f101a003c0168057807e03e2016c29909b60274166802c809f003c101404b8376001e00387450096015c00380050022018c3a38073007e1d2c02786ed003e04ba039c0f90e961d54027874f05da0a1424b82a480c7001c025804700821cc43aa874f0dda077408e87508097001402b807300f20174025800700221d2c3a780630e3901e6023830d079207dc0fa4073800e071c0084063803e04e202bc0070e8a012c00380110e9a1d440cd82c5021a050c2528489081a024425f404f86a21c7408387528097001c3a3402983c600a2004c2990036101c0a88450800f002400380110036012c02b883d053213a442f80a305f21c4401f80f905820b341a8804f1082049c3c840578036101c24b87f901661ff2025c8010ff2010400d80ab0e05002600880090096015c00d8119080e1164235849702da02cc412400980220024025c11908b211ac0b688328013004400280090036046422c846b02da0104055870a8013002408c845908d605b442440098036046422c804106461f7c023804b029e05240b98008809716943824009829608240d180c5019a1e0c2ee87a2800f001c00887ff00121fe400d8407092e018c025883c80c7101c0bc87fc80131fe402088010036000c3818161043e0a340cc805a800f004400380091042006c203849700a22034142882a8013006c08c8407092e015c004804b85320544028400988b211ac0b68824800f001c008811908b211ac0b6882c800f011c008800500360464203840908b211ac211816d026a066440780d700820b0c050809f01ee0334003807f0de2054c3d540078dde054c3c440058012001c01f8004801300243a2801100360024003804b0532018c043807303d220ea039c007001200440258063010e01e414c8073007e1c3a043c6e10dca0a14028848f0902130c05282c30c2e1ba4373816702c200fc35e40638532006c0318087107603a441f408780f21fe2031c6e10dca1b8c1428051091e120405282c50dcd012e00380090067011c3fe402d81e21e0a004c009009500561f785d8801300440bf8011002a00b414c801b080e1b6c004880e802b00440bf8015104900b600880330022005400d81a7005a203a00ac047000f005403180070da901e614c826902b901ae134805880c700543a280630022006c00a87fd0daa200c14c87f904d201643ff81090011018e00a86d50ff2010438182631001016629381ec802b036400a404b802200ce36280330ea10056008804b0d8a1d4400a819b0e8e01e4376806b0e9d012e008804b00b2006c203805702fe209436d8299001100b600d8825105a00b436d40598022012c07c811908d611640b68825036e20b202bc11908d611640b6880e8097012c020812d101e20cc131870a8097004400d814503361b6a019c06303f5) (ReplayFast.packedGroup 5 0x10c3a9401586a2007c00a81cf001200ca00fc351003e008c03680470091008e0e98826803f073c00ac047104d004600f802a801700341aa8023001600b43f383510fea004400a8054805b00b403b8028805b00d4011800d007e01b4022800d06a200b201fc01d007e2002022c82300961e2201fc0530ff900b641380530f19002e01183550016201c3fb806d05d5008e004818706aa002c00680290fee1fc4146802300361d0c02d8044804700342c981c30586079c3f6400b80160c24010401d80121e0200ac09b0045002e1db800b002a00741aa8351004701dc3fa401d81ba06f416e802c802b00540148242802b00541aa80290f7a06743f9401580520b9a005c009001600541aa80350fcd005600487fc8017002c12183550efe1ef400f80aa801700d403680668013061c00580290f862024005801500121c1c05b88148013002c01e8008802b00d4005c05f002a002c0d280230f86010400e80be80470d54005c01500be008c3de8701001600fc3f887f3033a1fa201fc271008a1fdc3a183c9045e0b3409580110fe9008e0208014803b008c0ab87d0802b005401b8815007e0074404403f8f86205440d88190182015a00ac06500be0d5400a8701003e1fcc0ea804c802b0d5402f801f007a00543fb80630fda1d0c14c801f028200fc3cf40158fda1d0c14c806310be0d4417c80150fe9018e00787e8808b01143f6405f830e1e14014824880b702a4195401d8fd61e14383801d038501661a987fb0006207202ac7ed0fd61dfc3f88053803e04da027c31900dd012e00f81c280030004045404986aa1fb2017c7e90fd61fbc017800f020a1fca01dc003024500e60e4806d011d00de00987ea806b0114002402f804a1ef2011c00f005d004e3e18013103d00860e0825b0359000e010806106aa20541aa881b101201040098355103e20641e9870701720a3406f80ad033204fc001402180c2004c01083551012207c40c8303021e206a010c27100c200841aa88090046205a010c021003a205c04d8784805f005c00681ca805b05ac0cb80c3022a045c0f74003801a016c0014029806a0012013c075000900960298004802f1f0c002830a80230c3400a4005800a01b400880090f99004600483510f850026002806d0392001403680110012011c00b801b06a200a403340118022001403b81f3002d00460088017004a03e400d806705320d4441c8811001e0502012c011002e006c00280090376009416682d5057a0b043d7883905860be4081826705220c8c26c81d703b2076c3ef8197032a068c0cc80af10ae214c41b817d004d009600280110376005c00d8025033d))) (q (ReplayFast.packedGroup 3 0x1d0c3f5801b0fe206cc3f6400d802e002e005806100160d54404803d0e0e002c009800d1036067402c400d81ce002e01e8007800a002c3f54005800a00a40068027000b00140b880310356001c0da816300e1001e03b806d006a001c027400b8fe21fa40058700801b01b402e80090ff5002e006801100520d5417c800b0f3e0c3c01087ec8023003417c8011061e0d54010806700da1fb2008c00b00290036005800d002200561a887af00da0602008c00d00161e8400481cf033d003615f828d001a0b0c1298483092200540288011008600e2008c00d051a0b0c1298483092200540288351003e02a4008801c803f) (q (ReplayFast.packedGroup 2 0x141aa881b000e00141aa87fb0002066c09e4007807600160178003800e0d540058749000e048c00287fb0006001a002c8090012004413982c3000e006400782a90e0e002400882730586001401b800f001a206c0cd8085018d00460918006801f20641aa8007801e0104003400f801a00143f4800f0016) (ReplayFast.packedGroup 0 0x18025000a018400283551012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14089 : (runProg 6 (evenMask 217) (s14089,get4 s14089 0) p14089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h99 h110 h111 h114 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s14089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7638 u21 21) u85 85) u118 118),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1549 96),(R u112 (R u96 Z3309 96) 112),Z5743⟩,⟨Z379,(R (R Z1918 u97 97) u117 117),Z3632,(R (R Z6452 u21 21) u85 85)⟩,⟨Z724,Z2311,Z3885,(R (R Z6959 u21 21) u85 85)⟩,⟨(R u32 Z1221 32),(R (R Z2865 u52 52) u55 55),Z5133,(R (R Z7332 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7660 u21 21) u85 85),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1604 96),Z3372,Z6050⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u119 Z2019 119),Z3703,(R (R Z6488 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2359 48),Z4779,(R Z7059 u99 99)⟩,⟨(R (R Z1355 u82 82) u122 122),Z3044,Z5197,(R (R Z7423 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z7725 u118 118),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u96 Z1653 96),Z3441,(R Z6152 u118 118)⟩,⟨(R Z563 u67 67),(R (R (R Z2135 u73 73) u97 97) u121 121),Z3764,(R Z6722 u99 99)⟩,⟨(R u51 Z956 51),(R u48 Z2466 48),Z4930,(R Z7093 u82 82)⟩,⟨Z1404,(R (R Z3126 u53 53) u57 57),Z5266,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98)⟩⟩,⟨⟨(R Z299 u66 66),(R u51 Z1784 51),Z3542,(R (R (R Z6356 u21 21) u82 82) u85 85)⟩,⟨(R (R Z643 u5 5) u9 9),(R (R Z2240 u99 99) u111 111),Z3861,(R Z6829 u98 98)⟩,⟨Z1114,(R u116 Z2673 116),Z5067,(R (R Z7140 u99 99) u118 118)⟩,⟨Z1499,Z3184,Z5462,(R (R Z7559 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z7643 u21 21) u85 85) u98 98) u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1573 32),Z3321,Z5801⟩,⟨Z392,Z1934,Z3641,(R (R (R Z6457 u21 21) u85 85) u99 99)⟩,⟨Z738,Z2315,Z4738,(R (R Z6975 u21 21) u85 85)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2959,Z5144,(R (R (R Z7338 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨Z158,(R (R Z7666 u21 21) u85 85),Z158,Z158⟩,(R u96 Z1608 96),Z3385,(R Z6062 u98 98)⟩,⟨Z522,(R u48 Z2048 48),Z3713,(R (R Z6552 u98 98) u118 118)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2364 48),Z4817,(R Z7065 u122 122)⟩,⟨Z1383,(R (R Z3051 u115 115) u121 121),Z5217,(R (R Z7427 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),(R (R (R Z7760 u98 98) u118 118) u122 122),(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,(R u96 Z1657 96),Z3447,(R (R Z6245 u21 21) u85 85)⟩,⟨Z590,(R u74 Z2166 74),Z3827,Z6764⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2483 112),Z4957,(R (R (R Z7109 u21 21) u85 85) u99 99)⟩,⟨(R u32 Z1430 32),(R (R Z3153 u117 117) u121 121),Z5284,(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118)⟩⟩,⟨⟨Z310,Z1822,Z3559,(R Z6400 u82 82)⟩,⟨(R u69 Z652 69),(R u48 Z2253 48),Z3866,Z6838⟩,⟨(R (R Z1147 u82 82) u118 118),Z2749,Z5071,Z7150⟩,⟨Z1511,Z3234,Z5505,(R (R (R Z7568 u21 21) u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R (R Z7650 u21 21) u85 85) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1578 32),Z3327,Z5816⟩,⟨(R u74 Z497 74),(R (R Z1974 u110 110) u118 118),Z3665,(R (R Z6462 u21 21) u85 85)⟩,⟨Z747,Z2340,Z4754,(R Z6987 u118 118)⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R Z2971 u50 50) u57 57),Z5152,(R Z7348 u118 118)⟩⟩,⟨⟨⟨Z184,(R (R Z7672 u21 21) u85 85),Z184,Z184⟩,(R u32 Z1642 32),Z3399,Z6094⟩,⟨(R Z535 u9 9),Z2084,Z3741,Z6622⟩,⟨Z895,(R u48 Z2405 48),Z4904,(R (R Z7070 u21 21) u85 85)⟩,⟨Z1394,(R Z3077 u52 52),Z5253,(R Z7445 u98 98)⟩⟩,⟨⟨⟨Z263,(R (R (R Z7788 u99 99) u118 118) u122 122),Z263,Z263⟩,(R (R Z1736 u33 33) u50 50),Z3467,(R Z6282 u122 122)⟩,⟨Z618,Z2204,Z3831,(R (R Z6796 u82 82) u98 98)⟩,⟨Z992,(R u51 (R u49 Z2589 49) 51),Z5057,(R (R (R Z7115 u21 21) u85 85) u122 122)⟩,⟨(R u96 Z1446 96),Z3158,Z5304,(R (R (R Z7522 u82 82) u98 98) u99 99)⟩⟩,⟨⟨(R Z326 u5 5),Z1871,Z3613,(R Z6414 u99 99)⟩,⟨Z660,(R u112 Z2274 112),Z3872,(R (R Z6934 u21 21) u85 85)⟩,⟨Z1180,(R u119 Z2821 119),Z5091,(R Z7166 u118 118)⟩,⟨(R Z1517 u85 85),(R Z3260 u111 111),Z5541,(R (R (R Z7573 u21 21) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z7655 u21 21) u85 85) u99 99) u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1599 96),Z3337,(R (R Z5981 u21 21) u85 85)⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z1990,Z3688,(R (R (R Z6474 u21 21) u85 85) u118 118)⟩,⟨(R Z773 u111 111),(R (R Z2345 u110 110) u111 111),Z4767,(R Z7000 u98 98)⟩,⟨Z1307,(R u51 Z3017 51),Z5183,(R Z7404 u82 82)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7687 u21 21) u85 85),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1649 96),Z3434,(R (R Z6121 u21 21) u85 85)⟩,⟨Z557,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3760,(R Z6688 u118 118)⟩,⟨(R (R Z908 u17 17) u50 50),(R u48 Z2410 48),Z4916,(R (R (R Z7083 u21 21) u82 82) u85 85)⟩,⟨Z1400,Z3108,Z5262,(R Z7454 u99 99)⟩⟩,⟨⟨(R Z270 u5 5),Z1774,Z3495,(R (R Z6304 u21 21) u85 85)⟩,⟨Z634,Z2218,Z3849,(R (R (R Z6820 u21 21) u85 85) u99 99)⟩,⟨(R u116 Z1024 116),(R u116 (R u114 Z2669 114) 116),Z5062,Z7120⟩,⟨Z1476,Z3175,Z5389,(R (R Z7543 u82 82) u122 122)⟩⟩,⟨⟨Z354,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3617,Z6442⟩,⟨(R Z697 u10 10),Z2295,Z3880,(R Z6951 u82 82)⟩,⟨(R Z1195 u85 85),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5106,(R (R Z7317 u82 82) u122 122)⟩,⟨(R u32 Z1532 32),(R u48 (R u32 Z3283 32) 48),Z5720,(R (R (R Z7633 u21 21) u85 85) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R Z7640 u21 21) u85 85) u122 122),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1557 96),(R u112 (R u96 Z3310 96) 112),Z5744⟩,⟨Z380,Z1924,Z3635,(R (R (R Z6453 u21 21) u85 85) u98 98)⟩,⟨Z735,Z2312,Z3886,(R (R Z6971 u21 21) u85 85)⟩,⟨(R u96 Z1229 96),(R Z2866 u52 52),Z5140,(R (R (R Z7333 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7662 u21 21) u85 85) u118 118),Z141,Z141⟩,(R u96 Z1605 96),Z3375,(R (R Z6053 u21 21) u85 85)⟩,⟨Z512,(R (R Z2025 u99 99) u111 111),Z3704,(R (R Z6489 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2360 48),Z4799,Z7060⟩,⟨Z1360,(R (R Z3046 u115 115) u121 121),Z5203,(R (R (R Z7424 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z7741 u98 98),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u96 Z1654 96),Z3443,(R Z6158 u122 122)⟩,⟨(R (R Z564 u67 67) u73 73),Z2136,Z3810,Z6733⟩,⟨(R Z957 u17 17),(R u48 Z2471 48),Z4932,(R (R Z7095 u21 21) u85 85)⟩,⟨Z1406,(R (R Z3130 u53 53) u57 57),Z5267,(R (R (R (R Z7503 u21 21) u82 82) u85 85) u99 99)⟩⟩,⟨⟨Z300,(R u51 Z1785 51),Z3553,(R (R Z6384 u82 82) u118 118)⟩,⟨(R (R Z644 u5 5) u9 9),(R u48 Z2243 48),Z3862,Z6832⟩,⟨(R (R Z1142 u82 82) u85 85),(R u116 Z2674 116),Z5068,(R (R Z7142 u99 99) u122 122)⟩,⟨Z1502,(R (R Z3207 u110 110) u122 122),Z5478,(R (R Z7565 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7644 u21 21) u85 85) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1574 32),Z3323,Z5809⟩,⟨Z398,Z1937,Z3651,(R (R (R Z6459 u21 21) u85 85) u99 99)⟩,⟨Z740,Z2318,Z4742,(R (R (R Z6979 u21 21) u85 85) u122 122)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2965,Z5145,(R (R (R Z7340 u21 21) u85 85) u122 122)⟩⟩,⟨⟨⟨Z159,(R (R (R Z7668 u21 21) u85 85) u118 118),Z159,Z159⟩,(R u32 Z1628 32),Z3394,(R Z6064 u98 98)⟩,⟨Z530,(R u48 Z2050 48),Z3716,(R (R Z6560 u98 98) u122 122)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2402 48),Z4854,Z7066⟩,⟨Z1388,Z3052,Z5224,(R (R (R Z7429 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨Z247,(R Z7769 u99 99),Z247,Z247⟩,(R u96 Z1658 96),Z3452,(R (R Z6246 u21 21) u85 85)⟩,⟨(R Z591 u10 10),(R (R (R Z2183 u98 98) u110 110) u122 122),Z3828,(R Z6765 u82 82)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2484 112),Z5007,(R (R Z7110 u21 21) u85 85)⟩,⟨(R u32 Z1432 32),(R Z3155 u117 117),Z5287,(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122)⟩⟩,⟨⟨Z320,(R Z1843 u52 52),Z3560,(R (R Z6401 u21 21) u85 85)⟩,⟨(R u69 Z653 69),(R u48 Z2260 48),Z3868,(R (R Z6839 u98 98) u99 99)⟩,⟨Z1148,Z2750,Z5072,(R Z7153 u118 118)⟩,⟨(R Z1513 u85 85),(R Z3235 u55 55),Z5508,(R (R (R Z7569 u21 21) u85 85) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z7651 u21 21) u85 85) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1580 32),Z3328,Z5871⟩,⟨(R u74 Z498 74),(R (R (R Z1976 u98 98) u110 110) u118 118),Z3666,(R (R Z6464 u21 21) u85 85)⟩,⟨Z749,(R (R Z2342 u110 110) u111 111),Z4757,(R (R Z6992 u98 98) u99 99)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z2999,Z5164,(R Z7354 u98 98)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1643 96),Z3424,Z6100⟩,⟨(R Z536 u9 9),(R (R Z2105 u9 9) u33 33),Z3756,Z6646⟩,⟨(R (R Z905 u17 17) u50 50),(R u48 Z2407 48),Z4910,(R Z7073 u99 99)⟩,⟨Z1395,(R Z3078 u52 52),Z5258,(R Z7446 u98 98)⟩⟩,⟨⟨Z264,(R (R Z1737 u33 33) u50 50),Z3488,Z6290⟩,⟨Z621,Z2205,Z3832,(R Z6798 u82 82)⟩,⟨Z1021,(R u51 (R u49 Z2590 49) 51),Z5058,(R (R Z7116 u21 21) u85 85)⟩,⟨(R u96 Z1450 96),Z3163,Z5305,(R (R Z7523 u82 82) u98 98)⟩⟩,⟨⟨(R u69 Z328 69),(R (R Z1892 u33 33) u53 53),Z3614,Z6418⟩,⟨(R u69 Z664 69),(R u112 Z2275 112),Z3874,(R (R (R Z6947 u21 21) u82 82) u85 85)⟩,⟨(R u119 Z1181 119),(R u119 Z2822 119),Z5101,(R (R Z7295 u21 21) u85 85)⟩,⟨(R Z1518 u85 85),Z3264,Z5624,(R (R (R Z7575 u21 21) u85 85) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z7657 u21 21) u85 85) u99 99) u122 122),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1600 96),Z3339,(R Z6012 u118 118)⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z1992,Z3697,(R (R (R Z6476 u21 21) u85 85) u118 118)⟩,⟨(R Z774 u111 111),(R Z2346 u110 110),Z4769,Z7053⟩,⟨Z1316,Z3031,Z5184,(R (R Z7408 u82 82) u122 122)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7692 u98 98) u118 118),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1650 96),Z3436,(R (R Z6122 u21 21) u85 85)⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z2131 u73 73) u97 97),Z3761,(R Z6717 u82 82)⟩,⟨Z936,(R u48 Z2411 48),Z4919,(R Z7087 u82 82)⟩,⟨Z1401,Z3109,Z5263,(R Z7460 u99 99)⟩⟩,⟨⟨(R Z272 u5 5),(R u51 Z1775 51),Z3496,(R Z6330 u118 118)⟩,⟨(R (R Z639 u5 5) u9 9),Z2219,Z3854,(R (R (R Z6826 u21 21) u85 85) u122 122)⟩,⟨(R u116 Z1025 116),(R u116 (R u114 Z2670 114) 116),Z5063,(R Z7123 u118 118)⟩,⟨Z1482,Z3176,Z5422,(R Z7544 u82 82)⟩⟩,⟨⟨Z372,(R u69 Z1901 69),Z3618,Z6446⟩,⟨(R u74 Z702 74),Z2302,Z3881,(R (R Z6954 u82 82) u118 118)⟩,⟨(R u32 Z1209 32),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5107,(R Z7318 u82 82)⟩,⟨(R u32 Z1535 32),(R u48 (R u32 Z3284 32) 48),Z5723,(R (R (R Z7634 u21 21) u85 85) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7641 u21 21) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1558 96),Z3317,Z5745⟩,⟨Z385,Z1930,Z3637,(R (R (R Z6454 u21 21) u85 85) u98 98)⟩,⟨Z736,Z2313,Z4733,(R (R (R Z6972 u21 21) u85 85) u98 98)⟩,⟨(R u96 Z1244 96),(R u119 (R u116 Z2873 116) 119),Z5142,(R (R (R Z7334 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨Z146,(R (R (R Z7664 u21 21) u85 85) u122 122),Z146,Z146⟩,(R u96 Z1606 96),Z3380,(R (R Z6054 u21 21) u85 85)⟩,⟨Z517,(R u48 Z2039 48),Z3706,(R (R Z6490 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2361 48),Z4805,Z7061⟩,⟨Z1374,(R (R Z3047 u115 115) u121 121),Z5211,(R (R (R Z7425 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z7747 u98 98),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u96 Z1655 96),Z3445,Z6162⟩,⟨Z565,Z2144,Z3813,(R (R Z6736 u21 21) u85 85)⟩,⟨Z967,(R u112 Z2481 112),Z4934,(R (R Z7107 u21 21) u85 85)⟩,⟨Z1411,(R (R Z3131 u53 53) u57 57),Z5272,(R (R (R Z7504 u21 21) u82 82) u85 85)⟩⟩,⟨⟨Z308,(R Z1787 u33 33),Z3555,(R (R Z6392 u82 82) u122 122)⟩,⟨(R u69 Z646 69),(R u48 Z2247 48),Z3863,(R Z6834 u118 118)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u116 (R Z2679 u115 115) 116),Z5069,Z7145⟩,⟨Z1505,(R (R (R Z3210 u110 110) u118 118) u122 122),Z5479,(R Z7566 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7645 u21 21) u85 85) u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1575 32),Z3325,Z5813⟩,⟨Z403,Z1943,Z3656,(R (R (R Z6460 u21 21) u85 85) u99 99)⟩,⟨Z741,Z2338,Z4745,(R (R Z6981 u21 21) u85 85)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z2967 u50 50) u57 57),Z5146,(R (R Z7341 u21 21) u85 85)⟩⟩,⟨⟨⟨Z163,(R (R (R Z7670 u21 21) u85 85) u122 122),Z163,Z163⟩,(R u32 Z1629 32),Z3395,(R Z6084 u118 118)⟩,⟨Z531,(R u112 Z2074 112),Z3719,(R (R Z6581 u99 99) u118 118)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2403 48),Z4868,Z7067⟩,⟨Z1389,Z3055,Z5230,(R (R (R Z7431 u21 21) u85 85) u122 122)⟩⟩,⟨⟨⟨Z261,(R Z7775 u99 99),Z261,Z261⟩,Z1723,Z3456,(R Z6274 u118 118)⟩,⟨(R u74 Z593 74),Z2189,Z3829,Z6778⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2485 112),Z5028,(R (R Z7111 u21 21) u85 85)⟩,⟨(R u96 Z1440 96),(R (R Z3156 u117 117) u121 121),Z5298,(R (R (R Z7510 u21 21) u82 82) u85 85)⟩⟩,⟨⟨(R Z321 u5 5),(R u116 Z1863 116),Z3561,(R (R Z6402 u21 21) u85 85)⟩,⟨(R u69 Z658 69),(R u48 Z2261 48),Z3869,(R (R Z6889 u21 21) u85 85)⟩,⟨(R Z1173 u55 55),Z2754,Z5077,(R (R Z7164 u118 118) u122 122)⟩,⟨(R Z1514 u85 85),(R Z3236 u55 55),Z5537,(R (R Z7570 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R (R Z7652 u21 21) u85 85) u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1581 32),Z3333,Z5883⟩,⟨(R u74 Z501 74),Z1977,Z3668,(R (R Z6465 u21 21) u85 85)⟩,⟨Z761,(R (R Z2343 u110 110) u111 111),Z4760,(R Z6993 u98 98)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R u51 Z3004 51),Z5167,(R (R (R Z7399 u21 21) u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z7680 u21 21) u85 85) u118 118),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1646 96),Z3427,(R Z6114 u82 82)⟩,⟨(R Z538 u9 9),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3758,(R (R Z6680 u118 118) u122 122)⟩,⟨(R (R Z906 u17 17) u50 50),(R u48 Z2408 48),Z4912,(R Z7077 u118 118)⟩,⟨Z1397,(R Z3101 u122 122),Z5259,(R Z7452 u98 98)⟩⟩,⟨⟨Z267,(R u51 Z1771 51),Z3491,(R (R Z6301 u21 21) u85 85)⟩,⟨Z622,Z2209,Z3842,(R (R Z6818 u21 21) u85 85)⟩,⟨(R u116 Z1022 116),(R u51 (R u49 Z2591 49) 51),Z5059,(R (R Z7117 u21 21) u85 85)⟩,⟨(R u96 Z1456 96),Z3166,Z5306,(R (R Z7529 u82 82) u98 98)⟩⟩,⟨⟨(R u69 Z342 69),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3615,Z6422⟩,⟨(R Z667 u73 73),(R u112 Z2279 112),Z3875,(R (R Z6949 u82 82) u98 98)⟩,⟨(R u119 Z1192 119),(R u119 Z2823 119),Z5103,(R (R (R Z7308 u21 21) u82 82) u85 85)⟩,⟨(R u32 Z1522 32),(R u48 (R u32 Z3274 32) 48),Z5658,(R (R Z7576 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R (R Z7658 u21 21) u85 85) u99 99),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1601 96),Z3351,Z6026⟩,⟨(R u74 (R Z508 u73 73) 74),(R Z2002 u55 55),Z3699,(R (R (R Z6481 u21 21) u85 85) u122 122)⟩,⟨(R Z775 u111 111),(R u48 Z2351 48),Z4773,(R (R Z7056 u21 21) u85 85)⟩,⟨(R u74 Z1336 74),Z3032,Z5185,(R Z7410 u82 82)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z7707 u118 118),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u96 Z1651 96),Z3437,(R Z6134 u99 99)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R (R Z2133 u73 73) u97 97) u121 121),Z3762,Z6720⟩,⟨(R u51 Z945 51),(R u48 Z2457 48),Z4924,(R Z7088 u82 82)⟩,⟨Z1402,Z3115,Z5264,(R (R (R Z7489 u21 21) u82 82) u85 85)⟩⟩,⟨⟨(R u69 Z275 69),(R u51 Z1782 51),Z3505,(R (R (R Z6353 u21 21) u82 82) u85 85)⟩,⟨(R (R Z640 u5 5) u9 9),Z2231,Z3858,(R (R Z6827 u21 21) u85 85)⟩,⟨(R u116 Z1034 116),(R u116 Z2671 116),Z5064,(R (R Z7128 u98 98) u99 99)⟩,⟨Z1485,Z3177,Z5455,(R Z7545 u82 82)⟩⟩,⟨⟨Z377,(R u69 Z1906 69),Z3619,(R (R Z6449 u21 21) u85 85)⟩,⟨(R u74 Z714 74),Z2305,Z3883,(R (R Z6956 u82 82) u122 122)⟩,⟨(R u32 Z1212 32),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5110,(R Z7319 u82 82)⟩,⟨(R u96 Z1546 96),(R u112 (R u96 Z3300 96) 112),Z5727,(R (R Z7635 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7642 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1561 96),Z3319,Z5746⟩,⟨Z391,Z1931,Z3639,(R (R (R Z6456 u21 21) u85 85) u98 98)⟩,⟨Z737,Z2314,Z4734,(R (R (R Z6973 u21 21) u85 85) u99 99)⟩,⟨Z1254,Z2958,Z5143,(R (R Z7335 u21 21) u85 85)⟩⟩,⟨⟨⟨Z152,(R (R Z7665 u21 21) u85 85),Z152,Z152⟩,(R u96 Z1607 96),Z3384,(R (R Z6056 u21 21) u85 85)⟩,⟨Z518,(R u48 Z2041 48),Z3708,(R (R Z6492 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2362 48),Z4812,(R Z7063 u118 118)⟩,⟨Z1376,(R (R Z3049 u115 115) u121 121),Z5213,(R (R Z7426 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z7753 u98 98),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u96 Z1656 96),Z3446,Z6166⟩,⟨(R Z588 u10 10),(R Z2162 u10 10),Z3823,(R Z6739 u99 99)⟩,⟨(R (R Z984 u81 81) u115 115),(R u112 Z2482 112),Z4935,(R (R (R Z7108 u21 21) u85 85) u98 98)⟩,⟨(R u32 Z1419 32),(R (R Z3152 u117 117) u121 121),Z5277,(R (R (R Z7505 u21 21) u82 82) u85 85)⟩⟩,⟨⟨Z309,Z1818,Z3557,(R Z6398 u82 82)⟩,⟨Z647,(R u48 Z2249 48),Z3864,(R Z6836 u122 122)⟩,⟨(R (R Z1145 u85 85) u118 118),Z2748,Z5070,(R Z7149 u122 122)⟩,⟨Z1508,(R Z3233 u55 55),Z5480,(R (R Z7567 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z7649 u21 21) u85 85) u98 98) u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1576 32),Z3326,Z5815⟩,⟨Z404,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3661,(R (R Z6461 u21 21) u85 85)⟩,⟨Z742,Z2339,Z4751,(R Z6982 u98 98)⟩,⟨Z1281,(R (R Z2970 u50 50) u57 57),Z5147,(R (R Z7342 u21 21) u85 85)⟩⟩,⟨⟨⟨Z165,(R (R Z7671 u21 21) u85 85),Z165,Z165⟩,(R u32 Z1636 32),Z3397,(R Z6092 u122 122)⟩,⟨(R Z533 u9 9),Z2083,Z3724,(R Z6594 u99 99)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2404 48),Z4875,(R Z7068 u82 82)⟩,⟨Z1390,Z3056,Z5247,(R (R Z7432 u21 21) u85 85)⟩⟩,⟨⟨⟨Z262,(R Z7781 u99 99),Z262,Z262⟩,(R (R Z1735 u33 33) u50 50),Z3465,(R Z6276 u118 118)⟩,⟨Z616,Z2203,Z3830,(R (R (R Z6794 u21 21) u82 82) u85 85)⟩,⟨Z989,(R u112 (R (R Z2487 u110 110) u111 111) 112),Z5036,(R (R (R Z7113 u21 21) u85 85) u118 118)⟩,⟨(R u96 Z1444 96),(R (R Z3157 u117 117) u121 121),Z5303,(R (R (R Z7511 u21 21) u82 82) u85 85)⟩⟩,⟨⟨(R Z322 u5 5),(R u116 Z1864 116),Z3572,(R (R Z6404 u21 21) u85 85)⟩,⟨(R u69 Z659 69),(R u112 Z2269 112),Z3871,(R (R Z6920 u21 21) u85 85)⟩,⟨(R (R Z1174 u21 21) u55 55),(R (R Z2759 u50 50) u53 53),Z5083,(R Z7165 u118 118)⟩,⟨(R Z1516 u85 85),(R u119 Z3248 119),Z5540,(R (R Z7571 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R Z7653 u21 21) u85 85) u99 99),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1582 32),Z3335,(R Z5934 u118 118)⟩,⟨(R u74 Z504 74),Z1981,Z3670,(R (R Z6466 u21 21) u85 85)⟩,⟨Z767,(R (R Z2344 u110 110) u111 111),Z4763,(R Z6999 u98 98)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R u51 Z3016 51),Z5178,(R Z7403 u82 82)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z7685 u21 21) u85 85) u122 122),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1647 96),Z3433,Z6118⟩,⟨Z548,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3759,(R Z6686 u118 118)⟩,⟨(R (R Z907 u17 17) u50 50),(R u48 Z2409 48),Z4915,(R Z7079 u122 122)⟩,⟨Z1398,Z3105,Z5260,(R Z7453 u99 99)⟩⟩,⟨⟨(R Z269 u5 5),(R u51 Z1773 51),Z3493,(R (R Z6302 u21 21) u85 85)⟩,⟨Z628,Z2212,Z3848,(R (R (R Z6819 u21 21) u85 85) u98 98)⟩,⟨Z1023,(R u116 (R u114 Z2667 114) 116),Z5060,(R Z7119 u99 99)⟩,⟨Z1466,Z3167,Z5368,(R Z7539 u82 82)⟩⟩,⟨⟨(R Z351 u67 67),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3616,(R Z6432 u118 118)⟩,⟨Z671,(R u112 Z2281 112),Z3878,(R (R Z6950 u82 82) u99 99)⟩,⟨(R u119 Z1193 119),(R u119 Z2833 119),Z5104,(R Z7312 u82 82)⟩,⟨(R u32 Z1523 32),(R u48 (R u32 Z3280 32) 48),Z5712,(R (R Z7577 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R (R Z7659 u21 21) u85 85) u99 99),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1603 96),Z3352,(R Z6046 u82 82)⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u119 Z2006 119),Z3701,(R (R Z6485 u21 21) u85 85)⟩,⟨Z777,(R u48 Z2352 48),Z4775,Z7057⟩,⟨(R u74 Z1339 74),Z3035,Z5186,(R (R Z7411 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z7713 u118 118),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u96 Z1652 96),Z3439,(R Z6150 u118 118)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R (R Z2134 u73 73) u97 97) u121 121),Z3763,(R Z6721 u98 98)⟩,⟨(R u51 Z946 51),(R u48 Z2458 48),Z4926,(R (R Z7090 u82 82) u118 118)⟩,⟨Z1403,Z3121,Z5265,(R (R (R Z7501 u21 21) u82 82) u85 85)⟩⟩,⟨⟨(R u69 Z276 69),Z1783,Z3536,(R (R (R Z6354 u21 21) u82 82) u85 85)⟩,⟨(R Z642 u5 5),(R (R Z2237 u99 99) u111 111),Z3860,(R (R Z6828 u21 21) u85 85)⟩,⟨(R Z1036 u82 82),(R u116 Z2672 116),Z5065,(R Z7137 u99 99)⟩,⟨Z1498,Z3182,Z5459,(R Z7551 u82 82)⟩⟩,⟨⟨Z378,(R u69 Z1912 69),Z3620,(R (R Z6450 u21 21) u85 85)⟩,⟨(R Z721 u110 110),Z2308,Z3884,(R Z6957 u82 82)⟩,⟨(R u32 Z1218 32),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5127,(R (R Z7320 u21 21) u85 85)⟩,⟨(R u96 Z1548 96),(R u112 (R u96 Z3306 96) 112),Z5738,(R (R Z7636 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14089 ok14089)
