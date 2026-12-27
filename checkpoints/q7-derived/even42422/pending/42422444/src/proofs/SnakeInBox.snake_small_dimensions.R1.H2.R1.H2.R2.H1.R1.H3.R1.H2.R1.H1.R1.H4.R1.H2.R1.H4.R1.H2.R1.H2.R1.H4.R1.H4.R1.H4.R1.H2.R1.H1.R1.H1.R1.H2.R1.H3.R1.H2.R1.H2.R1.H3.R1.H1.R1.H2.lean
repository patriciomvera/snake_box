import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s29738 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3228003) (lf 286731) (lf 286731)) (node (lf 128104984289447) (lf 7527028273677414498334) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 88520081457164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114734767) (lf 9224416948942327840780) (lf 17114734767) (lf 17114734767))) (node (node (lf 9887797121270329483274) (lf 878304192522305566) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879686289) (lf 8855274917277769089064) (lf 11879686289) (lf 11879686289)) (node (lf 8043744303020015894674) (lf 1125988427864424474) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 882795691481792534) (lf 16712130745) (lf 16712130745))) (node (node (lf 12147957893) (lf 9372080975723843518480) (lf 12147957893) (lf 12147957893)) (node (lf 16845873339) (lf 8043618181331607306286) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 1126008767151816774) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293443) (lf 8560235090792355086362) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 7600959361861928157208) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 7822338331533634011208) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 9076680864566774104072) (lf 1827033) (lf 1827033)) (node (lf 3227955) (lf 1044950569250865202) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1351813) (lf 3211639) (lf 1351813) (lf 1351813)) (node (lf 1425580) (lf 7600896314765679738910) (lf 1425580) (lf 1425580)) (node (lf 1486246157188972554) (lf 725164211931660302) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1974449) (lf 7748326143371455447054) (lf 1974449) (lf 1974449))) (node (node (lf 43433863553039) (lf 963883575726948387) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9371873823335123632168) (lf 12685058213) (lf 12685058213)) (node (lf 1745093) (lf 1157552658589745188) (lf 1745093) (lf 1745093)) (node (lf 13946306041455445885018) (lf 127550328553494) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 47832447049751) (lf 6641539518842936737816) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 7527172400960118521908) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 9224002615577585745928) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 1044925280483164196) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 6715326497336932417564) (lf 270361) (lf 270361)) (node (lf 178126521466949) (lf 9150666037728258162766) (lf 178126521466949) (lf 178126521466949)) (node (lf 1990887) (lf 7305550241306580729868) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 8560235114981610897478) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989886728962057) (lf 3375485) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1417357) (lf 9298140884738121613342) (lf 1417357) (lf 1417357)) (node (lf 114912858267791) (lf 91270269943830) (lf 114912858267791) (lf 114912858267791)) (node (lf 138555110080692) (lf 9076545759876487626766) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 783713206245908614) (lf 7895891089861657165840) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135252682408119) (lf 9371729710346070769708) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568621101266) (lf 1157560355305472038) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020102025499227422780) (lf 1126027458379579414) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50029859676187) (lf 7895963151853741735960) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 9150485880549023481910) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 1044909887320145928) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 9224416962136467374116) (lf 3277083) (lf 3277083))) (node (node (lf 98967590600869) (lf 9297933718055750565916) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393167559) (lf 9298276037806919712880) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 8559982881516640485388) (lf 66528037642281) (lf 66528037642281)) (lf 3342663))) (node (node (node (lf 7379454317793297612932) (lf 774698303698001936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226791) (lf 9371729708147047514152) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 1157515274522755098) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 9076743918260092289038) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114910844559497) (lf 6715371526736136437776) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639129) (lf 8043699245025388494892) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 1157533969039278148) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 9224119719063502241818) (lf 2105473) (lf 2105473))) (node (node (lf 981871590655615122) (lf 7822203197156533583896) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 499769) (lf 9298059835337991585850) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 8560027915313891016712) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 9224263840848648126502) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981531652230) (lf 8043681221830785957916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 1157516372826439688) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129196200) (lf 9224119711366920847372) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293523)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 7527046288075924013086) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231051) (lf 747686058225090572) (lf 5302231051) (lf 5302231051)) (node (lf 15503843503) (lf 747675606019391502) (lf 15503843503) (lf 15503843503))) (node (node (lf 112710479126669) (lf 981891931754414110) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 7527172394363048755240) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1157516374705487908) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 1107975676205760534) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14295474309) (lf 6420169582758764707864) (lf 14295474309) (lf 14295474309)) (node (lf 1126004373065261210) (lf 9371846805035894243374) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855771) (lf 1126015366369067090) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 9224416956638909235226) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431771) (lf 9371864807339775852568) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 9371873840927309676616) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 9224263824355973709832) (lf 1810649) (lf 1810649)) (node (lf 3391797) (lf 1126027458379579442) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 9150422816960100646942) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432133) (lf 1157516373229092878) (lf 14027432133) (lf 14027432133)) (node (lf 1990867) (lf 738668407570071566) (lf 1990867) (lf 1990867))) (node (node (lf 43433863667727) (lf 1135026965952036954) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 9371909852132142661672) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 1157562554194542628) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140467) (lf 945863679390810134) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1252047979033116695) (lf 7526983234382605828120) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058205) (lf 7600977391653600460852) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 7231763262812585050120) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 7748515306650433257508) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 7822131141761518780444) (lf 1319065) (lf 1319065)) (node (lf 954875284611965122) (lf 9371909876321398472788) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1908967) (lf 747674506507763724) (lf 1908967) (lf 1908967)) (node (lf 3547567) (lf 9224416980828165046342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3473789) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142112670088899641358) (lf 9372080983420424912926) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378695822) (lf 107762944606230) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2023543) (lf 945833992576712718) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354310790) (lf 9297843639466133225488) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515577) (lf 7822230229749414133804) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 107762944606258) (lf 1777753) (lf 1777753)) (node (lf 2072797) (lf 7231862351899992031258) (lf 2072797) (lf 2072797))) (node (node (lf 50029859659787) (lf 6862963498122637312024) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325087) (lf 9150512902146787754038) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 6125012661583527231496) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 945847186716246054) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 8043591149838238384156) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 88520082333708) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098088) (lf 738667308058443788) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195211))) (node (node (node (lf 1812045835) (lf 981891930814890000) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 7822230227550390878248) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 84671052791834) (lf 16174948553) (lf 16174948553)) (node (lf 140204310421687) (lf 9224480000436622770190) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7674638256168252833928) (lf 7379517363785671557136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 8043735273822407524396) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 1157552660737228868) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 1044919782925025306) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 7600869289869380583448) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 8855364999165921312826) (lf 466977) (lf 466977)) (node (lf 778321) (lf 7231871349203642138632) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 9076843010646034153510) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241189) (lf 8043735265026314502172) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 882780302412906504) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517037) (lf 1125976880844259340) (lf 16980517037) (lf 16980517037)) (lf 3359063)))) (node (node (node (node (lf 106662426886276) (lf 3285391) (lf 106662426886276) (lf 106662426886276)) (node (lf 8560118009301034123428) (lf 8043591150937750011934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7181393999) (lf 945844441829752844) (lf 7181393999) (lf 7181393999)) (node (lf 131956832059566) (lf 945833992576483342) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 918820095555379332) (lf 963865983540641827) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1378133375436873762) (lf 7600977385056530694184) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1531274456747122770) (lf 882795691481792545) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 69827377979451) (lf 891803990382395414) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 954848893111255172) (lf 7379400274593406222360) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8389107771) (lf 9371873826633658515502) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051418) (lf 5239505895649074839560) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550765582) (lf 9371909843336049639448) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630403) (lf 9371927884122838220872) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 9076842994153359736840) (lf 1777873) (lf 1777873)) (node (lf 3359035) (lf 9076689904751377694788) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 7600977379558972555294) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 1157533965415399438) (lf 13758931085) (lf 13758931085)) (node (lf 16980582643) (lf 8560027918612425900046) (lf 16980582643) (lf 16980582643))) (node (node (lf 9961593105864873598986) (lf 5756068777307456864272) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65424633258007) (lf 9298275998224501112872) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 882796797234806822) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 945864778902454294) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10330573028833030774792) (lf 9150296712871999160344) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091037) (lf 7822347327737772490804) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 9076437670186895654920) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 7748524313849688014884) (lf 3293463) (lf 3293463))) (node (node (lf 417827) (lf 9150296715071022415900) (lf 417827) (lf 417827)) (node (lf 954875284410613892) (lf 9372026971011221946454) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023655) (lf 1044912086343401484) (lf 2023655) (lf 2023655)) (node (lf 3260741) (lf 9224480037820018114642) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702695) (lf 7822194198753371848744) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 141301337702422) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 7748515294555805351950) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175854089) (lf 6862891436130552741904) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 7822257251347178405932) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 141301337702450) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 9076536759274302636058) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10404369013426501148682) (lf 7822194189957278826520) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325175) (lf 9150548930943806783542) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 7748326140072920563720) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 7305793449980110340134) (lf 3490079) (lf 3490079))) (node (node (lf 1324087979945549858) (lf 7379535384781250838556) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 8486466154191170060422) (lf 725157614459142152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 8560027917512914272268) (lf 128108608430249) (lf 128108608430249)) (lf 3342667))) (node (node (node (lf 221195) (lf 927825091356811288) (lf 221195) (lf 221195)) (node (lf 7583703085) (lf 7600878305864728363048) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 891801247240732698) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968232630) (lf 882790193923571734) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10537345171) (lf 7600896307069098344464) (lf 10537345171) (lf 10537345171)) (node (lf 1531963) (lf 7379508373079091216430) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 945864784204152902) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 7748515301152875118618) (lf 2105585) (lf 2105585))) (node (node (lf 10478164982626875817996) (lf 7527091320773662916632) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 96718788214909369626001440) (lf 9150566947541339553850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056861) (lf 9076545756577952743432) (lf 1056861) (lf 1056861)) (node (lf 3457325) (lf 945863679390810162) (lf 3457325) (lf 3457325))) (node (node (lf 57727112224777) (lf 9150566931048665137180) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 945844441561317384) (lf 128106595147913) (lf 128106595147913)) (node (lf 16913399980) (lf 9224254819355742208012) (lf 16913399980) (lf 16913399980)) (lf 3408225)))) (node (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 8043600158137004769310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486246157188972620) (lf 1107974028415385612) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1657395039200477232) (lf 6051225688587089690638) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1171471) (lf 1144021519950659638) (lf 1171471) (lf 1171471)) (node (lf 1387141674337476658) (lf 9371864816135868874792) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1745107) (lf 945846087204503585) (lf 1745107) (lf 1745107)) (node (lf 69827243630683) (lf 1125991174495322134) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 954862087519273092) (lf 9150287705672744402968) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4094009373) (lf 7527109350565335220276) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 630578717978099720) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 9224119724561060380708) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619609742) (lf 6198817663272125448220) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 9372081006510169096264) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 6051171644292049518604) (lf 1712289) (lf 1712289)) (node (lf 3522875) (lf 9224317900536851087428) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 8043735266125826129950) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 1157560353694859278) (lf 5302181903) (lf 5302181903)) (node (lf 16980582613) (lf 7231871352502177021966) (lf 16980582613) (lf 16980582613))) (node (node (lf 113811198713999) (lf 6641512492847125954576) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 7379481350381815316524) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1044926379994693665) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052310303523002) (lf 1044950569250865174) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 972878685320454280) (lf 7379454317788934766616) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 8043618185729653817398) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 747672307484508168) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 8560235096289913225252) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681179164706) (lf 7527028272577902870556) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1468220762757857351) (lf 9372026973210245202010) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577781927) (lf 6125012663782550487052) (lf 16577781927) (lf 16577781927)) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 7527055300772736909352) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 141303753916438) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537855774774) (lf 7748524301755060109326) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072136) (lf 6862900443329807499280) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 7822320301741961707564) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 137449758998578) (lf 5973286937) (lf 5973286937)) (node (lf 17114816703) (lf 7305658335394219212826) (lf 17114816703) (lf 17114816703))) (node (node (lf 120409073885339) (lf 6862972505321892069400) (lf 120409073885339) (lf 120409073885339)) (node (lf 516157) (lf 9372026953419035902006) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 738665109035188232) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 9224254833649393369126) (lf 3309861) (lf 3309861))) (node (node (lf 819750800968704134) (lf 8855274910680699322396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259987013) (lf 738665108095639560) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 7231871351402665394188) (lf 136904835670185) (lf 136904835670185)) (lf 3162451))) (node (node (node (lf 42333143965709) (lf 774704900767768604) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 9150404808059149271080) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 1044923634571608090) (lf 185823505596499) (lf 185823505596499)) (node (lf 2039929) (lf 1107970178647539734) (lf 2039929) (lf 2039929))) (node (node (lf 14295474323) (lf 9371873810140984098832) (lf 14295474323) (lf 14295474323)) (node (lf 67624193450011) (lf 9371756733043346669614) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 1157552660871446598) (lf 67626341195859) (lf 67626341195859)) (node (lf 3219847) (lf 7748524308352129875994) (lf 3219847) (lf 3219847))) (node (node (lf 12684861595) (lf 9371765728147973521432) (lf 12684861595) (lf 12684861595)) (node (lf 2105535) (lf 9372026955618059157562) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 945830694041829384) (lf 1056849) (lf 1056849)) (node (lf 3457327) (lf 945864778902454322) (lf 3457327) (lf 3457327))) (node (node (lf 101716168335525) (lf 9372062967922403770396) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 1107974028146950152) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114734823) (lf 9224263826554996965388) (lf 17114734823) (lf 17114734823)) (lf 3514795))))) (node (node (node (node (node (lf 17314365450) (lf 3260771) (lf 17314365450) (lf 17314365450)) (node (lf 101716168335497) (lf 7895963155152276619294) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 725164211797442572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16174932143) (lf 9224479999337111142412) (lf 16174932143) (lf 16174932143))) (node (node (lf 9887797121271134789642) (lf 900806791724818462) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16174686381) (lf 9150422822457658785832) (lf 16174686381) (lf 16174686381)) (node (lf 8929188018558074372242) (lf 1157562553523453978) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456441) (lf 891802890870751254) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295441541) (lf 5829873772398985314328) (lf 14295441541) (lf 14295441541)) (node (lf 12819325083) (lf 7527172397661583638574) (lf 12819325083) (lf 12819325083)) (node (lf 8255135771) (lf 1157552661676752978) (lf 8255135771) (lf 8255135771)) (node (lf 3318163) (lf 9076743924857162055706) (lf 3318163) (lf 3318163))) (node (node (lf 17044242358287) (lf 7822320290746845429784) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 9371864833728054919240) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 9224254817156718952456) (lf 1827025) (lf 1827025)) (node (lf 3277107) (lf 1108000964973576242) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 1523884) (lf 7822257243650597011486) (lf 1523884) (lf 1523884)) (node (lf 1679437) (lf 738668406630522894) (lf 1679437) (lf 1679437)) (node (lf 16175145137) (lf 8559982882616152113166) (lf 16175145137) (lf 16175145137))) (node (node (lf 25840603750411) (lf 981902379597906006) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482917) (lf 7896161319033439420456) (lf 1482917) (lf 1482917)) (node (lf 1761367) (lf 1157560355171254308) (lf 1761367) (lf 1761367)) (node (lf 13946306041455445884986) (lf 135247849472022) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1252030385236410391) (lf 6715326495137909162008) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 7600959377255090946100) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 6051171642093026263048) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 1107975676205875236) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 6862900449926877265948) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 9372026966613175435342) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 7748272099076415275020) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 9076743949046417866822) (lf 3473729) (lf 3473729)))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611185293) (lf 9371927861033094037534) (lf 11611185293) (lf 11611185293)) (node (lf 122609439662223) (lf 141298384551958) (lf 122609439662223) (lf 122609439662223)) (node (lf 136355683926196) (lf 9224119712466432475150) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 927828394321764486) (lf 8043465042451602014224) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135252279746726) (lf 7379508371979579588652) (lf 135252279746726) (lf 135252279746726)) (node (lf 1108004270019068102) (lf 1125991174495322145) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020102025499227422780) (lf 1126035154961088534) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50029725442059) (lf 9371702677753190219800) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341855) (lf 9371846809433940754486) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 1107960283042856968) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 9224480012531250675748) (lf 3293467) (lf 3293467))) (node (node (lf 94569275629700) (lf 6862972507520915324956) (lf 94569275629700) (lf 94569275629700)) (node (lf 127007486189767) (lf 9372063014101892137072) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 9076491715581447454732) (lf 62129453998121) (lf 62129453998121)) (lf 3424585))) (node (node (node (lf 7379454317793767399558) (lf 918813493921341456) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745419407) (lf 7379508369780556333096) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 747686059164614682) (lf 14027448465) (lf 14027448465)) (node (lf 136905775440087) (lf 9224317870850037137422) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6493974569610265067656) (lf 7379472327789397770256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622839) (lf 9371864818334892130348) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 945863684692525124) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 882790193923768346) (lf 1056895) (lf 1056895))) (node (node (lf 981886983952629915) (lf 9371729699350954491928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499761) (lf 9371846811632964010042) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 9076536749378697986056) (lf 14966972575) (lf 14966972575)) (node (lf 3260711) (lf 8560235097389424853030) (lf 3260711) (lf 3260711))) (node (node (lf 1384489) (lf 9371846795140289593372) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 88519813251080) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117024664621220008) (lf 882782497342373900) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 8043555122140730982430) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181393997) (lf 88520081686540) (lf 7181393997) (lf 7181393997)) (node (lf 17114456239) (lf 78068681195534) (lf 17114456239) (lf 17114456239))) (node (node (lf 112711552868493) (lf 981891932425502760) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439284441139) (lf 7600959370658021179432) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 90163309215777) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 1125990074983677974) (lf 2056315) (lf 2056315))) (node (node (lf 14295670941) (lf 6641530511643681980440) (lf 14295670941) (lf 14295670941)) (node (lf 4094124085) (lf 7822338317239982850094) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051474) (lf 1157560359734657128) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3449251) (lf 9224480007033692536858) (lf 3449251) (lf 3449251))) (node (node (lf 34636696838159) (lf 7896134288639582126104) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 9371900862525073948744) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 8560235080896750436360) (lf 1810641) (lf 1810641)) (node (lf 3424565) (lf 1126035154961088562) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 1351112876781576228) (lf 9297996769550045495326) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 114912724033677) (lf 88520215904270) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846348531) (lf 7231862345302922264590) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961448981879765196810) (lf 1144046259834699888) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 34638307680295) (lf 9298140890235679752232) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 91270270042150) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067229371) (lf 1044942872669356054) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1253401) (lf 7895918115857467949080) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 7822338320538517733428) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 7305550239107557474312) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 8560172045895129923620) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 7895918118056491204636) (lf 1319057) (lf 1319057)) (node (lf 7822338331541218279556) (lf 9371927890719907987540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 882782497342144524) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 9224480031222948347974) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187370119) (lf 3506557) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702695) (lf 7379472340983537303592) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 108862456250390) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 1044913185855258638) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1187857) (lf 9371630615761105649680) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 9371756731943835041836) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 108862456250418) (lf 5973401685) (lf 5973401685)) (node (lf 2072765) (lf 7305649328194964455450) (lf 2072765) (lf 2072765))) (node (node (lf 50031738740763) (lf 7379472332187444281368) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 9371900852629469298742) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 693629112761401352) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 1044926379994791974) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 6863008536317934354460) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 88521021857818) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551554600) (lf 7231862344203410636812) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3244363))) (node (node (node (lf 106507) (lf 878287699444989976) (lf 106507) (lf 106507)) (node (lf 7583703087) (lf 7896017203845363302440) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 141297579343898) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 738675003700232214) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 7896026197850478526480) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 9371900847131911159852) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 1107993268392067105) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 1107970178647736346) (lf 2105599) (lf 2105599))) (node (node (lf 33537051025421) (lf 7822230218754297856024) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 9150512904345811009594) (lf 1056825) (lf 1056825)) (node (lf 778273) (lf 7305658325498614562824) (lf 778273) (lf 778273)) (node (lf 3375405) (lf 9224416963235979001894) (lf 3375405) (lf 3375405))) (node (node (lf 57727649128487) (lf 8043744272225569259548) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 1157532865501102088) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174915757) (lf 7305793435686459179020) (lf 16174915757) (lf 16174915757)) (lf 3539287)))) (node (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 6863008537417445982238) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6107553803) (lf 1157540562351046668) (lf 6107553803) (lf 6107553803)) (node (lf 139654084542638) (lf 1044913185855029262) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 918828891648401540) (lf 981891933230809140) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 7822338313941447966760) (lf 1482805) (lf 1482805)) (node (lf 1531274456747122756) (lf 882795695575695396) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 68727732002907) (lf 945847186716147734) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 954862087519273106) (lf 7526974227183351070744) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4094074925) (lf 8043735274921919152174) (lf 4094074925) (lf 4094074925)) (node (lf 1126020867820241050) (lf 5682227753418909384712) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3383707) (lf 7748380198661611896868) (lf 3383707) (lf 3383707))) (node (node (lf 855771900802187406) (lf 9372026936926361485336) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1728707) (lf 9298239987019668127816) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 9224416946743304585224) (lf 2105561) (lf 2105561)) (node (lf 3391803) (lf 9224263857341322543172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 7896125284738862252062) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989720716) (lf 945844441963970574) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980533461) (lf 9076536752677232869390) (lf 16980533461) (lf 16980533461))) (node (node (lf 113809185431687) (lf 5829855753602429288464) (lf 113809185431687) (lf 113809185431687)) (node (lf 65425170161703) (lf 9372062974519473537064) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215052822) (lf 891803996489564198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663513274) (lf 1044943972181000214) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12416393353) (lf 9297870665461944008728) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 8043708256622689763380) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 9224011622776840503304) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 8560181053094384680996) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9372062999808240975958) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 1107962482066112524) (lf 1892551) (lf 1892551)) (node (lf 3293509) (lf 9224480049914646020200) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 7895981175048344272936) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 127554154201110) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923154006) (lf 8560172033800502018062) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 26939175837705) (lf 8043483056850111528976) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639449) (lf 8043618180232095678508) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 141302814277682) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 9224110711864247484442) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 102815008792731) (lf 9371720692151699734552) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 9371909859828724056118) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 8559982879317617229832) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 7748515307749944885286) (lf 3178789) (lf 3178789))) (node (node (lf 1324087980348203042) (lf 7527109337371195686940) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8486466157489704943750) (lf 1157503178686709768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 9076536751577721241612) (lf 136905372803273) (lf 136905372803273)) (lf 3391821))) (node (node (node (lf 1155085) (lf 963877532842246168) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 7822239234749645635624) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 1157533966220705818) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9150697582724241866934) (lf 891797393312530454) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147957907) (lf 8043618164838932889616) (lf 12147957907) (lf 12147957907)) (node (lf 33539064487963) (lf 7527082325669036064814) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398278171) (lf 945864782056669254) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 8560172040397571784730) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958042) (lf 7600878297068635340824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 761889) (lf 9224119709167897591816) (lf 761889) (lf 761889)) (node (lf 3506477) (lf 1044942872669356082) (lf 3506477) (lf 3506477))) (node (node (lf 89462576903014139050622984) (lf 9298140883638609985564) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035269) (lf 1044909887320236040) (lf 128107132035269) (lf 128107132035269)) (node (lf 16107798700) (lf 7748524300655548481548) (lf 16107798700) (lf 16107798700)) (lf 3440993)))) (node (node (node (node (lf 1155205) (lf 3506545) (lf 1155205) (lf 1155205)) (node (lf 12550791341) (lf 9150404802561591132190) (lf 12550791341) (lf 12550791341)) (node (lf 1486237360290627594) (lf 1125988426924900364) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 13577380161131920359472) (lf 6125012664882062114830) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17043571204107) (lf 981891933633462330) (lf 17043571204107) (lf 17043571204107)) (node (lf 1387141674337476644) (lf 7896134297435675148328) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14564368581) (lf 945846092506480676) (lf 14564368581) (lf 14564368581)) (node (lf 69827243630651) (lf 107756703334422) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 30238650343447) (lf 9371648634557661675544) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 7600896326860307644468) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 7305541231908302716936) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 882795691481907236) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 6346391615862070296604) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 8043708269816829296716) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 6124958620587021942796) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3350935) (lf 9076843027138708570180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3244411) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417381) (lf 8043744273325080887326) (lf 1417381) (lf 1417381)) (node (lf 6375989263) (lf 88521021014038) (lf 6375989263) (lf 6375989263)) (node (lf 16980582581) (lf 7305658328797149446158) (lf 16980582581) (lf 16980582581))) (node (node (lf 96217938911367) (lf 6862873421732043227152) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 7527055302971760164908) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1044926383820439590) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 1108000964973576214) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 7527028270378879615000) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9371783759039157452854) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 882780298318888968) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 9076743930354720194596) (lf 3490073) (lf 3490073))) (node (node (lf 1315079681447600162) (lf 8043537106642709839900) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 179225630408775) (lf 9298276025712291807322) (lf 179225630408775) (lf 179225630408775)) (node (lf 15503777959) (lf 693631311784656908) (lf 15503777959) (lf 15503777959)) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 702640709056036880) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1564847) (lf 7600842277067709333544) (lf 1564847) (lf 1564847)) (node (lf 7583965201) (lf 137449758998550) (lf 7583965201) (lf 7583965201)) (node (lf 136905775538359) (lf 9076689875064563744782) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 82209907429036952849055752) (lf 7526983229984559317008) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 9371846803936382615596) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 891820483057057825) (lf 8120901657) (lf 8120901657)) (node (lf 17114783967) (lf 7748380193164053757978) (lf 17114783967) (lf 17114783967))) (node (node (lf 102815008776339) (lf 7379481339386699038744) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 9372062982216054931510) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 7231862342004387381256) (lf 14967038159) (lf 14967038159)) (node (lf 3326245) (lf 7748524314949199642662) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981531660455) (lf 9150422815860589019164) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 738678858701897736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 7305658327697637818380) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195219))) (node (node (node (lf 42334217707533) (lf 878304192388087836) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 9371765736944066543656) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 1157552657918656538) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259286072) (lf 1125984577425457174) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14295670931) (lf 9371900831738748370960) (lf 14295670931) (lf 14295670931)) (node (lf 67623924949019) (lf 7896026214343152943150) (lf 67623924949019) (lf 67623924949019)) (node (lf 8255168603) (lf 1107994370789785670) (lf 8255168603) (lf 8255168603)) (node (lf 3227907) (lf 8560181047596826542106) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 7600896311467144855576) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 9298276008120105762874) (lf 1548473) (lf 1548473)) (node (lf 663585) (lf 1044909887320375304) (lf 663585) (lf 663585)) (node (lf 3506479) (lf 1044943972181000242) (lf 3506479) (lf 3506479))) (node (node (lf 92919941079177) (lf 9372080982320913285148) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1157560353292206088) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175128783) (lf 8560235083095773691916) (lf 16175128783) (lf 16175128783)) (lf 3539297))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 8043537107742221467678) (lf 128105521160359) (lf 128105521160359)) (node (lf 6107553869) (lf 738678858970333196) (lf 6107553869) (lf 6107553869)) (node (lf 17114652879) (lf 693632409685639182) (lf 17114652879) (lf 17114652879))) (node (node (lf 95117487743109) (lf 963857187447529502) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879653521) (lf 9297996775047603634216) (lf 11879653521) (lf 11879653521)) (node (lf 8929206032956583854226) (lf 747687700647411745) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775325369) (lf 945846087204503574) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14295670937) (lf 6198808653873847435288) (lf 14295670937) (lf 14295670937)) (node (lf 16845889723) (lf 7600959373956556062766) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066907) (lf 1108000967859552338) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 9224317877447106904090) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915351) (lf 9371846792941266337816) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 8855365006862502707272) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 7748524298456525225992) (lf 2105567) (lf 2105567)) (node (lf 3309875) (lf 1126015363751493682) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 1523886) (lf 8043618172535514284062) (lf 1523886) (lf 1523886)) (node (lf 5167947789) (lf 738678859104550926) (lf 5167947789) (lf 5167947789)) (node (lf 2023667) (lf 9076491716680959082510) (lf 2023667) (lf 2023667))) (node (node (lf 43432789794827) (lf 1080981565829988387) (lf 43432789794827) (lf 43432789794827)) (node (lf 1499191) (lf 8043735271623384268840) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 1125990074983677985) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946297033705294348346) (lf 137447141163030) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1252047977422454807) (lf 6862900447727854010392) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 7822320306140008218676) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 6124958618387998687240) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 1125990074983792676) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 7526983236581629083676) (lf 1319071) (lf 1319071)) (node (lf 112713432342661) (lf 9372062995410194464846) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 8559928838321111941132) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 9224317901636362715206) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 9372026940224896368670) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 10804936726) (lf 13893165199) (lf 13893165199)) (node (lf 138554707181748) (lf 882783596854001678) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 927837190414786694) (lf 8855121781696298680336) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287311014) (lf 7527082324569524437036) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 1125991177113255974) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1711438235534327868) (lf 6125057707475405668378) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 50031738724379) (lf 6420241640352802766872) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 7896134305132256542774) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 1125974681820774408) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 882796790993535014) (lf 3391773) (lf 3391773))) (node (node (lf 98967322140804) (lf 7822203199355556839452) (lf 98967322140804) (lf 98967322140804)) (node (lf 113812943986823) (lf 9372081028500401651824) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 9224065668171392303116) (lf 66527500509225) (lf 66527500509225)) (lf 3457353))) (node (node (node (lf 7379454317793767399556) (lf 927820693310300176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288719405) (lf 7527082322370501181480) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 84665751052314) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440055) (lf 9076842997451894620174) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7674638256168252850316) (lf 7379481334988652527632) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 7822347323339725979692) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 1044942872669356065) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 891797393312727066) (lf 1056893) (lf 1056893))) (node (node (lf 981886983818403986) (lf 7379508360984463310872) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 499745) (lf 8043699252721969889338) (lf 499745) (lf 499745)) (node (lf 17114587295) (lf 9224110701968642834440) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 9076743931454231822374) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663461) (lf 8043699236229295472668) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 882780298318979080) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1007723) (lf 891789696731332620) (lf 1007723) (lf 1007723)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 7527055295275178770462) (lf 128105521160329) (lf 128105521160329)) (node (lf 6107537419) (lf 882794047046451212) (lf 6107537419) (lf 6107537419)) (node (lf 139654084739278) (lf 882783596853772302) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 112711552966797) (lf 918828887084204067) (lf 112711552966797) (lf 112711552966797)) (node (lf 1378131176279400482) (lf 7822320299542938452008) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 51132995625029) (lf 90170758414372) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979499) (lf 91262820859926) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14295670917) (lf 6715317487938654404632) (lf 14295670917) (lf 14295670917)) (node (lf 4094124077) (lf 7822347324439237607470) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253867162) (lf 1126027458849489000) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 747687701452734500) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798358) (lf 9371873814539030609944) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9445588753034933305504) (lf 9371909869724328706120) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 9076743914961557405704) (lf 2105565) (lf 2105565)) (node (lf 3473717) (lf 7748524331441874059332) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876781576204) (lf 9371783745845017919518) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14832738501) (lf 882794047180668942) (lf 14832738501) (lf 14832738501)) (node (lf 16577880275) (lf 7305649321597894688782) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593097067841052682) (lf 1144050657881211000) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 30239992635415) (lf 9298239969427482083368) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 141298384650278) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578857147) (lf 1107993268392067094) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 10330573028833030774806) (lf 8043492068447412797464) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12684992669) (lf 8043699249423435006004) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 7748272096877392019464) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 9076680879959936892964) (lf 3211543) (lf 3211543))) (node (node (lf 303139) (lf 8043492070646436053020) (lf 303139) (lf 303139)) (node (lf 918844288368394372) (lf 9372026969911710318676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 891789696731103244) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 9076843034835289964626) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702671) (lf 7527046293573482151976) (lf 11879702671) (lf 11879702671)) (node (lf 5436465225) (lf 141300532297750) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 1125977980355887118) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 7527109346167288709164) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 141300532297778) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 7748371185964799000602) (lf 2089087) (lf 2089087))) (node (node (lf 10404224882845128286218) (lf 7527046284777389129752) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819292335) (lf 8043744286519220420662) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 7231817306008113594376) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 1107976775717503014) (lf 3359007) (lf 3359007))) (node (node (lf 10846928735012546469922) (lf 8043600157037493141532) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8486466157489772093634) (lf 141302814277665) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621361843598065704) (lf 7305649320498383061004) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260747))) (node (node (node (lf 1812062219) (lf 878288798956634136) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 7379517376979811090472) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 882794047985975322) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957968363734) (lf 747682203089190934) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1728659) (lf 9150404794865009737744) (lf 1728659) (lf 1728659)) (node (lf 16711622825) (lf 9372026947921477763116) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 1157560357318737988) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 1125984577425653786) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069837) (lf 9371756720948718764056) (lf 51129237069837) (lf 51129237069837)) (node (lf 401441) (lf 8043735281518988918842) (lf 401441) (lf 401441)) (node (lf 761945) (lf 7748380183268449107976) (lf 761945) (lf 761945)) (node (lf 3391789) (lf 9224480013630762303526) (lf 3391789) (lf 3391789))) (node (node (lf 57728185999399) (lf 9371909845535072895004) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 891801246032773128) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980222125) (lf 8560172032700990390284) (lf 16980222125) (lf 16980222125)) (lf 3318163)))) (node (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (node (lf 8560118005452542083208) (lf 7600878300367170224158) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7181295627) (lf 1044923633632083980) (lf 7181295627) (lf 7181295627)) (node (lf 139653413453998) (lf 1107963581577740302) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 918828892453732493) (lf 918841538581725238) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339638579237) (lf 7896125290236420390952) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916741) (lf 891802890870751265) (lf 14295916741) (lf 14295916741)) (node (lf 68727732002875) (lf 1044926379994693654) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 954862087250788484) (lf 7895909108658213191704) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4094074909) (lf 9371900848231422787630) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967331868826) (lf 6051162634893771505672) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 999903581619609754) (lf 9372062965723380514840) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1613893) (lf 9372026963314640552008) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 9224479997138087886856) (lf 1777825) (lf 1777825)) (node (lf 3473723) (lf 8560235113882099269700) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450157) (lf 8043699237328807100446) (lf 1450157) (lf 1450157)) (node (lf 1695823) (lf 1157552657113350158) (lf 1695823) (lf 1695823)) (node (lf 16980533429) (lf 9224110705267177717774) (lf 16980533429) (lf 16980533429))) (node (node (lf 96217938927759) (lf 6198790635077291409424) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 9372080988917983051816) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 1157533967026012198) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663316666) (lf 1107994367903711254) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14563877001) (lf 9371657641756916432920) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 8043735278220454035508) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 693629111150755848) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 9076689887159191650340) (lf 3375385) (lf 3375385))) (node (node (lf 29140078370853) (lf 9371657643955939688476) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 9372081014206750490710) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892519) (lf 1125976880844029964) (lf 1892519) (lf 1892519)) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 3473791) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745419407) (lf 6715398561528040243240) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 141302814277654) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537923153974) (lf 9076680867865308987406) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 44533509398537) (lf 6346391609265000529936) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 7527172396562072010796) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 135250735710258) (lf 8120901717) (lf 8120901717)) (node (lf 17114816759) (lf 747682203894595610) (lf 17114816759) (lf 17114816759))) (node (node (lf 120407194837147) (lf 6641611576436974796824) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 9371927874227233570870) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 9224065665972369047560) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 8560172046994641551398) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 7822257242551085383708) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 88519813021704) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 9224110704167666089996) (lf 136905372803241) (lf 136905372803241)) (lf 3457357))) (node (node (node (lf 15944059559947) (lf 981891931351760920) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703057) (lf 7896026211044618059816) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 945844442769276954) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372063017957162926262) (lf 945840589646282774) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295441555) (lf 9371846788543219826704) (lf 14295441555) (lf 14295441555)) (node (lf 34638576115739) (lf 7600869301964008489006) (lf 34638576115739) (lf 34638576115739)) (node (lf 8255152219) (lf 1157540566243360838) (lf 8255152219) (lf 8255152219)) (node (lf 3187075) (lf 9076680874462378754074) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958028) (lf 7822239225953552613400) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 882780298319118344) (lf 1056857) (lf 1056857)) (node (lf 3522861) (lf 1107993268392067122) (lf 3522861) (lf 3522861))) (node (node (lf 89464347826477860678565896) (lf 9371927859933582409756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 1044923633363648520) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554572898476) (lf 8560181039900245147660) (lf 138554572898476) (lf 138554572898476)) (lf 3473761)))) (node (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (node (lf 12483674284) (lf 7379535385880762466334) (lf 12483674284) (lf 12483674284)) (node (lf 1486246156383649802) (lf 88520215674894) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 13577380161131920359472) (lf 693632411296284686) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 25840603766799) (lf 981894683016511560) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 8855364989270316662824) (lf 12416622757) (lf 12416622757)) (node (lf 1777877) (lf 1044925280483049505) (lf 1777877) (lf 1777877)) (node (lf 69827243499579) (lf 108856349179926) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47830836387863) (lf 6198817661073102192664) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 7822257255745224917044) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 8559919828922833928200) (lf 8389369947) (lf 8389369947)) (node (lf 3211535) (lf 891802890870865956) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 6420178592157042720796) (lf 270367) (lf 270367)) (node (lf 178125984563269) (lf 9298140911126400680014) (lf 178125984563269) (lf 178125984563269)) (node (lf 876579) (lf 639588116256112652) (lf 876579) (lf 876579)) (node (lf 3375425) (lf 9224416979728653418564) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188972293469110281) (lf 3277179) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12684992653) (lf 8855419026968287068190) (lf 12684992653) (lf 12684992653)) (node (lf 12322848423588720590862) (lf 141297579147286) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16711852213) (lf 7748380186566983991310) (lf 16711852213) (lf 16711852213))) (node (node (lf 113810124955783) (lf 7379382255796850196496) (lf 113810124955783) (lf 113810124955783)) (node (lf 104465954168998) (lf 7600842279266732589100) (lf 104465954168998) (lf 104465954168998)) (node (lf 9076798002144061571270) (lf 1157552658723962918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438235534573660) (lf 1126015363751493654) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 17044376608779) (lf 7600815246673852039192) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228309023) (lf 7600959378354602573878) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 891787497707847688) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 9224317882944665042980) (lf 3522841) (lf 3522841))) (node (node (lf 99517413531813) (lf 6862963500321660567580) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 9372063002007264231514) (lf 179226167279687) (lf 179226167279687)) (node (lf 1908841) (lf 7305604284502109274124) (lf 1908841) (lf 1908841)) (lf 3260743))) (node (node (node (lf 7379382255801213173892) (lf 711647908310794256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433743) (lf 7822203205952626606120) (lf 1433743) (lf 1433743)) (node (lf 14027448525) (lf 738675003700289562) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672231) (lf 9224263827654508593166) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 79724190736521) (lf 7895918111459421437968) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 7600977387255553949740) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 891820489163980868) (lf 14564384981) (lf 14564384981)) (node (lf 17114783935) (lf 8560036932408750424090) (lf 17114783935) (lf 17114783935))) (node (node (lf 120409073868947) (lf 7527055291976643887128) (lf 120409073868947) (lf 120409073868947)) (node (lf 516145) (lf 9372080996614564446262) (lf 516145) (lf 516145)) (node (lf 17114587351) (lf 7305649318299359805448) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 8560181054193896308774) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583082487942) (lf 9297996768450533867548) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259986953) (lf 747672307484598280) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465768) (lf 7748380185467472363532) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 918820090991108124) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 7379535391378320605224) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 1107974029354909722) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070709319761976) (lf 747687700647411734) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12147990681) (lf 9372026932528314974224) (lf 12147990681) (lf 12147990681)) (node (lf 11585104751533025091610) (lf 7600896323561772761134) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8255135827) (lf 1157560357452955718) (lf 8255135827) (lf 8255135827)) (node (lf 3252619) (lf 9076689881661633511450) (lf 3252619) (lf 3252619))) (node (node (lf 12684861581) (lf 8043618169236979400728) (lf 12684861581) (lf 12684861581)) (node (lf 1548449) (lf 9372062984415078187066) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 1125974681821003784) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162419) (lf 1107994367903711282) (lf 3162419) (lf 3162419))) (node (node (lf 128104447402149) (lf 6715371534432717832222) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 1125988426656464904) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175128751) (lf 9224317869750525509644) (lf 16175128751) (lf 16175128751)) (lf 3162467))))) (node (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 6862963501421172195358) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181295693) (lf 1157515273583230988) (lf 7181295693) (lf 7181295693)) (node (lf 17114652847) (lf 738668406630432782) (lf 17114652847) (lf 17114652847))) (node (node (lf 95118293082253) (lf 963877533244899358) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 9371783751342576058408) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056095482002) (lf 747687708901818404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712016057) (lf 1044925280483049494) (lf 16712016057) (lf 16712016057))) (node (node (lf 12147990661) (lf 6346382606463792283672) (lf 12147990661) (lf 12147990661)) (node (lf 16845856923) (lf 7822320302841473335342) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356763) (lf 1157560358258262098) (lf 138003676356763) (lf 138003676356763)) (node (lf 3350935) (lf 9076843004048964386842) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 7896125281440327368728) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 9150512912042392404040) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 9076689871766028861448) (lf 1826977) (lf 1826977)) (node (lf 3326259) (lf 1108013059601662002) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493409292) (lf 747686058359308302) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2056435) (lf 9224065669270903930894) (lf 2056435) (lf 2056435))) (node (node (lf 43433863536651) (lf 1144031961552699427) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339772796967) (lf 9371900844932887904296) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641470487) (lf 1125990077601628196) (lf 52232641470487) (lf 52232641470487)) (node (lf 13946306040904549089338) (lf 891820483057057814) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1252047979033067543) (lf 7379409281792660979736) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058221) (lf 9371846808334429126708) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 639585917232857096) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 7305793448880598712356) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 7600770212876601507868) (lf 1319069) (lf 1319069)) (node (lf 117111747289221) (lf 9372081009808703979598) (lf 117111747289221) (lf 117111747289221)) (node (lf 16242229442) (lf 9224011624975863758860) (lf 16242229442) (lf 16242229442)) (node (lf 3522881) (lf 9076843028238220197958) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 110510650499207) (lf 110510650499207)) (node (lf 1360121175547961358) (lf 9372062969021915398174) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14966972559) (lf 17247387670) (lf 14966972559) (lf 14966972559)) (node (lf 138555109834932) (lf 891790796242960398) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 927837191354318991) (lf 9150269686876188377104) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135252682399910) (lf 7600869300864496861228) (lf 135252682399910) (lf 135252682399910)) (node (lf 1108007568553951430) (lf 1157562554328760358) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072827) (lf 738675004639838234) (lf 2072827) (lf 2072827))) (node (node (lf 32437673615371) (lf 6641602569237720039448) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325103) (lf 8855364996966898057270) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 6051225685288554807304) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 891803990382493734) (lf 3440925) (lf 3440925))) (node (node (lf 98967590576260) (lf 8043564128240474112028) (lf 98967590576260) (lf 98967590576260)) (node (lf 118210990497927) (lf 9372081032898448162936) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361844068098120) (lf 6125057699778824273932) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3162443))) (node (node (node (lf 1006739467) (lf 963849490866135056) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 7600869298665473605672) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 88521021210650) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 9224416950041839468558) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252850312) (lf 8043564121643404345360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 8043708252224643252268) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 1044942874347372612) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 945840589646479386) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952621714) (lf 7527082313574408159256) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466993) (lf 8043708259921224646714) (lf 466993) (lf 466993)) (node (lf 778333) (lf 747672308289945608) (lf 778333) (lf 778333)) (node (lf 3326247) (lf 9224317884044176670758) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 8043708243428550230044) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 882794046778015752) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980517069) (lf 1044912086343630860) (lf 16980517069) (lf 16980517069)) (lf 3424597)))) (node (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 8043564129339985739806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7181279243) (lf 891801246301208588) (lf 7181279243) (lf 7181279243)) (node (lf 139654084739246) (lf 891790796242731022) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 774704907479523460) (lf 981891932693938220) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1378133375302656034) (lf 9371846801737359360040) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 12544200349672429731908) (lf 141298250432548) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827377979483) (lf 882796790993436694) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 810733705035399300) (lf 6862891440528599253016) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4094124061) (lf 8043708253324154880046) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 1157562558757945448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 9371900836136794882072) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1614019) (lf 9298140907827865796680) (lf 1614019) (lf 1614019)) (node (lf 1810593) (lf 9224317867551502254088) (lf 1810593) (lf 1810593)) (node (lf 3359031) (lf 8560181070686570725444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 11068316686594672459788) (lf 8043681222930297585694) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793800333) (lf 891801246435426318) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 7748371179367729233934) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961593105863934074890) (lf 1144052856904466556) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633258023) (lf 9372026945722454507560) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 882796790993436705) (lf 65427317907527) (lf 65427317907527)) (node (lf 138005018534075) (lf 1126007667169984534) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84628054252200188107210760) (lf 8855148807692109463576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 9371864822732938641460) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 8559928836122088685576) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 9224254832549881741348) (lf 3277079) (lf 3277079))) (node (node (lf 319523) (lf 8855148809891132719132) (lf 319523) (lf 319523)) (node (lf 954873085387358340) (lf 9372062998708729348180) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 945832893064855564) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 9224416987425234813010) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110510650499205) (lf 3359103) (lf 110510650499205) (lf 110510650499205)) (node (lf 1450159) (lf 7600833269868454576168) (lf 1450159) (lf 1450159)) (node (lf 7583965263) (lf 115459526115350) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 7305793436785970806798) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44531361898509) (lf 6715317483540607893520) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639543) (lf 7600896322462261133356) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 115459526115378) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 8560027925209495666714) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404368998033204142090) (lf 7600833261072361553944) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292319) (lf 8855401025763917086774) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 7305604282303086018568) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 1125991174495420454) (lf 3440927) (lf 3440927))) (node (node (lf 1324083581899038754) (lf 9371765730346996776988) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8486430125394151096454) (lf 137449759055994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 7748371178268217606156) (lf 136905372803303) (lf 136905372803303)) (lf 3293515))) (node (node (node (lf 122891) (lf 783709901133471768) (lf 122891) (lf 122891)) (node (lf 3288702993) (lf 7527091329569755938856) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1157532866709061658) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363702) (lf 84665750994966) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14161240211) (lf 9371765723749927010320) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 9372062976718496792620) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1126007669787672644) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 7305793443383040573466) (lf 2105593) (lf 2105593))) (node (node (lf 10478020867438799962124) (lf 7379517368183718068248) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1056817) (lf 8855419042361449857082) (lf 1056817) (lf 1056817)) (node (lf 761937) (lf 8560036922513145774088) (lf 761937) (lf 761937)) (node (lf 3440941) (lf 891820483057057842) (lf 3440941) (lf 3440941))) (node (node (lf 57727112241161) (lf 8855419025868775440412) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 1157533965012746248) (lf 128107668906183) (lf 128107668906183)) (node (lf 16913400012) (lf 9076680866765797359628) (lf 16913400012) (lf 16913400012)) (lf 3375457)))) (node (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 7896026205547059920926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7181393931) (lf 1157552656979132428) (lf 7181393931) (lf 7181393931)) (node (lf 1974385) (lf 1125977980355657742) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707908) (lf 963877534855512118) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538661834789) (lf 8043699242826365239336) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295916741) (lf 891802894830452772) (lf 14295916741) (lf 14295916741)) (node (lf 68727731871803) (lf 1107976775717404694) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 954862087519223940) (lf 8043483061248158040088) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8389107765) (lf 9371765743541136310324) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 6124949611188743929864) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 9076545771971115532324) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104910) (lf 9372080980121890029592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 9372062992111659581512) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 5682236762817187397644) (lf 2105553) (lf 2105553)) (node (lf 3506491) (lf 9076743947946906239044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 8043708244528061857822) (lf 12684992677) (lf 12684992677)) (node (lf 5436465167) (lf 1107974028549603342) (lf 5436465167) (lf 5436465167)) (node (lf 16309199029) (lf 747675606824828942) (lf 16309199029) (lf 16309199029))) (node (node (lf 113810124972175) (lf 6346364587667236257808) (lf 113810124972175) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 6641611587432091074604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068499) (lf 945847192018108454) (lf 135804653068499) (lf 135804653068499)) (node (lf 1135045111048782010) (lf 1126008766681628694) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 119309428007049) (lf 6715371531134182948888) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341791) (lf 9371900851529957670964) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 738665108095549448) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 9224263839749136498724) (lf 3408153) (lf 3408153))) (node (node (lf 1315075283132653602) (lf 6862945485923151052828) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1468220762757857351) (lf 9298239996915272777818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577781959) (lf 6051225687487578062860) (lf 16577781959) (lf 16577781959)) (lf 3162439))) (node (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433767) (lf 7379481348182792060968) (lf 1433767) (lf 1433767)) (node (lf 7583965257) (lf 135250735710230) (lf 7583965257) (lf 7583965257)) (node (lf 1684412239320891446) (lf 9224254820455253835790) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849072140) (lf 6715326490739862650896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 7600959372857044434988) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 141303753916466) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889919) (lf 7231871359099246788634) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 102814874558611) (lf 6715398552731947221016) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 9150666024534118629430) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 6125057697579801018376) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 9076680881059448520742) (lf 3227941) (lf 3227941))) (node (node (lf 127005875314855) (lf 8043618171436002656284) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 725164211529007112) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789159081) (lf 747674507313201164) (lf 132506789159081) (lf 132506789159081)) (lf 3457359))) (node (node (node (lf 24740957921293) (lf 878288799225069596) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 8855256902879259574312) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 1157540563290570778) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372058511608756486326) (lf 1044919782924828694) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147990675) (lf 8043708236831480463376) (lf 12147990675) (lf 12147990675)) (node (lf 67624193450035) (lf 7822230230848925761582) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978075) (lf 1044943976006484038) (lf 67626206978075) (lf 67626206978075)) (node (lf 3195139) (lf 9224254827052323602458) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 7896026202248525037592) (lf 10537361549) (lf 10537361549)) (node (lf 1564833) (lf 9298239979323086733370) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 891787497708077064) (lf 729121) (lf 729121)) (node (lf 3359023) (lf 1126007667169984562) (lf 3359023) (lf 3359023))) (node (node (lf 97318121824421) (lf 9372026939125384740892) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 1157552656710696968) (lf 128107668906181) (lf 128107668906181)) (node (lf 16913105068) (lf 9076689873965052117004) (lf 16913105068) (lf 16913105068)) (lf 3490145)))) (node (node (node (node (lf 13221601413) (lf 3162487) (lf 13221601413) (lf 13221601413)) (node (lf 12483674284) (lf 7527109338470707314718) (lf 12483674284) (lf 12483674284)) (node (lf 1486246157188956170) (lf 141296773808142) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 1974505) (lf 7231817309306648477710) (lf 1974505) (lf 1974505))) (node (node (lf 43432789811215) (lf 981896882039767116) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515701) (lf 9150512894450206359592) (lf 1515701) (lf 1515701)) (node (lf 14832804037) (lf 1044925284308811812) (lf 14832804037) (lf 14832804037)) (node (lf 67627146502203) (lf 115454224252950) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 47832447000599) (lf 6346391613663047041048) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 8043618184630142189620) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 9076428662987640897544) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 945846087204618276) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 6641539521041959993372) (lf 270365) (lf 270365)) (node (lf 178126521434181) (lf 9371927887421373104206) (lf 178126521434181) (lf 178126521434181)) (node (lf 23757406242) (lf 7231763265011608305676) (lf 23757406242) (lf 23757406242)) (node (lf 3408193) (lf 9224480030123436720196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989886728896521) (lf 3309947) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1548461) (lf 9150566932148176764958) (lf 1548461) (lf 1548461)) (node (lf 14027448519) (lf 90170758299670) (lf 14027448519) (lf 14027448519)) (node (lf 138555110080724) (lf 8560036925811680657422) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 113811198697607) (lf 7526956208386795044880) (lf 113811198697607) (lf 113811198697607)) (node (lf 1107989974287311014) (lf 7822203208151649861676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 1107976778603741222) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1711438235534573628) (lf 1108013059601661974) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 32437673631771) (lf 7822176175558769311768) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 8855337975369133785142) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 945830694041600008) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 9076843009546522525732) (lf 3244315) (lf 3244315))) (node (node (lf 810742502202318980) (lf 8043555121041219354652) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179226167328839) (lf 9372081016405773746266) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642313) (lf 7748326142271943819276) (lf 66528037642313) (lf 66528037642313)) (lf 3293511))) (node (node (node (lf 7379454313395251101828) (lf 878288798419763216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 7895990182247599030312) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 738678859909857306) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 8560235084195285319694) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316510998665) (lf 8043492064049366286352) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639145) (lf 7822338316140471222316) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 891820487016497220) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 9076545766473557393434) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 837756402579759250) (lf 7600842268271616311320) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516129) (lf 8043681238323460374586) (lf 516129) (lf 516129)) (node (lf 14967038111) (lf 7748371176069194350600) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 9076689888258703278118) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981128999046) (lf 9371783744745506291740) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729796874309) (lf 747686057956655112) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110232232) (lf 9076545758776975998988) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3277139))) (node (node (node (lf 9887652997286160605194) (lf 981891931620196380) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879686313) (lf 8043618178033072422952) (lf 11879686313) (lf 11879686313)) (node (lf 8929206034056162730178) (lf 1157560354500165658) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130793) (lf 90163309215766) (lf 16712130793) (lf 16712130793))) (node (node (lf 14295474329) (lf 9372062961325334003728) (lf 14295474329) (lf 14295474329)) (node (lf 12685107355) (lf 7822257252446690033710) (lf 12685107355) (lf 12685107355)) (node (lf 6107586587) (lf 1126008769299300422) (lf 6107586587) (lf 6107586587)) (node (lf 3260675) (lf 9224263834251578359834) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939724) (lf 7527172385566955733016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 9372080998813587701818) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 8560172030501967134728) (lf 1827037) (lf 1827037)) (node (lf 3195187) (lf 1126008766681628722) (lf 3195187) (lf 3195187))) (node (node (lf 97318121824393) (lf 6862945487022662680606) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 725157614727577612) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114734799) (lf 9076842996352382992396) (lf 17114734799) (lf 17114734799)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p29738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226437685970b2617c42f7842321560ff417b86ef0dda0e241c285a70c8216ec0de821085ef1bac3778b5b0de22d642df8b430b8229ec2cb85bd0b26100c02c897909b60b6c02b88ef08b609d40d180330dda2d74370858d07160dfc2528637162e0c5c09887370e721c24385878910861c943d082990d8a1afc06d83710a56147403982f7139e2d5459d815902fd129637586ef16b6136c16d86f116b2116c0d185bf0dda2d743708b4b0a4604c439b87390e761c24385870f0fca1fcc4198493092215f433d839d094a19643d58837103d42ae37886ed0bde17c43758b590dde2d6c2df8b430b8229ec2de86e10b2616342c28389070a0e541d1863f0c8e2d2c3128627037a142c10c8b5500ae0fac47784bd0346116c8368b52a1530a8c32050a78b3e1eac852c8370ff9428e2c6838b06fe03ac0bf50a182e6427e3a5870f10961b1284ec6eb1132004263fc62f18fd426e037841ca13311e43efc0030fbe204437f5097807e1d7438ac8370e29425680581d298ff1bb437586b10a121be23b3c76718fe0ef2849c2ad1899424637585610b35423e13f81bd041d27068478311061a2702847c9bd06362772846c6e7099e14fc2be43d387220f4a841c465210541c68388174a117117c0089079071e0ffa0cbc3790b0a065a0abc157002142261968222909f15f44278492a10f0e4c25f5085834e0c8c1a2838ca1070e8c1ff5081874614cc219479f8f3e0dc283fc0eb02bd41f61c783aea0cf419c1b8507b837a086283cc391078a004233ac0eb021d19c633885a10ce941de38887faa0eb075415e50738e1620b2838c57d0e8a21143f84a5594f60d0452a506d8a3241b2837c8450ed941b629f906c8a73069c29c808d02fd41b626584710afa123c427c7f10fef21143f247138e1e1fdc2be46d38afa1fbc389884f0da541ae2c08448a0d30b2c32883710da6419e3ce906590a2213a396c8390e59418e27f8f3ca0c321143c4505f842e00c4200505d8536416e1b88789108a1e7a823c031208d1f7623b81510fba1cfe411873e980b301c602838ca0b30d1411250578352410c2c9838c8f1720bc3c550558c56169a829c6270b4d41462d785a6a09f06940c9504d89ca11941d18402a09706940d4891ca0931b64307429d853a07e40e25033871e40ca823c5bb03c14116274904289db06a42768138a08706a409c5041a04a1f7281fc23b044540e618e9038a07b16c42d347618ec2208c38f503b8daa16c433b479190a21e421e6c39107991b4e37186d2a0731b94295837102ea1e7c81bc8450e8940d630d8371102e20643d15033892e1212813c845102540063ee8fff904620ea7fec241011d2dfe1c783e907992a0e11c808e8fd321443f44a81a016073a3ffc7ff0b3d29f63b1872f90221cba34ac59707160e2404580e48d1b1bb4375868d0d2a1a6c34f8bbe8d271bc43778a8314fa16fc540468d8dda1bac3468b750d262dfa346c6990d1a2dca3c0c78107751efe3f687be8df71bec0014ffb9fd21d727facfdd0e7d1c0e00187018e061c027f3cfcf07751c1e383876699db1d9c668c3bf18ff1c1c3e046f983921be431585b1200131ce3dc83be8e3b20e438e46f98de21bb437586f9206531360d78ffd03a51be637886ed0dd61be481347cb835e0abc7fa8fee8f031efc3f687648ebf16a42ed46fd895a313237cc4f1086a33440e48379070a0afc37886ed0dd6165c2c685850a1a0e4c31786b305e2169c2d985a908921be467e8c7300e23fbc3c086fd0f963f9a37cc58d0b0a143437c8c7f055e1d7c1df84b118792fee00c80108ebf06bc7fd87b88df313c437886ed0ebe342c0388bfb07761ee437c87c91fcd2fee1c983d507b20f746768bfb0032009c7ff83ae8ebf06bc7f782af0efe1be43af87b903a20efc1dd84b118aa2d5e37886ef0b8617145ab4cd199ae31ac37886ed0dd640d466883930c5e1ac435984f100e2169c2d990372022184a81bcccd086a40dc3e486f90f720efc2588c46a06f1bc43768fe79fce106a81ad02908de16342c2850ca067183430985a120221aca818c4a9205f0efc816c47920571ee441c87daa0531bc437686eb204f1ad435885a12022183a812c8230f95408e1d090218f561bd4379c6f30005407e11c81c69fdf06bc7f7475b8e0e1d6a80ecfcb0fb1403637886ed20193f1e0018fc70375406e15784a9201140668038476a02f1fb43f048039006167a80ac59f08ee200e401901390221f7a808c21b0be1403e01081c6a01b08ec2f8500b8b3e1d7c41c87fea01311e414890078fc21fb43c25005835e0abc7efc59f1fbe0a42801c01f0021400637786eb070a0de415e866e9fff11f40084ffd8ebe3fee37c877f05213fe601081169fef00840084ff583a63fce7dc877e9fe30ab462c4fef855e0a427f6c8030b3d3fae3be8fe9906e1d4a7f3c4230bdd1c6641b87189f773eec3e54fe58de21bb42f74fe38dde1bb47f0c4990c7d3f7e401878390221e0a7eec8230df53f6e02380e69fb3037401380c49faf3efc21047cf8fda1f3a7eacfbf083d3f4e01780109f7f3efc3e54fd1877e3f3e7e087c89f9b1f1c7e5c8370f553f260018fc78ea620dc3794fc5804e00427e1c7ff1f8320e43dc4fbf8dfa3ef6400859e9f77208c4004fb990721d7a7dbc6f10dd6095c3074fb5835e074a146c1b10519) (q (ReplayFast.packedGroup 6 0x1d1c039808d011205dc57788ff04e2113c37786eb0dc2165c2c2838b032e11245238ba50a9e027c2be80d709f21fd2227c6f10dda0e14013802d1fe2423c2f840b98dd61bbc3788bc31fca165c2c284570e8e02e4227845b174a23fc06e84488e8f165c2c684328e7b15f439c882f0fe5115e37586ef132a1bc45e184890b2e164c1c5838907fe2e5c22b80b901d223fc01b8a7b16b102e637786eb115a01cc00d80b901ef03dc00840b98dd61bbc4ca84d7016e148c24486e10b1a16144fc8111063a03ac07680b920e214345d9853f177913e63868726891f164c2c2838b070a0de48218173804e066205fc58507160de40ca40bd8dde1bac07e89f9063a02dc29184890dda1b842c6858506fe0de4362884b0e1e1d2c0b9813b0c7e189c31483090a1e2df40a28bbc816f1bbc375819f034227e407e899480ab3f9424486ef0dd6165c1c58389071e008c21883af13da02dc0d081a3132a23fc02a80e8816f1bbc37589ed00460e3c24483af0b260e1405b84cb09ae2ecc4ca80b92086012c00840b98b26161407684be816f1bbc37589ed0de22f0c7f2843100460e541c785230dc2165c2c9858d0b0a41b43f2848f16fa02f42be844f08b602cc5d288ff089202e405b860f0022291c2d880eb01da428c28684bd13f22ef45d9813f08e231da05ecfe5071e0e5401189ed20da12241d7873d0dde1bac37885970b26161407580bd177a13e4523854f174a112400880bf004e183c2d4840089f303ac2c9838502aa0044088804b208502f637786eb0b2e16142a08545174a291c22480bd0021123e1ca8fe513da0e3c011906d0fca10c429186ef0dd61b842c6858521be27e4870857d0e7a04ec0b987470e961c2c38787e71096123c361846f0d1613e42858bbc8e7b148c37786eb0dc216342c290e3177a1434288846f0d16123c361873d0fcd438e37786eb0b0a0e2c1bc8545032a291a870c6ef0dd61bc45e186ed0b2e16342c2837f06f2113c22d80b3174a23fc22480b90c1e00442d080eb01da0c2428686b0a1bf1bbc37586e10b1a0e2c1bf817f02b2054c0ab8bbd148e02cc2a2857c8fcb148c37786eb0dc2164c2c685850fe21c243f28843091e1b0c237868b0a162ef423884bf176541b637786eb0a461b842c9858506fe0c74188831b13f22df4577853902b2054c0ab8bbd148e1514059857d20da1fc45d987090fca123c23784be81671bac37786f11786165c2c2844f08b62e9447f80b3089127b6011838f09120ebc1ca85230dde1bb437085970b2616141c2837909aa124c3f287e70e121c2c39b882b108e1b141b08365063a19f433d85bd0c92100401981310c7e18a425e89ed0c9e0b0402849ed8dd627b407e8990a1bb3f9c20e49cf871e273a86dc13117de05d286cc65921af1dfc410c8391041435637786ed0b4a18fa37fc6ff0005434e00a8010a1a30e141bc82bca1770e3c85d50bf96b20f8485f50a98b26165c1ff86f10dde1bb42f185db217a1684854410d8c8218fc07dc10d01f504060808010a19f171455740ff8b822a3a07ec6ef0dda03fc07e8646a19b165c2c984030de21bbc3758993132a43044c250cb80722fda864c6ed0dd61bbc5e386f1178a165c2c98403173216fc01b8bf6a18f1bb437586ef178e1bc45e285970b260ffc81390c11731431637786ed0dd62f1c3278bb482171bbc3768641021618fa861c00b000a0a8c0878049038943062df8b5919d242fe1ed8cf89fe31bc437785930b2e0ffc2f186eb172e2654559803b16b1335e37886ef0bc61bac5e18993155e2e542e2803b17ed03e666b8ff1198103de37786ed01f203dc32350278de21bbc3768a7b0bb6042c81350bd8de21bbc2cb859307120e1410783ff0b5e176a85dc4a1139d42e61c28379058142de37886ef0b5e081c2ee50b5855a0142395c25503b91c46388872aa16700d45fb43b7876e3f0e7e1859e81f703ec00850278b4219023b6d0270ed9418614d90610e6d417e2cb859307120e14026905ea01f0a8c80750b18ffa167a7ddc59f1f761072857c0eb002142b61ce87b3036d2fbe3a288450e6d2fae386881696b71bc437785dd00b2176a5accbef17d60f645fb47c590321f125a9c389070a084410b80171f892d0e37886ef037a178a58bc0f3002129ee37886ef0dda18fc2d085da939f008c1d848ef81b61c943858739026120567e587b685ab00ac00840518dd61bbc5ad86ed0b26161440f8051099e135426d8b53169625e408286410c4a1302028c0510dd61bbc5ad86f116b21bb45ae86e10b2e0e2c1c482d5139e067c295831d213a1b141b382d905b6210c4258a7b12f21c2438788130e9618740ba845708b601cc5a188ef00b203a216ac6f10dda17bc2f880510dd61bbc5ad8b590dc20b5433e882b105a20cc384870b0e1e210c40a873b162e25e40d081310066226447790ab84ea116c30e4b178dda1bac5ae86e101fe03f45a58b170a460c5e18b86c485ab0b6c16a897901fa2c5a84ec31d0a5619f43628b5590562cee42288429133165c1c58389011603a240fc6291fc51ece3ac87898fda1eca028c6eb0de22d643778b5b0b8229ec2de8389070a014417bd00d0431014637586ef16b61bc45ac85c114f60bdc2df8b43009a0144076909c8e7b20bc42344a58e221cf217bc6eb0de22d643778b5b0b7e2d0c2e08a7b0b7a) (ReplayFast.packedGroup 6 0xdfc1bc80bf0612189c37786ed0c7e19041c880fa817f16341bf838b02fe1bac0cb818b059e168411182271fca108c05f80f518d606c411d80fc81eb03d44fa89df029626d207ec6f10dde320c63080fd18f617742ed81e307aa0fa48568c6e81fb1a3402a86ef0dda1bac2cf87fd0dea1d4c0db81e30b8203f45e38697177903d607a8a2d02822dd2167c6ef0dda18fc2c685971fca128421941978dda1bac31386b2831716342c2881f0a1d041e1f5805e81fb015437786eb16fa170454340f5828a04fc5214089997a342c1578cd280ab1bc437588ab0112133c4fb90a300aa005416a80890dd61bc426789f700aa005485188ab00221bac37786f11786133c4fb80fd1326068402a80330dc2136c16786490b2616141c2837900520b1426280f480ab1bac37884cf13ee022408380fd214622ac02a80110dd61bc44c9859707120e2c04480e911fa065c5578cd7006a062a02ac6f10dd61bb402a8bc4820f1bbc37681070212191a357c0230865133e26786f10dd616342c2838b06f204ec0ca8a45027e05045bc8bb90a2214343578fe289231c2c24844cf8dd61bc437684ce8e13008c00845e3870a0de415e85b90581133e5e2831d0a56067c37090a089231f9c24840f7808e004207acbb10c9e0142044c6ed0dd61bc45e286ef178601cc07a89930342136c16d80f70112133a07bc6ed0dd61bc45e286ef1786178c52280f513260b6c26d80730dc20e141bc811b00a20b04324867b10561c243a280f7011227da07bc1a10a5602e2044c6eb0de2006c04488ab01ed1c3e0d090da8e1b1bbc37684950c5218fa360c82f0e71187600d90ae8bc7022437586f11156006c00880eb017d135600d8010899f27dc29580b917de04b21e3c7a106e10ebe37886eb0b66183a1cdc6f10dde1d7a18dc6eb0c19065e00580050de21bac377858507160e241c28379005e00c40cc8217148a16b41cd85db176241e408e8ba3013e307a0c5c00b000a1bc4375858507160de483c802f17462f4c0cc809f1489022637586f10dda2f141bf8089063a0c6c4fb8aed02ee14e47f240898dd61bbc3788bc301ea264c16d84db00e61bb45e286e107160ebc2b7852b0a4627dc5d68fe502ee02340448aed11fa09bc1e38197148a062c33e85bd08ae00dc01a8b9520be2aba22bc1a111dd0f2639c882f0e49062e0d0882d10661c2c38787250f421cec06b8371031604b21e3c593005e009c0169083204e0f1a1d7c6eb0dde1bc45e180f513260b6c26d86e1075e00bc013802d078e16f433e86eb0dde1bc45e180f513260b6c26d81a100e61bb45e2858507160e141bc882b10661c2438787450e7602e409689f702ee0654522811b057a01421e3c5970b260e241c282170802335a1d7c6eb0de203d44c985930b0a0e2c1bc8199148a0ebc08e8bb10736131432486eb0dde1bc45e180f51326136c0d086ed178a1b8402a8033059d0ebe37586ef0de22f0c07a899305b6136c0d080730dda2f14370858d0b0a04b439b87090e8a210c05c86c113ee1a2c0bb8511187a140c5dc439b8de21bac2cb838b07120f2401583c71746039c5ca88fd006e027c5e942d990a21e3a07ac389070a0dfc1bc9057002601cc37886eb0dda2f1445586ef178603d400880490096123c0218027155e178c07f8a4511fa0b645e68c55186a09cc0c58183207231ec0bb89f681eb1bb437780f501e6191a17bc2190e4600cc06d42cf85b619ec098883304e31fe439d410b8b86432a05cc31d02e902ce076848280ab015437886ef0dda1bac37085970b2616342c2838b07123f94059838f0046128421883af175a2ebc31f80e908021894313862911f616f425e850b0346116c13a861d17522eac40b851d0e1a1fd484640b38dde1bac2cb859307fe42a405c80b3172d02e685f8b5919c20f7467440b3a15201541c4838505ee1bac2c9859707fe2e2c24c90a91fca108c37080ff151e33e46748d0305b20e6c3d586f50fb211d426784a9213a342c4f186250215015637786ed0dd6165c2c985850912015405980b907fe191c31f90a9016e18943148271097a03fc67c8ce917ee342c68183db09522e3205cc0b90166135402a8fe50912165c2c982cf07fa005437786ed07120e1432390d50c7e0a8c05b85a10c4a115c108874700ba1a5412a90b903c11d1e00a8b1688af005458b8060859f00cc37786ed0dd61b842c98585070a0de42de90b70c7e1684312862916b60afc25e8051059e03e433e864f10662644227c70f03421cec09840b98166015424480b9089e1bc437786ed0c7e29ec2d0804d0bb9113e01485970b260e141bc83fd08ae03fc62a8cbd089e334a22bc029001600141c48385009208441518114889f0af485a40b9816e165c1c4838b0172039c02a8593016612241c29043089d03fe37886eb01fe16fc86740ff8de21bac07f8b94889f164c2cb83ff0016001437886ef022a113c2f18b432179113e2c9859707fe1bac866827119ae430447a80bd151d09c61c4838520f502f62e090b28173002c00280b300aa3f9424486f10dde1bac2cb859307160e241c2837f06f2009c01683ff20ae044408a80b901d202dc8478cd70bc6430447a8a8f0b822fdc01a90cc8173023405bc6f10dda17c2059c0551fca148c24486f10dde1bac5e180b7017a265426b80b9000a002c08881150166))) (q (q (ReplayFast.packedGroup 6 0xff42008019104a004426280f90332040c30980510c962d24416ca1b013e23b2412c0ed09791bf637886fd104a17142e08b84904b1bc43778ba10b862e1a267c15d01321614267481f8c962d223f3c5b30fcd201e3bf8fee8ffb204441241bb835a06ea39dc8111079133e2678fe48e730e2c2c28379033112f62d984bc8bc70abc3a444bd8b6a178c25e46fd8de21bbc39c46138de21bbc39d44bd8c260de41c282bf0b26161425e815d01320e2c07c81990dfa057404c838b0b2e0e2457d8a170c122d1404f88eb01ca1ff4401c24104451ff63d58afa8c2716140ae80990de21bac2cb82450c251f9e2c2815d01321bc437585970c271124309415d8b6a0572148c1b105211d4e2cf90a50ea505762d9815c8fcb005420146e18b1a1614288847d81de142a02ac6f10dda01545db869116dd05762d086ed0dd6057435983070df230a42d886eb0b421bb435983070df211f42d48379070a0afc2d18cbd16a61b8407c874888fb1bac2d086ed0d660c1c35885a10dde1bb42c685850a1a11f431f47b999da3ed23c0c7811f691eae10d80b68f431794038877b8a0610820aec5b102b91d2e0d88fde8e8f403410845e38dde1bac2c985850bc51ca666887868e0306bc84a41d383a60dfe00187010ec909ae2cf80030e0220120aec379070a0afc3a386f10dd6164c2c2837f0b5209743098225086a0bc4184813b0f4205740ad80ef098a03e4028826b0dfb1ca437e8cfc8e531d2c394426b95f62d3c50b8b4d068209ac0ce8545031e091c3a887f90ef51e861bc8385057e168c5a986e101f21d2465e8d0b19a631547f7877f107233e42588c728e8f16c4614838506f20afc2d481af0e8e30d2338c2451899178e2f184bf0ce11bf637e8cf48e9712a42588c5081f31d2c62180f9056232b237ac6f10dde1bb437a47299a0e12ac62c40ff8dde1bac02a80ff0e52170c5cb478f8d4e400423c4767877e1d7e00187b910721bda3a6c80308f11d2637886ef0e922d5c59f85c116811d2e07c82af056a311a3a4c6f10dde29dc53c85bf14d91d1e6188c390de21bbc2c98585183e131415a84b116a22d3c2e085bf02dd1d1680581d08e772d3c53a85c116a11ce654e8a9f0b7e2a2a394c6ef0dd603fc5594727870a0de415f808900a11c7e403859e8e17194435346f597822ab42e28b928dc3168c2cb859307fa1004357c02717f5022e34e869701151a360d78a808c6f18cc46f80a911cd18ce04f80a1141d01960c180b100063f7438f406380ca0014031461b8c66169a2e8c28101c904e609981148093012409c454f88da0a2407344cf88ba1122247c4650a5e166a213c6e90c350f2e23580e482330c7436141138232001c08943c5872e114c21342f789a204740964175834601e429481748327067c18c807702e9062e0018ff5029905ce314839301da126424241718c561aca0b7c76703a1043612a822482171bc437785ad07d2176a082c7f90e51040e1c5859707123f6a080c27508b6035a07ec3090445022e05b86ef0dda1bac1c5858506f2022c07e863f0c52189408186ed0dd6164c2c2838506f212f426782c114922d74247818a81fb022c37686eb0dde22bc24c81010c82169c082899702161bbc37686eb0b26161425f85e316ba19c407e410b8dda1bac01885b721a20f2c07e8b5c8203126404586ed0dd60e2c2c283790c4a0404081c02f099e0bda080c6370c4a128424c808b0dda1bac08084cf149104060058005071616141bc848f021e05cc863408b8dda1bac45786ef071616141bc81010932043431284cf149205bc37686ef0dd622bc0458fe50202043405f8103002a265c44c810b1201040604580bf0dde1bb431f86290c4a0dfc32386271fca1bac457837901e6265c267810b1492240434a8899016a0054112801101d60c22079c0f30201042e2c286290c4a1bb437588af07160de42678a49021605be00880eb0329042e01180152152432205ec6250b56169a046c5d10b4d022e02a86eb0dda3f94045890108b609d404689fb003601cc457838b0b0a0de412181710276187407580bd02de064c5d3810b05ef066452441938de21bbc2cb8585089216a41e285da82df0e2c2c98385004e00bc09c90a909420442085c1a3013e153c06b87210e4e214440c874d0e92063c1ac816e817b1bb437586ef178e01541c585970b0a0e241c28379017a042c0148027042211240cc8ab5174e29242e0809f186905c60c986ed0dd60bdc5df838b0b0a0de42de8171032a292217bc58d0b0a144428686271fc505c602a845b04ea068c370851f028205c43a587f91036186a0c9c05508b609d40d186ed0dd61bbc5e388af071616342c28389070a0de40c9801101da14340ca8bbf1492147c0a0817118f61d142e0884505ee2ad20c9c6ed0dd61bbc5e380550716165c2c28389070a0de405e810b0052009c1088449156a2e9c2e08c350326027c524410b80aa1bb437585970b260e241c2821908022ad40858b98817b1bb437586ef178e01541c5859307120e14018802b042204e455a80bd132d133e37686eb0dde2f1c2c98585070a0de426082c1176a0144327812118b102e6295909f017103f637686eb218a03f45da42d581d63fda05fc0bf0722165c2c68fe501d61abc00842cf8ff21d2a0cbc6250b4d062e8628bb5132e03f608f8c58817f) (ReplayFast.packedGroup 6 0x30c62d983ce9827304c608838c983f31dc63a838c97f709848244bef855e07325e9c2af05192f3614981c496f3078c5bc81c4978716bc5e14bc79c8a0f6c6934b57895a2d5a5e2c4a907792f0e0fe81dc9783419c3684bbf936a20225dec0eb1db12ee624484f108ed2ede1ea84a307a12ed625183be976700c40178e3c9763004c0084b4987f62d225d7c7830dfd2eb67e481b6887f004c03043ed887e0fb41e74839873a1ecc0db42c7887220e2161c2c706e60b0a41cc83907752eae178900497530bc47f74ba7848a3ed25d0c2b10e952e660f781d0972f0fa41d648ed87aa23b25cac49720f92e4e00f83ac971b3fa45a64b878c5e121a5c2d02107392df621c87bf077d2de6149828c96eb10845aed04108ed2d6e366865884a316bc128820103b905ee0b081a702f6166a5acc4e309812d5e15a812896a73f341ce4b5180320fac83e4b4f8b5a0fa41e74b4d83ce06da5a4c01920f92c5e2d68b16968f00bc7064b45856a3ed25a1c7db0e5a04a25a0c75106e11fe63fe87f893eb10d44fa47978ea21e5a59fc2b305521e9a59ec02307592c5e1f483d095f73f0c1de4aef884612241d84aed871e169a55ac01500c12ace1ea848920f92abe32b85c503a12ab61ec83bc953b0f741de4845908a167a543c4391fa21072541c3bd150340ac23a4a7b8e0629e63c2828c94ef0b7c1604a4988ce039a523c4ef02290a8615081c6948b1aa42d34a1b90562cec361442f885e0ec250bc489142b0a4c32149fb9e3a201471449f987b60ef24fbc4a9095a3a0a4fac6cd0c2923b647683ce93db32443d349e383e206da4efc421136b128c21a83d2932f091430b8610932b033437d871b0101264e7f581ba92e70e3c82949018ffe208432b48ff872223f62d9905291f705dc04b48ef804a0ec2476c4350839211680b8474907700940e34839883a0f5421183ac906f1bdc417cfc10779208e23a8819a03a0e82408c0eb1075202e1f5802b00b9194e3668652901313fc23c480588720efa3fdc61917d61fc23fcc65908f21b3427886b88fdb0cfc83440b9833e02e23d4c1af203504e600a8138820f006408342f783420bda1e2c521078904663728118862f1b9c18b479b85be41d233ec6e70cf91b3e37186ce8da31b8c368467b8dce19ea35fc6e50d7d06de0d681b6837306b40dc40db8346036a06bc1a301ad04c60d08130825b0684096412f834204ba362c6e50d891af637286bc8d871b9436146198dd218623ccc7a90f311dd63d487748ea31fe43a840038f36000a3c3c79b0f0d1cce3cd87328e871fb43a147318fda1cc238bc7ed0e2d1f5e40c87d68fab20643ea477990321de23b8c8190ee11f0e41787c28fa721143e94793908a1e4a3a0c8110e811c6e411871a8feb20e440547f3906e20222cfc8050b3d15f63fd857c8fe31fd42be47ef8fe615f23d2c7f10af91e8e3f7857c86e31e941b847058f460dc2001c70500051bde37b800286371bc4022831a91cf0e3c801418d833a06320c7c19d031d03660d180d8851f06c414741d1835e07420e6c1af0399073e0d781ce832306740c845d1835617421e5c1ab079504060d18100915f1ba485540b3872602ca456c4e5210522ae172908e913311948404851803a2a0a421c021053903a60d580e881c706ac07140e78356039a1d6c38f075903960d580e482ff069c0bf4199834a06620cac1a503290eae1c783aa87630e3c1d844838726120a240c393090111fe1c9847e87530e3c1d443d187220f421e7c391079d12161c98484890f0e4c24346898dde1a2236fc6eb0dbd153e0d5854e875f0ebc0444539865a14e241ec5b51f6d1da641787688f4f0dc42be90770f4d20ee0bb81648f3b1e741b8482d86e21ea43d348018b66111401783d28fc303ac0b3470b8b3e3f7c40288010fda208c3f0883b0e1611e2412c0dd0181133e25484ce80cb01b4032481f8c5e169a40bc24504491f9e31485a68eef21443bb4753804e434a3a4cfc10ea91d1e0d7816e8e73116c2be87f51032205c855472785e2089c11146fd835a1d4c0db461384aa00b4064460983624022267c4fd205d12f67e784208717095401681e082e30c1c112415d8df20c1c37686eb02e103e61c985a68113011437886eb0b2e1614306860f04ba1122028cfc10efd012625883be808b01141c285bb01120e242d68746808b16d404484bd02ba168c37785930b0a0e241c283790b5216c41088217057e005c267838b00921824077801101f213140228051105a184c325843919f9184e50b809f11d518262d485b1099e0e2c02484bd0b4616842c98585104a131424384bd02ba16342c2860918fe1442304c43919690e2e0ae80990e7101261c48089070a084410b801706f20afc2d186f10dde0e2c2c98585104a004407c84c5009201345a48b47142a25cc5a28b3d023a16fc62a40898b6a0222081c02917f502260ae87e70c1216a42d98089196a32f430985b1011233042d48103197902260ae87e70b6616c42d48609048a02246858cfd0c2633f40ae83d501f210e43c0461388721bf2044c15d06f21f9c2d985b10b52182412286ef070a0afc3098cf90e4e022421c881f0f71184e0ae83790fce16c41c282bf0b66182408186fd0e920abc21c8ccc8207057404c83790fce16c41c282bf0b6616a430485a30dde0e2c2cb85930b0a)) (q (ReplayFast.packedGroup 6 0xe327dfc1b1035a06bc7868255005a343e2da81dc991b09542da810d04420e2c190834904fe0b7c1c64c67a0b20762446c231044121e6016886090b706ac0d48029002e216a07dcc8d01f606ac0d381a9036206bc0108879022232ac00580eb188a319c16a8c2b1a1e2f8c42dc1fb00b50b560d581a510c103ee0d581a5036206bc42d838f0046125c64688791956223407d82d5038a319c62281fb17c6343c4308c2a9a1f06ac0d28183019a2172446c1b1199e06bc65585950b0e06ac0168031005230ac6228ccb097e2f8c25580cd10cd216e1c181ab034e0df41c38377035a216c43c8c0510fb006c7fe48798356069c0d888511815216e42d823b1919218e68783a090c30954060485b80e616642c784330356069c42d888d10c201e443c485b8356216c03e807710c5216e0d581a710fa01ec42d4d0fa03a11da681c4ab205d33a60f381cf171b2e343ae4cc780d60904605475583ce331c3aa8b4c998f06940d48fc11f720efc0e8811f02422472646c1b1035a323265ec023022132a60d581a90052005402d4ca38f7e2032650c2570449323e2ce86f6991304a41df8c7f8e661f0261cc5b10daa19b23bdc5e50ef530d67dc8fc1077a193c0e8437f835e0ab41bf4c2984f6088260bc4e10d11301e2d4905297c341bc1164bcd8aba0d4433586de97770a240744b938036043a5c8c62b20792e3e12b8fcc96f710c45c94b7784420d1c1114b658b52187c3084b63812e024414080e696c3045c08882e720852ac630f85f29557081415c81de808b011461c417b808a05ea247c045091d2a1602290848b3701142cd438d808a0e32516c4a9077109f613e8a0b846a0882503c045044207740f0823505be0e324f9c2f104491bae3758a408e1706c438549dd828227724d5c0670e051ece1cf87b30371245621a83ba92031cbc09147458e8a0e82429c9ab0236245241ed0650da120c64f28a35027e2d923f2c0ef0a1205823dcc99b14160514503447b88f614323c9c0dd00b91d3618382228e8b06b4853470d97d620c237cc1af0e891bd60f781ce8113108421a808907a51bc67ff86a482df06bc25882b502dd1bbe4fe8a75023a24da376c789073d1bae5b9813f13e51a5600d80928d271c7405745f581da40ca2f1c1e90d1916fe03884208b2f3efc20c45938062077a2c6cfed0f060a321dbc24504410ebe00d817701d6045a1d2c181048a03221cdc4ad0e990e260148010870b1a3c516437988723f9c84d431b8c960eda0aec03107a1042e1588900820f005c1cd40ff8722169a044c4a308f1015615787b8808b022418d8445008a163437886ed0be23f942188423201a042c1c48385107a0844083843500aa0f540ae81ad01fe30a40378fbb0bca25cc3f240ff80aa0f5418d8435020e403441e810b07120e141088fe50846163421883af02ba1bc437685f10436089c2df80ff03d21bf434985e506220ce43f286f902760bf43c887931082214c36185670da105761c283791912301c0d7806b1f761794654815d057e323c2f18ca2820f022418d8445086a042c61a900d00de32840d681070b260e947dd410781120c6c222810b186a20f465e900d07120e141088ca100de10d41d782450de21bb47f285f108461a542cb87c91f72073c5f0802b020d164e085859319d1170e0f481ce8b7f0f5437786ed0dea170c2df8ab0873707ec0e1410b80aa0f541cd40558b1a0154085808880ab01542c6870d1a0601148068fe512e6328421184311a1e06b460b85e509fa01ac7ea4597883a106c2f284f12052343a2c6c6f10dda165c2c685f11a0e17ba2c9c6f10dda108c21285f50482305a1d2c5e51a1e20f41d28c7f197901561d786ed0dd6164c02a40b7a0320a3a02ac055016e1f9611383af048a403441e8ca9198e1eae0f481b70dc33fec0e745938c4e02dc10d86b28b0b00a486943a58b2e16342c28fe5205210cc28680bf860e200a045c1e3179901565b085bd0b2e164c044805501161f941d28fe4811741e418d4055875e1eac34586e10016403404485bd07120e1440180bf00aa20f410840558de21bbc376805501161a3c5bb8b7b0b822a1202ac6ed00aa2d8c2e08aab0d2229fa5b1c6ef0dda2eec3488b7096c302241c8868b075e011437686eb0b1a161405b85a7043618a42858b6301162d825b1c6ed0dd62d7c5c88691171d2d865b1868f16c1400e0d68fc8a0033f2c1cf4ff595020efa7f8c1e3036d3f8e16081de9fbf1e141484fdd8e761a9a7e8c3911fa13f6e01583d09fa300ac8694fcf81d61d4a7e6c24104413f26853839e8f4b2cec3d24fc389fa11e27dbc2ad0e95265603389949a171d547dc81d09a0f0904219437f86fe074267ec1fb19e91c963928cf98d8204c2227c44f06e133d601481dc97ef0f641ce8815902a0eea5f0ccf517ee07a45f04cf583ce07c465e4ce185c61a2266bc1a30fe21fbc27c86c101b20d9c098432982fe0ca408a4cd38a6a0c8c0bf4cd18c5e14240778484999b1d7c1dd4cc187aa177a65ac021038532b633c86569907005c0e34c5583fa2f0c0ef81c505ba0d341604c5398aa314c1c64c7b895a11d263bc48909e21212639c2af03a131be15a81d098d7128c630c489090531662d485a698a314240778b86989b10d41df4c47886a1852621c2b1052130f637f8741029d30e619382770719) (ReplayFast.packedGroup 6 0x25bc01a88e885430b9416e81de803b007480f4237846e0a8223dc52d0aa611ea46ec3f100560f3a460c8dd0236230283dc4390ecd131e030805b09be11ac2cd43c985b6136c09783c901b1130e26385810985162e1c783910b12162c1fe50798722117c2245077871e0e442c1858107f9075616f827903aa085a33dc2db0cf541d62b28198a0e3139426e83d0a0db1b1c359505f8b72415282cc4ab08e9415e0bb815ea093077c1a682dd0089410624481148463088c1128237046240f6129838ca07308ec0e14cb585c60e32438c5ab20a9075e1ec839c8197032c11d81d7019603ec43888a119690d561aa834b044940861a69058a03b1584646c3510dbd31fe2b0834b0dbd123e2a9848e96eb10941ce49fb847617da453c4fd16e9229627e84769107001411182210386071c437831f11052286111822111070d1c13c838c90e3032c010886f838e0b940e14209802e08240e2486187c20e723d7c00b170e121426e84c483af032c11b81d705410c9e00b81fb064d1dee01685b504c60782299cf7b07b63dca231c5330b350c9e0e183270389075e01080ca81c31ebc1ce40cb836206b40d78f0d01c2075c2dc80cb03b3095c0f040cb836206b40d78f0d006200a478e8d5901960f6c4308f1a819706c40d681af1e1a03840eb85b9071638a43bd80311e3a076423183bf0f6e1c540ed81e30052356401f80cd1b9227cc0654861836206b40d78f0d01c2075c2dc838b1c5216743bd80311e3a00045438423000a0f541d640cb836206b40d78f0d01c2075c2dc838b1c5216743bd80311e3a0004543842303b2118c1df87bb0e7e1edc38a81db03c600a46ac8e7f000a00fc065809102d205dc7638183029921761ed839c8ef7076407081b1035a06bc78681d70b72076c0188f1d1cfe03ec25184ab1e3e18b433b867305da08941a58fe683af06c40d681af1e1a095c0eb461389c6410a0ecc1b1035a06bc12b8f0c83af06b40d88f23035e3c3407090471e3a184c64680fb03ae118c1df87bd0e5e076401680291c5239fc6ac85b5194208840ed8fe504fe0d2c18182190c1e3b1c2a785d7030621744418037024907660d681b1035e3c3407090471e3a184c23183bf0f76409407d800103b208947f38303060a3b1c3bd8f2483af06b40d88f23035e3c3407090471e3a184c23181d68c2706c40d684b11cfd118e0d681b1035e3c3407090471e3a323421a861308c5075e0d681b1035e3c3407090471e3a0efc2da87bd202606b40d881af1e1a03840f081db000a002c17582e5022a122424c84751e3d038664681b1035a06bc78680fb01c200b412a80c910c210d44378f1f10e216842dd85b903ae3c7479182dd05c612a41df87bd202611d4244864290e321c40d881ad01c206bc786802d04aa03ec0ee889185be3f9a438c1b1035a06bc786887101c1221627e903890df06b40d880fb035e3c340708255203603ec0d881ad035e3c340708255005a21bc15d85b905724102437c1ad03623c7407d81af1e1a03846468255005a2184791886f03ae07747f38871868a04320ebc1d7044221946338281071921be64681b1035a06bc78680e104aa00b4064843505be0b7417181dd1cfe16842d780491e421edc7e58643092a122478d83d9073d219e12a802d0b6a408408640e1836206b40708e7e90cb0894190822081c3415c0d681b1203a3c747148c8d035e3c3407d80e1110a12c479182bb0b720ae4432838d049608847f38281046633d442e8dc9019a3562141c24b05060882432c1ad036206bc78687c989d20c84282c257044113a611f822288430bfc27440e1835a06c480e8f1d1c523234000859d03063b1c23180e105fe141421084f12112058a282c1ad03623c7471481831d8e0bfc64687c91f8227ec2558f1f01de13a60bc815e88c706c40d6904881c306c40d68e2903063b1c82b901d1e3a0a940d78f0d01f600042ce846310ce12ac2588f1f1e4603bc3168483057616e415c84870a5a0e3427885050a123c9421087cd0e760384125886f09d2410c0ff8cf481c303ec2ce8245013a089417886a70d9a19b4273859b01c2118430740e190e22194070904290cf0efc63f812688c706c40d68e2920ae407478e82a5035e3c3407d811d11420efc3de87fd1122091404e886708c640f4452905f114e19641a88f2305720e341408220a0bf1b3412281b1035a06bc78686170b6a183a448c1ad0362415c0d78f0d04ae224282bc1ad036206bc7868257035a06c480e8f1d0946415c1df87bd0ffa417c0d78f0d01f641b42ad85b50c1e0894110834506420a0c1c682df05ba0b8415c81dd098a001400584dd022941b60d881ad035e419c7865069840e33d2833c5b50c29417e25182a5035a06c4366866b0cb23c8a82bc1ad0362407478e9049887238a2820cfe703b940f61448fcd01c9123e26f848ea0731084819d04108f140ae12b81708cb7338432d85a68fc30c1c3f05029847e409e18082228f5f1ebc812909aa03b06c40d681af1e1a00c42dd80fb20391a561208694a03716ec018901aa0430774110834505be3f9280ec2572037077416f8225068a3f9e7f38224a033157c0cc4c8d835a06c40d78f0d191a402612b85b520123284806c349033140262b185650c293efe11e8222991b06b40d880fb035e3c346468fbe9fcf08847f2c27f0642)))) (q (q (q (ReplayFast.packedGroup 6 0x72415f416d8336058c0d28a25035623cc0d4897d067a227c37384db017205ac0d3889b0d6e27bc07a834302022dbc2a88451013e05b41378ad30bd21bac295871310961b120b6c7050f4e13e40b680d6867b058c19e80b902d606ac47981a912fa0694512889b0336069c35b89ef01ea1b8c22b8b6f04ea0404416856d09ae21345b686c50c722dca22bc89b11f102e60b581ab11e606a44be81a5144a226c0b1819b034e0dac16682db05a621a444f8b1f0cc203d42a8863b0c7a1bac5b6852b09ae1b1405c884b00ee01e43898ad31062116c2f58b6e82d7058c1b08363063205ac18a831d15a62c7c5b985e916de18d40d588f308b606a44be845709ae136c5b6863d113d18d65698b1f035623cc0d4897d11360e0c1c38033006a00dc53f8b5f037a086431a808c8f4b1b1422a87a4942709d422d903493e3069c0d588d313ae058c1378275137e17a44bd49ef8b0e0ddc87286de91e3179c34746bd82c627c435b81a5034e06a443d88f101ea43440d281a713460d0c2a289dd0d1e14744f786bc93e31adc0b181a5034e05140a5887711e203d434e85430672272c4d983110d7e27be41e8840939706a40d390d092f706940d389ef027e28f247cd0e511ef16541c1861f0d1123c62c383770dbe19740cb489f82c6227c5b846eb82c606940d386ea913f06940d389f090d3058c0d281a71672284c0a089ca902f16e42d345e38c3e316487386a90bdd13ee36a900089eb16a457641638d6e06940d38163035616642c78c811006300c6508c6309ea0e3c840887f10d210cc03c889e89eb06940d3816309ea430461044f58b0e0ddc5cd86df034a069c0b18803180632042cc80990bc6205c27a85b318e2112421c88f689eb13d427d85a101322f2c2ca8587070606ac0cd8599035231642d9868918e2112421c88f90d3a2bf45b5897b11e217f426d87fb16d123e60d5819b03522c4447c898d174a17f426d87fb1745178e0d281a702c632041bb838306fa0e1c2f184fd0fce307a2f1c1a5034e058c64085e51006300c0338b9b0b0e0ddc36f80fb0bc6091430a8b9f886a3f5a2f1c1a5034e058c2f1903f18bd178e0d281a702c632042f28b9b0b0e0ddc36f8b9f086a183430f85e2973f06940d381631006300c64085e500ce03ec7eb4b9b834a069c0b18c81173616c4840838306fa0e1c1bb84fd0b4e18b460f4b9b8b622e6c5cec391032d178e2f18c78973706940d3816319021794112825d1842200c84a80fb18e210e47eb48f78356069c47b8b9f16ce279c348807700f22e7457385ed17352c3e0d581a5146e23dc04e8b0ea1cf187c2d4860ea1cb16c40cb50e384ea1862840c38306fa0e1c1bb839321011fee13a845b0ff540ce33f85da948719fc2ee4697a066107a02ac4a900a90e161c286970d22290a1c2c3851449420627e8c1e8f231e4417e4a1b99f21fba0c4ca1b0cf904060c4845b04ea1e9c1b8816d020a09c408081830259062613a8189030a420219ec89b034a28940d38343067a03d43308b38a1ab09c426c90d4a1b70694169863d1421432e0d2884d0c72436a32fc5950b0e0e0c1bb865f219543860d28889034e0ccc19c8a190cc203d2227c2d7089d437e0d2813f0356237c1878595070618ec34490cf148216f4361884917d622ba330c5950b0e0e0c1bb86612197432c34450db8d86290286ac0370261434e2558478a1a318ec31c8112889f00d4139844e947f18f44f449db834a069c514814113b527760d281a713b9243e0d281a70352243c0a0892493e327c409f8a3ea19f04fc2958a40925b06940d381a9125a04fc48b4b4182360b345a08190945706940d3869d0d221baa347c1a5034e1a3c4eec9dd145532e685f87c1077530f60cf819d18792fce39f814e95f70f6457d4bdd99722fcc0f48bdc9973079c0f88cb882ab0554866c53102fd432e60386dea193157c0ca443f81ca10fc07350c7850203a2862c06d0005430612e8224a17f06bc00150bd87a2117c1e950018c561ae21dcd00107711ade31386c70d6d3f6e1f58fdaa173122408b425984b209341c6442f803e10ba85bc1bb216b1c9c14743e787ce41f2859c39d080e0eea856c0131f8942ae2d58aeca153189c36386b3214b181c2d34797805e030a0c7c33705fa1e5c0c750a3800e024283fc1a7034a0c1c83f50a18f0e424a84fc2a50c1142760d581a510f1425684a806700da300a84acbff00d23082849cfb50522423e12289f2a11b16d412b8610a11312b43045085895212ac62b508385e241fa663c4ab055a182263ac3d503c617824c9c0eb18e921f64c9828e80030004037806b17fe06ac0d3887c9837006c0484001835606940d3800104ba0894060822105e20014016809100d601c46008c09180605c460d8cc70bca3eda34ac1ab0d2900060d581a500023ff612e80c0994f0ab47da4001800a00040d581a700d601c47fe8c028eab19fc32045978c5a169a000c00b034e06940af82f1005a13c42cb830700020884122806b180230248498c0a800300bc013802d084606ac0d282270476086c063843500d600046074597800a069c0d58ffc80030e0c1c3820f0b2e000466245978002316c653875517f9000600085e50b2d420609686c1078d407e2ca85870b7216ec2624baf975e0a42800d0010f6d29b61c18377058123a60d581a914da) (ReplayFast.packedGroup 6 0x227c2ea90e50d11034605c808d02c6069c4eb81ab11a609d44bd80d104e626ec13489c706ce06944d681a9122e0ddc26d80db025e046c3cd89cc81b702e404689f10dd6069c0d588d304de26fc0b189d704ea25ec2f589e50a4e0d8c39b8b3b02321b0a069c183030e1cf409740d1834e06ac4698273137609a44e3826f137e06a448b8383070e00cc01b80d301a227842eb8219042e090c1318bfe811b06940d380b9135a06a448b89d702c604040468183027e0d8418589c90c76227c26d812d034e02e404681a5135a06ac469809d138e027c4f3860b13ae058c07a80db030e0cdc41e8734827f036c0d380b9034a26b40d588d3011a02744e38163030e04044eb83370352245c43f819b1396227c37382db0f3a419409f86d101ea1aa485240db834e02e40d289ad02c6275c0a3887f01f6036a046c1a70172275c0b181a5135a051c43f80fb011a036e34589ef01ea1a6c135408d834e02e44eb8163034a26b40a381a9122e06ac46980fb01b600cc01a89bb0e061d64046830d061626fc0db89c9115606f40868c24811b06a40d380b9122e04040d588d301b600d44dd803713c2272c44f82db0dce275c0d289ad00660cdc43f85950706066c2cc83870f3a419409f816b0d520234200821702db16ec2d3416b834e02e44eb81a5135a0cdc0d4891702c60e0c0cd837701ea40042a88b4102d904fe0d380b913ae06944d6833710fe058c4f780f50aa21b4206dc10101b6069c05c89d7034a26b419b81ab11a6066c06c8105027e061444f816b0c761adc4e48bcf06160dc20c2c1a7035602e446980db034a26b40d4891707060ddc1e4811b02db0b044e6413f834e06ac05c88d301b603643909065020a275c0d289ad066e06a448b81630c9204fc44f83c9023604740c289cd13d61b3c33580f4827f04040d380b913ae06944d68337033605ac0b68371061604fa0b6c1a7017221fc0b181a50dc62f3c07a86a90cba169a0b5c1a9034e02e448b82d3027f18ec4e4410181b6069c05c89d702c606944d681470356234c37581010a4e148c41889e9023204fc35a816b032605b406c41938352069c48b81ab11a603ec01b89e1170a06461d18cee82db04640d380b913ae1bac188872316761afa0b5c13f0d6a06940d38163023202e44d6818318b504fe0d381a5017226b40d588d3027e279c0b5809d0c16271a0b5c0b9034e04fc4f386eb0202148c4f481a502c6149c418856713ae0c4437280db135a0cdc0d489170356234c43f819b16822734330889f05b61c141b884f90ea203640c88033006e04744f089eb078222b209fc1a701721bac080852313d206940b185271062159c4eb83110dca036c4d683370352245c0d588d310fe066c04f8b41139a198444f82db0e0a13e406c80d7006e01cc44c89e082031bac08081198d16161c1bb81a5034e058c37580b913ae1a4407a86df0b6221fc0cb4101834e02e44eb83110dca036c0d289ad066e06a448b887f02c6066c361884b109a20b416682db05a6273444f89c90cc203d42a8871309ae28fa06dc1a70172275c0d289ad066e06a448b81ab11a621fc0b18595033615e42b7845508b61144418897b13ce17ac2f386eb1382036c361884d105a0b5c16682db1376273444f85d50bf6196a06dc163034a069c34885ff01e902e60b181a5017224b409f816b02da04041ad82f921c2227c26d80db0dd6433c08c88470d8204c40b180b9027e06940d588df125a05ac0b6810106b60be406d90cf0dd6046442590d5145e21245f58335141e0ccc50c8033006a28140ea85bd0bae22bc4bd40db82c602e4496813f02d605b408090e1113e136c0d281a7067203d419a8a0f066628640d588df061e066c300897b08b6036c3dc85ed146a01e429481931036041438980d70876182c51b41938356069446f817588b6438a06dc45b00ee08b43b9906f020a204c06d8427006600d42de81d5140905b60d581a502c602e409f88df034e1ba4372897b1482179c2f48a35012a01e45e4416b835606940b180b9027e237c1348275141e25ec30081ab034a058c05c813f11be09d44bd81a704de1ee42f58a350bd2433c375830f070a046442582cf02e904060d28163017204fc444830f125a066c0d381010ada134426b84db147628e444f865f21b603d441690cb0c7228aa080c1a502c602e409f8889125a069c08082cd05b60b4c50c889f1422198407a863b0dd6433c515811910962104832816b0a9228ec33388f721be25ea0b5c1ab034a058c05c813f11be066c389845b0d9e25ec32488f6820306ac0d28163017204fc46f830f125a16540cd81a70b321c14416879f06e22fac426903704e24354517810102d605b43d390cf0a52149441881311472179c01983a312f6100c2de8a1282db058c05c813f034a06ac46f830f0ace18644bd816d0dd61b0c1c285ff0c0218cc51b416d835606940b180b9027e237c0d385e903261ee20b5c19b01720c3c3cf81010e0a2fac27c81ab034a058c09f88df034e035c03b80790f7220c42f590e312f504060d581a502c602e409f88df061e069c22a845b106225ec2f587b900ee2f8205cc163070606ac0d2819b034e0ddc0d4889b144a25f4479816b01720cf444f86e709b61adc4f780f5068615440808b6f02da2d9c30185fb1602065c134809d0e0a2d043bc88690492)) (q (ReplayFast.packedGroup 6 0xb66125888c859f004c3c942cd8b5640ca15fc5ab14850ade016872a842b008c250907c842708541c0821284eb08ec4414273803623ea134c8670ef5098e2d58aaa848718ac81d41f78c5630e20eac25720cd06f62da8bfa832716cc1f641918b5a23720c3c35720e905762dd815c830b11b45dd416d87b205ae61a85cc82c72f142548a80828b13c4251848682870f841cf4141835e0f640e887651f721efc3c487ff0776101c1cc412f83be07840fc81f7207904661c8816c81f7187c2ee40f5892a120c06ac00720f9034e28a857f0a2502e625883bc811b06940d38163011a034c0a2814b01f603d406a80b90ace15a42a089a7023226cc18886c310922fac0d381ab034a23342ff90e3135d04660d281a702c603ec07a808d01a6052c0a280d5017215044d3860510ee29144f740d5834a069c0a2814b10ee1a2c4f740b9834a069c0b180fb01ea02e404680d3028a06a40a5890309b606ac46686e7033604641ac8335133a04bc06a89b30d86212c389845b0c0226ba06ac0b90dce058c04680d3028a052c0d281a9034e240c26d811906b203ec07a8335133a04bc06a877506ba06ac466819b028626940a381410f71051e03d822c828717b4111412f834a069c43b851d0a3226cc4d486070c3504660d281a702c602e404680d3028a06a40a5890309b606ac46686e70232207409787b9061a09bc06a856f0a3a146c4d989a50bce18644d740d5909a06940cd81a70afa1b0c06a89b2825f069c0d581a5119a066c097857d08aa116c4d285eb135d04be0d281a70285046605c8163011a034c0a281a50352069c0a5890305b606ac46686e7033604bc3dc81190287147428d89b30bda269208cc163034e069404680d30296066c05c86e7028a06ac46681a912060b6c09787b909b604644d981418bd21fec4d7412f861a09bc41641198172058c04680d3028a06940d481a70296240c16d84db03562334373819b06221b0c416884b04ea09bc38989af0f7211542f589a481f702e40b1808d01a605140d281a9034e052c48182db09b606ac46686e703361a742a1833901f626cc28e83110d86212c4268713105a115422d826f134a26bc2f587b881f7034c19c808d0a861a7405c8163028a06940d481a70296240c16d81ab119a1b9c0cd80fb0a3626942f385ed135e1ee413a830d178103ee0b1808d01a605140a580d50672150c34e80b9034a06a40d3890309b61b9c1c1819b06ee1e8c83286cf0c92193416089a081ab069c0d581a5119a115422d89a50bce26ba069c0b90dce02340b181ab034a066c0d3890f09b60b6c35b80d30282147c46c888113de03d42a18119011a06940d381630d6e034c0a0888113de03d42a181ab11b2147c05c890f09b61b9c07d819b143a035422a87130a0613fc202840b10663424510867b0c520c6c2d383c319fd0356046816301a605040d281a70d6e22044f780f50a8606ac46c81430a3e02e448782db09b61b9c50f80d5025e06940d588d90336289c22d8a1a827f04c4080c4930fee1cda06ac1a5143e28740d588d909b61b9c07d85950b3200cc01a89ff0e062e14080813f080620ac1d187f70926288a069c6b702c6023448780fb035606940d388d113460524069803713a2035428d851909ee274c5c2819113a903560468163034a069c4d180fb0356234448780d302921c0c01b80350d6e21ec4f780f50686151405c82db09b61b9c0cd80d5027e20cc41a8713105a115422d89d313b217ac2f389c0827f203416d84db0dce066c33e87fb0b9503560d381ab11a2058c046890f01a600dc4e88035136e06944d186b710f627bc07a83430a8a02e426d86e7033609d4137826901aa27644de89c30f461c4c2eb85e905b2212c4ee8317028d034e0d281a702c61adc43d89ef01ea02344d185450356234405c890f05b6136c373819b02d606144ec80d306c609bc4de85eb0bd2274c3d289dc81a7069c0cd890f035623440d289a30a8a06144ec834301a6115409f88f113a5061613a845b01a505ae0b186b7011a13dc27981731a11051e0468163029202e448782db01f60e0c1c38033042e075438181c910d21e1408d828f056d034e069857d0e22036209fc1ab034e23440cd856f08aa274c2f585e713822774416884d0d8504be2f587b9063201dc3874101834a06ac46c819b0b7a175c0804119806e116450d41018e72289a05cc08d02c602e40a081a5028a28a4440851f034e1adc4f789cb01ea27742a1868f063a1b14420906502020d7436841018172058c04681450282069451489cb13ba0c7428f86c510922fac4209065034e1adc44089ef01ea1a3c2a18119035623642ca8383025e0d6c36786490d1216f42ea8101084e289a097c0b902c602340a28141034a28a44e589dd063a147c362884d1096069c35b888113de03d43718119033620b4097833f10d104be0d28881035224940d588d90b2a0e0c86a8a1d0bb21a24332865a823302340b180b9028206940a28a29110206a449281ab11b2147c1c1819b034e0ddc4ff82d704e600d435b89ef139603d44ee86e30d1e0c743628bfd109a20b419f886919520af2080c45b08b2289c2e98a1c817302340b186bd0171036e39280d881a30b5c09840b9834a069c4ed814b136102360b18595070606ac0d380b910fe275c469808d04e609d44dd897b01a2) (ReplayFast.packedGroup 6 0x290e11d900e90b7167c80b885a9483405c7e14a278016001c62a40fd86ee0df407e485b901213fc0388a268fbf216c3ef4a3f8476141251ec4251ba128ee2f28f3c90b706c4381450f8386216c2c7850e947301c44d74a3783620c647e38785216928be0d88342945713fc5ae856690b7070c1bb8007038608dc42d49af836226ba0a8c1b10df61bfc199873f0f060542514c5e51b89277e27e8326800713f40d8800b00060ccc3e889de8f370a4c3cd86428fd31fa42594a2789462e7c1e948a1989e070e00382370476070c43788a0944b16dc511c00f032d0d6e1bb858f06fa0c241ad41438f12050a510c5b7143f003c82a4a1d9a1606da50cc227048a1eaa3bac1e90ee9285627b81b694270ab41588f64942303b40758f028e6703b475d414982922d5a2a2c06d0306277437f418f895a0abc0d690050e3e167c7f6833d04d61ccc38390170ffa0a5c5ab8b4508f219642a280a30d3a063a507c00b0ad229b40ec4a0581d63c2a4ffc50105f624b60368183125a1bfa4f8c0eb1e1127be0758ee093d703ac76e49b7836201b44db485590aa1de412349e981d639e24f3c0eb1dd51236246848b0f4d279633c8a1493c303ac76f49dd8e5e04a24edc0eb1da927660358db893af12b43198c4290b70c24046410790b6041a4eac06f00d6366a4e9c62513a319fc32149cd81d639ea4e5c75d1c2d08e611c900e939303ac776434d81d63b42193c0eb1da507ee33f866c83bf1c1c1e14107864e33f40fd810703be071413b834d05420e320fecbc303fa071482481c2938f03ac6a8408b8362402c04542db85aa095416d408b855a0cf404581d08f4b06bc3d245138196144a4e1c6bb052619120e9c2ad03a5270617d870a937f0bc414849bd835e408a4ddc703103126de381881493670ab453d49b1902a01c438146719f9a19c440149af855a2eba48bc3e117091d7648b875c8887108c1ce4441888611042cd48ed8f121f3c476839c935b03ac76249a981960d0a4d3c7e31347032c00147438e860a42206c789202e10341d049a1835a09aa2eac24b0ba926760958112824b0a4c0b48471022604ac09245d584a617524bec76503a125ee0758ee482a305440908290925b1d040a849178016430412e844502b6032248ac0eb1d95243e110867185e219c2400c4ad108905260a484788ebb002c22290c110020974064834921911c9e0f482ad0e561d743b18fe90f0606dc39382908acf01c42b348fb81d63b1a47cc0eb1cdd23de0f48bac897b10e425e8804882712ac135859f0f7e405c35e841308f11fee07687fa91e73a140778e6a91e30c1411248dd81d639aa46cc0ed1d25234e0758e6c91a303ac73848af81d63bca456c07109fe0cca455c0eb1dad227e208847891370bc4650488d886a0322441cff305212206255880890f703b40758eda80cb10e403248698252052c148486781da3ae241ac0eb106920c6076883090bb03ac73b484d81da3a12425c25d1f9920e6388875f082e2bea3afc75f0cf520de48a8fd8906b03b478048338e0e4282418c0eb1ce920ae2b18194903b10d45da481b81da3e0240cc2ad102b1d943c29092902703ac76647fb81d63b9a3f6c71d01591d0e0a887430f091f7e3c2828e8ec312c41588c88815702ac3b08fb48f731d947da43c9835e0f2438f47afa14e075a373c3db0dcd1e96036826a8f3719e42e647938e061dee0f487590eca1dd60db84f70b850d561aa83088e5707a4395475183c20b7c0ee473d94fa2d5a39cc0dd011d1cd636a860e8e570ab40e8472585720782391c0eb1dd11c8615787468e2312ac816867a8dd71d6c3c390b68dd30bc486046e7902a2172367c3d91ac11b161f081f11071145625585148757108c1d546c387b60eea1a1c4ff00e20d0a35fc27b07191af625583be87570f541d546a984ba0882347c4ff0a261f8c239467b89560ef2335c57f0b1212fa333c1e903ce34ba332c1770221198623a84231031197e0478a49012d1976005800707e20182309c2e70c25196e0d381ab011d18f610281da8c6b3ee45d382208c67401c23a46198f821ed4859460b8f820ef2302c01b02fa08f4047420186ea0e041008fe28bff094c0f045dd868a0e322eac38d057217522ecc6d50d61175e01481de8bab080c0ef45d386a606622c6c1a9034e043a2bcc27b01cd15be14881e3054a076a2b6c3db17a115a612b82da8acf13fc20f4551835a149e289871e8a4706b438f875b03ce2d3427b868c87db06bc1f6451f8952211228ec4ad0a2b144c3f188088a2701c400144f983ce2d340e784f7844e0eda279c24306c232d40fb43a387460a3226dc02b07e20f42268c4ff00e23f52236c7d1083d1036206847688b703b426a4459848a3f3222bc071106d115636686a688a342fc38f440b8816103c1a1444f87b23f22201c4fd0bca40521f6c71f055a0f26383874b0787423c7da43a3854a19ca1c2c48901650d9e111836396ee0c221b0c23d204d0d7617d85010c110d6e287808c86b3043c822811686af08cc127822086871f7c23b42c780de0b1a19ec1b10b19042e0d8810a866f1b8c3f6413f89ae04fa19ac1a3089d0cce0d89098863b01bc83d426f805e1eba0a3c26f028d0c6e0d890c4863306b4381431180de2a1a07dc5a901f503d631480f4861f019c64742f984a6319a16dd01b208d))) (q (q (ReplayFast.packedGroup 6 0x23ee0078c0691bb278430444138c12104c448c4ab1072105420b8d02907306c43b38411066520ce41987c0882706c42098609835e1474304897a881b167c206826a8c131dd40d7808b0a3a182458848299ebe12b415889d70c4e1b1c23a82f10fb61acc4108b5a8a2b08ec3a641af819614540d7477581161cce0078b908d3f33ec79a81fd1f4d06be34f81af0116147400587330b6a095c66581d9044a077418288908e6714747a346578c8a18fc1498679051a435c32b46a385e2275a304c6270c111a7e0d7808b0a3a003c5c890530c4e16d43048f5e864f092c50541af8a3a0c9c03881af0e0603f43bd8a431e390c9e045851d00e2003c07e90530b523dea07ec1af1375022e3ba80fd139a1dd407e808b1391063e8308130811703f43ba818f064e1a7c25580cb011627bc35183d910711b963af84170e211a8e07e8775001e27c405e8a22811703f43ba818f064e1a7c00382ad0e66022c40a87bf082a1af20c7c0fd0eea063c51289ee831f1a7c25580fd0eea0ab435189f10b52063a351c3d903d21d1a0c7c77501fa003c2d38625140a1a7c15684ab102a20cc0c787bf1052078c33d865707aa19e42f0469f8a3a03f43ba80eb1dfd18ce25486331fdd1a667418c4b0385097e15d825f03c10f0e37186e50d4503f63ba83c30d3203f447d46998eea0f0c34f8a81144a1a6234fc0fd11b91a6607e89ac87871dd434c89b713ce0f0c51289da87871dd434f88f90956179447c82b50196167c3ff8afb0f7e3ee439183bd03a216a430f83c2936f003c87246998d3e1dd4007869921ca27a425489b7144a234a4dbc2af136e063c419885d03c620a465680fa8d33289434c49e18196104a34cc69f09561dd40078a8121ca2784158869909561dd40658afb13d616a430f810b0b3e19e43df85db0d370f5433d46998d321f6c3f188210f0e196434d82908d3f14743ba8b1f0d3e25ea07ec0eb01f92c7e0758e728d3f14743ba869f177a28960758a248d3f14743ba800f055a0fb440c90170d3243945884699895a11e434f869921b20a42588c0eb1df929b625484748eeb1dd409d8a248ddb0f64376877a8eeb1dd45368afd149204ec07e8e8a8eeb29b45248a8715fa3a9457e8a491d322bf452480cb0eea1f043f187d10f6a0d0c03884ff21662024580c397076a106a3bac7070ee92bf60658514955712ac45647758eb6003c4198775055e3b0405e8ec2950f032c2934733855a1cca536ca490a3a04ec75b8a6d144a3d82536ca490a3a2b4c7bf4a498196179429341fd8b5e07f2513c6250cfe18fa512c00b0f92095c2da8225136207824e1c7830e76270c1474a238b5e289a4e1c9c30d49285675a892d1cb5205e3128816942326dc74849c784aa21944e3435584ba4304432835521cd283e1589088938f04341c589b1868a0c224c9c6cb061103f60e1823b01f9243e38387748f970d0c77e451d88de14722dfcfb91fd21dd20a4c1490e0514762d987cb0196288c001800b121e129c28e8f8b0a2617942df490f8196003c00590530a1e3a923e5ca23000623e40079053139217943e548a1847e0bfc1114813850a039a3e5c0cb13ce0e6c27e84a7139116fe27f87e30fa22efc2df4727921e088a32ec61f0bbd0826320820914d90f0e0f18cc0800716cc1e181b111422aac001419190063f3417882450f95000e40988a1144a000c1e18a110e4e063c41a81e303ce271c0c884db0cba156c5ac48138006204c4508ad30785204e4c981c3102522864d888a10006003c2f28a0e936326c451280030786003c4508a130e960bec507d0531ecd272e4018dce936328940018a0f10f51cce0d8800714921bfa1e1c003144a1ccc1e1884d136216ec2d688d910ce26de0f4818e9363000c51287331062228446c82af136e1d7470848a1944a283a1e1c00311410d361e18fee800716cc001418f831e3fbc1788223044a089c12281b71ff62fba0c7c77f0efa3ee47f48a1517dd052625681488007000c4d889cb095a063c0a5881902931cc480b8148831f26c4001834d139612b40c78819202e06c4381841708f1272e1578a870362002c28789b7001e414c4e54a87801e414c4e681df855e06c42f2900503be1c7a4d8c003144a26c45438ad383622aae03889ba950f000c51289b1150e2a062f283ec936306c4007800b13d2414c761850f8bca216a1a6c5b30006143c54082ad069a12b44d889df902a405c40449b1895a0ab40078815202e11e482989de869b000c512850f15020ab41a681b113612a0646e81b1001e002c42d85e520a63a2a001c5b30005182625682b10d8e2a041788c430c121dfc278882116b61ac2540c00f091b42a41124003891a2a0451281b1001e2aac15884ad0eba414c001835d0a8a390a001c00f15021d7482989ef0bca000c0758e1a955706c44f084a71eda0bec280875d125a3902246ca81144a16cc25388d309fe3a5c2468e98829712b415881b10dfe0ccc39787830252052c6214a87894e2812540ca250b76283a4e0c2b1095a20240c18b42800701bc00144a7801e414a246c5e513810f7e0d8837f135e408c5c2833303d607b417a82f307be129c2464a7f8d8e191253dcc570385143e2d9800f0b4e0e5400381c3047603ac2874a6d89ce1a22524c78316f20dfa287c58f0b32161c32d82230866143c522c6ab0bed) (ReplayFast.packedGroup 6 0x88c13d832d071903ce35f819b133a0054170819f0346067415289ad00520e2407980ed01e20b0446685b900a6077415b84bd09d2067c0ce8999133e0bc41908301133606fc0da8ca5191631746118c9900da14043a146bf802a0b8407586bf07120af235fc19b133a0b840cf81a3033a168c43b885f057a26cc0bc86be933b0054170834f133a413c0cc80eb0ab226b41c485a31366092c1c6817905fe05924d9cfe719e926b617082bc933b0d3c17082bd005a0b024bec303044923f64d5897c91f316ec08341ad835a0f645fb83bb1f8232e420787fe8bbb0b742ee46b38d8e1adc35985570a5a143242ec8211f723f0425482af155e2f1229ac10f022a14d40bf482b8eba0042390c4a90e4120a62d685a68dc3079c37081b882a3096c0a8480b89fe140c7cc42838b6a0a0c30747cb8f963b4c27e8ecc8f97140c831479d93ee12ac79a47958f2a3d9c2818eda8f2b13f427f8ee08f1b14bc288477d97d61e52060c0c110560312393c30b0e4d1de629d817e8eab14ec7e6817e8e7f14ec401817e8e4f0b443ce47258c52002c2418005091d113e0d6844e8dcb18a424a84828d630f74666448f891e41f234fc4990a15195e0358425083d175e27e85e50d41175616e82e30c81123e1d8848f0909118e83e83ad09ba118a287c15f0ab2059205bc293016d13de0bb865e89b708ec39344bd8b72175219bc549066d123603784bc84df18bc13741078052041a11bc021046d110e1c9881e83b316d40ec42cf804e0b3a1efc01910150e2e2d684da84d34274134435d80260374013805e868709745b240d7820a035a179c1e709ee0a441788225044609141138b8d03990a6e2db819684bf06040b3424789e2059a0c5c12703160a32071caab01c5082e01484d483db0e447e941b184ae343a086c38b056e0434016834514ed0546127838c829f0ab439340e384be0d740a882fb00e20e4417480e30296048e47e8f6c81c7054417982f505f60bc427f807101c606c4156814904160d0c37d86f70526122439f872d03da060c0a7812302d226720f6c1b10dee3ee410583df0e560dfc0e981ed03d60a6c12387790f190f7e2468fb285d30e44872425f86ba097c038814b11f1097e23782e904be13fc0a882f10306026409d83df0c5616e412b86d50c1e087c2f486b287bf16e40698197201222221d1c6c70d61097e174825f02a20bc431582f98daa41b212fc0e300da0be40a882f1036213fc61e825f1ec234041ef8803084a37e2174c2e906bb226c0a842e985d205441788071044a088c12281d304763c420e9c1b103a50ba61ae807105d21ba40a8c4ff00e205421aec0e315a63d72174ce3b03d20dfa16ac25d1f9a376a12fcf5d0efa3ea212ac3d5088500b62dc802d04aa0b54392825e843b07a450e4125836201b437f87830e5e12240c18124840f1f6c4404201844e0bc410e418b852604ac08a40e3955621740714125925a062c092828e81c70e8c1ae85af05d200c410083910276022c23782db20a6081c069850f03060be46ca84ff09aa038c7019009019a237a287c50f1cd10be60d889fe840f16bc26d820709460a943aa42db80620b6a103c5af040e175a174c85d05d1081601685af04090ba61ae85af074616f409d81b119f61f2c244807109fe1c0c3ac86570c4e414c3638009001a18fc32290290d3e08041748293071a06e40f182f88caf04ec0d88fab138e0bec50a435d8746195c2d683910362414c37284ad05620d742a281491c8613fc3748a0e8dcb0e442d6905303621b947b6850105f624b4720802f0a1d1b961c885ad20a61b9451c82fb14863d0a372c6e5105125ee122843516c920a62d6877d1b2a136c25188ac8efb0bec51c44f783ce1dfc3be8fb91fd2073427b8b4c8eab06c41ae85451cd1195e1d1897b095a0ac41ae8149056212b47b0862710521b1c244865682930ac40d881490eca1e143aa8fb492f70e8c47ccf5f027623e42448071041626bc14982fb08263eaa47cc1b10f95217625688ac8eeb2d143aad08f18851b9603885268a1f06c428743a380e216ac0d886250cfe0e8c517452783ce0dfa1d1c48913a20a4c456870309461e141d1420b836226ca0e2c20b002e071228ec009001a07f212fc2b704aa097c7f344a7830622220d7c6250ea9022e29381af11f206bc293851d0eea1b94045885d13d20f6425385b511a62f14419c2af1065147629381af0a3a2c7a46ec6c70bed182630f85da8b3b081c2ef4527835e149c304859c8e671b1c399459d8b3a032c0458527035e003c73f8c4511ba3a3482f8ea3095220243f190c504d2382a46ec0710116149c0d7800f0e061dec6038ea08e6709042fb4609988a070a2cec51d035e3a74293c7330b3a182425481b1001613fc40485270fb61f647e08fcb0dca237412b85b5044a0784178909e91bb06bc74a83d903ae101c51647338c120abc2ce84a913bd182630481af0116003c5c88a7a8c13022c00786270b4e1ccc0d7860901151cce007808b035e1ccc3c9cb911d111cce007808b0dca06c40d78b911d7e01c43c946e591f6022a34cc3d902c5081616a8255021a0adc1108305040a3f92304c7330b6a3a5a2cec59d035e147434c459d8a3a06bc3ba8eb50116003c8298c070b6a284475944138c4e29fa0d7c4130c1206bc04588dd0b3a23ec39183d90dc9)) (q (ReplayFast.packedGroup 6 0x6940d381a9119e2434491813d06d1233e0d581a5034e00dc1b488cf027a235a1acc1ab034a21e46658359011a0bc41838c71189628e465948cb86d23f7a1acc0c711961d8c3c18c4b0356069443c8cb319960ab41c181a7051a0a4c464800500160d62465c7b90002312c0d581a510f232cc66582ad173233dc05e8cfb0c161dd23dcc00f07261bec462448586d21ee2063cbd5034a06ac43c8bdf07060ddc15e8be3055a1c345f6825d044a031c1788435090a2f5425184b104862fe2464c1ab034a3ff2463c25d02e123162c3858f07261432461c03f11771c5429b48b7a12e074245ac4a310a922ce43b81ce916306ac0d38013012121de7dc8556859721dc1658cba90ef079c0f78c9e90db02740508a3090d7404c217485b9f820e2242ac9a708f121261b48a78908f18bc1c99050905f20bc3bf4845834a069c0b04729834e06a424b8cbc890b1ca414843a7874e1212420c1e70de606e2400c4a107611ffe27f8c6c8f5f414c1ad479987d241f2305c3690f090d6e2c3835a87ff268c305404d8b2a166402683fe8f2f161c0d281a70b1e003c1c9850b02c11e4625584b11a091df681285008ecf0ab415a8cd48ebf1ff4217473f855a335238fc3bb13461f02386c1ab034a11143cb47038356069c85146378356069431b8b0e8dff10e41dd46fb8b0e06940d3858f02c2057c183850a8def0e0c1be838706ee304c15b8c328de70da43ac46bf835606a413d853707aa3fa47f880628197032c47e46b5819626aa358c0cb0d61147e065851e881b032c20644518196114234fc0cb10b5100e06584028d23032c48b468f819620021cdc0cb0735151606585448cfb032c47b460181961eba2ecc0cb1f8d019606580648ba3032c86245c181961d7a268c0cb09a1167e065868e88af032c22b458d81962bea205c0cb081509ae065826a863b032c18e457f819640522bdc0cb1fad15de06588448ad7032c7ea456581963eea2abc0cb0ded14de06586f28a03032c37d44e981961bfa273c0cb0e3d10be0658fec884f032c858440181963ef21e5c0cb0b3d0e2606587fe86db032c3b3436981961c0a1b2c0cb12590d7e1ed827a865b0e5418bc5990b1e341a17ec62b0bb10b2e0f881ef190d0ade065899485030084151858c84f7032c5c242778c5216542c3863f0906198c26241c5802e0e542ca81ab034e16640d482a3218616340e2805d011603b41fe8003199d0936065902283eb13c4178808c8113405c3e7800b011106fe0cd842f07ce166a0cdc49b093e166a0c4c4e7148d05561ee85cd19460ef20a9c689182e139c24140f787fa100400c83b081e70b2c1458298816b1174055c4330a6e17c2043c4ff09fa3bfa00ec01d069e03cc1b2835f0ad606840cd81a3010e200c112822304ee08fc1c682dd05be02d40aa80ab1176230c00a805b0016009c29a81870276232c34e82fd0da21e6442c40b5869e06840cf81a3116202ae05a80aa810f007407981a1033e068c043823f0482054c07b88b082a70d3c0a9817f0afe065207bc01d069e021c11f821b01e60db41af856b0342067c48480f7037e02640ca83090aca1a2c48d88550da103de0cf81a1003a0d3c04380f310d609040ad80151f8a02ae2e885830331021e00e834f01e60db41b483650342067c0cd8033044202ac0c480b5010e21ac48381bf02b622842ee838d12160b8c16f8919120a06d4115876f0ed207d42e28911009e03da0dfc34f209d021e05a834f010d0626079857306da0da41b281a1033e066c0d18033116222dc0a98323150a177417182df1172231c45a81b504561dbc3b88769109207d418b85c11192231429d85e7002a024c0bf40ab8342067c0d1827b049a22c4043c153209d007607981a1034606744598189050200740d080f3033e06744818323034622cc436819b150a177417182df124224c448e8087123e02ac0d0819d126224842bb857306d206fc499831716aa19f20dfc1a1033a15ec2bb836d06d217a4213892e815717142e08927125e013c02385e902ae334c32340878342067c0ce89030646068c459886d0ae60db41b48365006606d4115876f0ee21da442481f5062e171449989270a76013c023815702fd00760d080f3033e06744818323034622cc1b6836906ca066c152803300e6037406f80871f9a2a142ee891f048a0b7c490801d045a24743b781b50ed2308c0f9806f015506261c481a301e606740d088b30336067c4819021044a24942bb857306d20d944018223037e0b8c16e82df12622474196868b056e24cc1e58188865b06740d089211262067c48185770ae60da41968933062e211c839867d07971704300892e865b0cb429d873f002a03ac0b381150aae1a7a1c4c1a301e606740d088b30336067c4819021044a09ec492857b0aee0db41b489351006088c0df823b05c60b7416f8931124224741c483cb0bd224bc2e08427884e1c3433e43cb833a068416f891d05c624c416e81a3116615dc2b9836906ca24cc3488189194a17140f48641124e330c2d0810d07950e260d0819f033a240c19689250ae60d941af868b056e24cc35a8317219a210409d8790856f06840cf819d12060cb42bd836d06ca0d7c29d85e902fe24bc09d85c1084e1df417e40f3a042066c4ce82e1033e068c0ce80f310ee217c0df8a8505030a0461441bf844a) (ReplayFast.packedGroup 6 0x3042000c04d0356069c178808d000214dc7f48039113601945ff8c27012a214411388b1062101960d581a71836019404680010aae3ee42c3858f0276143431788c507060df41c38377180a302433a8245043e089c33e86368ceb18bc2e1863798b23052032c0750356069c4288225048a019447f8c0e8c37306c60145f78bca13f42b5456d8a060d9223ec4ab10a90c466128b4d17a10b162568854857b06ac0d281a71412266c03c88d484df12c41b6408983062fcc280404d834a069c1379083011209bc1c181a5034e0df41c38377009a000403581610e0603bc04ec08b18250136026809d0d2a232c605409d84de1e5c0d581a7183601d460582ad0562302440b8c18809b09bc044804d054a109423e404d835606941378089084a0af41628075034e06a423e831106d21e141478293009a047c08d88db134a28cc03b901f1412086c0f080050ce901360d581a510f201d40d381a9122624a445f8077024225344c3821b203e411c4ae81db03c202740268029185e15b44bf42bd857a0c463be831088fb140481288cb062333642f2841f034a069c27884fd02c203bc66742bd80ea26bc66285e50ad606940d384f109fa05840778cb6811309bc03a8cc9011232c415e82c5061f0bc44d742c58b0e06940d3858f011a11f40af42bd834a069c000806b02c21c0c606408984ae022213bc5e5110902260d581a510f230b40378cef0bca09bc66485870706163c1bb82770b7600c482382a505820af437d850b19c6023427e82f101123f7a15ec06f01de12e442283d309e210d42bd42778356069443c8c2d00de33bc2f2826f0b0e16642248cdd087209dc67180ef108a13c42bd42778b0e163c23784fd0a1618da137c58706fa163c1bb817b86121444046415d938610ba03ac15d000e01d421180ed189e022c4008c4882bb01d4211826f139e05ec137815d183a0e3c2c385990b1e125462786fb1876143427f808d043618dc22485b30f5d05ee137815d183a0e3c0bd80750846237462d85f70bca09dc24484950c36313c18888a684ef09dc137c26f00e9057635482270072316c2f281ab034a21e4620838306fa0e1c1bb823b187e057462981e90df905761c785a902b909de03a8423139d05ee03a84230b2a161c0d28599000209dc381817b00e230ea13bc06b1801083e00d81ab034e083a0aec5a70c521bec1ad4075861e161c2c782bd18b60b143868c1d00ea1cfc005802f0e520004288850b083e057431487cd05e2169c39d86a50d76126413b473f8e1a232460e4729811a0df41bb800b108a0c22386c2bd00de316c162830f0ad50c4621c85b318950b16278850309fa30ec62780ef10890af61878039183a0af484d843911fe312a15eca43187e0b146248039183a1b1c31387c70fa23fa47e583a10912191414981bb044e1d3415e42c592e60e3c5218c3f00723074313830f0b2a161c1c1837d0b320e1c1bb84f521ca16d42d98c5318ae1a241628c410422312c22481e908720c44538864f153d0c3e2ca83830bca316c31386c7061e0e4c60390e50d123f82187c5e518b600e460e86c7034e06a4627870d1892022c3b38c3f0e7e1224088800900361ca41878c008ecf06ac0d385990b1e214421989fa8e7f1c346248c4f0bca316c01c8c1d0d8e0e843d68fc10e520e443dc8c4b05fa421440247298fea0e0c1be838706ee414c60390e50b6a16cc6298c571882312c0b6c1e902d91c3662785e518b600e460e86c70c4e16541c1838f12e613d487285b318ae1a2462584a90c7e10e41e0c4891fe90d660768728865b109412642bd98760c6c622426f884631240d581a7084a306c600420f81220cb432d415d834a069c0af413d85e21f7a01bc037013f16b404dc39120a500de1c8803702ba16ec02ec5950b0e4154107403780720e0c0d581a506ee06a402e806304de0af401b8be317aa2f7c5e88bf517b60ab40f489fd11c2026c1bf403787060ddc137805d06fa0e1c1ac80371882314c61f877b06d20004036808d060e30ea01bc05d05960e441c18377057a00dc04f8cab027a1d9a04fc38306ee0af41658391013e0ac465f813d8c5616dc2d34037835606a401b409f83560694156813d13fa238404f8a7086b30b2c01c838303560ddc0d48c27183a0af461582ad006f23a44708037126d09be010903900bb0e0c0d583870352085c108802b002e017201cc039004e232201cc70d0071083e22184c0827b0e0c0d581a506ee06a415682bd126e27f4470811d006e29d41e088e8818f0da43bd40c380d60da201cc039172201d600688c88073031c1ac81ab034a21e42ca8587098a00e43b2878500ea030c3b38cab056232fa061c0750356069443c86e907060ddc16280c305223352061c1ab035212c462188eb12ee32ac01a81d080eb06ac0d2887918ae310403a8fb5048a08945d48c4480eb06ac0d28879119d00e60d581a510f2031c3df826f0e7e0efc1de84350186002c4678383035606940d38387035223044298037007224ac4a0820f06d221440008075027a2114601473f919e12c439f8cbe919f315c62082af188909be3df81ab034a21e41c18377058a09bc0d581a911d625dc01b83bc84df1efc0d581a510f20e0c1bb82c50b0e069c47b87e511ae233c1dd8435018609bc000836891ef42143c88c4e91af30ec2588c7c919f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c37b83ce8a67179421c8310891b13c4246415f8a660d4c0af474187b20e9a39fc3d917891cd62a780e708ce17ca1ccc43900de0e641d847298b2241aa392c06f06d112e603380cd0fda155a243c007000a16dc25c848709060f4c85e85550a5a41c404e470d84da0c4c1b8445d864605643bc4259863e09621c0c55508ba027213cc27907020dd409042818ab60a020c5c72f0f06062a118c23120a11c261c8882883f716ac0fd4703934e11d237ec5b10e691bee58b8b4f07d21bde2ad867480a301240288c428ddf1794281856a8d9f008481c46bf847640e41118221038e21bc13c85328d4b0abc5cc469782a205c234ac2eb042d19f63a68a1902e119d601183ad20fa11740cd4663871e3fda32ec06100b611ac1fe465b803605dc40881ed201a058231bc4a318c20e7a0b2c43917ed04266688509060e04240b246138446088418182ff0c25186e0f481b88c27092c046432989323342088c3290221180e30981108bbf17942c6432589c604420bfc069120213a20abc3250a7605fc00a81568bbb0c7c4d841c5805207122edc5b301fd0dbe26f809c823f0d1408f436b864a023206dccd706d60dbc06d45cf8b46177c2ed82790b370bb40464599860a0232059c629093202ca2cac4d3072e213a2c9c3f720f9163e037857a8b0f0bbc27790428ad3012c276453f836a417229ac213042e09fc8074533863e0d1c046451d884a2fda08ec257044a16d40ec8345023913ce30f860c898f002c00281b9073e0a4c82044c190b62f1213ac49504e912f67ee842e892316a432e448f855e39fa23fcd5d0d9e356a079c30b01e5118e2318d751aee0f646bd44638a660f741f08f6e88833a4474b84a91d2510ce551852115290f7e27e8cc6874f216c1dd43a587123f04228840907750e662118564871b0b4c09843878a7e11c426584910fdd0e0e0f78bd8800303b4011800086fb3ed453e812886ef182483c8b6483ff07fc101808c86cb11741adc3f307590d663148001892a000218bc37b05ca14d2188c4fd0af50b2e1ec839884ef01bc21c82768003000424142bd8012169a000c001091d0546000815085030004231419b8002066a0dfc001037d09d6000872484b300042ee4231800214720fec00103f9086e0008568838700040e141c5800212f20d5c001088106a600084f2825f000409741a5800208c20bdc00104e9052e00084c6824b000412c412180023f9a08fc0011fc904760008a06808b000402241198002424204ec0010b350236000838c8113179427e869680ef2d5c1d28b4480eb3f2c21340018112000202ec439213500e6189882c806f16b45bf40018b0e0df42c7837702f6000401b801f00ed00de0008359038a01742448037023a01d401c8cfb19e231c4256859e8073047403a87910aae13a47e0901308ea201401c8c3280bb01d408e85950b0e00dc262809d00ba02341788039212a04643c8855702423f04402411980ea00dc08e8cfb199633c46388c2f024a275a02ec62f08fd00de000802300020df41bb809d011a0c2402e83e9006d01761be8377013a023418481a9000206ac1ef811d07060b041c78387023e40e410b85bb0062411c08c805d07a6086c30186ab0be1048608e8075185630dc610814b1865047e1bb811d07060b040d4800103560f7c2ca8587070e086409085bb023d04860d4800103560f7c1c1838704320ddc08e82c10b2a161c2c9811f834a047c1ac84c0823f047c090409d813a000208fc11f00e906961658bf517b607a45ef412180ea06940d486ee823f0a04090811f20950a0603a81a50352250408d8a02841f16b457641f5871e2e420e2c0392129069e42d86bc829b0e3c384411d80020e3c08e8b9106b504761ac8000815b001c1d3409d8b0e163c1ac850c80ef10c403b408980020d6407586fa809b0f6413d40018b1e1664000804d086501e60758fd0809b000400d83170cb50006026907f0002013404e8039185a089c34a8c0d00ea161c0d581a50b3231b40c1807911b60adc5f38089011a28d410d87ff141a338c43680ed1fa21122044c001199231b4026809d007230b403c8695181a0c6c3e88227056e2f9c03585870b1e13c4286841b01da10e47e88cdc80f301d4000804d007230b463681830d2a30340358587035606942c785570e3a022403c885f015a101421c88df19ba14342d9881e811301d42748741011102760008695181a0534000804d00ea00e43a68c2d030631b203bc1ab034e0242032c4ab06d900060d581a70002019430d8065009a0e0c0d281a706fa0e1c1bb80770fca1c0c04e4077834a069c03b4065809a06940d3806501d601de3f286fa80cb0004026803918421094035807300ee089c15b8bd700ca1afc62f407780ea013401c8c2113461ed4212814d00ee047418e8c71073a0f5401b414d838a0af203bc1a70352244c0d581a9129a01dc45f4089830605340fa8088812b089c46e4001809a025400041c5835606940d381c5134a01dc46d41c5835606940d3807d00f6233204ac627007201a403985950706109446e822700ca1b1c2f7809501da126422184830c7e173c3318688812b00e403a813b0b0e163c286808d05e2025407184ff06ca30aa04acc9b0dee1afc5f8406585020714076808b0dee2fc2000c04d0072000403a820f17fe0d9427884ff02e6) (ReplayFast.packedGroup 6 0x124a03ec03b09b2034201cc63b0c7201ec01d84d905ae068401c807d15f22bdc5798af501431b8c22980a080fb00ec26c82d7034218e40da847f00c62c2c58a8b0d08a6153409886e3062606d439b82710d8241bc38687ef045e0ce428d852900e62bfc589845d1389018e10b8063062606d40c2873720de036c117403989b2068401c407b807613640d0826d04ce00e655f8abb157a2adc560818508a614842528228803b085c00e826d04ce251200ec6390c76085c00e896112aa258c4ae894512be134c16886e308a60e5c290854d107a035c3ea833f067201f44ab895912120b8c542401d8c7218ec10b801d01ca2f7403d81b5129a00e44a8407b92d601ec4b340e5859211fc1f083db1e6501ee22983970592035c01c81b512da25a4371854d0faa01cc03d80e9117100e64a9894f0dc61534422401d8c7218ec10b8063003a251c4a6895112a6253c168845309a60e5c29086e30682153406b87d50f4e01cc18a830b01ca241c4a4802702ad007631c863b042e00744b5896d12ce25a41cb86e308a6153401c87d501af324465781e919c900e606d8062803b085c1688313036a20a40e580d70072263c00e897481af072c0da831305a2085c4c48971003b1b8c1a0801d045500e6269821708a60e5c2908c911e4e324c01c8979131a0b8c1da8c17132100e61a088510f4e14f42a6898b09c2131201ac8530b6218ec13e85e9038203dc31c85e70b6a16cc2fe85f90bf604fc10b86bb0cf200d401980d705a2054c01c895b1296260c4c2898112fe0c4c0da85210a9a112c0f98c85003a06720f9c3410dc6085c0c787a70ed213240f98ce1033b072c4b7415384da099c55c40398342085c31d86390066035c168803917022b545c18b03030a0c4c360818e8073068410b863b0c7200cc06b82d1033a06143608039160a2e2456b8313031d00e60c284a50a42135c0d0844b007208a4584403989ae068416880390452054c56d42298dc615342be419d80c62b6411480db80e603940138ab48073068425280db030a2e2c56c83410071061626b838c81b715d41c640d7964a25945938b231642135c0d082d70dc6112c050c54d0a42286a01ac035164a25945788b2715862c8c59084d703420b5c13383410dc6112c2a685210f4e1c4c18688570da2101420386f1080100d630b80d7030a00d4136819c806b2b644718adb15722b5c56a84d7006a0284225854d0a42036a0cec1b5033a358c6b08d5d0b8e20343df80b91a6d06760d0819c8593356c79581ef1e1d06160c2854f00e60264164826d04510b260d082d115b22b6c55c8ad715aa135c37183410896153429087ef0da61fc436087d7025a10f4203824990b602e2114c2d1062606d411787730ee208a45c48b8308121eba114c1a10dc61c141a08b0716062c1426b85210896153438940d785a2256c4a58985130225fc1338341062606d437180d7117a06142a78073013208bc3b5906f0eee1e7c12483831939035e225826705a2068c050807b01ae1c320cec2d1006a23d447288e30dc60d04189853e831f1b8c1a083c682a70b5c18981b5031d04fe31085b1042e18e442980f709de217c31d85a10c2e17ec2f385e90bf217f42d985b50752070409f85890b0213840ce822915262a9c49f8a5d14d2294455184530dc60d042a4826505a60c4c416833710a2216453987ff0da20b8c345850b0a2203bc0a94229842e18e40ce885f0c7619e41148a6514b224ec5488a4d15322a541698265089a0c4c371834110a20cdc1e3852514de1b044dc82e305ee0cc4500834f011908a62298521059208a45548a5314be29ac54d86e30682153440f42298a42114c19d8229076a293c5508a5b14ce0c4c13282d310a108a61cb8f8f1e4e3e447a88cdf0b92203c3ad870704510cee2a38549154108a6290839708a61f543f881b70f8a06e4189822907c62cfc5cc42c98a420e5c229893d12861534371884e833b068449e893f127625041cb83b519b504fe10b863910be18ec3448ce105921b2404e84eb08a604fc19d819d034215cc48e8937127e250c2af83970ca2250209fc6e30ae22a9c4a18397027e337c1ee8ce68677114c29e885f0b2a14f419d8aa714ba29a4528831304ca10cc3d3485f89a6136449f44338a421ffc5398553066e10ca275c53d06762a4c5328a5912762a445268a6f1532134c0d0844d04ca0c4c19b86e30f4e2a542a987fe81ef18e427585e70b6603da429c63b050e17a42da821089df13bc2f38a8889df16c410b89390c722a3426b81a10c7614842fd85e90bf217f4429421789de0bbc344421185da085c641821090a7292c5458a8f14ae298c49c854d08961b8c1a0881f84ca0b4c40f48518dc60d042a487a68677295419f833b14c1211622985958a42165241ec313036a27b23eac52109a61fc43ea83c484571e7c837822a90533c3c78a83d91e21207e18987a6902f2a9c0e58b4a8c6318c42d347278dc60ce441e87268fff1ffc28d852115491ffe54b8519152519462a486e3067e194467586d28fdb137c27086088fcb01ac2b547df872643921d1c627074513ce2d484f28f7305dc5c947af880e09aa3cbc629000118de2d08642879f0f6431b8aac85030f441e7836505011e4601886fa8efb18bc00040ad892a18a41d480ad20f91d9e20383888623179418846f78056)) (q (ReplayFast.packedGroup 6 0x6bc2f0862304b20c7c172866f0dae02322aec2d109e619e4329455b87b2163454185e50912054c76944eb9b6e42b46a343f9886a13aa1fac3f907e9153e4da88548a9b0abc72a45478bca13f43f24543856a028a29fcced03a114f621c8e248a7712244d44039852600e2287c5610a1d0efe2da87e680ef12b40058fc10e5a3ee41df843500ed01fe066807e8a733fa427cc70709f112ee6b68d8b03d2357a240c023092e0ec21d6c0070759119e233857888cb125423243f787ee19d2232c0ed09010ff623283fc845712ec11543f587ea027229ac3e9042914a600d81ec8a4b109c3f984011ffe0f2c80b84b50eb613f47e184a91bb62d4468b833b03e20a4c2e686790c96191c35d86a08a37009435f44ef8aee2acc26043eb847620ea1b1c62d00010b261f5821482fb05f41b1419d833a0b2427781f11ea9143e3348c8c8a1312240c544eb8dea265c27544f780ea0e72277c1e7059113ae0f785ca89c7079c0dc4337866e0544341820d01f50cde87386db0dba41e419b808d05da1242270c27f0b35137e33d8ab320b11376254880489af3d6427e8f52899f01c40378d968993158436f44c7882e11da25ac5e509cd1276392876489270cec3a48a9c82ab07c40aa448d80520472243c7ad03ae1d9c0d64485811a05445054471887201bc38f446b882a0eea22fc4a3016511765e6901d07a5114e21c84ce8897008c24b83988883128c246443f895604a221ec06f08720f6c38f443388e2106a209c5370aae3fa47dc84f8880b1d643b284f886fb1bcc5a6436b803613da1a3c34706d507fe1c8908681cf014c17580e70b22410a053c4df097d02960ff8cf48147028c1be812919121cbc05384e88147028c3e083bf0152029424240a38e0e42fc0518fb487c716ec1854113804612844e78113022a191c07584310ef10f361578814869b0abc1a643c7917601021e2c0711c350e9e2f2826a871b138c167438789fe140c7c2438386760c643ac43818eb6243a1bbc0dd0c0904be0c7812e86a713f4133434f822a044c07585388313062408b416b87ba07bc3fa816a868308941b081248673008c5ca4161804603ac0bb833902c2160c2b18b63079a00dc826433f80d610943484139853e04e2165c3d9059631ac1de433b83e206e219cc0eb0cb5057e1ba815e866f168c1bb43318d66054a01ac50900690cae03886ee864b0bb429a430d805e20aa0dfc01b037d06a61ab81a886170fac37b411d8f92047217bc0eb0f710b8e2d487ec81a3006c06841fb8c4a07ea16bc01711f10a0e00785a68497092c14142d18b521822083c017020d047e2da811e81d3111407442b98c5a121a144c52f07010a1e2d79068850319fc312863f0656274a13ec6730aba19ba02bc46b00ae204a138c4ab0b1907760058007014316b4050411f8016076412b850503ba1d4408f82248427086410982df208d09b62ad855d0c29099e435847884c3156c2ae860c845f1374192422b896a0272114c49d02a5085e3638640842311041088f5f09563d92108c4ad09623d6a0f9cebb055e3a7a0e5c7e90f45068628c8386833b0b246bf81e91ad1063e15d82b9011906263018482830b273c59e845f0335055e2448ff882130e4c749810908063a640ab8e6d071e3a3c05f8da902b301ac196415782120e4c4d48e92821312240848e6d150e179474c8153a052104c14f813f82a2089450585988213122408485e51d3240a4209829f0d2d042621384e71fd21e1c0848da9026301ac135410989120ebc14982a31d1a42dc73e40f787ba0e9a074c02f1861030601380dd0181039603584250ac9036e001801081af00c42dd81dc81a305dc04740bb8e2a3fa47e580410256131a050c3e9050101f636385f0806b0e4c084830702e200440b380bb006900e638c8fcb01060e840b490b8806b0d4c80c401d8c7600740078009031200741c780090c760034007839107fa00e431c803500be161c08a4035807200741c8838f07fa00340048289006a085c32e843f109603a201ac289014201f400e85a50b461a0436d8035068a0d1c33b855b0c29028600e8009013a14ec31c800f0c76045a03ec5e9044501ee28386b8807317a431d801d001a168c176828704221a2401a826100720782031c00f0a1d00e6171863b050e00d42f482bb042100d6365808c803b18c42d8863b0c72214c07b813f04fa17ec2f385e90bf217f42d985b50752070401a801d03420b5c26c803b0072018c03d8ac515962b240508ac680f718ec31c807b00760b5c26c81a10c7218ec10b811302621cdc36084a50fa61fdc03e8ae301a22baa03ec18f061601f406b8acd159e114c290822881af1b8c06b8add08a614841e287ef00e6150c22e8ae681af0cc422682290a4214640728ae080fb0cc456f8ae515a2114c114851b01ca2ba2031c0390c7618e403d803b09b20b5c0d0807d036a0c4c414847f00c6035c67c818e81af18e440b82e30d9602341a2821e80fb00ec26c82d70c7218ec10b807d16562cdc59884530682153437181a1022604c419882710d820dc43f7830d0a362c740728b3480fb136416b81a10c7218ec10b807d0e6e1b0425287d30fee044c19880d7031e0c3406d8b29163211341148519165a03960ac875481b71b8c2298521078a08a43f780731636150c22e8b3281af2cbc068c3970a42) (ReplayFast.packedGroup 6 0x12240d783d505261ecc0f180fa815b01f41c9887080fb01f418580ad0d663b6c14c8ee10f2a3b1476f8edd0bca15fc2448023042a0ec41ea842308621f9429240ad86163b7c03e80ad1db625cc77085e506721a2476c433987d217942178403202612241f880050f3102b6185807d1dbe110c19c8ed91dc217941e587bf015a0f543344339867201f2185c07d05320c2c3cb83fa88db12242bf43fb9e063c2c27e85e52176108c2188dc300d642fc236430b853201f431185c907f60c2c1a184fd0bca08541ea862103d212d4213842f0e0e1fcc80981d10b9a193c7e14621842a0f5477d87111ced0d0e7768eff1e120abc254885d03d214fc3ed889f07110c2e18583431aa635543608d4a86870d0c2f2862107c50d0e7768f09055e0d0c1f143fb8a6a0fec36884a90ca51b462f283528ca71b443298d4e8da3179410a83d507c613041578ee487f73bfc36883fb1aa91b4677681e70e421b261ea82148d5717dc57784028ca71aac5a445398f6e14e43e044f9896a1d6c27c45c980fa0a6431185c90d66194a360c5e503d21172359c79700f91a860958717008117263cb8f051dce17942e483fb1aa102b624a80ad01ea0ea42a9878c8c470a6403e8ed30bca188c3508ecf1d8e1acc6a386c106163b2a360c4a910ba1f6c7e146b3855e07bc37c46a19da613f476385351d96114c3d486e91c31188e03e8ecd071e1f9a2aec06b10ee31ca14cc97300f906463ed889e80fb01f40c88ef51dee3b2476b862305321acc77942999dee3bd42f284b5085e1c1c80982991a9a1a842ae8eee8533079c14c46b383d21a4625a8707053331bc738419180fa188c0c882991dfa3c2c2f289e11cf10aa617889c285333c2c27e85e501160f2c3e786571b86006c39281ed1c49064603e862308de022c0c88ee10f2a179430b8ed907961f3c32b8db9003607b470d806f058a39b20c8c19100fa188c14c82a90d2212d430b87071df607a4356cc6f1ce51aae24484028d233c2477f81e907b21c8477642a98552179421790130c2e3f0c2568e728c2f1794344455d89523f0a154ceff05523bb44488e7a855312a41c484c11f8220841ea855c8533064403e862305521a442f284fd07961f3c32b842f202612d438384270fe63f2c7f4839101160a64355802b07e20f541ce84230c2e13546e0461783d206dc2e582270c2e17ca14ccfe905310fc61f883d08d57354c0f48c6f1a691a4678481e901163bb415786f90d220d0e15786a50ce21d940618a288567109403588ec85530d0c2f2842f20261a8427e83cb0f9e195c25a8707084e3fa414c8d131a962eac401429983ce0f8c2718b4d18e61a3415482b306260a641328c6918ca416a350c38b07e3128c7e143438686389c0378eed055e14dc2ab86711fd23ee405a83f118e502d630f81e7169a073c1138245156202d45b24343888a0d0a348cfd11aa9064603e862308de3b143e581908d1312a41a941919da617941e587cf0cae36dc0c88ec68c47188c07c8f028ceb0f641d286008c47188c07c8eda8cd302e47364661872642b43068db884ab124412a8ab08ca32e9c7e6462380fa188c32846539e023c140f484b50e0e31bc73a46518ca2194c2f28f091dda07a41578e7b06fe196e338806b1451194e1c48fb90c42139c3c385f91cee1dd477446519da6179476382af0ce204c46db462380fa18fc78285e5096a1c1c1c488211cea0ad431140e587961f3c710843900ba0394211864b9b7e0904558463f872618ee3148c5887e335540f183f08c730abc311416d8fea3ba40b68ee48c6710940eb4631844e06ea311cfb503a209140f190e701f61b3433c86548c430abc15a8e6e82cb10940b2460d884a1f9463b87448c131094035804c8c0b110c76d407d858601f477a84431e06180e2c8840d881a102c126841710c501f604d807d1dae3b643018edd0886165476d460388863b6c254861f02a61b1c24486610bdd01f603e86050ab6182430181530bf612243768ee88c0711bc313815306620bc4301455b9d923b3c76584a90ab5181603e86050c133bbc2fd8ee28c0b11bc3138153066212241788603095217ec54183d50c0a0e843d68fc110421576626855c8c0b108c21287331b75180e2448ee513ae39ca04ac423012917ee237862702a60cc424482f10c6501f62fd807d0c06414c0a9839309123be478081e902820abc773460388863b3203ec5fb08863b9c829815309120abc301889507421eb47dc861f18e601f40f1824111321242301c423084a1ccc6df45fb88863bc22fcc1e90df1179e30f86ad0d56404487345e18482291440145c983ce117615786f887c7079c37c424b84ae143a06bc2570b6a00c41f1845d01ae084e12582128a1f439c2878b648b8f12840a945c187ba17022cdc5610891165634c85918912054a1a7c34f107513b6151900f042a13b41a74575852615d482c44ef895213ba2c3c6dd0cdd160e273842720061d6c3f984890f3606e21f8c3f109210166151900f042a01641a745818db6439a1fdc3fb042915f61c780bc8af30f545e2434f804a12841a788ee82ab12a40aa45758912274a2b9c39318b115c61ed839e8acb05544f284928a6303b42c245118a6214422b1cfc11f720ef463a81d08abf216c4fc40f98c5203e219cc3e9067109662d584430c561b1c33f82cd0662))) (q (q (ReplayFast.packedGroup 6 0xdd62d98ee486a33b3476385b10b6a16cc7688ec51d9621743ed859114d90d160a082c1005a3c042c38ee90b6216cc78385fb1df509c6178833084170f040a942038b42404c3fc4141805a16c4016821f06a2080c0a0820b0b4209c2105c375068a03b41054375868a11bc2dd844f0a3d0d162f285b51dc10b2e2da8ed6841716841a28ed906ea16843068dbd0b46082a0a0c3510406087c160802d0b4214f400081411e163bf477a85e50ce905060f481410d223bda0a0c1e90b4205b415785f90bca3bfc1ec81410e8e128c1c24203805a14cc016821f1da616cc7658ed106a2168c2d082030bca11bc165858d096223ca165c5e50e820f2c1c484390f7e1e240b58e19059613aa29ec5b300590d46160802d0b4214f41a8459583ce31ba29ec21f05823c242f28ecf08de00b42d085b10b6a3c1c76e88350a7909c62da8270890f10542078bf68417082c6a7444f889e3524015887b0b4616843068bb11b7105b67758ee502da121a2c3c5b51db914f677482af071218347dc86511b8114ce2da8ec48a3f16842dd8270890716d42d98ed8889f16841bac3e103e2160a1a8c0011de50d161ec85a10796113c3df84890dfe120c2518a9d0b6a35243308e1a8597109416542c18b5200b2138c0011dad087e24c815284070004764407d90b61b0a016c07d005a0e3c0cb41d989fa163a03ec271005a01f428f825706ea33d4014801904060764160834506a2087c30785eb100114964f4814c86eb095c10cc865044a0c241b98375068a08640ed40d78062035c0ec451f80fa09c4236c25716ca439c63f8ca0858f1efc3e782c6877f12a418e4355863a38721a9c2b106790ce625583528617128410a89cf07aa108c86e425189522152102cb7d079504362568fc2810f268c3e085371f960f64859826a805b01f4016811d001a065a016c07d005a021c12882051dea12a4086831d1c3d081603e820506163c2c2f284fd021a389429e858e861712a430b831d04d2389a102c07d06163bac1028337912239e2102c3371e0e09ac03782051c490cde2c8844e861712a4185831d066e04342ca8e22866f081470e88911c090c2e2c8851e84a3021c016807d1d923b4412886171da5029618080a484a31644254869908ea3b3c3ed82051f82137470c4087805a01f41288eef04e23bfc04385e5171e36f4171c4250fc909c603e811d001a414a128c21b00f901762128227056d00b603e805d04a23bc41388f0105c63be41ec8471005a3882171c2e900b909c61308f05005a3884131c06f074d098631585a7001a40a41938263011a063c2ff425184b201720b2c3d913421c7c203827a80bb01f402e80f91e063bc478081651e023c142f283cb0f7e3bc41288ef907b202e473a42518bca0b6c1258e2082cb026c77c8269171e38840b28dbe837b0e4c1df40e580de268202ec07d037a039407c8ef11e0a179477c83cb0f9e0ce4134805c81cb01f4018839101ca06f60de844304a23bc202ec05d1c41094677c807d040a388421c833904ae0a1c3738d5084971c941e541bd80fa00c41c885a70c3e094412b85e7037a1d4410f823f011903962d3824b03b102b6158884880fb02b40728ee10bca01f4185826100de01ac70d8db904e23b644f08e6c84e3007c1c7830c84c33b8427e85e50bee108c011846d076101f605680e51dc201f413083371dae17941748ed904e239b2130c0ad01ca01f4185846f01a63b745ce8ed91dc2065c27e8e6d0956228c17181ff0c3e098219bc2591db5039603e862b15da0c2c05680e500fa3b5c1748ed907b2054c3638489073e1ec4809833708ed0c2e05683551db503960568edd00fa03941858604853318ac14c905481cb039476b4511871e439225bcfb91f821b540e881cf054a0914121881d0c2902b6056838f032e01f222ac431139d0fee1788454850303b43168023092e17d42418189096e1442116c02f014103ce71383fb1aa903961c79054815b02b414080e51d923bdc7798ee30bca0e247dc872b1ce1039603e862501ca02b414085250a66179427e8427085e3fa4809858703d2186c0db8fc309460c4c0f485e507961f3c32b83891f7218942e186f904ca0a9411686770ede1b343c580f30979161e2f284fd07961f3c32b842f081a3ba46e0848905530aa440145339dda3c240f48e7b055a0dfc32d86f88a4b11bc76987cb1d8e17942bf842f079612243e789c30cae0bc44018db6850302b4072807d0502149477b4281815a0394140807c8a4b17941e58401202e3ffc2018fc30912128c51381fb0d761b342eb42818cfe189420684890502274c14f8151044a17742c38308898f01bc29940e580fa039426344f3855a39c2263c2591de10fee8568dc481cb02b403e80e506aa3c1478085e505d219d477c435584b201f2072c2e904b23c1477c85e506aa039219cc423084a192a12cc3930b2d02b603e80ad0672096415e8ef302a612241c0877b0fc6139c2638368857b18ac2d38a1f05330af414c43f1871216fc21343398c0602b219bc4f105f90c2e31582bd0b4e022c14cd029001a18ac38486d50c3e13cc873825d04b6093c39485cf066e422a12cc6031d9102b603e80ad04b23bc47668f01173a3be40ebc3d907021dec3e087b506d20eec20481d684b301f41c99054815b01f40568ef11d9a19fc0a986c704b2) (ReplayFast.packedGroup 6 0x1f443e084ff08a22c0485940b78682055400484ff0c4e11bc0a983310816122417880b68817189c36383310c820c14343853e87cb14a468f434182aa002403884ff0816105c1a083e4882f00bc20b43e59ede0f94219440b89fe01c4205859105f111ce01786fa868309441a0838f10e22bf475144339d3a0b147be4417829a01c47e884131ae9102e27f86270e12054c2448863084610943998de4876b14e44fc434185323dd217cc863217e102c2bd87e30f6a11cc1da839e83ef0d842cc8340801307dc0aa80eb0011091e255831c82bf07a415686f8808b105c20a9030801300241c781f705960552004c00903ee05540af80450cfa394a022c1f702aa091c2068489008a19f46d2806b0ab5091e0b8874d006a091411387ab1cbd057e00482f902be153400482f903ee05540b882451b3e01ac0e98e0c82bf0be40fb81550c0602fc0b88035048a368c03581d31c21011600d8177075e199417381710e9a057c0224009801207dc0d7c0bf02a906361d78bb9102102c60c0824680130be40fb815500121d3433e8035044e02c46f68dfb00de0df468e8fd1019e37d2058c171048a02c43928765194e36aa058c06f0e9a089c0b88245006a02c40e98daf019f10e4037840d134611c418e87d1072e10ca058c06f0e4a17643b2878505260d3404f81af1bed02be30386b88013019c17c81f702aa268c3f1830702e21d3433e85ef044e00242ad832902a61adc5dc8f948013019c12286b50eca1e141a685570e3a002404f84b708720c742388fb503a602bc05884cd0556033c2a5818c8013019c21280390012301a0d7c6c7035d17be3a6822706f9141e18381711022415c28385d285f317bc0fb815505f219f472542f98be618ac0fb8155060e0be22f9c06f0bde07dc0aa80c71f0e05c4122806f1d4221dc5a245ef83ee055430f80bf02e2096c3a688a10b7e17860a986c7113217ba165c307215205c201ac03518a107de0fb80ed059515e63c28765069a2e4475f42cb8ca207dc16585788bbb10c47e682410bc22bb41d6c5fd0be50b2e1d68071001e0b2c0638e5f115a12a432942cb875a003c2cb82ca875b01c41d685dd00e2003c27f8251018e194e5c88e64875b19d423883d5087201c485f87d10f82003c04584ff0bea137420d8423075a194a165c2cb0e4a1e143b2834d17223eb233ac2cb1f0119a60078b911f0d198639e8c6e8cb7122406a465397223ab2328c8fb03ed15c62518c610ae1193e3df8a9c8c973a846378f868c471c1c3c3834c8c43117c18e41f7843e07da302c393172106b621c81ac8bff12c415a8c888ae718bc2b9454d8532153433845fb83061d82049c357048210c439a8092808f09042188b7b008e024a2fac4391a0513ae0a888f1011912de14c8f9084e316cc015869e83ef04ec2bc859700e207dc72484e90aae1e0c1388e610b6212dc0f482991cbd09c67f782f10b8507de138857900e20ecc2ab831d1f72128c2fa85b10daa090c0fb82a51f6a091437e861508c20074224855505f90b1e16383ca84e315e42cb85f509d6189c13844eb85963eb2138c07109d21e0c09d82710af2165c2fa84eb1f0117d623883d505a31244168827905da40a404681510db2439a14cc5ab053115e62cb80710af2396404f85dd818e397a2bcc5970af2177447f82cb1f4117762ee8f7906361ed43998153084610c424483a11f19177638485e7100514ee00f84310a760ec22bcc5c70af1175e0e481e70975173e31585b715d917260f48c728b87189c19845798af2165c47f8f8c8b7f124427082d08af323fc2bc45a7802a00e601c8536868710942c883428af301c42bc85978a76054a2bccdf30ab710942c8824c87cb18ac855418d831a0f943e1874e87930abc1e4453fa05202340928a0a8a673c9c0718e828a3f02f475d44eb85963922249c7531af5114e1578848889f29b45598bc4807300e42ec43558b6212da1a8c36907990d0e036824c80d301a4063433783a63ae2165c06d018d080e01682c10282055419b85e504060ecc2d18ecd1d9e1f2c165855b08a612a470c83cb0982405c1ea83dd08e6351c244801901aa3f1219bc2031e0a16c476983b306863c2a101c351066e17941a281e90b66080c1c48fb90d590d162d98efa866f16cc77f42cb8b623b42101c5b10b663bf20aac141005a05541a2844f066e022c10183550b8e0b2a1aac08b03d20d5424981910b8e16c477a449383d20e2437c885d055a16c44f443558116171c771420381163b1c76485b10b6a3b4476284a910ba0abc3bf87db1fde29b41788489040603543de8578866f00b40a083450b423b34773833703d20d52227c16d0116171c1c243c187123ee439585b3163d0e162d98eee86a316cc765416d8b663be20aac141005a168c1a2835102da120c19b85b10b6a3b7c2548155063a35243a98e1a866f16d476d416d868a00b4160814106a20f040b68385089e16c419b446b87ba0e043bd87c108d60da219bc1e9066e0646254885d055e064429f444f83d20e2437c885d055a16c473c438582820b04016834506a20f040b681e90b420d562d883851e0505b61d985a31dce16c4775816d09523b8c0aa8d4b00323f141aa4155895216842498155052619e410b43c1868a00b40a0835103d216841ba853d0b623bf41c2cc730ec61e0c138c2711fdd)) (q (ReplayFast.packedGroup 6 0xecc03c837489d317941e5437586ea00b226dc06f00d63672234c0eb02990e1615884ad09d2142438140178592005a0b6c317076605b4016402b890600b200bc0790056032c00b853c805701e401580cb07660b5c27984da85af0e14016402b80f200aa04dc4250bed00ae16b831708d2000c065802b07222ec46dc806b084a0c5c76d83b30bee3b84241809a88d30b5c06580791dad02262f284fd084a11a45db808885af16ec06582d700f200b229cc31704363c4a207c06f00d6368a1f5c29307d5032e16480ca871702140048f388197013c06542719eae0e6c74740db8796109447640cb878a032a00bc3170722005c01580da81970c5c47f80cb070e086c1c5802b04e201c41c890e51f160b14752438b862e3d247c28e490bca1e92065c2e911fe032c10d840f005609c406588ff04360e2c78c8f43076a38d21c5c40f01c6385c20780e309fe01c429c88b5071514e674c87250eca3b0c2e48ec0881f0c5c2078f131c5e3cf429c8e84881f0ba4524840e88a7284c0f98e92881f0c5c001807100560e447318f671f621c94229876518e62ec40da8dfd002a00e2065c31711fe00ac405821b0a9a032c7bb82718bca16cc34f40cb81963cbc7158f0f0a723a02065c2e9019638e472a840f1cad032e2a6807104e217947cf8f59055e19c46f888550196128c0f4838b1f3909c6138854d862e3e647288f711ea63aa429cc071055a0f32052c30504ae0292294c42510c50cee78c8f6b067635ca283c9dd09d1133e1c084b4895f01ac6e5449385620cf44f2810a88d310945a9865688af109419542018eb21e140db82010521111637584e6817707c41f080ba882b182c621440f8bca0bec80243cd83060bec2818742878b005c35f439f80ea0e7a1dac72507990d560358d988287050c1e5433786520f1218bc6290bb50c360758506857306cc2eb40ff8b5e03fa142c2eb062d011e009804684c316bc130425981d619920f5c5ab04b1016602c86ce83a701ac267418981d6415a073c28501cd00260d9800882c703b40c440e9884a1802062c39109a9021647f8162809f16cc1c8830d088a03a412e802f0c2203141108469009e021486341638012058c7948f3103a64304717843917ee10944e541d3860e0554038808682c7002478f8f310012326434581f51e760abc0b18e2f087201bc15784e908a61c7c392831d0f061ff43b284af1fde31cc0f585c50e4e19520b1c077001243041a083071abe05545cc807110ed03060c185fe812b12240b14077801203ac0aa8095011603045698e8103a634dc03b82c91d0501de00484ff00e2094403b41d380122b4c03883690eca1a9403b40c189fe022c03880091cfe3c6c20a82c51e3a2884791409581d6055403880091e3e03f47424077801e1e4a034c39301da1d4a01ac29f0ad100260048329001214e401a8077012a05c4122833700d602fc6fd400980d2055403880350a72025415c806901da00241c980950a7200d40aa80710ea60da43c28765069a0dfc0f38b911b2101a604a8077006a14e40aa800900d201c41aa8eb903a60dfc12285d7036a089400a8341060a3e5406080391bf50d5603883691032219a15cc369072615e2034c07106d21d6412e8631044100d601a8077012a14e440d40358a7201a42078393012a0024293803502aa01c42094069881e01a41da82b9012a00247b9806b068235ec0f383690aae1d941aa864a876b103c034840f0c5e0e4c15c809500120ed4249440f812a01dc29c8f8080d300d40348154857314e404a8f7b012a00242948de700d600bc03b8f8107263f440088d7b0572079c18c87650c95081e6f290ad1aed05266c890ad1bfd01de2a680770292115c1034149840e103c2a68077055a081c04a800902921cac2a5c7630f061ba4148414982921d742ad4077840e103c2a6854b040e025400480770a7219a22a5c539040e02542a580088ab7003c5c88fa68a9b081c207855b0a9a081c04a80090a7213fc00790c117220bc43d48ebe8ab7002404a82070a9a156c3ae81e9001e09748608b9104420bc475a82271fde3fac0db455b8eba3aca2a6c0950a723a822a5c75d1ef50be62bf8aef0ad5081e2e38207012a180c17c853908163aaa17cc5390c060024103809503923e3c1c885291fa237b40ce806b06d21d94639829b1f35081e00482f90682152c29c8009012a0be41c78527080a0c6403882068a970e3c04a806b06d2031c3b28d7b03ce2e44325453f82e2055217cc2f90a73031c33e807102a90be604a8f730a72379c29f8f7b05f206ba29fc095001214e42948de68a7301ac21285911379149e6f390ad1af513d62688aef1351099e254826685f313fc17c4331833a0d5217cc07105f20cc442a44cd860e055222bc819202e2204207409591f60252103c8c702a901de03b8206882b12ac22b859f07aa196a207c0eb02a9025600488c70129102e44889e0816f105420786e6807301ac2128038812b02543be8009012a0d0405b8155071e21c403883690eca1e14205834d1b1a149c28f440b9af23e0c2ca8e9e812b15cc04a43b5880a0ed43c48570812b02dc0aa80951ee201c41b487650f0a0d3414c8f96812b055403880090816054c14984890bb2025412644b793461f44212865718ee093220bc4f50bce43021a0c38f0d5d0cc603890bf0f6a) (ReplayFast.packedGroup 6 0x24a089c0670225057e1ec815e83470f6c0afc3891f820ef4635839e825b0da43c28c43056212c4178825f0a0d048e316857b028a0db2089c0cd0d26155a080c7e3089d03ce1ee83f90775035e11982208177116434640b587ba0ffa04fc86b114901764d187e30fa201740028b970f32108c244809e80bb0fa458b8b4f094610d402e4003800614d402080090006005c05a85e501ae3ecc6ca804f1cd201bc3928383101a02ea06bc5e5055e0bcc00480171b2607a40278d33093a31ca05ac041016a035c017826b00de39940af8e1481af02d4020800304d601c406b84691e0d035e2fc82ad0a4902d6020800902da005c1d982af049602d4017826b0bf2199c7338e1300e201ac27e8661141e035c6d2818105e2062205ac041055e0f8c05a40d7868a00b205ac0410006005c1d9826b00e211a40a6802d0782354a020c0030082035c07980b50bca083c3138f6c816b010407980b4813f11d420e84a3013d03ce001879101af01041c880d701e6179409140f38082035c05ac00302da0e441d983cb0f9e1c942508e410046273c0178423215e159c015409f886a00da020c041005e00c4005800502da02d4159809f09d1010600186fb01ae02d4001804101e617940278e4281e705b41c883b3004642bc27a802a8083010403789a30e4a20343ac80d7016a000c00b84b506763dac05dc2930d9202ea06bc0b501ae000a05dc4a103e217341e386790256191c3658112816b171c0014041800605b400b8041000a00c40178d2500de171c3558d72811313f417c405d88ea107424484230751010600b88ff0082179410d8d728083000c1358071076611a4015403d89fe0be2001c16d076601740018005001600bc02080890176079c004803d1cd23b0c037837e811305b400b82af081a122417982af001202242f2900504d60cf437c82fb00de01ac149866705820ebc68840899a8a0b6c6994041800600bc02e816d002e01046c08e551d5a079c39281cc808300bc004801704e2079c6398765202e1c945a3810d1cad000e02e800902da0c5c1c883b30082000c04480bb007a1354701806b06d203cc3ac8765016900f6206848b03ce179427e842707c60f2c217868d0e2a3fa415582ad054e405c39d84e3169a3f0c14b828b04ca12f41e1854909661fac252882d025a068c01e40f3801209ac1be884113460da429b85e506261ed440787590e2a00fc7d940bb862e000c00480171b2a179427e83cb0f9e1c9432b83e51a61022615782f3062e000c004801707220d44037807100d6077c079861d1a41010602e800900823e7c2f28391076609ac038806b01760b5a020c16d00ba00241c880890b5a0dd40f38c730eca1d8c38b90170e4a0da43c1807100d62f4c160829507360ed44528fc30996128c25683d107a60f541f781ab0082145c080812c876b18746f8439b8c3a367a1bac05d002e013c138c0091b0617941258d288113017400b81c9033a013c0048c730eca1c1c39284b51cad017610d80890b5a05b418b839104e2000c02e8005005e414c04f83cb0bca3db4159ce4305b63a6204fd0170e4a390c720810d1c11017618b82710006005c10d80890722027c15985e51ae6013c0c98e4309aa01746f042b3862e000c2d6816d07220f2c26a82b31bc213f46ef839b1b51027e04f808880bb017405542db80de0e12138c21b011205b418b809f1eb2135c2f2827082eb01bc0a3c54f0af503163f18fc2817718746f74089843605b418b80c505b6000c044802f017638fc0378146817700bc1c881751c8238242d980bb20a612b43ec8fc31c8502260b685b3009e022471f806f134612d447f8f6a81130c5c001839102ea135482989d51b36022472142db84360a661c885b3009e38e403789a3096a414c7ac41dd80e20da2062c017043605b418b8d691ae2000c0278d2500de031400283851a71031600b804f1a4a01bc2d980c50bca23fc6b940c5802e0f2c47684251a2e0c5c00180c482eb01bc18c8383134614dc3ac880d052e1ed438a803e828f14dc00280bb1ed20e1474a403f83e20f844f18861007e172c0a3876d02e905b615c831705320dd40b684731c5d05b616d831705720a640ee8f3b06ea3a1415683910b6e415451d8f3d07d2005c6af806f079a268c4d7816d0fa20bc459e82230846089c20f82b709e220446e74375862e0ae400b8d5f05b63ce41c581ef14761be41568e8483bb0c5c00b82b91abe0b6c14c837503ba0ed4717802f11ce373c035835086eb0abc79c838b03de28ec37c429985720c5c14c804f1c5d0a6618b82b900de0a6451d826a85330c5c15c8f29002e357c16d83750e4a1d9441384f900060a6227cc317057218e479d43759e720e2c0f78a3b0d1a09ac122806b1f9a373a16dc2b90a71073615681cc85730b6c15c804f0012005c18b837509f234b21bac31707221c943b2837503ce31cc0e682ad0a3d07363b281cd048a08021bac06f0392005c18b83a706e902ae30f80ab15610ae616d8317002e0ae4027850900120c5c29e84f989f2398a29ec009062e01bc1bf826b0bca3af2284c317002e0ae40e483750bca1be41568d3e85b70c5c1c883b30a1201bc038806b176600ac16d861d1bb90b6e18b839105b61874207450984360c5c13585e511fe3d9a279c06b13410dd66b680091b1d032e1e280170196)))) (q (q (q (ReplayFast.packedGroup 6 0x7400b8257000a0474014822505e20484096c4710766097a090cf2d1e563a046ad83dd0361040e00b801d023e05fc0908103147601bc21c87410af63ce427887cb1d0a04b479d8327031d040e00b801d02fe048408e8029087a040a0d8c4b1105e310a0bfc01d000a3ca400b801d000a04840bcc4c71e5d048617c812082cf1ed43e083ce8243059c8158017003a00140908f29051a0c6c3e0861f087216d423886c307aa16746af416782ce033c00b4167802e0074002812102f210e427f903104c23cb2090c48d2056005c146806d000a007408980cf010e3ce2089cf2b02fe356a002c48d022600141178113000a1f7c2da825708da0862089c21b000b024c00241039aca09dc2558d36800b007408181211abe373c00b843900de00742da83b302261ac41228f3905822d94873850f0ac20012090c017087201bc00e85b50766155c7e084dd062237546b28f4302261ac47a082c1048a2d942878581000b0784224800506c9040e00b843900de0e3c00e83b30206357c6e781130d62091479c85e316ca439c214859a8207005c037902b02420a32080c9a3020101061c78102803b12340de81670082392400e902b1c9a179400b89e11c1501060b3801d002e010421c81b103b20a44109807d07b617943618b8f0f6e07546f44213887235f42f28741042635ea148c3b318a2334442384a30912118c1dc41d9887235d41948f770bca03dc1098f728363005c0ec8167036210f403783a71af9076600b843900de01040b3801d1ee240ac1888f76831f16d44508257031d065e2da82570f920d5c0c7c2250606063a020c01702ce06f421c806f0082065c7c285e50615065e1c790e50082091c148843900de065c21c81d8832f065c7c542918bca3a92080c7c1020108be240800106c6168428282570bd60894307908d060613220d8d02b0039063e0c7863d0119059e0d8801d002e06f481581670bca08bc2058e62851f39a405e8e66828b10e40378205028a15ea129c0b3088205ca117c5e51c2d059e2178783084e3fa40b341d59f962dd20cbc4a906d905fe21c86b0803b0a3400e801702fe01c40cb8bc71c8a09ec2128b8f1b39065e0bf8017032e3924038821b074e39320cbcafd1c1500760bf8017032e00741c9806d0ba21f043e8843900fe075435886c31eee301c7b941d58ba21f4403f822e803b01b41d985d10f821f4403f8253051e00747528f85070e11f200ec2570b6a189c36a86fd03aa1184224855504da0bf40fd801d0cd90a3e21c86c31ee213747ba4253887217443e8806d1af235d427f871f08360e5c2064197832e09d408e4197871e01b42e887c10fa210e403f82530d6201047c28f8909ba16bc0cb8f8a84a701046be422f85f235f210dc62f0581085e24b84548243008c090417f851a01c41b4817e83b7089c178887c83270e4c22d417d880e1c7a090c4390ba21f444d484ff0912106c1d5847080ff10e43d04017891a05f410d8f1d1c5a357400b811d0016001403787250a6e1e1438c85b504ae1414112822705e20c0c148828f054a0a4c0ed812105d60bdc0878dcd02d201fa00bc17d002e086c79b8f1d1c5a3b2c17d856d1d0502ae0c980aa84030f542df417d8402086c0be8e47002e01bc1c985311aee141411382f31ef6084e0f5846c8403086c0be80171ef2391c7bf84fd0bca01bc392857b107e10d412b81d507f608920bec48d0436005c0d88e5d040205f46d040358036128410a83af006a0962100c5e50261071611784c4820703bc08141638c5212640b1417d80360c9c120880306d605f432f41b18e4a05fe3c2875902cf16d412b8505044a089c178856f036d056627e85e502e903fe03380cd118502c66bc808b1ae9005e00b821b01623dbc0a98b8f091205646f240b1802e086c058877d1ef102c600b821b016240ac77240b19c8e01bc27f81f50865005e08f8017043602c417c8f308163086c058825702e214cc76540b1843602c43be8f308163086c741825702e2089476582f109fe283c0fa8f34814b16bc07c40418b6a25ca00bc5c705f2005c0528fd103920102052c0a50162393c6f5801b1d4e0c34777806d070a3e4445684a304860aec0d440b1838a36b418685971ce502965c78df280c70c1c0b340178392018c00b8041808218ac01886d504ae06c407f821280c70be42da806b00c602940bf8f8d1f2212b41588415115a0bc4058815482ff05fc72c81c581c605e20bfc42500d61c940bc827b049a134c280871b01c6060c6798fa3056202b420a8257040205fc14b82f5036a0cd404040a59d4e0d140bc40638c56018c0528f8d0b2e05540b883272052094c0468681042d02960528179a0560552052c4250c5601ac0718e59030617443e886d503aa10d425c841b1b0a13c405286b880c7383c7538425068a05540b8874d060e089c15b8d3d0b0a0714210817900c6174a1a2c4251d6213fc2c8886286770ca40aa42f98b6a110a03ac07510c10bce37989e2842f0a7c10b42db8ebe196216bc9f51a05035625583cb0aee1efc06a42c18b6a2bb2159c43121750356244869b01a90a9e0b68f84851b16d4016428b82da3c7a128c4ff04a109c606e801300b502c6256850701620b12132c01906b1097e1ed847e841f10ac1ad41f180de0d520e6c5630efe1f6c2ba828c835720cc26e4093803e) (ReplayFast.packedGroup 6 0x15602a821507aa12845a480230f3215f405a80cd023201fc6c78d2d0bca0b1a03fc21507e6027403f81d504b60914250861f00460f5409040cd9b0a3e8c7bc81e7055e22dc08c80931cb203346f9412199d2061411380eb0be2264c1114055842a0f542508b490afa02d4090805509fa1c442f285230982350a02ac21507e60f542508b490afa16f41c7809d023201fc0ea824500aa079c0e787650f7e2f1437f828e80ab36546be8d33087201520c2c1e70dc2073c14987650d420452090d0bb084612845a480230f3215f405a81d909fa17942d481e104ba430411082f1044e06145a68d3d1b0e04846bb41e18ad6148c0378d2a83b33eac7bf8d89055e079c0e887650e4a046472e41d596ca158487341858eb21d5c3e78fff0d4e1b3430a8435088e10642118184820304042388e68835701ac18c416783ce1c8203fc02300fd02d600080b514763a1486082f11f6e3c7a05ac38f016a072c27e85e5042a42ec15983d5084606ac7418dcd1e3a01ac1568167083d06ae87281aa8233097408c40b5871e008c0008f3d1d16072c79b84ab04ba43047e682f11baa01ac08c8f41016a35947e280eb1e4a1f2c6634119813a008c5b290e7088e0d941fb81188397013c00040c3871210bc1e58fc12026137c0618db483370e240cd842e837b3e9475e816f1f6106c617881b0835713f43888e89018a39fa0cdd0131f82137a08ed00f0d9e047413f8694832f0c0c046418f862e0a9a0bfc3171d4d05e603284ba82c3009c13840038366000a096c1b305710476151834e8207006c12c407d9e2601961348004803b3f6c0b0400180ca01f400e8e2f0c5e0004032801d1c5e01f41948e19072618bc18b8e2d18b238c403880871c5501f60328e35003a38bc18b8e2d072618a462c8e310bca01f4715845f0b1901f6032801d0f2e38ba00ec065003a01f43018e2a80fb171c00ec0651c6a007403e40c58952188c062401d80ca179400e407d80ca38b40328e350bca01941e590171c0e04341748e3280cb019403e810305163cc2081c103000a047403e88ff1e210476002810304c63c62081c07d023a04b403789a30fc6054c24489a908ee3b2c2788102825b3cdc0968f1c82cf1f3c40a412d8bca13f40378c95192e14044d18855062240943f1843b086e107c45285210996213c32b8dcd0792200c18781ca823b23fc08e41218c461f8c086411d80de0e4412585e521ca3c941a88f42806b0e4401a861c813b10b424f89ce80fb0194002807d1e2602741c580a38d8e187c2f882410bc20b4204ecf131e3e02747948a3b08721d0479c811d01460de208ec4390e823ce430f83d5059a124479d81e308b902761c787250eca1e14872834d1e7501f621c809d00fa001408e81211e2d0476002807d013a1b5408e84390766054c1d1848909e23fd423b84a30fb607ec7e088290dfd047621c862712e6144478b80af2061027603e80051e32001403e8277095639f203ec07d013a0472090c4a90415047621c811d0bea40c474440af89e213fc0aa8307015e05c208ec4f109fe0554081c3070d6d027603e80c10bea39fc0608439020501f604e811d035601f208ec0cf0a2205e2089c2ff1f7d040e81784a304860a943928814818313c427f84cd09f5028e2118425156209046e7409d898e3c9203fc19b0b26027203ec4c71e85019603e877d00c901f6032836300fe0c5c79b80051e223cd418b807c80ff01943be80650fbe01fc002824b020617947a182af00de10e401184970002120483e85a1084610a421683d50dfe1e043dd8245204a106c278846504da0dba03fc0650efa028c225406580ca181403f4065862e019403f80051e223c9c79a8f1d062e0ca476582af0ce20d0c6e6407f80ca0c5c1318f3680fb077c78e40658fbe019403e807f1e5a0ca421c81410bf63a0203fc07d000a01940768329028201fc21c83930c5e3164194814100da0c6c043836d0fa23cfc25182af170e19c42788a3d083501fe21c8f170bf639f203ec0650676001421c8f0d1e46030473f406580ca01fc03e8065072618b462c806f0bca021c7a041038bca3c62032c07d0c5a16c4032407f8bca3cba03ec25300fa17947a1407d84a601f408185e500fe3a2a081c0a304a502965ba8dd481471794792407f855e12c4051407d800a3c642f280051e1e10e43a0863f1e290196141814480830f2c258864e80533a1418b8e82803b0ce4703401793c20114162841100c9001600e8005008238a400b80291e4a01fc79085e50872095c143807d1ab101fe79285e508721d02014c017003a00147148041005210e44238b8f1e4214746e44041803a001400b8e29005210e40378f1b0a0240940528f2500fe3b1c0208d590d6239fc1378f2103d63c8a052c21b1e3500a600b801d000a3c7c73f84ab063a38a2002c0170206001400e811d0052348c1ed8e070016029412b822505e206c4719862d022638d42f281a28227029419d80710206007400b80a5000a16d431782831346059c4238e30814b00740028e2f000a007408e80291c0e02946914103800a007408e8e2b1c0e00a46918275003a001471780a5803a001400b8afd051a12ac12b902b044a38d417884fd1f8611f450787db03e238cc7e08197153a38c2002c017003a040c00280a5023a00a40f5812d00de044a052c103014a)) (q (ReplayFast.packedGroup 6 0x17e2d880951486017c05280af1e523e5c0048f990bca17e415a8ea8815f017c2d88095148602bc79680091f3e133c05240af814a017c04a8a430b6602bc07480c5001207a47bb82af032217e2074ca431e4e00247c940c5835e3cba057c05f012a179425a842f0c46404c0868e9a814b017c04a8a430b6616c42d48f951f363e3c79580091f3a03147b9405f812a16c42d480a500be00240578faf1f5a17941e48f80815f017c04a85b3014a002405784cf1f4902be0f485a107b2160c1ec83810c31017e0528095148616cc2d885a90b463cc40008f3907b202bc04280e91b9e017c856408594860212074ca430b52029479c85b31e6228ec07440af8b62029404a8a431e7616a479c85b31e62357c0b5838b14760e2202fca431e763ce479880771e7a02bc0f7805f02f102be521816f1cfe23cc1578c7305f6220a02fca43000203740058f31109a017c0f1816e814b02bc0528a430b6216a409d80011e7e09743048fcd1ba504ee04a8009015e02942d885a903ae3ecc2f289e11d7d02be05280950b6616c42d48fa714863cd400484cf1f55029604a8a430b6602940578009000209740b88f1d02aa01c41a840af8b66022c04a8a430b4602942d480af1e66000479b90c10ea613f425a85e505e235743838389097a07bc1f08b990fea19342e640af8b6616a405782af079219c42f2813b1bf207a42ae40af8b6616a47bd84cf1efd029604a84a9015e0f6439f8a830f6e12247f487f3014a186c0f482930b9a19e431b40a5815e1cfc3de90130f6e3f2c1ec84a914860004354825d030a090430b80a4830b290c0fa40af812a290c2d485a1030a002400090c1015e0bc43d48f20830b16a404a81850bca3e240228350830b12a404a8a430b6616a42d1858d030a00241e486171f11061626083db011604c40c241af948600042d090c1015e0bc43d48f1a8277290c79980091f51025610485b30b6216d404a8f511ebe04ec71d86a904ba430417881e109fe06bc12081d91bb6122429441e189063d1c0b88f610bca13f4385413b841216cc2da80951ea2168c037813b09063d1c1658f610bca17dc0f084251e2208e46ed413b8b6a16cc037813b09fe06bc7b081d90b86122417887dd1e8e060c0df41af8b6616d422b832b1bb6108c7e68241075902561048095041216c42da82130b6608440fd85b10b5216d410a820b047216d42ef81af08163a6210ac5b10b6a085410c86091bbe185c6f042198b6a168c10c82cb1b7108662128591104508562d885a90b6a082e2c3820b060e430418e8e3e842716c42da82090b52084c7ab84a910121f6c3f18fc10f0e137471c90c105e2310c747421389fe084c10583d9150e17947b684a908f21f6c3ec8fc11f960854516420b84163da210ac4070739084e071815309123a5434c8e96812b16c42d485b51e8a3d2c7a683d90c2e3d3c04a81528417185c7b542098b6a3d4c2da85b31eb616a47b183d908e238f435482410c1237720fdc5b10b6a3d5c00b8e8e83eb202429f41bf948639f47488109026b439400140f1837e06242ac881080bf004c02f805b026a03c41fe809083e31d0420486008113008c22a808900d6376a0f0c403088a07842448293075e376a0f3c0bd1ed5078621285470e8a077e24481d982a63d82033cddb00ce38ea0e9c0351a75073e27e8f40837b00d479641b198b2392a0c7c9a30f82187c16682bf07aa078c1dd897b11650616000839507b211fc8568dd082cf290c096c0351e3504a6191873882430e2437c8fc11f72078c7da835d048a0f5441b41158bca3932080cf6f019635d2079c4e7084e0e2438387f31f8203ca012c02506b103fe2f28eb681b710e42c740cd92fa0232061c4250a8d02d603580da813b01ac25b407f8a4e392a031c6270d9e0a8c36381530c820824192404b811620c201ac0350efa00d4004851b0002013c03180350012146c000804b00460e3c79980771f8a3c747418d5d055a152c5cc4063806a002428d80010096008c1168f311e3a00d40048001004608b41c788711d063cd4156879d0c4620543f18731101211e40948203122a13c40c0806280ab008c24d83e68097146c02a80350012012c12e8e7f02e23c7c57e820280ab012c01a88c7009600d4004851b0406430417881f5082e0e2c27f87a9198e3a22025c0350012146c00040358f2e146c02a80b500460e3c0e480350942085487283d5009601fc2f28399013a07a42fc83890fea173461a84531f05027610a83d5071e43947c08fad1cbe43040d88eb880ff0ecc7d781e90379012e02585e507e208541ea804b09fa1c441c790e51d42031475f404b80fe0acc10a83d5071e4394011804b0186009c12e90c110ca0c241a480c9013a111c1fa40c383a60402025c2150942008c234804b01fd01fe10a83d5071e439406682b3018607a4235807e81ff03ac4508115053e12140a8897c8187008c06140cd9f12364c0b38fb281270c0c17b8133011901fe6be81911b2900d602a80b5071e439401a807f1f4a3de40ef8fa280ff42ec211807f056617942a384e7070237d203fcf7f1f5207a41598df900d60dfc75b403580aa02d403f838f21ca000c2d9804f2176108c10a83d5012600d426d85f6806b42ec2118035065600b2049c0cb009e35f472681e7012603fc6f4407f831e04b42f283f11f01) (ReplayFast.packedGroup 6 0x316476b8f550a260f743e080b90fbe3d5a044c0390111011e04c8064807300d407d80470012001401c84050f7e1e24051800507b642ca07dc5e5008e0024002840501fe011c00284050072002402787250229011e521816f00721794000825d01f6080c03880351e3a011c78d40fb82e23c9207acf51009e38e2063c04f05a902de02380b70009011e0238004818b17947b540a38bca3dda028c5e51ec1011e1ed817d06bd001600280a30bca011c01c805101963dfa028c0470072179405183c5018a0004002805101ea3ddc75282471f0a06b47c481eb018d03d605183c5018a00142f2804700723932028c035008f179406c80051d32001406c80a3078a03142f28e4301963d847a780471eb22244238831d1ece0f5425180f4808f001406c85e5008e378421280a3078a031472180cb1e9e3d8407d84391ece2fdc1c9863b1ed5011e00280d90bca3d3c00280d901460f1406285e51c86032c7b0843910060bc4037800101f63d9c1c98193008e3a647ac805102ca079c7b640fb81b2179400280a301963d844488e988147028c00285e5007235f207cc14101d3017c01640a381b2001405140d9947e0192063cf8b0962150a062c065000a430412e8865018a3f342f28d7d1e4a37a47a780cf00d6031c7c440cfa1ce0d2c242820d019d024e1a58092819f03ec3418092818b013c03280050bca00e47b08d731d3222440348f66814717946b9409990860b640d283010b3100165218004804f08ec354400581460014004809900120004034803504ba05c402786a9019e09040138077010e3c82013c133002a009c07440058146001410f80c4819f40a409f40c58b8e03640aa80cb00ca031407c80d902aa032c06280cf00ca1a2c038825103be26a2062c05f018a0002067c06501b2171c0aa80cb019e03e67ad8f631ea601c40b240cf80be032c06780c58d5243048148235060a031427540e99f8a0a1455a865d09ca162c08840cf80ca03642e380cb019e18ac36a83a30d8e054c2e1847b06020c1412185d50909033e7af8f57019e390206cc17106521d3402f88a10d2e096c06580c58266005431386c720a6171c114829f0c820034270865c800b01946ab800504d21aa412e817102aa090468b862702a6122410f805f1ada2bb427f85291ad1001600280a31ade349447f80c51ad202264b9877d0111031603781651ad5026601c8d58812b189c118408780720024521800104ba05c45438202810300d4740403980720204042ca430012000402786a90482373403580fd1d0502060408039006a290c004800104ba05c41018071010a021c1688b6507aa10d465c4087948603f4743408594860024000808500d216f45218009000209740b8820300e207241a880870aae0cc47964081807202540408009148611bc02f800104ba43040b882f1040613fc3d480351e5a0af47954081812a00e40048a430002430417880c5010206f204ac0390012290c00086a904ba430411f824102e20bc4182820300e213fc3d480811ba618242128f3f040209ea040c25d02e21aa4237805f0daa1bf430a85e9088e0bf4286852d02a5011602284a9107100e60ad80810071024e0ea86df21cd02062f28a43010200040b586a904ba4304304806b084a08fc7a0827b21ce0f541a585be8103025414985e501261aa412e90c1048206140408d2100d204ec6fe8e01081a075487384890696274c36f40818126061435482270132025414b82950bca1824035842506d2140413d8759102a1c6c1ea83d7036e0aac041808103c607940cf80d909220414686837081270254049860900d6109419690bf06d2140413d87d10eb21c6c1ea83d701d2089c0da83b7116503a603585e5036e020c0f1819f092234347338439063a068420d40938bca024c1208da7019e0c7422f8dfc8127025414985e5012605940748da71c02033c2d480f91bf903a685f87b51f9a053c12288b303c6095476040938bca02dc0378071044608840748da71c4e0bfc1278092812b1794521813d016e01bc038806b090e05ac04a8d331cce389c6d3861f114219c47e68151055e083415f8e6882d700044258dd4827b290c51b8001027a430201cc15b02f2290c2f28f370072362420280ff86d21c940358e5d109637e201cc5e500723bfc03880fe8073290c2f28f370072397403780ff81fa03fa01cc0eb002a1aa41138241007237e20adc1790bca056c01a8f9282b717940ad806f00d600d472b884b1be1056e2f28351006a3e7c2d880f902d6102c0ad4185816e104a0bcc391026a05be52181ca82d700d47cc413b8d52089c09d415b806a3aba09dc5e503d2002410e87ab036e0ab4122875906d201ac7e68db481d317943548d32818b2174403405f80be00d40444095a182076c354408980be171c04a805f0b6616d40628f61080612242f28088818b017c011809500be16c42da80c51eda17940cd8e96818b025402f85b5018a005c74c40c58bca13ba057c3cb202e3d7c74882110562042c63d833d0cf2285a052c0590239025604a85b50b623d942d98f5b1d2608440528f67015e0c7471e40af84ba43040b882f11e923b6c62180710c1502962d980950b6216d41088e930b523d8c7b28f5b00be179425a8249040a0f2c28983dd1c7a1efc76d8d6d04ba43041a080270092056c4464095806a))) (q (q (ReplayFast.packedGroup 6 0x38207bc00509e903c6002857a81df001430640ed800a0f8a073c0050895039600281a681bf001432b40dd800a03da06bc0050749034e0028fb6819b00144e140c5800a114205bc0050c0102ce00284d0814f001419e409f800a042a04dc0050aed025e002842e811f0014200408d800a1e3a03dc84b003901ce002819a80b700142224057800a139a029c0050d1d004e00690ac8023004c008800d8472014c0068133053e0bda029c00d06f60dcc02d80970726027c2d1802d01a61e5418490c1003a042482784a6801b0d5c1c9809f012e01ec02d879501a6168c016801300e600cc006823d10ca0ddc111834700020c8c18f88a9011e21fc44980c50a56015c029889d10ea1364169809a801b00340a8808d1112209404f801d0306042203dc11306ae0544066405b86c2016c1ab813309d5016e1b0807b09d6003400980df04f2016a03dc0970726027c08480a7003a16941c885a300260dcc03d80b3005a060c05b84a30986039436a866f054a151205bc393072206a410888868167029c186407b8b4a413c0c38199060e01ea053c0970726027c1c880d706e602cc05b8109014e130c1088897026605841678873041a046c83b888705ee065206bc0e701ae07da046c865044a0d2404640bb800a1a3204bc0050026025c06e80e5072600342d283910b4603b4339827d0cd607fc09b814b03c602ea076c09705c2037405382dd0002168c17b80d900590396006838f07220bb417786850d061972053c3930b4a0e442d180e5016e19cc13e84bf014e0e32072c2ed05de058206ec393013e0e4426182c301ba03bc06e8393013e0b0c07281f308b202e2072c00507260e4426185a301ca3a7474182af00121d2c19e8eb7085e0bc417d82932026063401640e5895203c444b8009091d037600285a301ca3a2400480ed150e037407d802c81cb00141c9809f05860e44261809701fa01147be8f35055a17e400488971f4e0394106813302c103f6002839307223e8c7c18f3b055a2684090806f1cc103ee12080d081e312a444b82af0c2e3a92077c00507260e4415a8897096212b41e48f7881cb00141c980ed01de039473040ef800a0e4425580e51cb503b61c983911d6a385476184c71d75025e7e6801301ce00e404b811302a1039e0098125047a04a411140978482168c016807104460d9c191831f012e023c21180010726034c2d1802d0726003c1c7810f022e039c24480c5049a202a06cc0050aa10316449888b036a223a05cc0050e0102de17082df02c102ce17382e502c102b60028a8681570014125409f8b46041c032409b862a1c3a020c005008100de11d80370c25020e00284f6806f07e415081c0804b00141c4401d806e390c0a98489004a38f400e840d1c7100de71b801d1c72026c1c88083006d026e00e8e390136001471d80251c7a13f471b82671c82027c2448625000a13f4154842e813f0014012809f1c790076002801d1c76008c0128e3d0336382202ec1b71fd201560028426806f04d4000401d9c6e007471b82c9023a00041c78134803b02ac00283e9004a38f40118b3d1c12108c5158e1b006e083c00e80f10d46390201bc005004a38f44ea805c803b0fa4011907d093e2cf402a85ad041e08ac01b8289003902ae24480230f31026e6cd80251c7a275404d4083800a009471e808b09fa08e46cd89d5084a195c3e387cd0e32404c151900f044e020c0b4815708ed028e00283ca81330014291408994860002028c00505c5011e00283ec808b00144f04025800a011470d80ef062e38ec0238629004a02cc5218173094600042a9855f0c1a34946cd801502ee0712012c629008a386c07783171c760e4c71c849504ca00943728d250002128c2b28c591c7d011671b8005008a390c17d85030c5212640ae404781da0d8c71c81eb1c7e0c5c71d862d007d011617c800504d600e419b403f800a057a01cca430012000200bc26b000b03640028017007206fc74640058112013c0238045007e00e40028e3d1ea601bc2e78f651e9202b41f5816c800b0014044804f008a00e404c80a30bba173c4ea8dd71e9a38dc4d184ad058a1f8c40484f108223b5402884b88147011c01c8f44813302241c8803f00be011482a8089009e000c00081c302f6198c04c8047002e00e407a8f5713823b5a04cc04501120e443a6823b1722000c0e54089808e011401f801700723a447ad8f51071e17745c88ddb1ebe08447a3806b05620b14456850709e23b64028c1810fc1011e01f80170bca00e40238f5b03be1032023c8ff008b005c2f2803901b201441c88045039604d47a7404581b2179401c80450a363d62022c03901b2179411c8de1047605ec00b8051000a0e5419f80ab018900fe00b85e500720c5c01f80d91ec100fe18b8393002e00e4002862f0652011c76c8c5900e23d740228f1107060c6428985370eb220343da871513c60c4c01f85c71ea1011618b8039002e011c1c9862f18b23d7400282391bb60cfc3be8f50802f02dc06c85e50072022400b8e9911223d3a00bc0890072005c05f823902aa2bf42ee8e8e802f022401c80171d1e3764255806b06da104442a4017871e00e45c880171d1a011474b40178072005c4488f4c8113179401c80891eb21e5c7b3408980720224749877d1d1d0226002803901123d4c1c9862f0652) (ReplayFast.packedGroup 6 0x7e001814c8037000c0c540138006004a00cc0030139003e0068ddc8017000c0078f5900160c5c7b08e9902463784029801d00de10e42ab8fc1009203fc7b6400f8006003c00583930156006401d400f801e3a6400583171ec235cc01c8f5900363dac02082811ed9002e02580210016012c7b3801f0045012e7ac8f670016003402540219ec200847b340538006004c01c8d7280973b847a780e31d3100f60d9800680773f1400e403987b600e409a8de080730f6c01c8fcd0482097400e806f01c2108c55886b11ed500e621c807a8047008c0068ee08047007403683171ece008c01e401f8006007c0f68f6100433a640108de1095611bc04b901308f200343ca4021804235cc00c8072804301ac2e08f6b0037003c00d8f671dc2008c07b401b862e3d8407381190039003e006800b82463782003c003011207b401082990112000c0f680151aae006c6e3802f084a001c2d680b4800f01d478a4003800e03c4045806300c2003c08f800300f21afc7874003823e002c0528039023e003c0308063136e000c78b403981e2018c0258007095a0ac401c809f00ee029c04d867905e20a4c2448647044617b41d84039823e003c030806301e2022c03c8f0f00c2047c03180f100960ac4256808b000e027c03b811500a6029c04b809b0cf2189c14990130912191c0e384790bda1a741d88f58801f018401d80f100c611bc00786490072070c0328627015d014e02580f1095a018c04d848901f900e601d803900a601847b08065000e0a7402c400f8072018401d800f1ec202c47d5400f80a6025404280610076003c82f80311db1021604280f0812b00ec0788031010a3bf2029c061007603c40458f5100ca025401d80f1011600e47c98063009612b408b809f00a60a4c33c84890c4e190a04ac0951f2100e608f8061007603c404580071ea200e405f8dda80ef018c07d804a8077028403b8111007502860888065014216d408340a181e2012c07284ab0146405c23c8541013614643df867b09a6113404580b101422a7405440a181e2018c02584ab0146405c23c80970f061cc4005808b1f36028415888688163025403240a997ca2fa442740a1801603c404588ae80ef03c403b8afd009501de078808b022222aa005c0b100c201dc0058007015202840758ed901ee03c2058c0f1000e0354054c0eb01e2018403b808b015a3b5a030c0b100c6012c1568fb5048a27cc07a80628077018c02582ad01623ed40e880a303c6091402580f10956018c156808b0016001c3df8731077a1af421f812707aa10d40c080a9025600ec06480611a5102c67dc802480ef002c00381fd00c9018e078846f00ee022c5218f1b0206018c0898f6f0132032c05841138146012c07884ab011601dc5218f1b08de040c031800914823dda06ac073009501de078804b01aa01dc00580070142040c01a8f4680ef040c03b80f101163d2c01a8f72820703c404580770016001c03281fd1ee603dc3914077822601dc00386bf00ca040a089c07701e211bc08f80628223012c06a80f0820703c400380f713b501de02580f1020612ac2378a4300ee022c08886d11eed044602580f101aa040e078808b0206290c078808b025a032c078846f006a02640584103806a3dba07ac0d3009503c607880f5008e012a07ac11f015a21ea078c0ad0ff5016602c84ec812b16e404a40798116002c03c40c1814604c41b4404b9486012a04ac00b046e0b64097404b812a0304025807111a1012e06080710095030603280950182031474740c18116019406288d8817f01ac3554095800e1afc0328035015a234a042c00701ed01e600185b703660c5c1d980f50222030426b4011862e0042033c06704723c42033c00d01b23b6201cc2171eb614ec0068ed8806f01f418b8f10806300e4018902b006d00c60188067012a0192033c039001a048c6eb403180ce00c403c83b3010901e603380310012032c28a85c71e363c846ac80bf067e3722018c06701960ecc81585c700623d147a58d670b22046a033d02b00f2019c5218009010a3c7203cc0392056171c03c8f451e961824068c00d1bad01e681580370073231c01c40639e92022c7a24037801a1454018812306523774463801d13aa10e41df80f10182377a018c0d107220a6c068839120a6034401885c70b5a01e4001815300c612247878d5702363c52018c0650b7600c401b40d1a056019e0338a431e21019e03383291eb5019e2e38f51011602fc3a688c71bb6089c00e8067084a0adc2d38d6a812302ac00e40438956026a008c16d1e910036120800d05ee0a7c09d400d812203ac068800d00262ec40088133061a044c081804281a3090406882731f9a1aa4233409189320242081c233032d024600d81770206058c1208010808705dc00d80eb102206242ac850b0b1214b429781030122010c5b0401181d6034402180108277088411182ff02a104de03889d8826b10940414005800a0fc2057c005015d04c600281f08253001427940f3800a03ca091c0050261036e00280da80eb001403a40b5800a02d204ec0050139048600283c8823b00140a2411b800a050a08bc00506a5045600282da81ab001406a4111800a05d2087c005034500f6002803c821700140a34105800a17e207fc005024503f6002849281f700145d040e1800a)) (q (ReplayFast.packedGroup 6 0x1c00c8009001e00042d5867f00160ab425581cc8017007400c8001002200340038009001e004c6d5806b031d0006004800f00160004009801d000a005400b801f1d55002e000800b0002004c00e801f1afd00261748018800b00740008013000e00247bb80050722003c27e80a3202e434c74d4005802600740008023003a001c000800900263ddc27e80db001600147224001800e00d4521801900263b2400180071486004c7948f1b0002003400d800f005e16dc2578087021613f4797401b8006004c0038a431e363ca400088c721823cbc17883df1d0100660098007148600d400c8ec9001a000c0038a4300263ca47968f1b010e3cbc27e84af058a3a0200cc013000e00d400c801b00423b8a011c00b020100860018007006a00340098de300123ddc7b8806b09fa0b1474d401b800e048400cc007006a004c77a8007006a003400981231bdd004e00c8012802f001c00b80968027001c00d80130012008405180230e4a0094007804f019634440618d32804b001c00f804502521034090848900b60a4c6d889d31b65008e001800700360084011840f0189008e001800721820bc406980c500d636ba010c0571486003428980f88027000c0038a4300021aa48608321009e003c12e80870042357c0098dcf084a02dc0678f388043001c521808700024304178804f001e00846b284fd198e34da010ca430002013c00780130042008c212806b009a073c028402381823742010ca4300024304354832104ba033a00dca43004200046ac80130035008600180230d524304190825d000e002402b8381004235e40678f808043000c0038021001e008c02b838100be290c09180ad008a00b47508025001a3462012c0070d524304190825d0012033a011c0030042003c0038009004602ac7244023804601147054023898e091c7524021809e032c0558d268033002c00c816f001d006e0918dc880330f6c00380d70105005e2558043055a122400d400f800e00d400b8a43001e005c06c80a3148600340ee8eca802f005c0918de50032000c00380471d61006601280070046023c81280a3003213f4392840301be12246d086250042026468d4021812e008402d80cd05260bc4322822504460cbc0924025800e008c00480248047001c5218023010e3cda011ca430186373200cc007010e023c81280230032028c80b810d004b048c6fc40239f5637dc27e80de8033001c0438eb7011e409427e80df1b59005e0568eef001a048c6f540118006290c0744005807235d2001c0030c42005a001c019002e0e4c3cb8629000a391400181b0800b006400380050022048470a40118022007c00c8393017a00147094019800a00441c98023000e002c00c4023872600e40088017000a0e4c314800318b2002c6a040198072074a00bc007006a001452183170c52008c00b801900e203e40068dac804705fc002c007012e1e0c0128fb9004600140088317004e04147da824503d608944df8f7a804f001c02a8fe9004600140088317055a009c0db81e90051009e00380270022089c0da83b70175009e00380551fd2008c0028011062e06e40f48027055a00a60f58f7a804f01547f480110376089c00386350049008e01380050c5a0044521839300ae014c28980f90052012c011800d1b3a3f3c68c4029800e290c02b851301f200143168053004e00440058035072639147e78d74804f011c00340058c5200a400280070242009a014c005000e004418b83931efa0ab40828c591f4d0016003801700d601bc0088393000a00a40058c5900823992014c017002201ac03783930962001c15a8005004a048408a80b901da3f04366824500b201242d48c46804f005c035806f0022001c18b83931efa391c15a80ed0075004600380271486000486082f101a6004404040278022059c00340118726290c008800104ba430401f8039004e028c3c480291ac218cc68a4029800e290c008800104ba430401f802707b6012c04185a1084a03cc6e840279486212c000401f800a001a00ec035000d004652183171e3a001c521846f008e00a2007c00d01f1002e04c800794860194048801d001e001c1d9802700be231c860825d00160bc427e801f00560424008806b06664394108401180220072015c4fd09560b5c046401f89fa3a3423e806b01a1007600b8071026e08e407c400f804e290c03e80a300ae144c76d81ab001d00460068da8800f00cc003802f0121001e00380370022036401540078066007c0034011802200c4005401180660044027801d004e017c0ac4011806e004401940378066146c01e403380663d4401b842500ce376a01bc0371db2009c0598f5a806f00cc7a8800d1bb610940138f5b00aa3f2c1d084890a8e0762019c0271eb642ec21184a100ce07642a38dda804f1e5c048831700663d440198317072611bc86086a904ba089c0138037018e109401f8f5d0d8a00e46b5403f8b52110c0f5809321cd00ce314879700c200cc01f839318b23d540318f0f033a017411386a9003a10e406e4063807e1e5c11c81231bb10186048803f00d21e5c6b4403f807e18a4025403f81560074034863f1ade1aa405b84250482345a001c003007d0166001807e80a7000c08e404b8006043a020c003029100ee00182068073000c3a94023800603ba010c0030271) (ReplayFast.packedGroup 0 0x568003000e007400980011ee2011c7544001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29738 : (runProg 6 (evenMask 217) (s29738,get4 s29738 0) p29738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h75 h85 h89 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s29738 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3769,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1022,Z5199,Z1022,Z1022⟩,⟨Z1869,(R Z6038 u75 75),Z1869,Z1869⟩,⟨(R u119 Z2822 119),Z7026,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z270 u2 2),Z4212,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1241 96),Z5369,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2131,Z6346,Z2131,Z2131⟩,⟨(R u122 Z3082 122),(R Z7310 u75 75),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R u74 Z499 74),Z4903,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1501 85),Z5537,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2314,Z6599,Z2314,Z2314⟩,⟨Z3325,Z7468,Z3325,Z3325⟩⟩,⟨⟨Z724,Z5013,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5754,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),Z6846,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3557,(R Z7712 u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3852,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5260,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6110,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7075,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z310,Z4625,Z310,Z310⟩,⟨(R u74 Z1350 74),Z5396,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u122 (R u74 Z2182 74) 122),Z6380,(R u122 (R u74 Z2182 74) 122),(R u122 (R u74 Z2182 74) 122)⟩,⟨(R Z3126 u57 57),(R (R Z7347 u75 75) u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z531,Z4924,Z531,Z531⟩,⟨(R u96 Z1547 96),Z5608,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z6730,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,(R Z7516 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5061,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5832,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2512 113),Z6892,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,Z7776,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3873,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5305,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2010,(R Z6242 u75 75),Z2010,Z2010⟩,⟨(R u122 (R Z2994 u114 114) 122),Z7105,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨(R Z347 u69 69),Z4745,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5430,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2238 u75 75),Z6444,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3181 u58 58),(R Z7387 u75 75),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z622,Z4946,Z622,Z622⟩,⟨(R u32 Z1581 32),Z5669,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z6773 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7556,Z3446,Z3446⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5100,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1796,Z5869,Z1796,Z1796⟩,⟨Z2646,Z6940,Z2646,Z2646⟩,Z3651⟩⟩,⟨⟨⟨Z191,Z3989,Z191,Z191⟩,⟨(R u119 Z1192 119),Z5339,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),Z6296,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,Z7156,Z3032,Z3032⟩⟩,⟨⟨Z398,Z4787,Z398,Z398⟩,⟨(R u96 Z1445 96),Z5476,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z6536,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,Z7422,Z3264,Z3264⟩⟩,⟨⟨(R Z666 u69 69),Z4972,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1632 32),Z5715,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),Z6800,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3501,Z7604,Z3501,Z3501⟩⟩,⟨⟨(R Z988 u81 81),Z5152,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R Z2678 u114 114),Z6970,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,Z5213,Z1029,Z1029⟩,⟨(R u37 Z1875 37),Z6050,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u119 Z2832 119),(R Z7055 u75 75),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z288,Z4236,Z288,Z288⟩,⟨(R u96 Z1247 96),Z5373,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨Z3103,(R Z7318 u75 75),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z503 74),Z4907,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1515 u89 89),Z5550,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2340,Z6650,Z2340,Z2340⟩,⟨Z3331,Z7478,Z3331,Z3331⟩⟩,⟨⟨Z740,Z5028,Z740,Z740⟩,⟨(R u96 Z1656 96),Z5767,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z6855,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3564,(R Z7722 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,Z5265,Z1107,Z1107⟩,⟨(R u118 Z1962 118),Z6120,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z7084 u89 89),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z320,Z4704,Z320,Z320⟩,⟨Z1369,Z5407,Z1369,Z1369⟩,⟨Z2203,Z6400,Z2203,Z2203⟩,⟨Z3132,(R Z7355 u75 75),Z3132,Z3132⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4928,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5617,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z6738,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,Z7524,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5066,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u114 114),Z5842,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6919 u75 75),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3620,Z7786,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z175,Z3877,Z175,Z175⟩,⟨(R Z1173 u55 55),Z5312,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2025 u101 101),(R Z6254 u75 75),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2999,(R Z7121 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u69 69),Z4749,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1413,Z5436,Z1413,Z1413⟩,⟨Z2242,(R Z6494 u89 89),Z2242,Z2242⟩,⟨(R u122 (R u118 Z3201 118) 122),Z7401,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨Z633,Z4955,Z633,Z633⟩,⟨(R u96 Z1601 96),Z5684,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z6780,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R Z7581 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z936,Z5122,Z936,Z936⟩,⟨Z1809,Z5879,Z1809,Z1809⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6948 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4032,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1209 32),Z5345,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R Z6307 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3038,Z7172,Z3038,Z3038⟩⟩,⟨⟨Z405,Z4839,Z405,Z405⟩,⟨(R u96 Z1452 96),Z5489,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z6548,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7438 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z4983,Z671,Z671⟩,⟨(R u32 Z1637 32),Z5728,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2458 48),Z6808,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,Z7621,Z3510,Z3510⟩⟩,⟨⟨Z993,Z5173,Z993,Z993⟩,⟨Z1847,Z5991,Z1847,Z1847⟩,⟨(R u118 Z2775 118),(R Z6991 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3823,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1037,Z5242,Z1037,Z1037⟩,⟨(R u37 Z1885 37),Z6074,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7061 u75 75),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z295 u69 69),Z4397,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5382,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2159 u10 10) u58 58),Z6361,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨Z3109,(R Z7323 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z507 74),Z4911,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1523 32),Z5565,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2345 u101 101),Z6713,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩,⟨⟨Z749,Z5046,Z749,Z749⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5782,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),Z6872,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3589,Z7739,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1122 85),Z5277,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u118 Z1969 118),Z6136,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u122 Z2973 122),Z7089,(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R Z326 u3 3),Z4733,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1376,Z5415,Z1376,Z1376⟩,⟨Z2209,Z6410,Z2209,Z2209⟩,⟨(R Z3152 u117 117),(R Z7363 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z591 u10 10),Z4934,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1561 96),Z5625,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),Z6746,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,Z7532,Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5070,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1763 u114 114),Z5859,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6926 u75 75),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3637,Z7832,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨(R u119 Z1181 119),Z5320,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2039 48),(R Z6268 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,Z7130,Z3018,Z3018⟩⟩,⟨⟨Z359,Z4757,Z359,Z359⟩,⟨(R u32 Z1424 32),Z5457,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),(R Z6508 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3235 u55 55),Z7409,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z644 u9 9),Z4959,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1605 96),Z5695,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),Z6786,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,Z7588,Z3465,Z3465⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5138,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨Z2664,Z6953,Z2664,Z2664⟩,Z3670⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4089,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u32 Z1216 32),Z5355,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,Z6314,Z2084,Z2084⟩,⟨Z3048,(R Z7297 u75 75),Z3048,Z3048⟩⟩,⟨⟨(R u74 Z486 74),Z4851,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1466,Z5511,Z1466,Z1466⟩,⟨Z2295,Z6574,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7446,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z693 u10 10),Z4993,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1642 32),Z5744,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2463 48),Z6816,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3531,(R Z7690 u89 89),Z3531,Z3531⟩⟩,⟨⟨Z1005,Z5184,Z1005,Z1005⟩,⟨Z1854,Z6002,Z1854,Z1854⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7000,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,Z5253,Z1041,Z1041⟩,⟨(R u37 (R Z1892 u33 33) 37),Z6094,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7068,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z300,Z4512,Z300,Z300⟩,⟨(R (R Z1330 u10 10) u58 58),Z5389,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u122 (R u74 Z2172 74) 122),Z6373,(R u122 (R u74 Z2172 74) 122),(R u122 (R u74 Z2172 74) 122)⟩,⟨Z3119,(R Z7331 u75 75),Z3119,Z3119⟩⟩,⟨⟨(R u74 Z511 74),Z4918,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1533 32),Z5599,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R Z6720 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3372,Z7500,Z3372,Z3372⟩⟩,⟨⟨(R Z775 u75 75),Z5057,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5788,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6887,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3596,Z7753,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R u85 Z1127 85),Z5293,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1990 37),Z6164,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u122 Z2984 122),Z7097,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z336,Z4738,Z336,Z336⟩,⟨Z1395,Z5421,Z1395,Z1395⟩,⟨Z2229,Z6425,Z2229,Z2229⟩,⟨(R Z3157 u117 117),(R Z7377 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z616 u75 75),Z4942,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1576 32),Z5658,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R Z6766 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,Z7546,Z3434,Z3434⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5079,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5865,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2616 113),Z6933,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,⟨(R u85 Z1188 85),Z5331,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2048 48),(R Z6288 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7138,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4773,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5466,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R Z6530 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3252 119),Z7414,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z654,Z4968,Z654,Z654⟩,⟨(R u32 Z1627 32),Z5704,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),(R Z6795 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3495,Z7596,Z3495,Z3495⟩⟩,⟨⟨(R Z983 u81 81),Z5144,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1821,Z5973,Z1821,Z1821⟩,⟨Z2674,Z6961,Z2674,Z2674⟩,Z3697⟩⟩,⟨⟨⟨Z262,Z4129,Z262,Z262⟩,⟨(R u96 Z1232 96),Z5360,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6326,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3052,(R Z7305 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z492 74),Z4882,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1482,Z5520,Z1482,Z1482⟩,⟨Z2307,Z6580,Z2307,Z2307⟩,⟨Z3320,Z7454,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z703 74),Z5001,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1647 96),Z5749,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),(R Z6832 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3540,(R Z7698 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z1017,Z5191,Z1017,Z1017⟩,⟨Z1859,Z6022,Z1859,Z1859⟩,⟨(R u119 Z2818 119),Z7008,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3771,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨Z1870,Z6042,Z1870,Z1870⟩,⟨(R u119 Z2823 119),Z7036,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z272 u2 2),Z4213,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1242 96),Z5370,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2133,Z6348,Z2133,Z2133⟩,⟨Z3087,(R Z7311 u75 75),Z3087,Z3087⟩⟩,⟨⟨(R u74 Z500 74),Z4904,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1506 85),Z5542,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u37 Z2315 37),Z6632,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3326,Z7472,Z3326,Z3326⟩⟩,⟨⟨Z735,Z5014,Z735,Z735⟩,⟨(R u96 Z1653 96),Z5760,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z6847,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3559,(R Z7716 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3854,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5261,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z6113,Z1924,Z1924⟩,⟨(R u118 Z2879 118),Z7076,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z314,Z4676,Z314,Z314⟩,⟨(R u122 (R u74 Z1353 74) 122),Z5397,(R u122 (R u74 Z1353 74) 122),(R u122 (R u74 Z1353 74) 122)⟩,⟨Z2189,Z6396,Z2189,Z2189⟩,⟨(R Z3127 u57 57),(R (R Z7351 u75 75) u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4925,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5609,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z6734,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R Z7520 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5062,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5834,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6894,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,Z7780,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z172,Z3874,Z172,Z172⟩,⟨(R u118 Z1140 118),Z5306,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2021,(R Z6244 u75 75),Z2021,Z2021⟩,⟨(R u122 (R Z2996 u114 114) 122),Z7106,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨(R Z348 u69 69),Z4746,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5433,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),Z6445,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3182 u54 54),(R Z7397 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z627,Z4951,Z627,Z627⟩,⟨(R u32 Z1582 32),Z5671,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R Z6777 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,Z7566,Z3447,Z3447⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5104,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1797,Z5870,Z1797,Z1797⟩,⟨Z2647,Z6944,Z2647,Z2647⟩,Z3654⟩⟩,⟨⟨⟨Z192,Z4013,Z192,Z192⟩,⟨(R u119 Z1193 119),Z5342,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),Z6298,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3033,Z7157,Z3033,Z3033⟩⟩,⟨⟨Z400,Z4803,Z400,Z400⟩,⟨(R u96 Z1446 96),Z5480,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z6542,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7434 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z4978,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1633 32),Z5716,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z6804,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩,⟨⟨Z989,Z5156,Z989,Z989⟩,⟨Z1840,(R Z5986 u89 89),Z1840,Z1840⟩,⟨(R Z2680 u114 114),(R Z6982 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5217,Z1031,Z1031⟩,⟨(R u37 Z1879 37),(R Z6058 u89 89),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u119 Z2833 119),(R (R Z7057 u75 75) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z289,Z4296,Z289,Z289⟩,⟨Z1255,Z5374,Z1255,Z1255⟩,⟨Z2138,(R Z6357 u89 89),Z2138,Z2138⟩,⟨Z3105,(R Z7319 u75 75),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z504 74),Z4908,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z5552,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2342 u101 101),Z6668,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3333,Z7488,Z3333,Z3333⟩⟩,⟨⟨Z741,Z5030,Z741,Z741⟩,⟨(R u96 Z1657 96),Z5773,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),Z6863,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3566,(R Z7732 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5266,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1963,(R Z6126 u89 89),Z1963,Z1963⟩,⟨(R u113 Z2930 113),Z7085,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z321 u3 3),Z4720,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1371,Z5410,Z1371,Z1371⟩,⟨Z2204,(R Z6406 u89 89),Z2204,Z2204⟩,⟨Z3138,(R Z7356 u75 75),Z3138,Z3138⟩⟩,⟨⟨Z565,Z4931,Z565,Z565⟩,⟨(R u96 Z1558 96),Z5618,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6739,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,Z7525,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5067,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1760,Z5846,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R Z6922 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7796,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z176,Z3878,Z176,Z176⟩,⟨(R u85 Z1175 85),Z5317,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2032 48),(R Z6258 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,(R Z7122 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z353,Z4750,Z353,Z353⟩,⟨(R u32 Z1414 32),Z5442,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),(R Z6498 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 (R u118 Z3202 118) 122),Z7402,(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨Z634,Z4956,Z634,Z634⟩,⟨(R u96 Z1602 96),Z5692,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z6782 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R Z7582 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z941,Z5127,Z941,Z941⟩,⟨Z1811,Z5895,Z1811,Z1811⟩,⟨(R (R Z2651 u50 50) u51 51),Z6949,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3665⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4052,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1210 32),Z5346,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R Z6308 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,(R Z7293 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4843,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1456 96),Z5493,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6561,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7442 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z679,Z4984,Z679,Z679⟩,⟨(R u32 Z1638 32),Z5729,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2460 48),Z6809,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3527,Z7622,Z3527,Z3527⟩⟩,⟨⟨Z996,Z5178,Z996,Z996⟩,⟨Z1848,Z5992,Z1848,Z1848⟩,⟨(R u118 Z2776 118),Z6992,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5247,Z1038,Z1038⟩,⟨(R u37 Z1886 37),Z6076,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7062 u75 75),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z296 u69 69),Z4452,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z5383,Z1307,Z1307⟩,⟨(R (R Z2162 u10 10) u58 58),Z6363,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨Z3113,(R Z7325 u75 75),Z3113,Z3113⟩⟩,⟨⟨(R u74 Z508 74),Z4912,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u32 Z1530 32),Z5567,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2346 u101 101),Z6716,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3341,Z7494,Z3341,Z3341⟩⟩,⟨⟨(R Z771 u75 75),Z5053,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5784,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z6873,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3591,Z7740,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R u85 Z1124 85),Z5279,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1972 u101 101),Z6142,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u122 Z2978 122),Z7093,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z333,Z4734,Z333,Z333⟩,⟨Z1378,Z5416,Z1378,Z1378⟩,⟨Z2214,Z6414,Z2214,Z2214⟩,⟨(R Z3153 u117 117),(R Z7364 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 Z605 74),Z4935,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1573 32),Z5627,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6747,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3430,Z7533,Z3430,Z3430⟩⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨Z1765,Z5861,Z1765,Z1765⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6930 u75 75),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3639,Z7842,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,⟨(R u85 Z1185 85),Z5321,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2041 48),(R Z6270 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7131,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z365,Z4763,Z365,Z365⟩,⟨(R u32 Z1425 32),Z5459,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z6512 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u55 55),Z7410,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z647,Z4965,Z647,Z647⟩,⟨(R u96 Z1606 96),Z5697,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z6787,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,Z7590,Z3488,Z3488⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5139,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1817,Z5960,Z1817,Z1817⟩,⟨Z2671,Z6957,Z2671,Z2671⟩,Z3672⟩⟩,⟨⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R u32 Z1218 32),Z5356,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6316,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3049,(R Z7298 u75 75),Z3049,Z3049⟩⟩,⟨⟨(R u74 Z488 74),Z4854,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1472,Z5512,Z1472,Z1472⟩,⟨Z2302,Z6575,Z2302,Z2302⟩,⟨Z3317,Z7447,Z3317,Z3317⟩⟩,⟨⟨(R Z694 u10 10),Z4994,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2464 48),Z6817,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3533,(R Z7691 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z1010,Z5185,Z1010,Z1010⟩,⟨Z1856,Z6005,Z1856,Z1856⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7002,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3831,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1070 85),Z5255,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6098,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R Z2865 u55 55),Z7069,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z302,Z4536,Z302,Z302⟩,⟨(R (R Z1333 u10 10) u58 58),Z5391,(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨(R u74 Z2177 74),Z6374,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3120,(R (R Z7343 u75 75) u89 89),Z3120,Z3120⟩⟩,⟨⟨Z518,Z4920,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5600,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z6722,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3375,(R Z7512 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z777,Z5058,Z777,Z777⟩,⟨(R (R Z1734 u2 2) u33 33),Z5791,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2487 112),Z6888,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3613,Z7757,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z3869,Z161,Z161⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5298,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1992 37),(R Z6234 u75 75),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u122 Z2985 122),Z7098,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z343,Z4740,Z343,Z343⟩,⟨Z1404,Z5422,Z1404,Z1404⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,⟨Z3158,(R Z7381 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z618,Z4943,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5662,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R Z6769 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,Z7550,Z3437,Z3437⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5083,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5866,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2617 113),(R Z6935 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3645⟩⟩,⟨⟨⟨Z188,Z3977,Z188,Z188⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5332,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2050 48),(R Z6290 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3029,Z7143,Z3029,Z3029⟩⟩,⟨⟨Z379,Z4775,Z379,Z379⟩,⟨(R u32 Z1432 32),Z5472,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6533,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3254 119),Z7416,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z656,Z4969,Z656,Z656⟩,⟨(R u32 Z1628 32),Z5706,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),Z6796,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3496,Z7598,Z3496,Z3496⟩⟩,⟨⟨(R Z984 u81 81),Z5145,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨(R Z2675 u114 114),Z6962,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3699⟩⟩,⟨⟨⟨Z263,Z4148,Z263,Z263⟩,⟨(R u96 Z1235 96),Z5362,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6328,Z2110,Z2110⟩,⟨(R Z3075 u58 58),(R Z7306 u75 75),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u74 Z495 74),Z4888,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1485,Z5526,Z1485,Z1485⟩,⟨(R u37 Z2309 37),Z6594,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3321,Z7455,Z3321,Z3321⟩⟩,⟨⟨Z706,Z5004,Z706,Z706⟩,⟨(R u96 Z1648 96),Z5750,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2469 48),(R Z6833 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3542,(R Z7699 u89 89),Z3542,Z3542⟩⟩,⟨⟨Z1018,Z5192,Z1018,Z1018⟩,⟨Z1860,Z6024,Z1860,Z1860⟩,⟨(R u119 Z2819 119),Z7016,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨(R u37 Z1873 37),Z6046,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u119 Z2830 119),(R Z7053 u75 75),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z285,Z4229,Z285,Z285⟩,⟨(R u96 Z1244 96),Z5371,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2134,Z6349,Z2134,Z2134⟩,⟨Z3088,(R Z7313 u75 75),Z3088,Z3088⟩⟩,⟨⟨(R u74 Z501 74),Z4905,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1507 85),Z5543,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2334,Z6646,Z2334,Z2334⟩,⟨Z3327,Z7473,Z3327,Z3327⟩⟩,⟨⟨Z737,Z5020,Z737,Z737⟩,⟨(R u96 Z1654 96),Z5764,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z6849,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3560,(R Z7717 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5263,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1931 37),Z6114,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z7080,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z315,Z4677,Z315,Z315⟩,⟨Z1360,Z5398,Z1360,Z1360⟩,⟨Z2201,Z6397,Z2201,Z2201⟩,⟨(R Z3130 u57 57),(R (R Z7352 u75 75) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4926,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5610,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z6735,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R Z7521 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5064,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1751,Z5836,Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6895,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,Z7781,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,⟨Z1148,Z5309,Z1148,Z1148⟩,⟨(R u119 Z2022 119),(R (R Z6250 u75 75) u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z7118 u89 89),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨(R Z349 u69 69),Z4747,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1411 u75 75),Z5434,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2240 u75 75),Z6446,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3184 u54 54) u58 58),Z7398,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z628,Z4952,Z628,Z628⟩,⟨(R u96 Z1599 96),Z5681,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z6778 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,(R Z7578 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5108,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1798,Z5871,Z1798,Z1798⟩,⟨Z2648,Z6945,Z2648,Z2648⟩,Z3656⟩⟩,⟨⟨⟨Z193,Z4017,Z193,Z193⟩,⟨(R u32 Z1203 32),Z5343,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z6305 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3034,Z7161,Z3034,Z3034⟩⟩,⟨⟨Z403,Z4816,Z403,Z403⟩,⟨(R u96 Z1450 96),Z5481,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z6545,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7435 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z669 u69 69),Z4981,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1634 32),Z5720,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2437 112),Z6805,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,Z7616,Z3505,Z3505⟩⟩,⟨⟨Z990,Z5160,Z990,Z990⟩,⟨Z1844,Z5989,Z1844,Z1844⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z6983 u89 89),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z5226,Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z6062,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7058 u75 75),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z293,Z4333,Z293,Z293⟩,⟨(R (R Z1278 u9 9) u57 57),Z5375,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2141,(R Z6358 u89 89),Z2141,Z2141⟩,⟨Z3107,(R (R Z7321 u75 75) u89 89),Z3107,Z3107⟩⟩,⟨⟨(R u74 Z505 74),Z4909,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1521 32),Z5559,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2343 u101 101),Z6671,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3335,(R Z7490 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z747,Z5035,Z747,Z747⟩,⟨(R u96 Z1658 96),Z5778,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z6867,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3568,Z7734,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5267,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1967 118),Z6130,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2933 113),Z7086,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z322 u3 3),Z4728,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1374,Z5413,Z1374,Z1374⟩,⟨Z2205,(R Z6408 u89 89),Z2205,Z2205⟩,⟨Z3144,(R Z7360 u75 75),Z3144,Z3144⟩⟩,⟨⟨(R Z588 u10 10),Z4932,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1559 96),Z5620,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6741,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3424,Z7529,Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5068,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1761 u114 114),Z5849,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2604 113),(R Z6923 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,Z7821,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z177,Z3879,Z177,Z177⟩,⟨(R u85 Z1177 85),Z5318,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2035 48),(R Z6260 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,(R Z7127 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z354,Z4751,Z354,Z354⟩,⟨(R u32 Z1419 32),Z5455,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R Z6500 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,Z7404,Z3211,Z3211⟩⟩,⟨⟨(R Z639 u9 9),Z4957,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1603 96),Z5693,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z6783,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3460,(R Z7586 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z958 u51 51),Z5133,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1812,Z5930,Z1812,Z1812⟩,⟨(R (R Z2652 u50 50) u51 51),Z6950,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1212 32),Z5353,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),Z6310,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3046,(R Z7294 u75 75),Z3046,Z3046⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4846,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1457 96),Z5505,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6564,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7443 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z680,Z4990,Z680,Z680⟩,⟨(R u32 Z1639 32),Z5733,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2461 48),Z6811,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3528,Z7632,Z3528,Z3528⟩⟩,⟨⟨Z998,Z5182,Z998,Z998⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨(R u118 Z2780 118),Z6995,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3828,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1039,Z5250,Z1039,Z1039⟩,⟨(R u37 Z1887 37),Z6078,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7066 u75 75),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z297 u69 69),Z4480,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1309,Z5384,Z1309,Z1309⟩,⟨(R u122 Z2170 122),Z6365,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3114,(R Z7326 u75 75),Z3114,Z3114⟩⟩,⟨⟨(R u74 Z509 74),Z4915,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u32 Z1531 32),Z5571,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2347 u101 101),Z6717,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨(R Z773 u75 75),Z5055,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1712,Z5785,Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z6883,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3594,Z7748,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5280,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨(R u122 Z2979 122),Z7094,(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z334,Z4735,Z334,Z334⟩,⟨Z1380,Z5417,Z1380,Z1380⟩,⟨Z2223,Z6416,Z2223,Z2223⟩,⟨(R Z3155 u117 117),(R Z7368 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z606 74),Z4936,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1574 32),Z5633,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z6764 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,Z7537,Z3432,Z3432⟩⟩,⟨⟨Z894,Z5072,Z894,Z894⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6931 u75 75),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3641⟩⟩,⟨⟨⟨Z185,Z3884,Z185,Z185⟩,⟨(R u85 Z1186 85),Z5328,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2045 48),(R Z6272 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7135,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z372,Z4769,Z372,Z372⟩,⟨(R u32 Z1426 32),Z5464,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R Z6526 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3248 119),(R Z7412 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z648,Z4966,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5701,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z6792,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,Z7591,Z3489,Z3489⟩⟩,⟨⟨Z967,Z5141,Z967,Z967⟩,⟨Z1818,(R Z5966 u75 75),Z1818,Z1818⟩,⟨Z2672,Z6958,Z2672,Z2672⟩,Z3675⟩⟩,⟨⟨⟨Z249,Z4104,Z249,Z249⟩,⟨(R u32 Z1221 32),Z5357,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6322,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3050,(R Z7300 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R u74 Z489 74),Z4867,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1478,Z5513,Z1478,Z1478⟩,⟨(R u37 Z2303 37),Z6576,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3318,Z7451,Z3318,Z3318⟩⟩,⟨⟨(R Z697 u10 10),Z4995,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R Z6829 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3534,(R Z7695 u89 89),Z3534,Z3534⟩⟩,⟨⟨Z1015,Z5186,Z1015,Z1015⟩,⟨Z1857,Z6006,Z1857,Z1857⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7003,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5258,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6106 u75 75),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R Z2866 u54 54),(R Z7071 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z308,Z4572,Z308,Z308⟩,⟨(R u74 Z1347 74),Z5393,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u122 (R u74 Z2178 74) 122),Z6377,(R u122 (R u74 Z2178 74) 122),(R u122 (R u74 Z2178 74) 122)⟩,⟨Z3121,(R (R Z7344 u75 75) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z519,Z4921,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5601,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z6725,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3384,(R Z7513 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5059,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5830,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2501 49),(R Z6890 u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3614,Z7758,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3870,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5303,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2002 u55 55),(R Z6236 u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u122 Z2988 122),Z7100,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z344,Z4741,Z344,Z344⟩,⟨(R (R Z1407 u75 75) u89 89),Z5423,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2236,Z6428,Z2236,Z2236⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7382 u75 75),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z620,Z4944,Z620,Z620⟩,⟨(R u32 Z1578 32),Z5664,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,(R Z6770 u75 75),Z2401,Z2401⟩,⟨Z3439,Z7551,Z3439,Z3439⟩⟩,⟨⟨Z920,Z5091,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5867,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2628,Z6937,Z2628,Z2628⟩,Z3647⟩⟩,⟨⟨⟨Z189,Z3981,Z189,Z189⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5333,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2058 112),Z6293,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3030,Z7144,Z3030,Z3030⟩⟩,⟨⟨Z380,Z4778,Z380,Z380⟩,⟨(R u96 Z1440 96),Z5473,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6534,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3255 119),Z7417,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z663,Z4970,Z663,Z663⟩,⟨(R u32 Z1629 32),Z5707,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2433 112),Z6797,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩,⟨⟨(R Z985 u81 81),Z5146,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1828,Z5977,Z1828,Z1828⟩,⟨(R Z2676 u114 114),Z6964,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3701⟩⟩,⟨⟨⟨Z267,Z4153,Z267,Z267⟩,⟨(R u96 Z1236 96),Z5363,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,Z6342,Z2116,Z2116⟩,⟨(R Z3078 u58 58),(R Z7307 u75 75),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u74 Z497 74),Z4900,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1490 u21 21),Z5534,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u37 Z2312 37),Z6596,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3322,Z7459,Z3322,Z3322⟩⟩,⟨⟨(R u74 Z714 74),Z5007,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1650 96),Z5751,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z6838 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3553,(R Z7703 u89 89),Z3553,Z3553⟩⟩,⟨⟨Z1019,Z5196,Z1019,Z1019⟩,⟨Z1865,Z6026,Z1865,Z1865⟩,⟨(R u119 Z2820 119),Z7021,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z5211,Z1025,Z1025⟩,⟨(R u37 Z1874 37),Z6048,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u119 Z2831 119),(R Z7054 u75 75),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z287,Z4232,Z287,Z287⟩,⟨(R u96 Z1245 96),Z5372,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2135,Z6350,Z2135,Z2135⟩,⟨(R u122 Z3093 122),(R Z7314 u75 75),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u74 Z502 74),Z4906,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u85 Z1512 85),Z5544,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2337,Z6648,Z2337,Z2337⟩,⟨Z3328,Z7477,Z3328,Z3328⟩⟩,⟨⟨Z739,Z5023,Z739,Z739⟩,⟨(R u96 Z1655 96),Z5765,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z6854,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3561,(R Z7721 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5264,Z1095,Z1095⟩,⟨(R Z1950 u54 54),Z6118,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u122 (R u113 Z2924 113) 122),Z7081,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z316,Z4689,Z316,Z316⟩,⟨Z1362,Z5402,Z1362,Z1362⟩,⟨Z2202,Z6398,Z2202,Z2202⟩,⟨(R Z3131 u57 57),(R Z7353 u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4927,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5616,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R Z6737 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,Z7522,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5065,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1756,Z5837,Z1756,Z1756⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6900,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3619,Z7785,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z174,Z3876,Z174,Z174⟩,⟨(R (R Z1172 u21 21) u55 55),Z5311,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2023 119),(R (R Z6252 u75 75) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7119 u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R Z350 u69 69),Z4748,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5435,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2241 u75 75),Z6448,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u122 (R u118 Z3189 118) 122),(R Z7400 u89 89),(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨(R u96 Z1600 96),Z5683,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z6779,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3454,(R Z7579 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5110,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1800,Z5872,Z1800,Z1800⟩,⟨(R (R Z2649 u50 50) u51 51),Z6946,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4025,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),Z5344,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),(R Z6306 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,Z7162,Z3035,Z3035⟩⟩,⟨⟨Z404,Z4821,Z404,Z404⟩,⟨(R u96 Z1451 96),Z5483,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z6547,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7437 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z670 u69 69),Z4982,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1636 32),Z5727,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R Z6807 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3506,Z7617,Z3506,Z3506⟩⟩,⟨⟨Z992,Z5167,Z992,Z992⟩,⟨Z1846,Z5990,Z1846,Z1846⟩,⟨(R u118 Z2774 118),(R Z6986 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,Z5230,Z1036,Z1036⟩,⟨(R u37 Z1881 37),Z6066,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7059 u75 75),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z294 u69 69),Z4352,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5381,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2158 u10 10),(R Z6360 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3108,(R Z7322 u75 75),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z506 74),Z4910,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1522 32),Z5561,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,Z6672,Z2344,Z2344⟩,⟨Z3337,Z7491,Z3337,Z3337⟩⟩,⟨⟨Z748,Z5041,Z748,Z748⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5781,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2480 112),Z6868,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3572,Z7735,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u54 54),Z5272,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1968,Z6134,Z1968,Z1968⟩,⟨(R u113 Z2936 113),Z7088,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z323 u3 3),Z4732,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1375,Z5414,Z1375,Z1375⟩,⟨Z2206,Z6409,Z2206,Z2206⟩,⟨Z3150,(R Z7361 u75 75),Z3150,Z3150⟩⟩,⟨⟨Z590,Z4933,Z590,Z590⟩,⟨(R u96 Z1560 96),Z5624,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6742,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3427,Z7530,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5069,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u114 114),Z5851,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2605 113),(R Z6925 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,Z7822,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z180,Z3880,Z180,Z180⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5319,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2038 48),(R Z6266 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,Z7128,Z3009,Z3009⟩⟩,⟨⟨Z357,Z4756,Z357,Z357⟩,⟨(R u32 Z1420 32),Z5456,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),(R Z6506 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,Z7405,Z3234,Z3234⟩⟩,⟨⟨(R Z640 u9 9),Z4958,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1604 96),Z5694,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),Z6784,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,(R Z7587 u89 89),Z3463,Z3463⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5137,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1814,Z5951,Z1814,Z1814⟩,⟨Z2659,Z6952,Z2659,Z2659⟩,Z3668⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4065,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u32 Z1215 32),Z5354,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z6312,Z2083,Z2083⟩,⟨Z3047,(R (R Z7296 u75 75) u89 89),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z450 65),Z4848,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1458 96),Z5507,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6566,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7444,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z692 u10 10),Z4992,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1640 32),Z5743,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2462 48),Z6812,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3530,(R Z7688 u89 89),Z3530,Z3530⟩⟩,⟨⟨Z999,Z5183,Z999,Z999⟩,⟨Z1852,Z5996,Z1852,Z1852⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6999,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1040,Z5252,Z1040,Z1040⟩,⟨(R u37 Z1891 37),Z6080,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2840,(R Z7067 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R Z298 u69 69),Z4492,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1312,Z5385,Z1312,Z1312⟩,⟨(R u74 Z2171 74),Z6367,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3115,(R Z7330 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z510 74),Z4916,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u32 Z1532 32),Z5597,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,Z6718,Z2348,Z2348⟩,⟨Z3357,Z7499,Z3357,Z3357⟩⟩,⟨⟨Z774,Z5056,Z774,Z774⟩,⟨Z1723,Z5787,Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z6886,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3595,Z7752,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨(R u85 Z1126 85),Z5287,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1981 37),Z6162,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u122 Z2982 122),(R Z7096 u89 89),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z335,Z4736,Z335,Z335⟩,⟨Z1381,Z5418,Z1381,Z1381⟩,⟨Z2227,Z6422,Z2227,Z2227⟩,⟨(R Z3156 u117 117),(R Z7369 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z611,Z4940,Z611,Z611⟩,⟨(R u32 Z1575 32),Z5637,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z6765 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z7538,Z3433,Z3433⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5077,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5864,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),Z6932,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩⟩,⟨⟨⟨Z186,Z3885,Z186,Z186⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5330,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2047 48),(R Z6286 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7136,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4772,Z377,Z377⟩,⟨(R u32 Z1430 32),Z5465,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R Z6528 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3250,Z7413,Z3250,Z3250⟩⟩,⟨⟨Z650,Z4967,Z650,Z650⟩,⟨(R u96 Z1608 96),Z5702,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),Z6793,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,Z7595,Z3491,Z3491⟩⟩,⟨⟨Z971,Z5143,Z971,Z971⟩,⟨Z1819,Z5970,Z1819,Z1819⟩,⟨Z2673,(R Z6960 u89 89),Z2673,Z2673⟩,Z3684⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,⟨(R u96 Z1229 96),Z5359,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6324,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3051,(R Z7301 u75 75),Z3051,Z3051⟩⟩,⟨⟨(R u74 Z491 74),Z4878,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1479,Z5514,Z1479,Z1479⟩,⟨Z2305,Z6578,Z2305,Z2305⟩,⟨Z3319,Z7452,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z702 74),Z4996,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1646 96),Z5748,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),(R Z6830 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3536,(R Z7696 u89 89),Z3536,Z3536⟩⟩,⟨⟨Z1016,Z5189,Z1016,Z1016⟩,⟨Z1858,Z6008,Z1858,Z1858⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7007,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3850,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5259,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u37 (R Z1896 u33 33) 37),(R Z6108 u75 75),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z7072,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z309,Z4604,Z309,Z309⟩,⟨(R u122 (R u74 Z1349 74) 122),Z5394,(R u122 (R u74 Z1349 74) 122),(R u122 (R u74 Z1349 74) 122)⟩,⟨(R u74 Z2180 74),Z6378,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3125,(R (R Z7346 u75 75) u89 89),Z3125,Z3125⟩⟩,⟨⟨Z522,Z4922,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5603,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z6729,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3385,(R Z7515 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5060,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5831,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6891,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3615,Z7768,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3871,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5304,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u119 Z2009 119),(R Z6238 u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u122 (R Z2993 u114 114) 122),Z7101,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z345,Z4742,Z345,Z345⟩,⟨(R Z1408 u89 89),Z5424,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2237 u75 75),Z6442,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z7386 u75 75),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z621,Z4945,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5668,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R Z6772 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7555,Z3445,Z3445⟩⟩,⟨⟨(R Z930 u81 81),Z5097,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5868,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z6939,Z2645,Z2645⟩,Z3649⟩⟩,⟨⟨⟨Z190,Z3984,Z190,Z190⟩,⟨Z1191,Z5334,Z1191,Z1191⟩,⟨(R u112 Z2061 112),Z6294,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,Z7152,Z3031,Z3031⟩⟩,⟨⟨Z391,Z4779,Z391,Z391⟩,⟨(R u96 Z1444 96),Z5474,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6535,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,Z7421,Z3260,Z3260⟩⟩,⟨⟨(R Z665 u69 69),Z4971,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1630 32),Z5712,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2434 112),Z6799,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3500,Z7603,Z3500,Z3500⟩⟩,⟨⟨(R Z986 u81 81),Z5147,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1830,Z5978,Z1830,Z1830⟩,⟨(R Z2677 u114 114),Z6969,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3703⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4172,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1238 96),Z5368,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2130,Z6344,Z2130,Z2130⟩,⟨(R u122 Z3080 122),(R (R Z7309 u75 75) u89 89),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u74 Z498 74),Z4902,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1500 85),Z5535,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u37 Z2313 37),Z6598,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3323,Z7460,Z3323,Z3323⟩⟩,⟨⟨Z721,Z5012,Z721,Z721⟩,⟨(R u96 Z1651 96),Z5752,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z6842,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3555,(R Z7704 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z1021,Z5197,Z1021,Z1021⟩,⟨Z1866,Z6030,Z1866,Z1866⟩,⟨(R u119 Z2821 119),Z7025,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29738 ok29738)
