import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 137447141163046) (lf 57349)) (node (lf 1342104577746755594) (lf 1135024764781297750) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 114912724033677) (lf 9076464691784659927048) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528440148023) (lf 909805197839646734) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1108016358136594474) (lf 1171471)) (node (lf 29140480991253) (lf 6420178592157042720796) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 8560172030501967134728) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061708850118846) (lf 8560172037099036901396) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 30238650343447) (lf 131952334995496) (lf 108859436449862) (lf 30238650343447)) (node (lf 138001528610971) (lf 918828887084433452) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869853) (lf 76973598867468) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 7453367393773962166294) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 3355754529) (lf 1630403) (lf 1630403)) (node (lf 1080994218401956012) (lf 693632410356760590) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3457357) (lf 135247849373732) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006706695) (lf 878304191582781456) (lf 130849266352166) (lf 1006706695)) (node (lf 1062952877965025420) (lf 6420151563962208682000) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100949364644900102929465358) (lf 8559982879317617229832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113643749955257345633878072) (lf 675621311321653268) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113261375897743) (lf 1134996726765027356) (lf 1107994367903711282) (lf 113261375897743)) (node (lf 34638307680295) (lf 9298113862040845713436) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215052822) (lf 1071931485487513608) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 8781695095570539806740) (lf 3318163) (lf 3318163))) (node (node (lf 963870386017198226) (lf 954870334929666092) (lf 1062960570519355466) (lf 963870386017198226)) (node (lf 12685107381) (lf 74769341095944) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 882782497342373900) (lf 8523603999) (lf 8523603999)) (node (lf 3522857) (lf 1107967979624742934) (lf 3522857) (lf 3522857))) (node (node (lf 86441664369572614550798358) (lf 1080966176089964602) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47833655336967) (lf 107757643005985) (lf 47833655336967) (lf 47833655336967)) (node (lf 1144046262788374734) (lf 1071934784022020110) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3440987) (lf 135247849472036) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869319544422404) (lf 734173610880778264) (lf 127550328553514) (lf 79791760605869319544422404)) (node (lf 104465417232526) (lf 9297870661063897497616) (lf 104465417232526) (lf 104465417232526)) (node (lf 1071970524325265550) (lf 891787497707978760) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140204713140443) (lf 891794094777729044) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 114910844559501) (lf 918841536971112478) (lf 127551134302258) (lf 114910844559501)) (node (lf 135252682399894) (lf 783713201413275678) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901717) (lf 7305550241306580729868) (lf 8120901717) (lf 8120901717)) (node (lf 3375377) (lf 891795194289356822) (lf 3375377) (lf 3375377))) (node (node (lf 119309428007061) (lf 954870335063883822) (lf 1126035154961088628) (lf 119309428007061)) (node (lf 4228309039) (lf 78068681285646) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642313) (lf 909804096046317580) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 1107970178647638042) (lf 3391803) (lf 3391803))) (node (node (lf 1319069) (lf 138549404860488) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 630578717978099720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507192074417) (lf 909805195020812302) (lf 132507192074417) (lf 132507192074417)) (node (lf 3342701) (lf 1062960569982205988) (lf 3342701) (lf 3342701)))) (node (node (node (lf 42334217674763) (lf 918841536568459288) (lf 1126008766681628714) (lf 42334217674763)) (node (lf 11879702701) (lf 711652306692849688) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 74774575661064) (lf 14027432081) (lf 14027432081)) (node (lf 140754468946108) (lf 81369363726356) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 46732801187861) (lf 107214061027368) (lf 8560199085085080240196) (lf 46732801187861)) (node (lf 16711622837) (lf 95662343831592) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 7453160222693544607756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 891795194289405974) (lf 3522841) (lf 3522841))) (node (node (lf 120407194837147) (lf 954862087988478004) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371806279240076607646) (lf 82465788272662) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846250187) (lf 666610813532012558) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 882790197145141274) (lf 3162439) (lf 3162439))) (node (node (lf 1324087979945549830) (lf 981897979403911246) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 59928551710789) (lf 8781289765007005958152) (lf 59928551710789) (lf 59928551710789)) (node (lf 974931) (lf 1107963581577969678) (lf 974931) (lf 974931)) (node (lf 3424633) (lf 130849669234724) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1071964470836232230) (lf 1597587)) (node (lf 33538124898341) (lf 1117012565295038554) (lf 33538124898341) (lf 33538124898341)) (node (lf 936861435992506508) (lf 675614714251886600) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826975031351) (lf 8707908115977032499214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863667727) (lf 837759151358033948) (lf 107757643006002) (lf 43433863667727)) (node (lf 33538661720085) (lf 7600770212876601507868) (lf 33538661720085) (lf 33538661720085)) (node (lf 14497259716) (lf 8560181037701221892104) (lf 14497259716) (lf 14497259716)) (node (lf 1056881) (lf 891794095583313940) (lf 1056881) (lf 1056881))) (node (node (lf 47832447049751) (lf 783720904101576748) (lf 1044943972986585158) (lf 47832447049751)) (node (lf 137451705688218) (lf 7896026217641687826484) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369933) (lf 909804095509151756) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 9076680872263355498518) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186381) (lf 102265520717882) (lf 103914386186381) (lf 103914386186381)) (node (lf 42336097181701) (lf 130849265991713) (lf 42336097181701) (lf 42336097181701)) (node (lf 69826572574799) (lf 7305604285601620901902) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195219) (lf 127550328487972) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1543626759) (lf 918841536031588368) (lf 1071984262045827110) (lf 1543626759)) (node (lf 26941189349391) (lf 5829873768000938803216) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 74770146426888) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904835801273) (lf 8781325800401094754324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 82209907356971112272592904) (lf 774708756708950046) (lf 1062960569982206002) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 86866250760222) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 8781695088973470040072) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 1062930883705405460) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 1116987276527599660) (lf 130849669234770) (lf 13745439023113)) (node (lf 12685058221) (lf 1107960283781840904) (lf 12685058221) (lf 12685058221)) (node (lf 778273) (lf 1044912086343630860) (lf 778273) (lf 778273)) (node (lf 3309867) (lf 1125982378402938902) (lf 3309867) (lf 3309867))) (node (node (lf 105014032031895) (lf 1144021520219095098) (lf 105014032031895) (lf 105014032031895)) (node (lf 1468220762757849094) (lf 111059332120650) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1144045712696787118) (lf 882783596853903374) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3408225) (lf 1044942872669356068) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1245321) (lf 878296495538143256) (lf 135247849472042) (lf 1245321)) (node (lf 130854635823246) (lf 5829873772398985314328) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965263) (lf 1062924286098194440) (lf 7583965263) (lf 7583965263)) (node (lf 1144052860663447770) (lf 1071938082556903444) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 7674638256168252850316) (lf 963859941058854942) (lf 1126029657402867762) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 6715425577628246376478) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 9076437672385918910476) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 82471157006358) (lf 3490065) (lf 3490065))) (node (node (lf 7969822190145161576596) (lf 1116988376039227438) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341871) (lf 891790796242821134) (lf 8523341871) (lf 8523341871)) (node (lf 1621361844068098088) (lf 1071933684510769164) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408193) (lf 1062934181702877210) (lf 3408193) (lf 3408193))) (node (node (lf 24741763391493) (lf 954875282128011340) (lf 24741763391493) (lf 24741763391493)) (node (lf 43435877294091) (lf 9076428662987640897544) (lf 43435877294091) (lf 43435877294091)) (node (lf 132507057660081) (lf 1071934784022069262) (lf 132507057660081) (lf 132507057660081)) (node (lf 3309935) (lf 127550328815652) (lf 3309935) (lf 3309935)))) (node (node (node (lf 42334217707533) (lf 963859940656201752) (lf 1071967769371164714) (lf 42334217707533)) (node (lf 16174686381) (lf 6862900447727854010392) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 891787497708077064) (lf 5839167571) (lf 5839167571)) (node (lf 69827243729007) (lf 882786895388885012) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99516071190675) (lf 107214597963816) (lf 107759924822084) (lf 99516071190675)) (node (lf 33539064487979) (lf 963870381587218472) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 693631310845132812) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375389) (lf 1107967979624415254) (lf 3375389) (lf 3375389))) (node (node (lf 102815008776339) (lf 981883685752750132) (lf 102815008776339) (lf 102815008776339)) (node (lf 466977) (lf 82468875280406) (lf 466977) (lf 466977)) (node (lf 62129722466349) (lf 666610817961197582) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342663) (lf 909811792627712026) (lf 3342663) (lf 3342663))) (node (node (lf 22542605918217) (lf 1144027565989544014) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468997) (lf 5534689829625983565832) (lf 59929625468997) (lf 59929625468997)) (node (lf 679987) (lf 8707745986390446866446) (lf 679987) (lf 679987)) (node (lf 3539321) (lf 107756703268902) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 2483101701) (lf 734173610343907344) (lf 108857154650150) (lf 2483101701)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 675614716399370248) (lf 1695823) (lf 1695823)) (node (lf 140204310192311) (lf 8781713106670514438158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 81605370723245044522893318) (lf 927831143905607708) (lf 107759924707378) (lf 81605370723245044522893318)) (node (lf 93091568025198314593337364) (lf 9150296715071022415900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118761551593620) (lf 9076689871766028861448) (lf 118761551593620) (lf 118761551593620)) (node (lf 2105585) (lf 909808494092828692) (lf 2105585) (lf 2105585))) (node (node (lf 100615582834835) (lf 837764099630121004) (lf 1062960569982271562) (lf 100615582834835)) (node (lf 4094124061) (lf 963870381587365942) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 76969169731596) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 9076689879462610255894) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228692) (lf 927843788759089210) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459212463588810756) (lf 107756703334433) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1648379043718479918) (lf 8781343811501069385742) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3391829) (lf 137447141097508) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764917767) (lf 963859940119330832) (lf 1108016358136594470) (lf 4764917767)) (node (lf 25841409253391) (lf 6420178585559972954128) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 74772293910536) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445854497302006923448) (lf 693635709831168020) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 79724190736521) (lf 810737553727979550) (lf 1126010965704917042) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 1134993975837786142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270018969750) (lf 1071931485890396168) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211529) (lf 1125981278891311124) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252200188107210760) (lf 878300895061114926) (lf 1126035154961088594) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 882782497342234636) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 1107962482066341900) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457327) (lf 84665751076890) (lf 3457327) (lf 3457327))) (node (node (lf 855771900802187406) (lf 116559171977288) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 44535120453701) (lf 10805477458) (lf 44535120453701) (lf 44535120453701)) (node (lf 111225898279995991999184944) (lf 1044913185855160334) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3514795) (lf 1107993268392067108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 878300893584719896) (lf 1062957271447273514) (lf 5033271307)) (node (lf 3288719377) (lf 6862891440528599253016) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1125974681820905480) (lf 5436448785) (lf 5436448785)) (node (lf 2072701) (lf 81369363693588) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1080953531370700830) (lf 135247850012722) (lf 10403094675)) (node (lf 8120639541) (lf 7896017198347805163550) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 666609713215078412) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 891795194289373206) (lf 3227927) (lf 3227927))) (node (node (lf 32437673631771) (lf 878301994975412276) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 1071934784021995534) (lf 12819325087) (lf 12819325087)) (node (lf 16644964585) (lf 1044912087149379596) (lf 16644964585) (lf 16644964585)) (node (lf 3522881) (lf 84667898675226) (lf 3522881) (lf 3522881))) (node (node (lf 1315079681447600132) (lf 981896879892283468) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1486237360290619402) (lf 639585916427550728) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9445818464107209818288) (lf 882783596854001678) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3441009) (lf 137447141425188) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112710479126669) (lf 1134996726496591896) (lf 7785300010) (lf 112710479126669)) (node (lf 3691421747) (lf 954846689523728408) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1062924286098292744) (lf 1744981) (lf 1744981)) (node (lf 115457138711701987074490430) (lf 1044916484390141972) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 117108525703317) (lf 13086818344) (lf 9076843027138708570180) (lf 117108525703317)) (node (lf 34638576050203) (lf 981896874993221672) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003407790235) (lf 9224065668171392303116) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490077) (lf 82468875419670) (lf 3490077) (lf 3490077))) (node (node (lf 981871590655615122) (lf 1144013272338382900) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 891797397272313882) (lf 1564857) (lf 1564857)) (node (lf 1639378441399271468) (lf 675618012249899022) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3539273) (lf 9224434971037418749978) (lf 3539273) (lf 3539273))) (node (node (lf 57727112224777) (lf 1080980469741125716) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 666607514460258312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867061) (lf 891790797048430606) (lf 68727597867061) (lf 68727597867061)) (node (lf 3391869) (lf 107756703334438) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 4630618117) (lf 783715955024183312) (lf 1126008766681628710) (lf 4630618117)) (node (lf 130304812884109) (lf 1144052854756982908) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 9076473698983914684424) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654554370230) (lf 1107963581578510350) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 113811198828687) (lf 981874339434151964) (lf 1044943972181000242) (lf 113811198828687)) (node (lf 12617949332) (lf 8043591149838238384156) (lf 12617949332) (lf 12617949332)) (node (lf 65426781003799) (lf 8781559980984648679432) (lf 65426781003799) (lf 65426781003799)) (node (lf 3227907) (lf 1062930883168321556) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 918828892922937388) (lf 1126010965704982602) (lf 100615985488019)) (node (lf 8389107765) (lf 9298113888429124780108) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 76971317215244) (lf 8523604055) (lf 8523604055)) (node (lf 3375401) (lf 1044917583902031894) (lf 3375401) (lf 3375401))) (node (node (lf 17044242358287) (lf 963872585778118714) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924366530) (lf 17247649842) (lf 116561924366530) (lf 116561924366530)) (node (lf 140203907735759) (lf 891790796242845710) (lf 140203907735759) (lf 140203907735759)) (node (lf 3424599) (lf 127550328553508) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 1134996725959720976) (lf 107756703334442) (lf 40133852274697)) (node (lf 61027123585063) (lf 7526983229984559317008) (lf 61027123585063) (lf 61027123585063)) (node (lf 1071971074416656582) (lf 1107960283042971656) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 69827377979451) (lf 81366410887188) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114908697059465) (lf 878304192522305566) (lf 7785300018) (lf 114908697059465)) (node (lf 135252682408119) (lf 7895981169550786134046) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401673) (lf 639588115316588556) (lf 5973401673) (lf 5973401673)) (node (lf 3326221) (lf 9076491721079005593622) (lf 3326221) (lf 3326221))) (node (node (lf 119307280507029) (lf 918829992434565166) (lf 9224480049914646020200) (lf 119307280507029)) (node (lf 4228341815) (lf 1071933684510367756) (lf 4228341815) (lf 4228341815)) (node (lf 1925283) (lf 882782500563746828) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 84670180261914) (lf 3359031) (lf 3359031))) (node (node (lf 270365) (lf 119857706909768) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 5460866824533992112136) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192107241) (lf 1125977980355788814) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309929) (lf 1071965570347876388) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2885902347) (lf 878304192119652376) (lf 108857154650154) (lf 2885902347)) (node (lf 7583703085) (lf 8855139800492854706200) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 909801896485928968) (lf 14027448525) (lf 14027448525)) (node (lf 114852675792886373586534460) (lf 1107966880112754708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29139004497941) (lf 1144021518340046878) (lf 8560181070686570725444) (lf 29139004497941)) (node (lf 12416639157) (lf 7527109338470707314718) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 8707529812508821061644) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 82471157022742) (lf 3408153) (lf 3408153))) (node (node (lf 10404224882845128286218) (lf 107214463893556) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325175) (lf 882786895388745748) (lf 17114325175) (lf 17114325175)) (node (lf 16846266603) (lf 9076861010750892507148) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 84670180376602) (lf 3227973) (lf 3227973))) (node (node (lf 30239724199943) (lf 1144026466477916236) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 7305550239107557474312) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1007733) (lf 1044913185855258638) (lf 1007733) (lf 1007733)) (node (lf 3539313) (lf 1108013059601661988) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112160656195725) (lf 878288799225069596) (lf 127551134302250) (lf 112160656195725)) (node (lf 1482805) (lf 7896017195049270280216) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1125974681821003784) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153061709118619886) (lf 1107966880112853012) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 954848893111279762) (lf 116559171977256) (lf 909835984165224518) (lf 954848893111279762)) (node (lf 67623924883483) (lf 6862999537914772619308) (lf 67623924883483) (lf 67623924883483)) (node (lf 137453651968154) (lf 909804095509135372) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440927) (lf 82471157121046) (lf 3440927) (lf 3440927))) (node (node (lf 15944730714125) (lf 927841589735833654) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 108856349065249) (lf 1548449) (lf 1548449)) (node (lf 132507057627309) (lf 7453160223793056235534) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260747) (lf 127550328455204) (lf 3260747) (lf 3260747))) (node (node (lf 25841543503883) (lf 1144030866671910996) (lf 25841543503883) (lf 25841543503883)) (node (lf 130305886871749) (lf 666607517144612872) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147479) (lf 909805195557945358) (lf 8121147479) (lf 8121147479)) (node (lf 3506557) (lf 127550328553510) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 909834881834975270) (lf 90117)) (node (lf 1342104577880973322) (lf 1144031964036055126) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 130306155323533) (lf 675614713312362504) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800663) (lf 1071934784022396942) (lf 8523800663) (lf 8523800663))) (node (node (lf 25840603766799) (lf 810737553593761820) (lf 135247850012714) (lf 25840603766799)) (node (lf 64324987412517) (lf 6641539521041959993372) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 8707745983091911983112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1056895) (lf 8707745989688981749780) (lf 1056895) (lf 1056895))) (node (node (lf 47830836387863) (lf 136350381572136) (lf 1107994367903809606) (lf 47830836387863)) (node (lf 104466222637210) (lf 9150539918246993887276) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820749) (lf 1107962482066227212) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 882787995840184342) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736230924) (lf 1116992774085738550) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 108856349081633) (lf 1663171) (lf 1663171)) (node (lf 1135037413930401964) (lf 693632410490978318) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3490125) (lf 3355787300) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543577607) (lf 89619861930000) (lf 7785300006) (lf 1543577607)) (node (lf 129754989961356) (lf 6641512492847125954576) (lf 129754989961356) (lf 129754989961356)) (node (lf 100949364644900102929432590) (lf 693629117190586376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775456473) (lf 7231799298206673846292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 1144003926019784732) (lf 1126008766681628722) (lf 1187857)) (node (lf 34638307680279) (lf 783713199668396062) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415303) (lf 74774575988744) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 1044916485195890708) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419859607) (lf 963864889196724268) (lf 1071984262045827154) (lf 963870386419859607)) (node (lf 12685107373) (lf 74770146402312) (lf 12685107373) (lf 12685107373)) (node (lf 778333) (lf 891789696731332620) (lf 778333) (lf 778333)) (node (lf 3162411) (lf 9076843001849941131286) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614550798350) (lf 1116994973108994106) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834057990151) (lf 107759924707361) (lf 47834057990151) (lf 47834057990151)) (node (lf 1144046262788374702) (lf 78073110495246) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3490139) (lf 137447141163044) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10201727113) (lf 878288798956634136) (lf 129749620244522) (lf 10201727113)) (node (lf 130854635831471) (lf 783705503087001616) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712209) (lf 909801896485896200) (lf 1712209) (lf 1712209)) (node (lf 140204713140411) (lf 81369363677204) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 114910844559497) (lf 927831144039825438) (lf 1108013059601662002) (lf 114910844559497)) (node (lf 1515577) (lf 7527055295275178770462) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 8707502790911056789516) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 82468875304982) (lf 3408145) (lf 3408145))) (node (node (lf 119309428007049) (lf 963865988708352046) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 78073983025166) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642281) (lf 8707773006888699510796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 84665751126042) (lf 3506491) (lf 3506491))) (node (node (lf 1319065) (lf 139648916504648) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485861384) (lf 7231754255613330292744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507191877809) (lf 78070828843022) (lf 132507191877809) (lf 132507191877809)) (node (lf 3211631) (lf 1071967769371164708) (lf 3211631) (lf 3211631)))) (node (node (node (lf 15944059559941) (lf 927831143637172248) (lf 111056177938474) (lf 15944059559941)) (node (lf 11879702673) (lf 6346391613663047041048) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 1107960283043020808) (lf 16174948497) (lf 16174948497)) (node (lf 1153060609606910140) (lf 1071938082556952596) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10182981059645284720644) (lf 98966985670696) (lf 909834884653596740) (lf 10182981059645284720644)) (node (lf 16711622809) (lf 918829986595848232) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 675616915422625804) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244315) (lf 82468875354134) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 954870335466537012) (lf 102814874558611) (lf 102814874558611)) (node (lf 516157) (lf 82465922490390) (lf 516157) (lf 516157)) (node (lf 1941613) (lf 7231790287708884205582) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 891797394118197274) (lf 3211591) (lf 3211591))) (node (node (lf 1324087980348203014) (lf 1080977171206242382) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 42336231399437) (lf 639585921662042120) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1125977980355887118) (lf 974899) (lf 974899)) (node (lf 3449251) (lf 1108016358136594468) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13020446866) (lf 734170311808974864) (lf 107759924707366) (lf 13020446866)) (node (lf 24741897609229) (lf 1135026963804553306) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697804) (lf 7231799291609604079624) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140204444672215) (lf 8781695092272004923406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 81604190059559036492267526) (lf 878304192388087836) (lf 1044942872669356082) (lf 81604190059559036492267526)) (node (lf 64325524299813) (lf 7822131141761518780444) (lf 64325524299813) (lf 64325524299813)) (node (lf 14497259668) (lf 8707754990291166740488) (lf 14497259668) (lf 14497259668)) (node (lf 2105599) (lf 8781541973183208931348) (lf 2105599) (lf 2105599))) (node (node (lf 10256632915856673923078) (lf 810742501865848876) (lf 9076843028238220197958) (lf 10256632915856673923078)) (node (lf 1548349) (lf 7896044232040197341236) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1044912086343532556) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 891795195094941718) (lf 3326245) (lf 3326245))) (node (node (lf 103914386137229) (lf 107214866546746) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692805) (lf 3355787297) (lf 46734143692805) (lf 46734143692805)) (node (lf 69826572574767) (lf 7453178238191565750286) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227987) (lf 130849266024484) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2617368583) (lf 927831143100301328) (lf 1108013059601661990) (lf 2617368583)) (node (lf 26941189316623) (lf 7895909104260166680592) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 882780298319003656) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153058410315186392) (lf 675621315750838292) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 82209907429036952849072140) (lf 878296495940796446) (lf 1071967769371164722) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 927828389891735582) (lf 65424633258007) (lf 65424633258007)) (node (lf 135254427492550) (lf 1044909888126124040) (lf 135254427492550) (lf 135254427492550)) (node (lf 3514795) (lf 1071938082960162836) (lf 3514795) (lf 3514795))) (node (node (lf 84626873552489231146975240) (lf 1135001675037114412) (lf 1108016358136594514) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 639588115115261964) (lf 12685058205) (lf 12685058205)) (node (lf 761889) (lf 1062926485121548300) (lf 761889) (lf 761889)) (node (lf 3326251) (lf 9224480004834669281302) (lf 3326251) (lf 3326251))) (node (node (lf 105014032031887) (lf 112161125400648) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570228418) (lf 1071967769371164705) (lf 117661570228418) (lf 117661570228418)) (node (lf 1974385) (lf 891790796242862094) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 1062957271447273508) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10201727113) (lf 783715955561054232) (lf 137447141163050) (lf 10201727113)) (node (lf 1450033) (lf 6346382606463792283672) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 1071931485487153160) (lf 5436465169) (lf 5436465169)) (node (lf 1144052860663447738) (lf 81371645378580) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 7674638256168252850312) (lf 963877533244899358) (lf 130849669234738) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 6862999530218191224862) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 5534689831825006821388) (lf 14564384981) (lf 14564384981)) (node (lf 3522833) (lf 1107967979624366102) (lf 3522833) (lf 3522833))) (node (node (lf 7969822190145161576584) (lf 1135002774548742190) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 78070828769294) (lf 8523341855) (lf 8523341855)) (node (lf 1621357445551554600) (lf 76973599244300) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440961) (lf 882790193923768346) (lf 3440961) (lf 3440961))) (node (node (lf 29140078338053) (lf 954875284275494988) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175256455500821782538) (lf 5534662808028219293704) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132506789224625) (lf 78073110544398) (lf 132506789224625) (lf 132506789224625)) (node (lf 3342703) (lf 130849266352164) (lf 3342703) (lf 3342703)))) (node (node (node (lf 42334217805837) (lf 981874339165716504) (lf 111058459639850) (lf 42334217805837)) (node (lf 16174686353) (lf 783709901133512728) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 909801896485994504) (lf 6107603027) (lf 6107603027)) (node (lf 115457138711704186634747966) (lf 891794094777843732) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 117108257235091) (lf 102265520603176) (lf 1107993268392181828) (lf 117108257235091)) (node (lf 33539064422427) (lf 113254932742184) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961290) (lf 693631311247785996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391773) (lf 882787994900512790) (lf 3391773) (lf 3391773))) (node (node (lf 120407194820755) (lf 1080962877555081268) (lf 120407194820755) (lf 120407194820755)) (node (lf 401441) (lf 1044917583901630486) (lf 401441) (lf 401441)) (node (lf 68726792233005) (lf 5682272792713718054926) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424585) (lf 1071941381092163610) (lf 3424585) (lf 3424585))) (node (node (lf 57727112241189) (lf 963886879429279828) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 5682263782215928414216) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566549) (lf 8781532962685419290638) (lf 8389566549) (lf 8389566549)) (node (lf 3187075) (lf 111055640805414) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630585349) (lf 878288798419763216) (lf 1044943972181000230) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 1144046257687216240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139655) (lf 8559964864919107715080) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654621749462) (lf 1071934784425279502) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 96217938927759) (lf 954852741669879836) (lf 1107993268392067122) (lf 96217938927759)) (node (lf 103366442524820) (lf 9297870667660967264284) (lf 103366442524820) (lf 103366442524820)) (node (lf 1761367) (lf 909801897023062024) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 8781559987581718446100) (lf 3162371) (lf 3162371))) (node (node (lf 100615985504407) (lf 878304193461829676) (lf 1071967769371230282) (lf 100615985504407)) (node (lf 8389107771) (lf 1080976068271767624) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 882782497342308364) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 9224263832052555104278) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413228684) (lf 927848738104918074) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459212463857246212) (lf 5503336481) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 13503584177088541343790) (lf 78067876003854) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3424597) (lf 108856349179940) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4765048839) (lf 981874338628845584) (lf 135247850012710) (lf 4765048839)) (node (lf 61026049810471) (lf 6641539514444890226704) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 1044909887320260616) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058409375531192) (lf 7231817312605183361044) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 97316511015053) (lf 878300893987373086) (lf 127550328815666) (lf 97316511015053)) (node (lf 135802102669463) (lf 774706002158518302) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254360244374) (lf 9076870015751124008968) (lf 135254360244374) (lf 135254360244374)) (node (lf 3293449) (lf 693636808537489430) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107194376) (lf 819750800632234030) (lf 1062977063193772136) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 891789696731193356) (lf 16980091037) (lf 16980091037)) (node (lf 1777873) (lf 1125976880844259340) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 909811792090529818) (lf 3277107) (lf 3277107))) (node (node (lf 855771900802154638) (lf 116561319460936) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 48933166964805) (lf 17247928402) (lf 48933166964805) (lf 48933166964805)) (node (lf 111225898279995991998988336) (lf 1071934784022036494) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539297) (lf 108857154650148) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1812062219) (lf 819744752580083736) (lf 1071964470836232234) (lf 1812062219)) (node (lf 7583703087) (lf 702645109585575960) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 74770146476040) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792889672658419772) (lf 1044916484390043668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10403111059) (lf 1116982328389730334) (lf 137447141703730) (lf 10403111059)) (node (lf 3825541145) (lf 8043591150937750011934) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 666609713483513868) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 82468875321366) (lf 3277079) (lf 3277079))) (node (node (lf 50029859676187) (lf 837768497676632116) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 78073983565838) (lf 17114325179) (lf 17114325179)) (node (lf 1966313) (lf 9076842996352382992396) (lf 1966313) (lf 1966313)) (node (lf 3547567) (lf 1044919782925025306) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1080976071694614604) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 639585916695986184) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445818464106941382832) (lf 891790796242960398) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3457393) (lf 1062977062656868388) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112711552868493) (lf 1144003925751349272) (lf 135247849734186) (lf 112711552868493)) (node (lf 3959857203) (lf 963853888912687128) (lf 3959857203) (lf 3959857203)) (node (lf 51132995625029) (lf 1071931485487251464) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578889967) (lf 1062930883168059412) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 117110136316053) (lf 112161125400616) (lf 909835981883523142) (lf 117110136316053)) (node (lf 32439015923739) (lf 981901273039798312) (lf 32439015923739) (lf 32439015923739)) (node (lf 16779010250) (lf 76969169682444) (lf 16779010250) (lf 16779010250)) (node (lf 3522845) (lf 1044917583901769750) (lf 3522845) (lf 3522845))) (node (node (lf 981886983818403986) (lf 837769597188259894) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564849) (lf 2550431777) (lf 1564849) (lf 1564849)) (node (lf 139104396091627) (lf 675618012786769934) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162443) (lf 1107970178648277018) (lf 3162443) (lf 3162443))) (node (node (lf 89464347826477860678582280) (lf 1117009266760155220) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082885) (lf 666607514997129224) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528305913909) (lf 8560181040999756775438) (lf 66528305913909) (lf 66528305913909)) (node (lf 3416479) (lf 108856349179942) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483200005) (lf 810737552788455440) (lf 111056177938470) (lf 2483200005)) (node (lf 103365905588364) (lf 5756068777307456864272) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556239) (lf 9224047651573859532808) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528306077785) (lf 5682272796012252938260) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 95668115996815) (lf 981891931620196380) (lf 1062958370958917682) (lf 95668115996815)) (node (lf 1499191) (lf 954848888547246108) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 909801899304763400) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 1071938082557280276) (lf 3252619) (lf 3252619))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 8707908148962381332554) (lf 118209782210711)) (node (lf 4094009373) (lf 630578723279699976) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1062926485121482764) (lf 6376054815) (lf 6376054815)) (node (lf 3408169) (lf 1062931982679949334) (lf 3408169) (lf 3408169))) (node (node (lf 34636696870927) (lf 963877535123947578) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 10805477426) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 909805195020763150) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539287) (lf 129749620244516) (lf 3539287) (lf 3539287)))) (node (node (node (lf 40134926016521) (lf 1144003925214478352) (lf 108856349179946) (lf 40134926016521)) (node (lf 61026049777679) (lf 7822131135164449013776) (lf 61026049777679) (lf 61026049777679)) (node (lf 936862535504150670) (lf 1125974681820889096) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727731871803) (lf 81366679322644) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114910844559503) (lf 89620801454110) (lf 135247849734194) (lf 114910844559503)) (node (lf 1107989974287310998) (lf 8043555122140730982430) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901719) (lf 639588115450806284) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 82465922514966) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507017) (lf 927837191689322542) (lf 1071986461471785068) (lf 119307280507017)) (node (lf 4228341807) (lf 693632416597884942) (lf 4228341807) (lf 4228341807)) (node (lf 1597603) (lf 9076680866765797359628) (lf 1597603) (lf 1597603)) (node (lf 3473719) (lf 1125984577425539098) (lf 3473719) (lf 3473719))) (node (node (lf 270361) (lf 119859854393416) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 5534653800828964536328) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192107217) (lf 78068681359374) (lf 132507192107217) (lf 132507192107217)) (node (lf 3178861) (lf 108859436351524) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033385995) (lf 89620398800920) (lf 1062958370958917674) (lf 5033385995)) (node (lf 3288670225) (lf 9150287705672744402968) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 74772293959688) (lf 16174948559) (lf 16174948559)) (node (lf 139105067180221) (lf 1125981278890672148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46731190542357) (lf 94568939094056) (lf 891820486144081988) (lf 46731190542357)) (node (lf 12416639129) (lf 7822257243650597011486) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 666609718449569804) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424537) (lf 1107967979624382486) (lf 3424537) (lf 3424537))) (node (node (lf 10404368998033204142090) (lf 918833290969448500) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819226783) (lf 81369363652628) (lf 12819226783) (lf 12819226783)) (node (lf 15906726091) (lf 9224434963340837355532) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 1107970178647736346) (lf 3260741) (lf 3260741))) (node (node (lf 10846928735012546469894) (lf 1144026468625399884) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679437) (lf 7453124191697502322696) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 1062927584633176078) (lf 958547) (lf 958547)) (node (lf 3252619) (lf 1071986461069115428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112161729937549) (lf 89620666974236) (lf 1108013059601661994) (lf 112161729937549)) (node (lf 31339638579237) (lf 954846689523990552) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 7305793433487435923464) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445881521099734106302) (lf 1125981278890770452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 954862087250813074) (lf 116561319460904) (lf 9076707920249398837318) (lf 954862087250813074)) (node (lf 94905178124558541550665754) (lf 7822230229749414133804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 1044912086343516172) (lf 6241869909) (lf 6241869909)) (node (lf 3473695) (lf 1107967979624480790) (lf 3473695) (lf 3473695))) (node (node (lf 85835946946058649289785356) (lf 954863187500105782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1515697) (lf 127550328438817) (lf 1515697) (lf 1515697)) (node (lf 139104127393965) (lf 675618014934253582) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293515) (lf 129749620146212) (lf 3293515) (lf 3293515))) (node (node (lf 32438613270539) (lf 981902377450422358) (lf 32438613270539) (lf 32438613270539)) (node (lf 112713566560397) (lf 8559955857719852957704) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 8560199055398266290190) (lf 8121147447) (lf 8121147447)) (node (lf 3539325) (lf 130849266090022) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 141837671120900) (lf 3473791) (lf 107757643005990) (lf 141837671120900)) (node (lf 1417261) (lf 1144031966183538774) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 675614713446580232) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 78073110872078) (lf 8523800631) (lf 8523800631))) (node (node (lf 43432789811215) (lf 878300893853155356) (lf 891820483057057842) (lf 43432789811215)) (node (lf 64324987412501) (lf 711654507863588892) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 8781532959386884407304) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1056893) (lf 8781532965983954173972) (lf 1056893) (lf 1056893))) (node (node (lf 47832447000599) (lf 138549404860456) (lf 8707908146763358076998) (lf 47832447000599)) (node (lf 137451705696443) (lf 9298113870836938735660) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369941) (lf 1125976880844144652) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 8560172038198548529174) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 1135007172595253302) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 127550328455201) (lf 1613893) (lf 1613893)) (node (lf 1135039063399170220) (lf 693632410759413774) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3359055) (lf 108856349114404) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 107212047974416) (lf 135247849734182) (lf 2617319431)) (node (lf 1433647) (lf 6862873421732043227152) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 74769341120520) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905775456441) (lf 7305586274501646270484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9346855575561) (lf 89620801191966) (lf 111056177938482) (lf 9346855575561)) (node (lf 65425170161715) (lf 819741997224230942) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311441649815) (lf 1107960283043348488) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 9076843000750429503508) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 981879287706239020) (lf 127551134302290) (lf 963870386419851410)) (node (lf 12685107357) (lf 74775448141832) (lf 12685107357) (lf 12685107357)) (node (lf 778329) (lf 909804095509250060) (lf 778329) (lf 778329)) (node (lf 3195179) (lf 9076870023447705403414) (lf 3195179) (lf 3195179))) (node (node (lf 86441664369572614550765582) (lf 1135009371618508858) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468216364308684806) (lf 1044943972181000225) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1080995317913600174) (lf 1107963581577854990) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3318163) (lf 909834881834975268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10201727113) (lf 89620398538776) (lf 130849266090026) (lf 10201727113)) (node (lf 130853696299150) (lf 927820693310341136) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465229) (lf 74772293926920) (lf 5436465229) (lf 5436465229)) (node (lf 139105067032763) (lf 1044916484390027284) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6493974569610265067656) (lf 954852741804097566) (lf 1071986461069115442) (lf 6493974569610265067656)) (node (lf 3825655861) (lf 7822203200455068467230) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 8781289767206029213708) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 1044917583901655062) (lf 3440913) (lf 3440913))) (node (node (lf 6789122479188201341064) (lf 981880387217866798) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341879) (lf 882783596853862414) (lf 8523341879) (lf 8523341879)) (node (lf 62129453998121) (lf 1044912086343893004) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 891797393312661530) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 139651063988296) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 8559919828922833928200) (lf 1663051) (lf 1663051)) (node (lf 132507057856721) (lf 1044913185855193102) (lf 132507057856721) (lf 132507057856721)) (node (lf 3244399) (lf 111058459639844) (lf 3244399) (lf 3244399)))) (node (node (node (lf 24740957921293) (lf 954852741401444376) (lf 1044946171204288554) (lf 24740957921293)) (node (lf 16174686383) (lf 6420178589958019465240) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118928) (lf 1125974681820938248) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140754468831420) (lf 81371645427732) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 10182981059645553156100) (lf 107214463729704) (lf 1062957271447388228) (lf 10182981059645553156100)) (node (lf 1116994424628740248) (lf 927837185984806952) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 50033349713947) (lf 8707538819708075819020) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 1071939182068580374) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 963869287243235380) (lf 120407060603027) (lf 120407060603027)) (node (lf 516129) (lf 882787994900373526) (lf 516129) (lf 516129)) (node (lf 68727060930637) (lf 666610815679496206) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227975) (lf 8560181047596826542106) (lf 3227975) (lf 3227975))) (node (node (lf 26940786663461) (lf 1117005968225271886) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 9076437670186895654920) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007699) (lf 7453367389375915655182) (lf 1007699) (lf 1007699)) (node (lf 3473785) (lf 135247850012708) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 872488965) (lf 878285499884830736) (lf 1107993268392067110) (lf 872488965)) (node (lf 59926403964965) (lf 1144034163059310682) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062962225558880396) (lf 7305586267904576503816) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204444672183) (lf 1044913186661007374) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 81605370651179753903570950) (lf 89620667236380) (lf 1062957271447273522) (lf 81605370651179753903570950)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 64324987297813) (lf 64324987297813)) (node (lf 118761551593620) (lf 8781541966586139164680) (lf 118761551593620) (lf 118761551593620)) (node (lf 2105597) (lf 891794097865015316) (lf 2105597) (lf 2105597))) (node (node (lf 10256777031044749778950) (lf 878300894926897196) (lf 8781713137456840015942) (lf 10256777031044749778950)) (node (lf 4094124085) (lf 8043618184630142189620) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 1062926485121449996) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 8560181045397803286550) (lf 3162407) (lf 3162407))) (node (node (lf 6936696433977169445004) (lf 918836589504331834) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412128261) (lf 8657453098) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129856700463) (lf 693632413443768334) (lf 62129856700463) (lf 62129856700463)) (node (lf 3277139) (lf 7784972324) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764852231) (lf 954852740864573456) (lf 1071986461069115430) (lf 4764852231)) (node (lf 61026184060967) (lf 711647908646338576) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 891787497707962376) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153058410315186360) (lf 9076473705580984451092) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 82209907429036952849072136) (lf 783715955963707422) (lf 111058459639858) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 963857187447570462) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761685827734) (lf 9076842994153359736840) (lf 118761685827734) (lf 118761685827734)) (node (lf 3547567) (lf 9076870022348193775636) (lf 3547567) (lf 3547567))) (node (node (lf 84628054144109948558278664) (lf 1144008874291871788) (lf 135247850012754) (lf 84628054144109948558278664)) (node (lf 16980091061) (lf 666609719321985036) (lf 16980091061) (lf 16980091061)) (node (lf 729121) (lf 1071933684510507020) (lf 729121) (lf 729121)) (node (lf 3457325) (lf 84664945770522) (lf 3457325) (lf 3457325))) (node (node (lf 720663361889681550) (lf 112163272884296) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13826056386) (lf 127550328815649) (lf 13826056386) (lf 13826056386)) (node (lf 62129856946281) (lf 909805195020779534) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473761) (lf 1071964470836232228) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1812045835) (lf 878297595049787416) (lf 909834881834975274) (lf 1812045835)) (node (lf 3288719405) (lf 6420169582758764707864) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 74774575628296) (lf 5436448841) (lf 5436448841)) (node (lf 1135045110511911098) (lf 81367216209940) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 7674638256168252833928) (lf 981874339568369694) (lf 1108016358136594482) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 810734799177547806) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 5682263784414951669772) (lf 16711885015) (lf 16711885015)) (node (lf 3277077) (lf 82466727837718) (lf 3277077) (lf 3277077))) (node (node (lf 7969822190145161560200) (lf 1144009973803499566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325111) (lf 1044913185855119374) (lf 12819325111) (lf 12819325111)) (node (lf 1621361843598065704) (lf 1107962482066604044) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473729) (lf 891797393312727066) (lf 3473729) (lf 3473729))) (node (node (lf 1315075283132653572) (lf 963882481382768716) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1486230763086635018) (lf 5682236760618164142088) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9445818464107210014928) (lf 1107963581577904142) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3375473) (lf 7785300004) (lf 3375473) (lf 3375473)))) (node (node (node (lf 81000834017453136196747268) (lf 1080953530968047640) (lf 129749620506666) (lf 81000834017453136196747268)) (node (lf 1080961229026328720) (lf 819738698689347608) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 74772294025224) (lf 6107619411) (lf 6107619411)) (node (lf 115457138711704186634616894) (lf 909808493555761172) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99516339626131) (lf 107214866432040) (lf 8707908145663846449220) (lf 99516339626131)) (node (lf 67624059232299) (lf 117653516124200) (lf 67624059232299) (lf 67624059232299)) (node (lf 104576584825608357357961242) (lf 693631311784656908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440925) (lf 891795194289471510) (lf 3440925) (lf 3440925))) (node (node (lf 120409073901723) (lf 1116991674574110772) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 1107967979624341526) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1639378441600868396) (lf 675618011847245838) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3457353) (lf 84670180638746) (lf 3457353) (lf 3457353))) (node (node (lf 57727649128487) (lf 963886881576763476) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344237589254090412032012) (lf 666607514057605128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389566517) (lf 882783600075374606) (lf 8389566517) (lf 8389566517)) (node (lf 3219847) (lf 5503270950) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1409392645) (lf 89619861667856) (lf 1071965570347876390) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 1135043456478969976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104534087) (lf 8781325793804024987656) (lf 52232104534087) (lf 52232104534087)) (node (lf 139654621749430) (lf 9076870019049658892302) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 113810124972175) (lf 954870333855924252) (lf 909835981346619442) (lf 113810124972175)) (node (lf 12617973941) (lf 9371657643955939688476) (lf 12617973941) (lf 12617973941)) (node (lf 65426781003847) (lf 8560199052099731406856) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195139) (lf 909808496374530068) (lf 3195139) (lf 3195139))) (node (node (lf 118208171548823) (lf 94568939323436) (lf 111058459705418) (lf 118208171548823)) (node (lf 4094074925) (lf 1135019264605519944) (lf 4094074925) (lf 4094074925)) (node (lf 6376087583) (lf 891789696731267084) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 909809593604456470) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413179532) (lf 954865386523361338) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13691822274) (lf 10805198898) (lf 13691822274) (lf 13691822274)) (node (lf 1648386740299874350) (lf 78068144439310) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539285) (lf 111055640870948) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 137447141703718) (lf 1122313)) (node (lf 61027123585067) (lf 6862900443329807499280) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 1071931485487136776) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056315) (lf 693635711978651668) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059469) (lf 819744752982736926) (lf 129749620506674) (lf 114908697059469)) (node (lf 135802505322647) (lf 7527046288075924013086) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 9224443968341068857352) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 693636809342795798) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 837765199141748782) (lf 1071984262448529512) (lf 84122774184073)) (node (lf 9298010295745849426076) (lf 76971317141516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140751985574048) (lf 882782498282045452) (lf 140751985574048) (lf 140751985574048)) (node (lf 3309875) (lf 84667898560538) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 117658683621448) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1108013059601661985) (lf 57729259987013) (lf 57729259987013)) (node (lf 111225898279995991730552880) (lf 78073110511630) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178857) (lf 1044943972181000228) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2885804043) (lf 878301993096364056) (lf 107759924707370) (lf 2885804043)) (node (lf 3288703017) (lf 7600761203478323494936) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 882780298319052808) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792889672658288700) (lf 1071938082556919828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84672462880915) (lf 1134996726899245086) (lf 1126035154961088562) (lf 84672462880915)) (node (lf 8120639529) (lf 819741998432305182) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 666609714020384780) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 1044917583901671446) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 878304193998700596) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 81366276644884) (lf 12819292335) (lf 12819292335)) (node (lf 2031849) (lf 8781713105571002810380) (lf 2031849) (lf 2031849)) (node (lf 3178821) (lf 1062934181702942746) (lf 3178821) (lf 3178821))) (node (node (lf 25841275035655) (lf 1117004868713644108) (lf 25841275035655) (lf 25841275035655)) (node (lf 1053955576194228418) (lf 639585917232857096) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9445818463007429755056) (lf 909805195020877838) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3482023) (lf 1071984262045827108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 1144021517937393688) (lf 1062977062656868394) (lf 112711552966797)) (node (lf 3959873587) (lf 6715425574329711493144) (lf 3959873587) (lf 3959873587)) (node (lf 64327135158341) (lf 74774575726600) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204578889919) (lf 1071938082557018132) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 117110136348821) (lf 112163272884264) (lf 8560199086184591867974) (lf 117110136348821)) (node (lf 67623924949035) (lf 1144050653250650152) (lf 67623924949035) (lf 67623924949035)) (node (lf 14698496154) (lf 882782497342259212) (lf 14698496154) (lf 14698496154)) (node (lf 3359007) (lf 1062931982679687190) (lf 3359007) (lf 3359007))) (node (node (lf 981886983952621714) (lf 100066497462326) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548473) (lf 3355738145) (lf 1548473) (lf 1548473)) (node (lf 139104396091597) (lf 7231799294908138962958) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195211) (lf 3355754532) (lf 3195211) (lf 3195211))) (node (node (lf 89464347826477860678565896) (lf 1135023665269669972) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306155323595) (lf 7231790284410349322248) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727329169461) (lf 8781541969884674048014) (lf 68727329169461) (lf 68727329169461)) (node (lf 3441021) (lf 111055640870950) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 4630683653) (lf 819744752043212816) (lf 1062960569982205990) (lf 4630683653)) (node (lf 129754989985965) (lf 5829855753602429288464) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028197523471) (lf 693629111821877256) (lf 61028197523471) (lf 61028197523471)) (node (lf 113643749955258445950812216) (lf 675621310382129172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113260302041231) (lf 1080953531236483100) (lf 1071965570347876402) (lf 113260302041231)) (node (lf 31339772796967) (lf 7822338307344378200092) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1044909887320637448) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 81371645755412) (lf 3260675) (lf 3260675))) (node (node (lf 819742003801809042) (lf 927836092177694764) (lf 8781695125257353756746) (lf 819742003801809042)) (node (lf 8389107757) (lf 666607520298729480) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 1071933684510441484) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 1071939182068908054) (lf 3424553) (lf 3424553))) (node (node (lf 86440483642843358226989070) (lf 981886984287633466) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 47834058006599) (lf 17247928370) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507191861423) (lf 1044913185855143950) (lf 132507191861423) (lf 132507191861423)) (node (lf 3359067) (lf 130849266090020) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926082057) (lf 734172511369134104) (lf 111055640870954) (lf 40134926082057)) (node (lf 91277957943850287122169870) (lf 7895918111459421437968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 74770146443272) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523833435) (lf 81367216193556) (lf 8523833435) (lf 8523833435))) (node (node (lf 97316510998665) (lf 107212987498526) (lf 137447141425202) (lf 97316510998665)) (node (lf 135252279746710) (lf 6641611579735509680158) (lf 135252279746710) (lf 135252279746710)) (node (lf 5973401625) (lf 639588115719241740) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 82466190950422) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007063) (lf 927848737299611694) (lf 1126030756914561134) (lf 119309428007063)) (node (lf 4228341791) (lf 78067741761550) (lf 4228341791) (lf 4228341791)) (node (lf 15705063586) (lf 8707754992490189996044) (lf 15705063586) (lf 15705063586)) (node (lf 3506487) (lf 84665751093274) (lf 3506487) (lf 3506487))) (node (node (lf 270353) (lf 131952334995528) (lf 270353) (lf 270353)) (node (lf 57729796874249) (lf 630578717038575624) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192107185) (lf 882783596853936142) (lf 132507192107185) (lf 132507192107185)) (node (lf 3244397) (lf 1107994367903711268) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033517067) (lf 107212584845336) (lf 1071965570347876394) (lf 5033517067)) (node (lf 7583703081) (lf 9297861658262689251352) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 1044909887320309768) (lf 14027448465) (lf 14027448465)) (node (lf 140754468946156) (lf 81367216242708) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 29138736029701) (lf 107213926793256) (lf 9076689904751377694788) (lf 29138736029701)) (node (lf 16711622839) (lf 9297996769550045495326) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 9076464693983683182604) (lf 51133398278171) (lf 51133398278171)) (node (lf 3473689) (lf 1125982378402299926) (lf 3473689) (lf 3473689))) (node (node (lf 10404369013426501148682) (lf 918841538447507508) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325167) (lf 1044916484390002708) (lf 17114325167) (lf 17114325167)) (node (lf 16846282987) (lf 1107962482066882572) (lf 16846282987) (lf 16846282987)) (node (lf 3293509) (lf 1125984577425653786) (lf 3293509) (lf 3293509))) (node (node (lf 1324087980348211239) (lf 954876381639639118) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535388921925) (lf 8559928836122088685576) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 1071934784022134798) (lf 958515) (lf 958515)) (node (lf 3375481) (lf 129750157590564) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112161730035853) (lf 774708756574732316) (lf 1071986461069115434) (lf 112161730035853)) (node (lf 33538661834789) (lf 711654505716105244) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972254741) (lf 7453367386077380771848) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153061709118619838) (lf 7305793440084505690132) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 954862087519248530) (lf 117658683621416) (lf 1044943972181098566) (lf 954862087519248530)) (node (lf 94905178124558541550600218) (lf 9150395803058917769260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 1062926485121433612) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 1125982378402398230) (lf 3490079) (lf 3490079))) (node (node (lf 85837127537679366701088780) (lf 963870386754863158) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445588753034933305504) (lf 130849265975329) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1135039063399416012) (lf 8781325797102559870990) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342667) (lf 130849265991716) (lf 3342667) (lf 3342667))) (node (node (lf 10994520702001000833034) (lf 1080981569252753494) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130305886871693) (lf 8781316786604770230280) (lf 130305886871693) (lf 130305886871693)) (node (lf 69827109511255) (lf 8707773007988211138574) (lf 69827109511255) (lf 69827109511255)) (node (lf 3359103) (lf 7785037862) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 1335443) (lf 3506559) (lf 1044942872669356070) (lf 1335443)) (node (lf 26941055131685) (lf 1080983768276009050) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 675614713715015688) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986667575) (lf 1107963581578231822) (lf 7986667575) (lf 7986667575))) (node (node (lf 43433863553039) (lf 819744752848519196) (lf 909834881834975282) (lf 43433863553039)) (node (lf 31339638464533) (lf 7526983236581629083676) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 882780301540491272) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056889) (lf 882786898610257940) (lf 1056889) (lf 1056889))) (node (node (lf 30238650327047) (lf 139648916504616) (lf 8781695123058330501190) (lf 30238650327047)) (node (lf 137451571470490) (lf 9298276000423524368428) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241820701) (lf 76969169698828) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 882787998121885718) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186389) (lf 1144014371850010678) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412161093) (lf 129749620146209) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 693632411296284686) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 5503270948) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764803079) (lf 918823943845543952) (lf 1062977062656868390) (lf 4764803079)) (node (lf 26941189349415) (lf 684626313029550096) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967755) (lf 74769609555976) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905775325369) (lf 675621313469136916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82208726765350394861289480) (lf 107212987236382) (lf 1044946171204288562) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 837756396002148382) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 8707908112678497615880) (lf 135804250415255) (lf 135804250415255)) (node (lf 3449251) (lf 8781713109969049321492) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 129750157590610) (lf 1253401)) (node (lf 16980091067) (lf 1044909887320236040) (lf 16980091067) (lf 16980091067)) (node (lf 778321) (lf 76971317280780) (lf 778321) (lf 778321)) (node (lf 3244331) (lf 1107967979625021462) (lf 3244331) (lf 3244331))) (node (node (lf 87421577519247) (lf 1144016570873266234) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468220762355195910) (lf 111056177938465) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1144046262788145326) (lf 78068681326606) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3375457) (lf 107757643005988) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1179785) (lf 774708756306296856) (lf 7785037866) (lf 1179785)) (node (lf 1071961176731410574) (lf 7527046280379342618640) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 1044909887320277000) (lf 5436465225) (lf 5436465225)) (node (lf 140204578660539) (lf 1062930883167944724) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674566190327676371080) (lf 954870333990141982) (lf 129750157590578) (lf 7674566190327676371080)) (node (lf 3825655849) (lf 9297942726354516951070) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 639588120685297676) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 1071939182068531222) (lf 3457297) (lf 3457297))) (node (node (lf 7969714099905612644488) (lf 1080959579020197934) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228243487) (lf 882783600947789838) (lf 4228243487) (lf 4228243487)) (node (lf 66527500509225) (lf 1062926485121810444) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 84667898609690) (lf 3375425) (lf 3375425))) (node (node (lf 29140078370853) (lf 927853684363739212) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 8707493781512778776584) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057856689) (lf 1062927584633110542) (lf 132507057856689) (lf 132507057856689)) (node (lf 3285391) (lf 1126010965704917028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143965709) (lf 954870333587488792) (lf 1062960569982205994) (lf 42333143965709)) (node (lf 11879686289) (lf 6641539518842936737816) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 882780298319118344) (lf 50033618231379) (lf 50033618231379)) (node (lf 2089087) (lf 1107966880112787476) (lf 2089087) (lf 2089087))) (node (node (lf 86321931657363) (lf 100066497314856) (lf 1071964470836346948) (lf 86321931657363)) (node (lf 1531963) (lf 981880382318559272) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 9076473701182937939980) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326235) (lf 82471157055510) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 963877534721294388) (lf 120409073885339) (lf 120409073885339)) (node (lf 499745) (lf 882787998994300950) (lf 499745) (lf 499745)) (node (lf 68727060930605) (lf 8781316789903305113614) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293511) (lf 9224263834251578359834) (lf 3293511) (lf 3293511))) (node (node (lf 31338833174565) (lf 1135020366734786638) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 9224011622776840503304) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007667) (lf 882783597793673230) (lf 1007667) (lf 1007667)) (node (lf 3506553) (lf 3355787302) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1409359877) (lf 734172510832263184) (lf 1126007667169984550) (lf 1409359877)) (node (lf 59926403964941) (lf 1117024659922944112) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062963875027648652) (lf 7453160220494521352200) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905775308983) (lf 9076842997451894620174) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 81605370723237347941498886) (lf 918823944650850332) (lf 1071964470836232242) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 8855148809891132719132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295793812) (lf 891787500795248648) (lf 14295793812) (lf 14295793812)) (node (lf 2105593) (lf 9076689878363098628116) (lf 2105593) (lf 2105593))) (node (node (lf 10256777044239291965446) (lf 819749701120606252) (lf 9076870049835984470086) (lf 10256777044239291965446)) (node (lf 4094124077) (lf 9298113875234985246772) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1071933684510408716) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 891795197376643094) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 918841538850160698) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459208065542299652) (lf 7784972321) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 69826438094895) (lf 8559982882616152113166) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342675) (lf 135247849406500) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617434119) (lf 954870333050617872) (lf 130849669234726) (lf 2617434119)) (node (lf 34637770743847) (lf 6346391609265000529936) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 909801896485879816) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153058410315055288) (lf 693635709294297108) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849055752) (lf 878297595452440606) (lf 1107996566926999602) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 981871586225487902) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254427492502) (lf 9224416946743304585224) (lf 135254427492502) (lf 135254427492502)) (node (lf 3178761) (lf 1107966880113393684) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107210772) (lf 810743601377476654) (lf 137447141703762) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 76968230133772) (lf 12684992669) (lf 12684992669)) (node (lf 663585) (lf 76973598982156) (lf 663585) (lf 663585)) (node (lf 3506477) (lf 84665214205978) (lf 3506477) (lf 3506477))) (node (node (lf 855771900802187414) (lf 113260637044808) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14362927298) (lf 7785300001) (lf 14362927298) (lf 14362927298)) (node (lf 111225898279995991999184976) (lf 78070828810254) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490145) (lf 107759924707364) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 810737553325326360) (lf 107757643005994) (lf 2885787659)) (node (lf 3288719401) (lf 6641530511643681980440) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 1107960283042988040) (lf 7583965261) (lf 7583965261)) (node (lf 1144052309766652090) (lf 882786895388786708) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10134659219) (lf 981891931754414110) (lf 1126030756914511922) (lf 10134659219)) (node (lf 3825639449) (lf 7600869293167915466782) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 666609713080860684) (lf 14564384921) (lf 14564384921)) (node (lf 3326229) (lf 882787994900414486) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 1062927584633036814) (lf 12819325103) (lf 12819325103)) (node (lf 16644964585) (lf 8707908114877520871436) (lf 16644964585) (lf 16644964585)) (node (lf 3506497) (lf 909811792090644506) (lf 3506497) (lf 3506497))) (node (node (lf 1315079681179164676) (lf 963882483530252364) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1486237360156401674) (lf 639585916293333000) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9445818464107210014896) (lf 1125977980355821582) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3408241) (lf 135247849734180) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293082253) (lf 1116982327987077144) (lf 130849266352170) (lf 95118293082253)) (node (lf 32439284441139) (lf 927825091356852248) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846528083) (lf 1044909887320375304) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 115457138711704186097745982) (lf 81369363791892) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99516339658901) (lf 10939334696) (lf 8781695121958818873412) (lf 99516339658901)) (node (lf 34638576115755) (lf 954875276826345512) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357895706) (lf 8707556834106585333772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473693) (lf 909809593067388950) (lf 3473693) (lf 3473693))) (node (node (lf 837756402579759250) (lf 1135006073083625524) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564861) (lf 84664811528218) (lf 1564861) (lf 1564861)) (node (lf 1639371844329504812) (lf 675618011981463566) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3490121) (lf 1062934182240288794) (lf 3490121) (lf 3490121))) (node (node (lf 57727112241161) (lf 981901277938794580) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 666607514191822856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867093) (lf 9076680867865308987406) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375485) (lf 7784972326) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 1107994367903711270) (lf 2483134469)) (node (lf 130304007577741) (lf 1144050655733727352) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 675614718681071624) (lf 61028197556295) (lf 61028197556295)) (node (lf 136356019486902) (lf 9224443971639603740686) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 113811198713999) (lf 963859940924637212) (lf 108857154650162) (lf 113811198713999)) (node (lf 12349513876) (lf 6862999529118679597084) (lf 12349513876) (lf 12349513876)) (node (lf 47834326425623) (lf 8707773004689676255240) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 1044916484390404116) (lf 3219847) (lf 3219847))) (node (node (lf 118209782161559) (lf 107213927022636) (lf 1107996566927065162) (lf 118209782161559)) (node (lf 4094074909) (lf 1080977167783411784) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 909804095509184524) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 9076707893861119770646) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 14228693186) (lf 8657715250) (lf 14228693186) (lf 14228693186)) (node (lf 132507192090831) (lf 78068681310222) (lf 132507192090831) (lf 132507192090831)) (node (lf 3359063) (lf 5503336484) (lf 3359063) (lf 3359063)))) (node (node (node (lf 22541666230281) (lf 1116982327450206224) (lf 1126035154961088550) (lf 22541666230281)) (node (lf 61026049810447) (lf 711647910793822224) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 74774575611912) (lf 131405532684431) (lf 131405532684431)) (node (lf 69827377979483) (lf 693635714260353044) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 97316511015049) (lf 837759151492251678) (lf 130849266352178) (lf 97316511015049)) (node (lf 104465954168982) (lf 7822194193255813709854) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973401685) (lf 1107960283043627016) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 693636811490279446) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 95668450951214) (lf 9076870068527682142312) (lf 101715094462613)) (node (lf 1564735) (lf 76974471659532) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 8707745985290935238668) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 1062934181702828058) (lf 3391797) (lf 3391797))) (node (node (lf 270367) (lf 117660831105096) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 5239505895649074839560) (lf 40136939708425) (lf 40136939708425)) (node (lf 111225898279994892218925104) (lf 1107963581577871374) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3211625) (lf 1062958370958917668) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033287691) (lf 837759151089598488) (lf 909835981346619434) (lf 5033287691)) (node (lf 3288702993) (lf 8043483061248158040088) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 891787497708011528) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792889672121417788) (lf 81371645394964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 891820483862380612) (lf 1220629)) (node (lf 8120639513) (lf 837756396941819934) (lf 8120639513) (lf 8120639513)) (node (lf 1117012018962530456) (lf 666609716167868428) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3375385) (lf 1071939182068547606) (lf 3375385) (lf 3375385))) (node (node (lf 50031738740763) (lf 98966985834548) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 81366410862612) (lf 12819292319) (lf 12819292319)) (node (lf 16040960235) (lf 1062926485658894348) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 1071941381091901466) (lf 3195205) (lf 3195205))) (node (node (lf 30239321546759) (lf 1135019267223158860) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053962173263995074) (lf 7231763262812585050120) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974965) (lf 78070828908558) (lf 974965) (lf 974965)) (node (lf 3506545) (lf 127551134302244) (lf 3506545) (lf 3506545)))) (node (node (node (lf 94568470151309) (lf 734173611149213724) (lf 1071984262045827114) (lf 94568470151309)) (node (lf 1378133375436881971) (lf 6862999526919656341528) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 46734814781461) (lf 1107960283043086344) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578824383) (lf 81371645493268) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 810733705035423890) (lf 113260637044776) (lf 8707773038774536716358) (lf 810733705035423890)) (node (lf 67623924949019) (lf 783720897994670124) (lf 67623924949019) (lf 67623924949019)) (node (lf 16779010202) (lf 891789696731217932) (lf 16779010202) (lf 16779010202)) (node (lf 3408159) (lf 1071939182068645910) (lf 3408159) (lf 3408159))) (node (node (lf 1286173) (lf 918834390481076278) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 107756703219745) (lf 1548465) (lf 1548465)) (node (lf 139104396091565) (lf 7305586271203111387150) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244363) (lf 107756703236132) (lf 3244363) (lf 3244363))) (node (node (lf 32438747504683) (lf 1144030864524427348) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 7305577260705321746440) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 9076689875064563744782) (lf 2023543) (lf 2023543)) (node (lf 3473789) (lf 5503336486) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 4630814725) (lf 837759150552727568) (lf 1071967769371164710) (lf 4630814725)) (node (lf 129754184654988) (lf 6346364587667236257808) (lf 129754184654988) (lf 129754184654988)) (node (lf 100948774286038799349235726) (lf 7305604282303086018568) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 113643749955258445145505848) (lf 675621310516346900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113261375783055) (lf 1116982328255512604) (lf 108859436351538) (lf 113261375783055)) (node (lf 31339772698647) (lf 9298077833243826683932) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1062924286098554888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 1107966880113115156) (lf 3293443) (lf 3293443))) (node (node (lf 963857191877664914) (lf 954857689941966892) (lf 9076843030437243453514) (lf 963857191877664914)) (node (lf 8389107741) (lf 74769206878216) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 1125976880844193804) (lf 6375989279) (lf 6375989279)) (node (lf 3506473) (lf 82471157383190) (lf 3506473) (lf 3506473))) (node (node (lf 86441664234464075638292494) (lf 981891933633462330) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 43435608825863) (lf 891820483057057825) (lf 43435608825863) (lf 43435608825863)) (node (lf 140203773255855) (lf 1062927584633061390) (lf 140203773255855) (lf 140203773255855)) (node (lf 3391835) (lf 7785037860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605864921497911300) (lf 878287699444989976) (lf 5503336490) (lf 79791760605864921497911300)) (node (lf 131403519221903) (lf 8043492064049366286352) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416623758) (lf 882780298319020040) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69827243499579) (lf 882786895388770324) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114908697043081) (lf 918823944785068062) (lf 1071984262045827122) (lf 114908697043081)) (node (lf 1107989974287310998) (lf 6862972508620426952734) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 639588116256112652) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 82466727821334) (lf 3293455) (lf 3293455))) (node (node (lf 119307280490633) (lf 954858789453594670) (lf 9224480053213180903534) (lf 119307280490633)) (node (lf 8523341883) (lf 78073982910478) (lf 8523341883) (lf 8523341883)) (node (lf 1908841) (lf 891789699818504204) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 84667898576922) (lf 3359035) (lf 3359035))) (node (node (lf 1319071) (lf 136350381572168) (lf 1319071) (lf 1319071)) (node (lf 99135164195684672269221896) (lf 630578717172793352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507192074449) (lf 891790796242894862) (lf 132507192074449) (lf 132507192074449)) (node (lf 3309933) (lf 111056177938468) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1155085) (lf 918823944382414872) (lf 108859436351530) (lf 1155085)) (node (lf 7583703057) (lf 9371648634557661675544) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1071931485487185928) (lf 16174948557) (lf 16174948557)) (node (lf 1153060609606910140) (lf 882786895388819476) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 46732801155093) (lf 95668450738216) (lf 909834882371895364) (lf 46732801155093)) (node (lf 12416622745) (lf 963857187447832606) (lf 12416622745) (lf 12416622745)) (node (lf 51133398212635) (lf 675616913275142156) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490073) (lf 82466727870486) (lf 3490073) (lf 3490073))) (node (node (lf 102815008792731) (lf 927840490224205876) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 81371645354004) (lf 17114325151) (lf 17114325151)) (node (lf 16040943819) (lf 666610812995141646) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 882790194863439898) (lf 3342661) (lf 3342661))) (node (node (lf 1324083581899038726) (lf 963883580894396494) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 51132458688581) (lf 8707502788712033533960) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007735) (lf 78073110609934) (lf 1007735) (lf 1007735)) (node (lf 3408249) (lf 1126029657402867748) (lf 3408249) (lf 3408249)))) (node (node (node (lf 918828892453732493) (lf 783715955829489692) (lf 1126029657402867754) (lf 918828892453732493)) (node (lf 64325524299827) (lf 6346391615862070296604) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 882780299258789896) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153061709118554302) (lf 882786896328556564) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1237015) (lf 119857706909736) (lf 1071965570347974726) (lf 1237015)) (node (lf 138001394393243) (lf 9297969755648862617644) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369947) (lf 1071933684510392332) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 7305793441184017317910) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736280084) (lf 981884785264377910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 7784923169) (lf 1614019) (lf 1614019)) (node (lf 1135039063399415980) (lf 9076473702282449567758) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3391821) (lf 7784939556) (lf 3391821) (lf 3391821))) (node (node (lf 1342097980676988938) (lf 1117010366271782998) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 130306155323589) (lf 666607519426314248) (lf 130306155323589) (lf 130306155323589)) (node (lf 69827109511223) (lf 8781559984283183562766) (lf 69827109511223) (lf 69827109511223)) (node (lf 3383707) (lf 135247849472038) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p38655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c60df81b08cff1a2c33f467d8d1619f233dc68b0cf519e634586788cc31a34330465f8d1a197a32ec68d0cb948c60e29248872b0dfc1ca4af5838648c23a5c1f306da1d2c38ec7e30e391d461b6853115ea1d423a3c36d05f61cfc3a3526d8e8e0db2935c36d0ea61d42934c1a70139499e21b83aaa4cb02c403d526381a6069c0ba513180020732124c24924c643542f49130a4c717942f390ba849317842f185df217909161228373049149868a787028e2f00cc38b5169805a45a234ec69d0009497e8fb83a4a4bb007c1c851b5a36a078a35fc7a50d7d480e00f92028f8b007c1c94765875216443e2876489d713ac33687a30f62201a3e2c7db0f89496e0f1869f800a1a7c38a517b806645ea92cc4970062495292bc0d3034e049292ac3a90ec700143b187ed0d29494e0d380a08f871fb43e1525188220f428bdd19103c545c624983a8962b0ed41c74b13a2e20802580cb151602159c58946bd812200148bd86bca49f00e412b806524314936344825d0a8a16da925c26701914926231826b0195198e1998662a3b311648ec45b58d1216d2923c1c3022a06ca922c2530b6506560e08194a4870c7c32b52418dea1b5a918c11705b648c291fc5570b5148f61c3844d07e148ee0db844501124836298920d03490efe25f8387077d48e625e8103025d060e0de80670a16060a91bc1b9063601940c1437986f20ddc2308071019948d634285050bea1962919c283051a39aa363c2d7099214c4363812ea463133c0a447178e2e07828fed1fd07211b2e36587530ee1482606d8507241148be3eb86c98f621b22916c25f08ae02aa074c0e9001548ae1c08394a45306ec16b84c9025e484c31052278a1a0c7c32c817f0dff1fe4378c7b10de11ab635686fea44b150c16a9223a34a16da90fc1b9243d488626081b905ae036c90fc1330dd605fa90ec31f0a1a19548f6861ca41306ec90446db8fc61b6a90dc74b06d947968f2836ca43306ec09980af0fff1b6c3f186c48e731ffc39c52178f5e060290ac2d70c3a04cc909c7e70dbf1ec436f521181a2002a907c117029547c62f891f0a41b1bd43d346c78db61f8c3d546a98d521b1a905c7cd0deb1ffc37a520982661bac0c15207826a033c0905205a31e0e3a901c393231f463c0e752018542469a8ffc38f23fb463c0e646eb8dd61fcc36c47d38d521f4a3b6c7e50faa1db28fdc76b0fc61f42390c6ad0e4147e6069800aa3ef0e448fac7550ec147ce12f84570b6d47c618c8658a3df0c7c28686210cb247b63ef87f18fe61fc28f5c01f07261d7c8c481d0a32f46640f0518f8e121d763d2875c8e17007c385919707251b8635686e0948f015c1e640a587c6082c0528a468d5f1fac35747178e2e463c1d35151851a45428f4c68b0a69479e1b6861f23cb1a9c3a547838f5e060a0b1c1630015121629887830909478629891e10cd9478e29891ab23c31ff43d351df838214d28e9c2d10d0e0c3431f91d2a3bb0704192834d06f9476e1bd83710481088613082209a0f0aac1578d068bab1a442ea51d987a610ea8ebc0d101ed1d263a4836ca3ab0f4c205439786fe0e5a8e9c66d239f473c1b651c9854e39627e7ccdb0bba335257ac6ad0f651f86341868715e91a9e35387e08f5f14c437587f30f511e468e4817a851f0ce414747838f521fcc3c846ab8d561ebc298472f9f7a125c7e74215863a14242b5821507e21cbc3d88782a3a30db48d591cf8e8e1ff63ff87fc9fa30f4c27a4fc79fa213947e3428f861a0b14137836d239e0a3a39bc7f30e6d473e39b87f30e911b8e3ed86e2a39b0ca414a4145838605128e5c5590a794726378836d0d561d3a8e3cfe71fdf17747f751c5869a0c0a8e1c3810015199634686648297070c0a551c18832435a35dc6bb0fda1dd28dfc7770f1546f604891bba3621d928dcc37f001546de5ce8774a36b02448d9c71123631f6c35e51af8ce6186239fc7ff0e7d46b62ae853c87570e041d546718d06147433851ab8d0619c28d4c7f30dd5469e34485b5234b0db43e987d50e99468e34286890ad91e76298879d0ffe1e9a3cbc7ff0f2d1e163ff87848f771fac3dd5171a2e245da8d0c7130da71f1c36947678f4a1d9a8cfd17d07a11a6634c8004a33b01741e891710405466e02a823104054666380870c8e57065c0ae46a58d4a1caa8cbc6a50ebd465639486a1800a1a7e350869ea3271a9438b51918e2e0ea48c7c6a50ed146363f686baa3171d9c3d287148eef1f6c3bb4727803e074234dc727039a1a6c38251898d4a1c2a8c3c1d10e021c8a8aac00522aa07423c6c7c70f19461601981e0a30708cc0ff5181805608ec0f1401582f2005407247018fd61c02076c0ed00151ade3f586b68e671f1c399517f879e45f6002877722f71f6c34c5179973a077a8bbc05d079d45d600f81cca2e71dec1e851718e521dee3d2877aa2df0f841e7516d80b60f428b5c41722d30f448b3c3a922cb453c3ba5163879e45861c9915f8ee61d563f58754a2bb00741c9515b8162027a8acc1cf22af00148aac7010fd61a4a8a9c3e10725454600d81d08e1f078c5d982028d2f1a5c38781e2a29f1fb43b1514d8fb61c9a8a5c233228e45260f18bb38e4a2e763f6870e97332e642f485db17392e665d985dd1731451e02c82330405451620b83d0a287114c12e85450b69) (ReplayFast.packedGroup 6 0x12361ca848ca6c312a41d5535f8dd604ba9aec4d50c654d6e2028394a6b30d742d053578b721692943c07d00f2099c0654b998b7216020dfcb99037d49265cc9286a3bf2e6492451dd9732477a29acb9923b90df65cc853486132e641be430785ea0be47184299860e0dbc184429785320dd414b535582764d2a39ec6fd0e79463e00f918f07214d4e48289010ace236a8f0c521069647829a8c34b0cdd4d3e3fe866ea69b14e4324816d0c954d2e0588044a693060434593478d521bba9a2c2d70992187c2da87d30fc94d0e2da922f01594d061898750a67f124c14d8716a67b12741578716a677122c1cc5339891203ea99bc29501f54cd610683e123fd1b2e36583c0a637006c98d438f803e0e3a999c6a70e9d2c4e02e8b12a663061403e532f80aa023a996c2792657061406880fca65307a438b5297a52e0242993c0392431485e18f8067242d4c963ee87fd0cd94c8e0dc831b00d6485a990c1a10d5a14c298fc1eb03bd4c7630a84aea6370a340e751ff803e47fa949c05d25254c662ab853ca5274a4c1e653178332024298ac1eb25814c4e11d802b03bd4c4602986a0a61f1c048ba530d9202241c2c588dea61725342c48946a6131fc43a65307838248bc3455173a2e61ca2982c05d07994c0e1e984f28c6f18dc3f153018d3e078235ac6b50ed14bfe3e98804a5fb156c1fe83d4a5f7013c0ff52f9a3ea0e9297bc5570b414bd62cf8680a5e7063c0c9832b01f54bc61ad81b0a5df1d8c1d252ed86aa4bae16d82b8a5d3098c0665291a52207fa973c41707994b9620b9254a5c71fc43a452e1a32a080296fc08701594b761a88302a5b70abc6b952d986420c0a96bc02925654b562ea92d386ee1992968d2ab0c954b3e8ca81fea59b117c2ea52cb88ea395a964c0050eaa454a767cecf08ea3b62963c4d302914b1613485d08f3b1e7427652c38b56152a960c02f03c14afe1db8c20a57b116c1d6524d804a493295dd1cf0cdd4ae63bb83cea56f169495ac26b013d49ee00e927b22b94a4e949877ca5671a643bb921ca563455c0e652af8c960d6434052ad8c9e19241938664a5570cb433252a985ba18ba953c42b0759485620c9214858325f415ec2c106e20af2952c231179d4a8e93d8392a5430aa4604529fa00a08c46f35227816601da0dfc0d1030a47c40b880f901fa0bfc18081bf244d4a7693d838ea537117c2e8529988b6174294bc6bf0e511ae635c875ea52b098c12152938d4a07fa91ac1e924694a461e6858d0add4a3e37e836ca51b1a9c401528b846200ac0f1528980660e9a3c3c7870f4d4a1e1cb84cb0a694a16266862ea5071d043a4528186fe14f293fc135009149f600f8011187d49ee3aa8004a4f30ae416d811ea4ef45340ff5275841a0742939c23103fd49c61dc83a6983f0eec60f5167805a10648b383cca4df1b4c34e525180421a82927c77d079949360078694a4930bfc924524b88c2032a924c30106f9491626a80faa4870ccc0ca523d8fbe1fc432a523b80620e9a90ed21d075945761f0847722b948e60f8923580220732916c3310cc948a611281fea44f0b7c1be5225868e48ea910c6ab100d487620883cca42b0f34904c3db072947ce348914f074d47c6068818502e547be1f283cca3a716a426c9250a2871f4c3d347f384ba48923c1c1b90f051e460dc87908fdb0cfc8e947eb88aa493a3f1c68524391b1e0dd86c68fb71a148f747d58d0e48523e3c4c324111ef628392208f6f06e491347b58d1249123d9c68724510efe22683be8f6306ec91c47a58a0648f23d1c68524851d4e34391f08c431a1c310461f8d0e187a0c0c1b9030105fe0dc817e82f706e40bd417d837205f2336c6830cd919be341866e8cd71a0c33540a7837a029a054c1bd01511876343861c8ca71a1432940af837a02ba055c1bd015516c634485b08b5f1a242d745b78d1216da099c1bb026504b60dd812c825f06ec097412b837604aa098c1bb0261195634286548cb31a1432c46578d0a195a2d9c6890b651bce3a986f28edf1ec43d147458f621dba37ec7b10df91a563a286948dcf1d1437346cf8e8a1b3a35cc7450d711ad63a286b48dab1e9436a46b38f4a1aca3c3c7d50f0d1e063ea87808e631f54398472d8faa1cb23ccc7e30f311e4e3f187928ed71f8c3b5479f8fe61e7a3bfc7f30efd1d063f987408dcb1f1c37246cd8f8e1b323d6c7db0f791eae3f687b68d631fb435847a98fd61ed2298c7b30a611e9e3d685308e9f1eac298474d8f5214c2351c7a70a610db63a7836c8d271d341b640058d26001234ac6a300091a4634a800489d71a14289863709fe13aa0cfc1b7033d06860db81a0834706dc0d1419d836e0672056c1bd015906960db81a48d1b114c92646638d1a198a0e2c1c52495088619182208d1f0c6491a468b837a48b20e0c68923e503360e280cc818f071406340c5838a0312065c1c5019506460e0819081930714064418f8382063a0c6c1c10319064e0e0819287ab0e0c1ea41b3837e06ca0d7c1bf035d174e34885d28ba31a442e845cf8d22173a2e6c6910b990e661bf839887b31a248a143af87020eba1d6c3810759070e1c183d8829b070c0a641478386051a0a4c1c302910f5e1c183d68c671a3c31946818d161a02318c68f0c6118be347862e8c5b1a3c316462b8d1e18aa0d6c1bf0359)) (q (ReplayFast.packedGroup 6 0x176c64d5453892e514a97cc3b525f250e2a51c26306114b3e01792cea943004400d8bf4a93f08948ad549d892e00c41d452cf84664b3aa4dc35b035d4ae6272915d00b60f8495c8758a8b71394237945b0f1d526623b83b5003a525e1c891f5292b125c91d4ded9bda176c6f35493808e0512a48c19100ed523e0c280f8a91b2b4c1be842507a92f7e1f08bdea9170f84959548984d209ac03d524b80ee492c03e548786520872a42c295065603e2a41c20d00b24552a40c4cb092151fe3598708a8fb00c4350547b85b251e61908294a8ef07442b887ad0e0951d693083a4a31f0edc8c754538062514aa39c167271d51261938302961b0d341844ad387ee0df254cd44528912a5e54b8a99150605545694a9982ae2a6254bca97161a054c565538f864a06426c5c1b3271d36261ac85a8961714cc2484b098ce61922564c35b0b5129d65848ac9020629d253bcb0b1596040c53b4d739b16364420b8d8894f351cc568810114f135ae6b98d7105e635aaa39c109020a299aa38c079065e01eaa37c35b036551b66ee82831c2551ae13180caa8cb51946b482811bbd01fe191807ea8d30d7433f54678432085c184546585060a346b05463899e0122a30c6730c29517e27283ce886310c41d6545d84664c7aa2dc05b0d2951661da9288a8af133c07d5455824e01028bfc4e500b645faa29c05b23e551461ce83d0a89f188c309544d8506372aa25c3b703d2463aa24cd6509023812a23c2650481511623a84771ad1485602b9214a81306eca04429186260a428a1c6892285488e0de9222a3cf06ec8f353d7837a4f5a9e8c05727a14a5e02a9296a60300bc98051e1836e4782991c50b26451fce34387f28fdb144c3f6542f867250baa12c1bd28494cce0dd9332a7fb111c9fe53ab803e4eaa9b9c30d26e5459e02b91668fd7131c3f546c78d0e1b1a3eac1bb0fa94cee22c933aa86b097ca1a542d84a650b25c2c01717090436018810ca6eb0b3c9ba5371863a4dc23dbc6850f6d509e2649426a83b115ca0e53d38a1a4f4aa03c4d3280d4f6e2ae93daa78713249e153578aae4d5a9b7c2db26dd510e01981de8f4714343d153ff86ae4ffa9fcc32f27f14fde26893f6a8830d7c33e543f86be06ca9aec2e326b94aa626692a8a6cb118c9b2473785c61cda9d4c353275150f622e80c8a87716e42a85439876a0e3a99dc533267550de1b9837b056d50d622b80ab245e5072a19c4c50a82187aa18c261048150be18682c50d2550b62c685b49bf737cc70584171bf550ae1aa8240a8530dec1bb8292a84f0b5c30f5425861e095c935542389520eba911c25f08ae488a8a1c4572286070254cc1511531508617982a912e5507e2ab85b90b45157e21a855ea83b097c2d9541b8dfe06022b9c5730a7950662ad83fd07ad505e1028076a68f4d1c0575415a32a4bea9ebc2d327ad479e16b84c923cd4d462909350a82748f431054118ac214f29ebc03704b64f5c09947398e720ac2a07c74f281b1e6424f53338d0e0b5c26493330c3d502e3548692a8130404164928f0349501e0758148a80b4fbc019876907493ebe9398e4b08ee3eba939c47508f238fa5c2c20b03992d8e02a9272950b06e40db8a8496af00cc0188b57019e2d8a086c1bb036e125c0864b2785be03cc269814c96432e1459381eb16412e160f481f11709500e11b8590a80305840c953ff823606ba9fec4b90a2e14c29fdc04901954fe603a8194a7ef0b8431953f584ce03329f9c0530d294fc602c8694a7df00cc34a46bb883608ec35d5187a30e08029f6c32905254fae000819902154fa60e2845d08c6169a9f3c33104c2086a94bd29704054f961eb845903854b2602e92c8a7c7116c2e953e18efa0f429efc21f12314ab62b092ac8abf157c0e153dd8486026a9edc6730b412e6e2ed8b9aa7b346640e651ff876e07a48ff53d78db6486a9eac5210696068a9e9c31f0ca94eae3aa87010722037c0e7422388ba4eaa10fc21f06ee088a9e8c02d083249529e7c25f08ae16d29e6c3810706166422d8438a7970d6c2cd8680a7930b5c26481310ffe02b29e3c083068e06929e2c3dd07be1d3a9e1c2d70c394f0626583aea77f0d643088680a77b4af42e953bba57a17529dcc5d3276f118c02353b58abe10d41ea46cf8d9e1d7a9d6d3ad276a106c20e9094a76b42ac20c909ca7670d7c0d853b188ba03329d7c5f11df14eb66ee8dd3082e37529d5c263012e03229d4c6470cf94bd61ae92f4a74f0d6433e53a58b4216a49d1c2650ba94e8616d82b6a73f4c2432a46e78dce1df284cd099076e422a9cec45908794e6e30a861927331334319539788360f429cac2dd0c654e4e1ab811b03651aee1e886bb01214e4602a8694a71f0c140b7538d8afe0cb4330538b88b6167413285d28ecf0ed42a583a50ece1ee29c4c57f270f117c2e9522ba4560e5c1d783ad08b24e16265837ca70719cc309538187c24c129bfc35102da06ba8fec01f23f94c061539300a6fb01e49bdc32f03214de62d080970b454aa630792a8a6d7159c9b55377899a18c2257c4cb095d4dd606c84bd025d4dce19c82c50e914dc6286806b0ad6060437f8656a6df044c0a4536d85a217c430e536b84b216ca9b4c3590c2219f29b3c3310af6197a9b2c26b01991cde26a814885231cdc3f8829105ee19529b1c18b01ed) (q (ReplayFast.packedGroup 6 0x17a42f28efd019e39ea6afcd5f019e35c2825c5e5209552ae00480070bd2176c2f2853d0ac2434a964c009000e3e768d690aa96c7176ca5d8f588ef352dcaf08779296e52d47ce8009000e179429e855d1f451de696494b70ef217a4a774779a59252dc3bc85e91e62034471e4779a96e17a47ca94b722de1df435287790dca1dd48c6802f2916006402d95cd09ca053c07f80d51f0630a4679823303fe2d8c1028d97016252fc02152c9abc652aca5b85e929aa00bc23b801d1f2a4b247c154aba956578ea5b95e18bd21794004800728223e8aa55d4b708ee0074adb94aaab9b004cae655df9d36033c78e55ddaa964292aedc5e30bce44faaecd0bf0bc644daaebc437075957561f0805b2439574e7ae85d91eb157461ac82b6ab9f00bca4555cd8046522aae5c3530d013d1e7a395c981a63b8aae3c05d00ae370aae2cfed203656749c0548d8ac25232ae1c009000e14f27a0ceb9054e3d02ae0c2f305ee3e428a5c02f229556fe00480070a7a158489745d7a176175c85c55bd9cc203447a3514b85e60a9c8a550cfa19a177c867525b805e0a9c92d512d8bc6177489655bb9e16033c7444f639e16034c7b155b9aaf6425a7ddc2851f7543e62ee90f8ab6f139402d83e122c556d62ed90d0ab67176c7fe558f83d600acac754f7805653daad8c4a90c2d56be1ae859f0cfd3dae78e80d31ed556b62f190728adf0164179802b0adb46548cd43e98ade15b41f48654ab57175c73c55a9855e39e2ad3c5e3187156962ee8db4ab4744842ee90a8ab4343e42ee90948edb187c3b683c0a0bf177482f559f9d1a177473546e780ba1b9aacec4110759566e83885dd207d44062ee9100802b007c00a559988060df200ac28d09020052acbc20d03fd559e1029566802b0f8c00a515fa702457c8a9559589023982376c76b0dd9564e1f0958a8f2b1bcc3ca559180a6563e34f9312a917016ca45558d885a0df28c3c275230d562e3bd921cab1313c4a0c55879e86034472e558580ba411a373d1770dce0572ac1c37304395606118931ea977034473b45938cce164a35cc5e92ae50e4e2ed94ba82f300741f581790d720e4aabfc69f263d53de35094f6a82f0cc43254b63805e06645b18231282e056aa5fc0e700ed1eee3aa838f0f761c04a5f5579aaf23d32abec0b100f14ac601792b08e3719fc30a429185221c6c0f9557b8bb6427aabcc0d11cd54b5e02b92d6a28f0bcc8a35577854e4602abac2f720c155be10694e8a8bf185c1ac867e886710cc1d6516f80b613948b7478d8bb6431a3adc05b28bd0e8e3ac875f0eb61ddc3c6847700b6139434a846f07460f42a75d56f29d54fce27a864e9f3f3e5c2ed8f9ea7c3016c20c93f327c155ce2ed90ac9ddf3bbc0678e6caae33bbc0698f4eaadf03440678eb4aadb0d440d7556baad642b2958c1eb256155ae2ed90a4a2d310648b455699e9e034473654b58bd252d2ab3c3db24c955960698f02aac71e043d35547aa8e3b8aab0cf03019e39faaafc5330c653cfe72880d11e7d5576332864aaab717a486f4e979e32033c74b4f699ed2034c78a55598a2e503aa74c05929d1555ea139213026155562ee8f1eaaa73a440678f14aaa33a440688f68aa9f0ed4a4a4f1b9d32033c78d554d8bba41aaaa5c5dd22291d8e0188763292955262f49510aa8f033c73046cf8efa4b9a00ac0150d9e0e4aaa2c5e91d39550e77880cf1cdd1ae635c806ca9e7006ca795541802e013c1059154a8fb51f48aa872904e60802a9fcef101a63d4275bc0cf1e3d38d671a80d1019e3ada71ace2701a638d28b8c41122e154f698a81eb2a771c3438094fea423484473755398ce6193aa9bc5e92a6b176c848553383d62e129ecc1eb27b24c7aa98c28d218d54be2f4952d8bb6411aa93c5db2a4e3be2a95cedf01a63d0aa94c5db1a5d549e0698f58aa2711dca89552588ee11d4754552388ee11d4751476f8ede1fe2a90c2690ba9547e2ee8d38aa3b1b843fd551b8502336aa8cc3d92a2f07cc39087d8aa2b0a0c1408e64aa2711d473252118012001c9088f50aa23177483851bd805a46f41d2550f841a42d2a86c4f107ad505ea0b808aaa17006c7345417814605dca0b55098bba43a2a5cd4b921d1541e2ee8f50aa0b44bc85c85d9217944be2ee85e7225d540e2ee8e9caa0313c40e154ff80360a040e754fd841a01641799186a9f7009c94e54f985024552a7bc72916c51d9620e8764a9eb08345b1549f8822527a988c02d262153ce1469154a4eb006c1409274a62b0a9c98a53f3805a4fcaa61c5db298553c62f485db218153be71e80cf1d7d53b62ed8e76a9d738840698e30a9d30bcc10054e78bb617a47ac54d5a9aa3cc2a72c3110f8d538e7ab80d31ded53860f59184a9bf3bcc0678e70a9bb3b340678e4ca9b7033c73a4ef59ce6033c77a54d98bd231baa6bc3b5186553560698ebea9a7179c62854d198de533e2f38caea99b3e640f78f74a997179c61d54c998ce177464354c78bba328aa62c5e12125529e01394a6a98739dc0678ef8a98317a46e954bf8ade15148ba537da6fa01eaa5ed1010bba425aa5dc5e9213d52e62ee9088a583466496054b79f2e52d62ee8fcca967375c702c5dd1c0952c66d185dd1b2d52be2ed85e91bbd52b62ed90f8a957176c7e254a98162011aa53c3b707493a562ed8e94a94b) (ReplayFast.packedGroup 6 0x29d653c8a749f8f00440f481cf1f7f4664a214f3581e60522799cfbf1e763cd42718f329f7f3f1c27484e71f7d342680e900307d63422965c5792589402e9659005201611e472752cba7224b2c7285391890211dc8115329875a12ca972c5f10fb54b5e18692d6a5c3118c2e952d7859a49b2964c0ef03214ae604a81aca56709ac0645225803a1abc0f493ab0081488e1aa82650611478619886609613157458451bf93ae4f7c8d1c56713a545a61ab82b8a2cb4f948f4515d85320c141a88170a28b0b842aa514392ae257c1ce8964a0a70cb414a43fb87f60e527f4d05304763fa2810c231046e4082893c9471212159c4a5512188ea5652867c23104764112835c1970121400692081a29feb0edc9944fc5868650227cac51f24493bd602b916896c706f48a1478b8d12488a35dc0570d751e2634191e08ec70e0ca084749abb6433a369d5651ebd156e224942c87d306140b743a785be0a521d1c32306050e86034803e873f455c91a438da002154a086c5e9021a549c86985e9073e52ac1c683a3074e007423b95b725923e5402c83a11fe90e9e2f4810d07d252ac2f4810d074601641c686d321a50e8e1c694ab073e17a408695e5207a00748ae438da9560e7c2f4810d224e0e3495c9094874300cc8ca95ec873f17a408690d3074e4acc3b183a1003a0e7a1d0c6350012001c2ad853c873f0e8c23b84e500b20e443a493f1073e0e8488c91bf08dd1d8e004800723963bd23a4c78f0efa514423746d38012001c77794dd09ca4fbc8d6877d228a536a1f4c01f003a53ba1d3c5e921a6002400391cb20850e3677680cf1cd504362f4838d003a04345b1438d821a17a4a5592b3092e00c486995c30aba0e34ab495872bc60174972438da566434cae185590aba00c424b94ab0bb617a4856958524aa49ec20b90c485e31584a8642eb8ac25402086d0d32b86158408680012566125c2f485db215a0e9c1c5838d292a45943ad410da566434cae185610bb60bac0868fc485d700c424b917f28b60e1ca29410d8bb64acc01890d32b8615642b086350f1201649f8869d000a1a643b187c10da61c048a683b5076e0ec40869121041a520c10081ff234645d417582f1049e0b343a5874904661fc48d383e88f13434c2b0906a874f139423787890f16453c3bb83a707121d6a960c3b523ee553a959c5db0bd2449c84f5291876a07ac38b52778996185a085c1b70376042a869c5e50bd2434a8aec3a322b945e638a9312a2db176c793512fa2f21a42869c5db21a5449e77e85e5000e002429e85db224e1564869512782f23bf4863455ba24e15642ad90b0a24f43242b090a8a23313948b64f539ce203447a9504b8b72154a80dc35f0d0140062d585909fdf1a7c8c04fe78d3e4a2a7cec2a923013da601593909e8f07dc0e84efd9dfa2c4c79fc5e9225d3bf62f481790bba449a6f1c2f720fd35e63cb84a09627002400391ca8adb00ac17a80550ad91eee0ec82028ef3178c1484697851a42e22ecc267290d05e60bc8007001214f42b0869716261a5c3bc85d90bca42e23bcc7bb02f21a5c3bc801f041a001c004853d0ac253dc2198de299c3179481f4b13a09640fa3ddc6970f7617947fb47bb82f21a5c00380090a7a158480046978bd256fc0bc42918bba40ca0bcc1791dfa0a448524473a3ca1872148c1791dfa1a5c3bc801f2916016caea91890d4a0a4481f820d03ab07340ea81fe85233bf47fb81798d2e3bf414887730ef2083434b8059003e11cc0bc92cf1dfa0a4400480071f3a4b820bcc77908e6007c10694f70d2e016477e82910bc2179477790af08ee05e43dd95ed259242c23ddc779003e1ca43508025284635e467094a9181d1dce2ed906a88e71a5c77e8ff505231de400f8009000e5754adb86a508ee0a44ae794b5235a5794af694da85231de402d95930f7e007cadb847308ee45bc3b995d50d4a462427285db29ba5734a96805b07c2007c1068b1303a207fc3dd81cd0ae2093c16682909dfb17a434b8779003e3bf483194fd2ade016414087292aa61dec350802f2b893bf62f485e30d2e1de400f83af2baa1a94ab78efd2b9e3b8c25490729dfb1a5c3bc95d50d4a55bc7f746979e7e1a5c77e90a507c21de400f953f005e4acc02e903e9dfb1a5cab98f3f0d2e3bf401785db0ef2007c1f0958525653bf62f287790012001c77e94eb2ae246b48ae94e32a561d64106805d046649da34bcf3f1e8e0a9c01785e90bce1de400480071ed2554488c91ad20c6444c93a82330d2e1c0a7b4c02f0ef2007c1f092d72566014402e82a70bd2370c68c95bd2952316c0f492c129fd3d1e2f48f690bd238d43bc95ef1e8d3cfe79f8ff51fee53548ae87590f5a1ddc8a685e507c21de4a5b8fe7041a01749484f3f8ef217a480d8f3f1fda57be93a805d2b261c22af6c233041a01640ff55d58efa57527a0c2ab1e8157ae0048007235957a615382ab2049579e02e952aa5c301647fa90b1005e0be497055e59dbe033c72e4d619ac203446c352d787c21de400f92d6abc3014c01481992bc21a72a7bc05529ed517ea2f8612a9b7536c77b55e39cea03447ab55e18da6043a61dc2f51875535672680d11e7952de0048007296e17a429e855d200152de2f48ffa8ef31de4a5b85e91ee952fe8d594bb834a3d7635688089dfb3bf40698f5ca96b)))) (q (q (ReplayFast.packedGroup 6 0x20fc08c40b7837206ec045883d036e292441f8119037206ec04581bd143606dc5248093149a17ec05b8a4b03ee29441ab883d107e002c0b481ae816f06e40dd81bd0116286c05880b706ea204a05bc1b90376022c0db8a4906ae06f450d80b7036a0c241948a4f064629441988a5d016220f441f852d0a560d9c1b28529057617dc10f800b0ac606bc0b58a570c76195c3f787f50ffa1a9c336936d14be183452d484d86ea0ada045c08b0091058e07380ed81da058c00548499442287c0fb8a2490270dec10d408b81161dbe1ab83888a6b07cc39087e887130b6c0b2c113056d058e42381f7109503b642481f71099039e42b88590015022e0dd80e7036e06f450e80ed00de298c058808b108621040b191c514d103b60db81bb01ce022c076818d14c605940c3832b14ce14d453041658116039c0db81bb108621040b1808b01ce06dc0dd8843108205940ba80d1032903b60de81b70376039c50e85fb04ce098c5318a6503ee29a404581b70376039c421884102c5039e2fd808b01da0e240c28ac701e204fc07388b308c247721c4c0ed01ce2b020fdc35529450566230840881db03b492180ed02b207ec16d81b709a605240ca8111065e0e220fdc15901da0e5c0db8195065e07ea368c267043507ee5ac8ab682b30b6c8c981fb01da2bd404585fb036e1dbc1928159159a2b4456581f7157a088c56783ab0da11dbe076819482b306dc0ac85351561056619281b702b22a9c29ac1c716aa204c5ba415982b2053c295836706ca07dc29a86570fde1cfc17d876f038e2d54409c28516fd1dbe0db8aa915462ab411183ab15561b461ce8b3304162de229ac1b705ea18ec5ba81c7114a229c0b28aae83f703b457a82db011606f40db8a3d032a0c94199832b146a07ec2698149036e06f4409881123f107ee0db81bd146629044098811029e14ac1b38a3b0bea059451f863b03f61dbc32a416582ca002a0fdc52b0a5218ec23384ec81db022c16d81bd036e03b4408881323f2524a076c08b05b62bd407688ab031217ec0da81b7017a01c429a830906aa07ec45c81f7115d07ee0db85fb146207ec16d8a2f0da2134c0a4811123f208540fb88ac945f11c41c38399174217a45c848ab837a06dc51788a911562ae403891f900162acc55a8165280e2aec55b839916bd03b60458af505b606f40db807500de28e44088813147a47e40a484d3146e0e6451d838716ca2e8424b83af173d022e0de81b7011603b455f8ac715ae02c49bd8a2e95af03b455f818f158f06dc073838915822b16197826700de086a55fc0ed011606ec0de81b7143a298c03780b7031b0cbc10d40ed811606ec0de81b7157e0cac56188411086287405880ed03192b0e19592c8957f022c0dd81bd036e2afc0588a1d15820b6c08880e729252afe55f82db031e064c09a836f056d2b060de81b710222e3a459c1b7073222cc45e88c7070e22fc460800a918f231c462800a917b22ec45e800a957f06dc0dd85fb171629a4533926f14c128c656b81f7158122ce598820b16ed1b4656d81f7158907ee56181f715b10566106820f165d022e9d58baf011603bc07880e7026a17ec0db829b071205641bf88c7114e22f445981c716de2cf45b08b7700b20e2c5d24159836e4eac5d7808b01ce0e24077813505b617ec00588b1114a50dc0e3853516de2dd4179821481172ebc04593ab0bf6063c02f80bd00e207ec0ac836f03210e2645488ab0015085645b88b90015056616d85350a5e0dac0da81b705360c24199832b042a07e40fb88b711722b6456b8aa715ba0564565421585b606dc45488ab0016044415b41fb8116063c0388baf27560b6c0db8191065607ec45488ab00160444a038b5b156d07ee045818f175e02f40c8836f05b614d42fd81b7042a09040fd8abe842b2ebc045818f00e202f402f852f06d606dc14d836f066609044578ac315822a8c4568abd158e056600581c7042a044459e8b6107122e92045ca31031e4eac5d785fb053604d407781b7037a28cc51781bb037228b40e38b6f167a2d8402c8029174a4fac36891b10dc6022c0fb8158946306f40db881310222ebc5c381bd036e4eac51785fb29224e3c1b78377146a07dc1208a30a7572ebc19793ab037a06dc409881103222e1e073800a969f2e1c1188b4e975f06ec0de81b7143a2ebc9d5c32f00de064a5d7c1bd036e06ec50e85fb14c62e2c53481f7175e2992959c263048149be0e38b6f05e62dd292fc3250605483e03781c4a38b17ec0dd81b7238a07dc53251ed80e2064a8e2c1bd036e06ec50e8baf84c650aa5d6d1ed0c412e96014810a82b713940ad4ba388c64aca5afc38708ce2e825adc39916b32d645d08b5b09022eba5accb5f16b211e45d14b5f88ea11dc5af4b6b974a2dac24b8baca3270cac1494b8f9026002a08cc119001529e61978a7906112e2e19291c494f3099c021410ba4de042a3b3c01f0d211cb62ed8b8e8bf72e2c2ee8b8e8a9b0b6c53c421385b6483a030c03303d6007c1da92f90ece4eac1d2925f089e1d843b487010f52464c0e7854d03c2077c18a82cb098217cca02806104261f942fd861c8427096439687d3042608cc3da53aba5f215a43b35391868e068a586c2d916193f9e0158fe6a33308cc0ef46b38d661d740208391024e11c407d501d832603da53cc4cf241d) (ReplayFast.packedGroup 6 0x21ae02f8aa3151e083c797415582aa0bdc17c886b01b6397255ec6ff27a52aee003832122b90efe1ce83be95732adc69982f319e12ade17c82f519d92ad655a820d1a260f8468b4ab599ea0f8467c4aa99a560bcc68d4aa7931a276431c8a79155208441078f9094f32a9c53c8fde9567276445f893927aa020404180c9104d2ac60f59412955f0544555c36d0de205fa554cd05041a347a553cd5b1a560bd468d4aa3951e3cda54ac08310fd2a4e4d289a30bde2652548c893070e223a547ca8f0422082c7a44a8f99de08346754a8d923e01ac4e44a8b80ca019c48c4a898a72087c2be826904352a1e0f488ea950b1444541c445016d2a062ce82428bb301e42ec807c94ff34e42ed8d3494fb0b8414a4a7b94f6082c83383e320a129ee7d583e31f8129e6105907e94d70d4496c4a699c56395c1538e7694cb29941d74a6791b6211c494891f000e242c07d85f301be295472581f11d45299626684cf094a128c48a8929108e0af4487804911b6151c01e8a63988e32b41548c6e811714fc0458b2116e607bc58f4a5f85aa150c30f4a5d84be02b252dc2df028929660d3811e83c705c41928304821f00bc15381e32342043a067c0cf026a047a52bc333032129565278c29186e0a145f64a51993617746354a4f949e31d41468bf2949f0a0c1408bfe949b32ac619828318dd292e2ae953894930e5422c8a208d371a6c1004a43872a10045104a41812a117495c81b106de0dc41b983570196481c22e80cf019604d451c93368f67212c3d98948947f004c1db9496935b4644a214719935626b429e41fb8e3207ea211c719084528f638c922294771c648b24a398e324e1251bc719161928d638c8a7894671c64acc4a318e325632517c719291928ae38c8ad294531c64a334a258e3248aa510c7192491287638c91de94371c648f4437d8e320df2184c719061122e63418345243522ce03993f4915f047c16d814c91570f6c8bf48a78d2a493a43cc49724a920fe8ca820290270f8c8bb47f5846224223c9c0d914f51dbe920819c8ed701448f7476380661a7ca21474d883644620fec2312292466a0edc025041607a40ed81fc8e8b2b84521803914d51cf639e82b08cdf19bc8cd4721803e073a38cc71917362e521fcc3f907291c7e00881e922b11c7623a918e8e3317742f48bb08e17082c140890a8d971b2c588810315a91b2e082810115bd19be5d9928a83b71c945ce81da8cb349343be4603a2e607fa2d3c23127b1165e8a884810e150e7e012839e8a5f05c4181452d8462510a295c05d22fa4c12294c233082e4a4a211c48706f90f0e26892448717134c79a43699b5a36cc20b8daa86cb0be415fc2f51e6107d61ab8121035907ce28e868304be16248e841b5824206ba0b5c6170cf9046616f80ef02910446321944081d3131401d85470d9602b205bc3c709fa1d343cf84ee811702dc16d8119016e022c0dc81b710f221dc0748111001505961ce83c0822304441aa93a081d306e404581b7016e29f443b8a8510f206d407485f70016044415e410b873a108a074c0e90fea200c0db81b9011600d42fd80b702ca2a140de8a29016202e453e816b151e2a0443b887905b614bc296852b06d60da41b383650a520a6c0058111280e2a2c0f983c307820e14086838707162a1c08587371522103c2b18575152617bc32c410b81ae2d5c59a8b69009e042a0f9c11105b61dc439081f3046646acae88a9481d306dc0dc808b006a02dc5428a7d037206dc43b887905b6002c0889407151606d407485f7057903a63c9876b0e3a1a9c0dc81b710ee21e4297852d0a560dac1b481f50786187c0868a910e6e035c074848315060a0c5c9416b837206dc540887710f214bc296836b06d20d94294854502d607cc11985b50f9a1f443fe86a7001608cc16d8111057e2a542cb866e857f0d6415f85f70c1a50cc548416b8a8a21dc38f871d0e8a1f441e0855b07b20e6c54485870b162a541ac867f0ec610e20b2c0b7011617ec297836b037206f40db803502d605945148a85174629f454785450b4e2a24a1e822304ce2a0453f86030e3a1f441ec85b7046e083c595460386d60da40f981f50462082c59545a78a8a06f40db81b9145214bc29685a7152a0d64301855b07b22a042c38263048d180e1ac82db0fae1d141e0839d151a045c30882be8b4f1514297836b06ca14a42c482bb0b6a1f343fe85978bbe46aa15dc52f06d60d9429485890b6a4bfc337416b816e05ac1ab81c5822606ca0b5c0b7011606e40db8a8514fa05ac0dac53f0a8e2a4426a939482d706e404581b7037a28a405e80bf10ee2a140da816b0bf600d40e2942b150208c41198b4d16a2154c2cb82bb25022d1215dc1b9036e21dc43c800b021a2d2a0e2c1b9036e29f4297852d06d60da40f987190e3e1c743fe87450fa20f041cd843f037206dc53e83650a52161c1ec8a8f0b322a5430191aa82d705ac0dac1b9036e022c05b81bd038a1dbc54684cf017e06d41be41c594524e4c515416b89260eac04585fb037206f40db816514522a1454480bd073a2d240b5942b150105963b780b682330d5c0b240b7811606ec0dc81b714920d5c05b8119036505ae1188b8282d306e40dd8a5514be06f450d8ba30192071452c8263149616242d38b3904162df208cc08b037206ec0db8a49107a)) (q (ReplayFast.packedGroup 6 0x30923a5c68314aa035c60b82dd05c60b0c1bd83710a7e4574121942d282a24ec4bc88630682093c0e981bb187a313413f874aa82b1a0c60b82dd05c60dd42c78589109624cc4a3834508c6171440c89370cca131c4a5831927ad457629c85bf0b41305e17082e306f60dc4471915d282a305c315946711ee51b4a04804904861a0446f89070b1e50b661a942d18e551b660b837ca8cf305ca0a946706f9305e8ae82e111c60b7417184cd0092305aa33c53308b6154c3155415a2ba0b8447182e3108a0b0c1ba837b0c4e50541be845d08b611642218043102a23bc48092ff14aa131c12f821b01ae017c90c541585c60124a0a86270c4a457417088e305ba0b8c60b860b06fa241c52688f70a72118c23089010b420e541d688ef0b12477c903942d850632c2a0ac62722ba0b84471800705ba0b8c1bd83710086295407d8c170c1650b41be845f28230e5424453ab902a010c47b884511ce001c08e88a5013a04040428bca982f2114003812122a2300e6018c090506305a8aec2e305c2238c16e837506e245749d594110c4a5052a28c303060a191c0a78635150a23faa16c901102a23dc29c89070b42162412188df013e021ca368da0a82b21149c288f70376239c00383ad11de131c01c881508c6118448088f3072a1a2484c826f11d60c0c182814f0c6a2a1447f864702da186408e84aca8230b8c42293ab22ba18ac2a988ef08c648aaa04c5bf0aa5501e15493f19dda125477853ab86fa457601a82e3108a001c17082dd099a134431483c30242454447783af072e4574782c3b707723c129cacefb1d960a0c793538588ba4dee40a9337807223ba97fc8f31202205429c807b11b616040348569178d4bb68e29195103a25d44c0825b098e151461981c70502243c90c805f04354b661408c32a5930aac1538c4ea5174a2c609526fa4de298c945cc0303d63012937d24d249e3aec76ac1f11da9493e0f4924e987330e461291df055225d2927c1ef05523f62926d4cd03d207c47fc52498076216a722ce3903de3912922c3db0a7208140e380690ad601ec2c18cfc954f246455389d6a48307ac6174c01a4820aa46008c38a48330941408beea45700e440a5223a446569c600828111ce07ac5fd5223929e238c53182a903d630e2903cc67076a31a2600c281055230028f7c1eb187e0ed462051e983d62fba8efcc2d29ae30aa8cad1951851474647b88ef073a23f28e2c037007a208a8cdd19b21324652833c8e312ae220c4b0803d20cd31468e382f518a1468684c8c6718d20ed46375099a1320ee41dd9084a33730a47c983b91f31465661e81eb18dd30ee6138c3b1851463e0a88eb4a2fb237c0e38908a2e70a9c1548e2ca2cb239c01e8974a2bb3b048a8803d188231a45fb8c2d2a7a32228a8c8e7020a23f28a4c91d073a248a5f4c97511de26d44d881051da6037c5f48b8a8d9712cc7868ec10d953c36786897d02022322786c103020a22d2760ceff1e1a0eec60646cb89661b2c47789b51da63b040f48c0c97d307a45f4512b911a225c1ce8890a243037c06c8892a1831e043fb4ed39da23b6c24a8ed2a0ff21140e9884aa0cf213ca728952a0a32424037887e95f30c4418d831715f13f060d08f5d0cd93ebe344825d24d93eae28d8521140518762f982d10c393e9e07782929f4717a48954f9b841a4a4a7c8c11f1e6f0d349754f35892e44aa754d0a10bd2440a751c00705320d3c0f14e99854e24ca741d4470b4139ee7ae91aa9ccf54ec0f04c63875e12945184a5b98c63e3c8248e670502471c15e8ee9054e04a44a78a5b10a539c616d8359057138fe1f187189b1341242ee90829a7313944dc4d3392fa0e744ba4d138c8215f2682c3ad08560df2677c03324a933b60038539023e049467482db01420ae46c48e1499d3001c08f92ed02491b9e27282f30dcd32ae14b828111c5326e0f480110ec52ec6105801728292ebe77d85e91e412eb622885090156195c3f886c2974b15e4039821e9743038406f883c973f14e41fb83d51737117403c4b5796ae242a5caca1513ea17cc4b74b9188be153a5c7c007027e03e25c5ce391c7e2fb472283bb03de23ba5c3cb7f170e30ac61683b517052e1e5bf81ef1eee0eec5c1c9bf0a8626f25bfc901120615044774b7d808a21bc42d88450a8e30cc01d880a96ef27941ce89be83eb07d40d84b75864e0c125b9c2851f3521ae4358ce896df391c1078cce86cb0d945b24b699f5e3e9c7e684811c852d967d195c11e752d2e10f832316951bfe37f817e96c3166433f4b5f851a33525adc56304220f949ef4b5589d22d525abc91f01c221f25aac2f913392d3600f9152969701e4133821c96930a348234b45a08e0a3472e4b3da242413c23c8e5e967301ac68d4b35aa264152599ce3705023d62598c39900fa34dc6ab848119b11f6e26182d70bde1f6a597c32304352cae2bc821e96232c44140828d21812c4675182831ce12c36262875295c3037c099475385a21d4c2f88bac95bf0cc42bb8add84d2087256dce832a4a3a6256ccad9050254c256cce7305063aa256bce7b05063ac2210c445078e108256ac9f50bda25822f5c5eb12c12b4e4b780e113e92b461308242959f424423b90b8959b001c07e8e5695970a0c4a94ac7846207a446f4ac18bd2314a55fc9050ace2402551c5bd0b49) (q (ReplayFast.packedGroup 6 0x3eaa86c32b052951de1f5821128ed52fe0b88ae902e54f9e1bb837b052948161db81e924094d7e1dd81f12409328e0f58720986330c41418ca2a68f4bcc07c51c1899e03e26f3d1c11bcd48de1af81ae951f14645474a6d8a3229b23d8c7b1067a146c08186d70dea06827b0c0db0a0e4d7c0bf4f4ba46e01949a34f3b8ce615742d14f3982a205fa085c447021518862f986209e670254a1f45358a8614d452f4f318d1a00ec2a295169e5f1484044858f297d07b62ad8089068e07b2719c3d70871387e286831f030105f606d850702f933c61a1851f034933ae01c82c9098e04c261bd173186e387a599c35d0cf92ade14082851e71267e6758ab719e1233e2be93e70b01226e1bf80d7091e226c7af8f6108f2258c1428f4a9137035c44d837f091e233c2408963050a3cc2467cf3911370dfc06b848f1136233c7b684771666258a467c28d0902258a44dc37f091e38cc7af8f61051a11e44b142bf801205bc1c18f33133e233c44d81511e760afc797550188aa131c01c82cf01b24862a77c06701b22ee2917d3cf245e2972a72c0d901b6258aa71c6830b16113c8f153098372143498487a2890b12fc1c38484a3db0ccc8f6462185a218826a2cd510bb63512a6ec5750cb9535e311837ca9ab0ddc1b7867f0cb6174298cc5d326321752a66c33d034552de2ba85d0951f17f4336486b951e21aaa5ac0832957094405654a382020b24098461d89821872a4bc1b708960214a4b540f88ce143ca0754978a3e4832a46c1510a364c8aa45c5f3070e0384743546d85c613540a54ae986a206ca556c113035d2a962cf824491671184459407f864a01fa539c4d505c618ba536c6090cd929865308aa514e604245364aa58202040c5744a61955a29840828aa4a0b7113c2d9410b8a2e042a7dbc1bb09921aaa7c2c3d509e53456305928494bb115c52e4cf799ee34f482d82111a2933de7db8cf7041e3e1269ec20d041634f2570c2cf15c14c9e8ea83d30afe156427952ed899e0df28eac45923a9492606f9020a33b040c098502188aa0b3c993458587b615ac1c38585073234da7f6c0f102993b6622c91dc9b5f36bc8108fec9b9f08ec1198dce982f16e497b4c03882e08cc8ce4a75802600645de46298c12250a170ced31d763b3476c828312c909fe170924f04fe29d460242e190a6253c7868c0282570b74171862910a6459417082dd0c52253c17188530256305c00382c306ea0dec0248a5507860df4221845d08b6154c97646298256305c17082e30c520df4221845d08b611640248553072a4724924881b12d651b42a28956a8db096c6238c2f2543074c4975249800e4ce452a520b909e21b442d8545149947268e29249101518a660b800705c20b741718627099a134431483c3024201241cb926f054649349058129186f0aac8e442a3a5924652095cc17000e0b74171812b05464a8461b946d232a0df431384cd25920484945546d85c60122817d46d205d30de15182e105ba0b8c4a78c37009209faa36c2831ff530de171804905ba0b844a792a10546305c526919503d6177461b52a1825618a41be524fa49e4a8460c546784ba095449353439276278c2c589e882c7001c0b1524fa5920abc63b507f92f2074c49d4be9a0fe214a151c12b06fa0a8c01a8c17000e0b8416e82e30c4e1334268862907860eac0908397241600f45f4520ba49a214c432924f201519c61868319134918ae2cd82428547305c17082e3054507b690581a48257305c17082e3025607b4151c84f007a255a095c2e3009214cc60b82e10256255c151846308c225ac2a9839512b61514640838709122582151c2e305c20124095884f12ae131c4af82dd129e14cc2218c1705860dec1b8881b2686096c8ed82430102161ca0480ad0c56465436086c50d9217dc3fe86db0fae04c41ec82a312d619c42cd8970a687206c4af892f013e074c0438bd0985f0dec1b891db048602042c3934283db07b417182dd182e22e4299837506e25024315924d04de30bc01e91c51312118c9ed8304985f001c42d80e700760c14405846327b507b617182dd182e22e41bd8371048607b46178e3f27765054425885b0b1a00ec43684631015505601e91c5126e118c2c689bca777218c01e89aea54f212c01b88189c7f40a40f88f7c985f0b8c60b837b06e2090c16e88b903da14e42a983ad08c6117c8e2809f07aa218c425880b010e0da245cd16510a507b683f81d3007a24da095cc17000e0b74171837b06e209fc0f68121185e090ca168e3f0c4a1a0445c81d3025538fe13f8a4d232a4a2c0f582a7184e08cc4994c2f800e0b8c16e81ed024209fc2998c1706ea0dc4a04862b149a465494586190ce607ac1538305187625ca0f6cc2f1c7e04ae60b82dd05c60dec1b8812b03da25348ae82429c7f14cc1b8860b0d024a9c2554c4d93024c1c40e4c2f84fe14cc60b8371044a074c45c860b0c561d2c34048b985ba04ac4c3474b8a7216fc2d2427f989a30f20f6c987000e0dd41b89195189a09bc0e982a7134e2534945830323b6069c08e412b94aa035c60b853905ba0b8c161837506f60dc43a58a4d232a31340f581ed163e30dc613827f025650b42d085bb08c6117c9dd821d07aa0e5403d8c2f23be30ac71f8bbc8257161c1218233109624cc15388b90db604aa626cc4d0506) (ReplayFast.packedGroup 6 0x5a4ac6804b153100c61c1836f0cb613cc01840eda5aa15dc2ba800906fe0e0c076866109e60ccc03e81730092232c9b2816916d22cd410582071572222c4c5885912aa54044104169809222544d988671396258c47d882f007a53ba018c00902e60dfc1c081af057e00c454b8b110bca05a459a951513da40ec24b903e8bcb14dc56b85e51a2d14de140828d1df105a61bf838102d20a0414690b9213e526484841698702567c56b8d17060e125c4cd40318702226c71b959f1c62333470d8e2f050600c4aa040ed870614dc32784f5029e18d49cd85f7096a00241c0865b147a03b421c95990b0e16f40408a5906120cdc1ab884310c103b62bb80491196158c1bf923f0ba609aca449437013e490c07f816910ea03b459a89ed112a219c4e589630a161baa076c30f001203b40fb88e1110224c44a082cd1ec1232e1bf8921121a2374463d58d14a905a60b485fa908706dc0dd884290eb244c4c5898f1352264c4cb882100d22b8a430c86110ea281428d88d890eb149c29187890a32232a430c00910c2271443a89ed118e27e47ae8866938b00244db88bd138a3d7442e48758a060dfc22683871182281446c887502062d9c90648c18d06478a430c9cf10c223044ed8f5d820657e47ae819eaa4715cc53ec32d14f915ce2b981550256001c1e18632aa3715d420353c7836e12129d5c97112be22c4797892ea39f45f40e388a9125a2474797c3471e5d05562b98adf02aa473c7d484cd09a213544278847108a0ebc1cb885b00924c628e7c12b0c662b7c26891cf2733049c02484d1072e13341d792bb1362247c4b09319838e2b9a95dc12b257618b296fc2bd144e465494580df2592253a95dc127009213441cb8007099a18340908d4323d2402c945894f054e46520aac57302aa049c6d78fa909a20ebc1cb8049239e47a452a896112ae2da48f78c812a4632728f4c397007a56344d851cf872e2b7c46d88e311f223bc5b48b3501be08349398adb0aea23ca7d4c12b0c653dde8e28a269b5f04ac9cc4c1d81b2036c4b04b7b824e4dec9d54155a6ba15cc427884502aa09ac0218b65a39229520aac57302562dec56f8155273621cc2fb860f1b5e146443441558baa15d42b98adf108e213c0958845038e2dec00385391f52183c15a8f77023e0c2454082410c66196c193833307aa024c52c84d101ce20f402191c909ea30745b2815510c93ea6095939a9eef17542ba8b7b15be04ac15a83090c660c9c268816310ca0e6459a4ecf91524f1c40b4daf82561cdc15b9437109e21cc423833706aa0d5c2e98683062a212c4208587108a09340db91ab059a473a5bdc12b0c592de68b98e20963f0af44e189b112ae25d442d89b501be04143048e2c95ef14e49d285cc95c7111c341851d15c52b9e52991df07760edc7da4ae184aa093c57b44c389862b8254dc24f006e4b7a529cc2b1f5207bc7bb4793838e2fb43c98a9b01be294a3c9c0e10f25289e5fd91e917d9288e5de8bc503d62efa242c44d0a06121250fc1bd0376288c50f8a27038e2dec58f83b9075e2de2572c683257529c625f84c714e10b8e26a82e30c610a2622684bf0a061214144875095c7140c25f87a70f021e92530c1e903d63172025c12314c2012c7508ecf1b5d012e025874515ca2b9c57183c7181d3a86119823b1ae135d66588e3f189532c60f481eb19512a66091804b20162cd459e8bfd03de1d145308231153235d2424c745007a00ec4244bfda26a3a8423c9122967b32145fe848119612cd659e8b3520e115ce98c83770ae619929a7ce6f1cee11d47345273870e39a47438e7f050649ca721c3b91cf9350e5b48b1103d6402a697c4671a2f390c74e82831cdd34060e38b6899f33404a8d8d2e95e7345c6a1820d19f12bc6341833f269e4b5a577caef09fa140c5794aef95e213ec57755fd807a04caab1c44d16b21e942819562abf7191432f55f9869619b255ecabd1c3d461e1389186a4771334a1d51f58a6612b258acb1523ea48ea62bcc57184e471c62e81eb2bef0ed44774c658bce3192afad1c7184e07ac477523b876a48eaaf9c6152be30d4c33f55ef830a03da7a5c2571e9557b61c1800b26fa14e422e83d4abb750a451b51f7876a47dca2c55d586e20dd418253e189ca4f82ae8c42907a9573e09a811c82b706e40db815aab9b1ad41d6546b88ba51aaae2c55d27b616a4132942aab87000c00082a705e61c3a630cc610bba314aae0d231019656de2308580803b007400995b717e556fe929917124ad56de009801d0bba2ffaad3ce010bb637e282ad0550bb6413aaccc533087556563bd9214a72f015c9cb54fb876e53ea567c281159d4dce186826f26e61d0417d558da01607a45b4558584aa0c541b6557189a614cc1cb84088f07141c032831b0f0555a60a9817eaacb095c2868f4a945f19fc340843f087a128c517424784c6167c1ae8246946f0c8451b52178d0a111490b46eb81b20c5c9ba86eb02fd54ee22c837caa730e0429e527789a249daa98c36f06ee0902a92c17502e20c940ca5517a7820e5aa35c09728d54bee11992faaa270b6415c947f86de0a52a3ac3b928ea48e295fd47f007d3dce09582b30c2d1ad61ca839708b2108a020c6b500813d962f185dd1ee5308e60e82831845307e60f83b5257d307e60f8f64a32f465c0e75485a90a))))) (q (q (q (ReplayFast.packedGroup 6 0x27a44e1851b067a05441ce84b9034212843cc86f88a4f149c66687b71312289c45d4ccd91922664513c15118051ede00384b9144e0854461833f073a1edc3364a278972300cafc8151100626443cc839d09411e26309812b0c3217dc00385390c6a192c324834d056e03fc08f84d5144e54ec6668d010a4e34fc3c489c1140223544f384b9073a1edcafc4d3f90ee225c293912b111a57e425c87b69a03059c92f45278a46149a3c4cccd0a72184c00386190256192c1a682b7023e1354513953b0bee18d42868d010a4f149c28c851d0f1226d2680c6130a72192c30c834d000e04ac15b811f09aa289ca9d850d063e06e4666868301fe17dc31a8ccf18060d2cafc8801100e1fc437e8657034a020431995c5029e0c0c1bb85632536154a667c8c911861a8c45d4ccd8a72192430980070c3204ac325834d056e047c26a8a272a7603fc2fb8a0311ae28644f4851b036e1a146668303064a228c28689c30d4712e41ce84470d453336342953b13d2059c1be88a31386110c28684b9073a1a8e6bc86a298073eac1a58fc096e715a42b58a1095b32b647238b731fb92bae575893896cf24044de8927263225aa58cc45d008d2c5e9a1930b0b1e1634509478993be230c4f484b90f112c3ea268dba95d7237c4978909103249144a54ae388ba26bc45d89c31e5e24da56bc4d5154304ac54fc5530c65289e30980070c3204ac29c864b069a0adc08f84d50c66289c3248a050b06154c54e85cb06f92a7629c8a1d253229161ea84f4944f184c09585390c9618641a68007056e047c26a8633144e291454cc5bf06f92a5e48389f7125a34044b84a6f897e12e44f54a459e764f6c1208a2d885e0df2513c5c10aa528161d1832302ce2a245148b4a93f3142428588a093db0fac55a8a230076205a4edc9d71232559444749cf906a150441b49cb8d121a1c50748fb87322714548850b089a0e1c48f88fb1059271657389c503e207a480349c5933632023c1c8ef11e623e4452881511fa240c43d88db089a146c343878293772bac522803914dd26de29e821b11e623dc47c88ef120e017c57149b386ba0d3c32549a997ca178c5ea499ba3de477a4cbc45508ae112c58b499386a205b40d8498f84ba16da4c5c1d30b1a36ca4b3c1b7037a28b24b1c34d05712576a6c8c9c92b30d7c05048cb8a2e232a4aad1c9251520a651388291c89254644e912b111a21fc448858d0a8a441a4a0c0831c1524c60cb84931e1a04244294921914621fc7978890922f14cc204491384d2174a486c521297619aa47dc03b1e9523d613292b491db2b9c8f78c4691d3433c49e48e589320abc4be48dd98323b2c7918f0900264d7a46ccf111e2e10646bf48cb888e4c2245ec49d0bc6425a44dce511cc23a6c7448c031d21225601e888b94a632040f58c3e910b509c2649213025d22061db928890eb32e41078d9e90cf34fc2ee8d2290c333e41428283199d217630693a687170b7c1c548598a8a546238bc0330e2d215630b8675056d1ea60c280768e2f46645d992fa8d5f17a46e1403f802207bc1dc8027092e525438b8761055a0a7c35787010f5200fc91c81cf0a96095c34583152815214604e949b013d210e0089250905307a40f88e52904b3f341428f968bcb38942f28e2c8f271e4c7158f0708ee3c7a3c9c7931c4e1204781482183e22c42406cec91d7e0a1470e47b790061e64250479388f211d471141238246048406981b08d1f1a3c5828315161d1a3e18e831915f5189e1ce8ec08bcb125471345779d3e17a473c42dd8986547434742bf8bea03843db416982d20afc2828507153d0afe0b48a9d0a1a2c620b4c5030a12142c55040ed81264bc2018ca7d2a4600241be83c309aa1344266803107060dfca8d8577009205a413593fb019a01f452b947302be29640768959122e23c44d9885d136e26ec45e81c70206119c76140edaa460df426a804909a20e0c1bf951b14fa15dc1c0882500620df40b4826b14fa548c00483c30aee0e0c1bf951b09aa0124066807d14ae179426884cd06fe18b416e80ed16d2294c47d40ed857e0dfc1c080ed162229541408e428bcb0c9c3138a1d0cc105a61be84d52a4629f400483c309a20e0c1bf951b0aee01ec2f2924302d21e4c024837f057e203447288f516d20a04939480d86fe0e04573880d23de3202406c03b007a20322f2c07b008e00241bf838101f6490c0b487930bca20841c391df007620a2412c5e510422b9a3c9c00901f6011c4ac891711e220943c9803710b920be0de86aa8aef09a42bb85d49043179441081c712c60e1c4ae482192420e1c48d45e591f60e1c47a403180620df215fc37f07024682076c85111ca00f44b3800906fe0e040908951020a47bc6094031806229f4a9180090786135426884cd06fe18b496a82dd0aea012409080ed12b2259c4b1885112ba25444728387020a563460540ed80920dfc1c08a55057e4264076885504de216215fc37f1366350c47840ed86fe0e0484c803d11da09bc474403194fa548c00483c309aa1344266837f0c4e4b542ba80ed0c1a0484025803112b2259c4b1885112ba22144a894e5070e0414711404b8aee15d419992430cc201eca44867325c100c6004812101da4f3496a85770aea0dfc1c1807d0062198433a86730c820124184817326ca295413281b50136) (ReplayFast.packedGroup 6 0xebc8508ce901fe3e848248fff1f561e84afc88070dfa06941188c9b10fe31dc0678a568f43001c08f8ce920923ffc4a688a3046608c452b90cd19da378409c842f23b91d0600382bd023e0b6c15c836f066e258c07f8fab1eb6300c0d0816f134e1bdc7d3874112e20c3417d44ef8c6a0f1427889fb09f613ba3ccc08b0bd244b23c4c9a7126a08cc118890c8c8b03c40b8449f81ea0a5a053c08b0c6a232446b849f057a22d41a2860914da200c36d80a710823c3425e82c902623b6c4178eca89db0c8414940a78116235c05388c5093e19144648635057a22d41a28a6d10121824341838b116213b415e88b5058a2db476d8ecb04fa1e22276c2a71f020a0c276464591920af445a86091df60ebc85084970c891e2693581e51149127e05388c511ae232428c808b000e14e431a80ff19d2049408f88ad05b6134c1a489630c96085431788d30bfa12ec54788030f32127c2f48fff209208cc0fb90cd1152060e56f85a2814f235c464808b000e14e40c180a70c9e233423386451f220af2322c8c9000e049445a8609217640941538f208307235c464808b000e14e432588d5030604ac4b18125116a182427685f528f222c20c1c8d51192001c46985ef0bfa060c2768f37024913b68689033057a3c9c15388b48307001c08f8841057a3c3479340a7800e232425b88d7011618d43228215067e029c46985fd151e200c35386db0c3a22c40c1811f10820af478693c305ae3c8423c812e83070cb41d340a791ae001c464808b0306182405388b4830729f445880070c8a0854464808b0306049445a826f1df6130e85d8497075e42820c1c0070116029e15e8a73023d022e00386350bee1864309812b0f1229f404580a71192235c45885190d06060c46284b709da191410a833f072e19b440188070db61e8426a83c310822da480584c3105f07a445247a1aa760df445f844308ba140c417881089db12dc46b85190a7218d432788cd064e0d3418184fb08ce0adc0a784ed01fe50343d04183814e235c464851901161e24309812b0c3217dc003853909a2060c3278327069a0c0c24582b702e203c408f418389a21a0c53e88b1000e18d4322953b042a0df445f8395067e0c3422d845d161619b4468881101ae2004404825f037a46a49358183059e21dc0788840814f022c309812b0c32001c0538355056e047c26a837d08b6001c56b811e9427109c2148244814f022c309812b0c32001c053836f056e047c490c4d526ba0efe1be845b0aa5029e309812b0c3217dc31a80a7077e0d3418182b7029e03fc6018906877f029c309878901161edc7d585f70a72193c1df837d2a76116c1ca84891f5606dc475890711fa237c47788f9120223cc19e84b90a06538a1dfc3af14fa186400385390a6612d426a862309a20f0c21c811f00620e5c33283d3286e158c2c0821b120e23bc47c88f300be1a0cab140a781161e2430980a708b6284a053c08b0c26186409580a701fe0adc1a683370f121edc2a9955f0c2614e432783af1f5606dc53e85f7000e18d421c837d07a6135426883c3072a01241df86832bf21ff4490824f144e2cd4ac6900b04662cf2513c99525ae2582053c08b075e184c3c487b7014e026c22e8a7d000e1994513843906fa154c1fc84d509a20f0c08f80490f264a2c4d8803d10c9289e22e8a13a9ae00c23dbcf3b08b600c42dc86648ee303c424540a78c26022c053812b087e149e2998a9e877f0e544ec89c313ee0aee1c389c484f715ec03a821e814f116c1d7843e8117184c3c48a7d025618642fb80070a7218d41d5808b0c9e070c193834d06060adc0a780ff023e13541be827b0b52028405393ab036e3eac60189e9129a4eb41a3808903421bf448382cd05762b7c49691cf167e561215dc2cd13d2253404483470a7216a458b82bb04fa3682053c34d056e03fc18488cd1192143c05388a484f707ec51e809d27b60912053c8c311ae110c12585390b52028445683490b1e19b440286a90fa6029c4088087015a3684139c1e91b65029e1358ae307b22342045c6130f1229f430c85f7000e14e431a864501160cdc1b782b506aa16a405080a7042a232446b88c3116222b428c858f114a093c57885fb16a208c45c440a79f5606dc29c85a914fa09ec50189a713d225c4483894d061a0b34127808904e64b5c935836d0dea1dc436494cd034a053c0a88103114621cc52b819328da03c402f803513ee029c41d91ed13860efc4ec427384e62d0a13dc1b70d0657e440387fd0dfa149c49080890b1e1edc6d08db31bba254c475827d03ca09ec9364921925e237c509825d04aa251c56f89088f6f02242c794cd1b920bcc6ee45279322257c47b893b049e4b5a045c7890c8a184c53e812b0c3217dc31a82b701fe149c04581b71f561edc341834b2bf2201c3fe86fd034a0204ae2824512424eac19983090496284c797899125ae23da509c93525ae237a3dbc5f7134e27a44b888a3120e0cf41868333059a0aec56f8a3d125a253405091cf011207dc6ca42bb93d206dc9ed8a131f5e1bd40d28081011209144a6408b8c261e2453e812b0c3217dc0038635042a232446b8877118622c419f8519066619b418487fd114a092c341833f25ae06f404582bb102209ac46845278c32184c09582b701fe1e2432285f70c6a149c50188d7134e)) (q (ReplayFast.packedGroup 6 0x4fb44b282d10f420c2412580c30d2620c435494b48f4325944ff800706620cbc500816f0be22adc71b43118ff6090a114c8c9011608a44cc83110f4219d433982b712fa185c3f7810110d21354a36837d04ea231c8e38ffb0ff6090c4a182371b4e2ac605c809a921b433c6dd48c78ff6090c4a181d311f920be1198ddc8ff7030c02347ef8622022c3d08675056e25f433988c90452266419e87ef1dbe3afc7668ef70466250c1218ad104c6099449188fd106227f41068209058e07ac3c547ef845226643d08311011619d415b827512f91e861148999057a25f413a87ef13fe1fec3d08efa8ff70af44be88c9020229cc43447ef857a25f41888229133223240458007105e1fec32089fb02ea1fbc0ab8f408ff70af44be89991402231c4b2826f0be21fea463ca0111920af44be810110d22664003838b2a1a27ac0b788970bde05447a08f58905f0c4411489991192022c00388c70c8220bc486950d02de463c44b490d94024ebc4b2482f857a25f44cc88c9000e09bc4b2950d02de225c0a8882e918f0af44be89991192001c4fd81750fde055c417ceb305523ae2188c8c90452266419e81b701160dc41bd8375058604ac4ff882f10d2231c4b282d912fa3c3430b88fd151e2434188830f0626225c4918a01043601bc56f80430aa249ba547c24f04ba250c31589fc921b1324343836d0dbe04bc06b8296918f20bc434812b13fe1a1c1bd8371119208a44cc833d01160c3446382bd0bee19cc47e82431286093c8f385471369231e4178869025627fc1148999011625f4786861704de1fbc32093af140120be09589ff0452266404582db05be25f430b896504de1fbc3208a010be23be43fdcffd055e43423f7c9991192001c4fd817502ae3d6c75a82af1e7908a60458643140220bc114890d1e1a21a43f7812b05be231a3f7c82f0116190c5008229121a3c3443488c906a6191c4fd8153000e51e44b285f50be227ac4ff84d109124b1c1ca80f102e20df41d183ff080221ac4914229951e20bc464808b06a6191c4fd81530a2a190c50084ff0c6a08a44ff812b056e25f4786834310d214bc4b28319058a041a297c00706423e9c2974229951e20bc464808b06a6191c4fd81530a2a190c50084ff0c6a2ac44be8f0d06860b2c4348ad7020e0c2c18c831f12ca3e9c44b41078d0a06dc32a87ef0ff61bd493581a304960204114810695af1a140db82df12ca23f418c86550fde1fec37a926b0346093c12a8081128650c44914ab18c8628043428353036e0af4a1b82b70bee19cc51b824305860b6c47e8965128621a418c8347049e47949e14a8f905e022c1a9864713f6190c50084ff0c6a471c5478ad713fe2b8c4be9437056e28dc16182db11fa259443483191f1a13245584ae3a38e0a6c15382af0c2e412256bd1c702560adc4be82a7208d2a3e8e3882f1192022c1a9864713f6054c3218a01121a25f478682a7055e21a47a1904905fe185c09584d526ba0c241be8a278b96154a486c2bd286e183451b88c793fe17c44b24153829e054c1818325112d20be4178ef90bb63bc2417c5e92aa9041e18495311285022e08385e3011519664a685fd1291181624a84991dc10a7e4d181f71291089e113828105063a32113cfbb1c81029e68b88250502345a045c107014e3eac0db808b000e18d414f8605092a19646748125023e0b6c4b18a732a2620bc7cb90b9044e033c737828d12e217f44b642279fee3e5c636822703d2241a113c5fd13462524481896d0466089c578482f820e0a7c3028495207d20061ff83948cb3125424e8ef08c0b0a7c08380a7011619641d786048f43178477847998bfa18044c34741942e18244c14605857a3bb43028931130e17f453989828cb30a7c083808b000e14e46748125023e0b6c4b1864f09b20ebc32c894d0bfa29cc4a446599fe640ec29c8233046242746e985a9085e104421a837d212a04e409d805d07a239ac32c8c688c0b3bb41578ff28583001c302429f9406041c045800705820a7c302c11f0272134c09d829713d60e5c4b288c711f9130e02b805520790fee96d8da685830fec3028a03020e029c7d5808b0c6a250c261834b1b76369c1199351100e1bf40d280ff055e0b02261c0a71286022404189df098620c2302c3fb09df028404d84c388ba0df21fdca03020e022c674829f857a18144be4107814e3eac04580070c6a1e647ff90491f421d040928efb1e1a130c0838109053e21a450195f910061a9c3d083af214213bc02c81991bc20fec857837d1002277c92a8459003e0e5484948018a72104420b809d219a118c2d043fb8a720fec92a841107aa02743cfc46106f90fee7d0801f002e424c1fd8d3089df022c3cc80a70986001c3a081251df604247d58635140657e41d790a1100e1bf4400879f1eb64f5485d882f13d613bc857846b1de920be3a087990116001c0928efb1e1a029c261810910d23eac31a8a032bf2201c37e93d501023ffc82482311286476c14f88030d4e1e840a482450b0e3d6c15681b7071603c44b2816f112e0c5c50e824b15c91e8625a84d309aa0ebc1cb89b513fe428484983b50c3d130e3cc808b000e1d040928efb098625f23c4d0a1092e42ea3a0c08b0f3241247ff80a7000e14e431a82bd01fe33a408f82db12c60ae432583370e82053c02c878902a2) (q (ReplayFast.packedGroup 6 0x284c5cf845b08ba22f410f89cb090a23544d289d7291a24aa242c17702d2121428d88c5117e22ec40888a900ce1612242c1b90a624c2435691271d9e15ac8d141ed896e110c22c845f08c22c846bc89cb07de19c40db85fb03da27cc24289e48ce323144088505037a333a0f6c1b70bf607b44f8848513c517ee4d88937135e208c2828347292d07b60db854103da24fc49d84858a0a1a8a0f6c1b7068e07b44ee882b0a0a020c90643ef91aa28544e089e71422252c1b1c54103d9094e25b8007024a047c16d844304a623544fa88a1142a275c0db851b0a065434343874f12de1a9c30e4253896e001c092811f05b635dc129851b1af2234c43b88bf08b6543446888bb116215942a0875284a735dc3428007024a047c16d80ff075e110c29c8363029e13d41e283d51426116c22e88bd0852153c3c1886b1b3e035c1f788bf13aa24e44e9898d12b606dc1a382d104a64d021f7cd770d0a369c338848507de159402f8657043e1fe457586ab169e17ea6d3c68512da258445889570bde4f1a1f7c671090a159432b90c107dd121634288d1141e26f44f881b70be212126cfc0072bda063a435c00701fa223c441889d0aca2b623c1c007024a047c16d82972a1a473406b80cf111e223447d878286c7001c29c83632a1a47340b7858300fa21ac43e43639aee0d8c0db836711a62314458936d0bde48f225bc4bb096e27ca6bcc51b0a2e230a1b1c6851aee14c43a786ab0d5a1a9c3fc836311a64db4458436383420d8c19e8a930ca935de28285091391350e29980071a8613d43b8816e9a8714cc69fc48907e60e523a1c08b000e17dc3a181251ce2047a45ec53908b2116c2be47438bee0af436583af020e022c29c8499180622d43a188bd092a181469f89791a860274050846108c602d44678cf7043e243a6a1cd7704620214499881d06ba4aca69fc2bd25ea1174499809b046235da45ec499057a3b8c7858975073a25e497a845d1266026c1188d7a8e870ebc08388e511791b2e08380070e86049436583af06fa135430b84991956300c2fc898299db1264601897509a60e5c26a8ced1e163c0c1da85551e3133b64bd84951dfe11d47874cab89aa185c1d78cab175d33361db88ee99573aa424b912d217512667698499202e125c8124499893212748084c0385520abc9f84b519da6501c5d746cb96a215543654b899df20aa47934b6d9e420aa47784b518e861b2c55b8107118e001c09285e506f92c86121824504c602722f2c12b000e13441cb83af290a179414b879312c214dc4064ab7a9ae185a365c1070e86231c0038125156e04ac365837d24ee0e5ca4280490f26243447c46cb8256231c00381250c620ebc2688ed3072e012448686cb11de426460446cb921a239c42288ef249e0aa436583b71e112ade0838743118e001c0928617156e012447388a5120621141a184bb0c020b2c60c8efb1dd23b6c7658b210dae04bc06b8caa9643146c37a8797034a128402a823119352ade3a18107118e001c0928931809224369458b211219231e4988f0d10811d0e083808b000e0d643a1837b058604ac16c82db023e0af42fb867306fa090c2aa84b50ba6231c0248235956e35d411a928b164307a476a42359642272c578824f167a471c11a8b510206234c45888d10a863fe413e91e696a3272c427886f10da150c52f8ff90fd209f49354b3d84662982578c8ad0206212a55bc90d15ae040c46988ad156e234256bc86f10da212c55bc5431f123f541198f78921b4a2c75d81ef1d89231e452884511be040c4638ebd1d8e08cc75d48c7908a238c4818b7f1de60a04442474381160d6400382b70572047c306837d0272134c09d83af052e0e5c2aa82c11206238c47c88ef14aa2da42f98b11159e0eec74342c1872e0b045b48ae713610b0641483970582255c4108a548583466c4e2828112c225b424084770a8e4492114c397166a26c44b088f915ce54548cd41078452041c160837c820f022c0038229024a0d6408f82db0572183433981070e8615548e388fd0f43298461381ef1f111d0e4648359057217dc30689ff0e86250c1a384430d0e06dc3d08309061623f416a8a8f0d2649ac35487e90aaa231c4fe94331369231e9708831136a00eca5a47a192861e8447e88c7121a172c2a8490d8fde08c411b8e3e8fdf1fbc0f781f11b25231e05d809a905f08c411b90288fdf36740f48db08f43250c1d788c911fa1e842e5845b08be26d44ef80a1072a266c0448bdc8f4323f44ff89fd0aa2150c6548233188d1d0e221829b044a0914121826304ca020404e88fd049620c44fe89b508220b5407484c5007645ec29a41078116001c114812506b2047c16d82b90ce60c444a181071562054e0a9822b845620bc6d3422b846208dc7fd4153921a471a083c08b000e08a40928359023e0b6c15c86730622250c067860d13fe03fc4648635020e1e844cc822b029e054444b8a57140254340a9422ba38e08ac14b896484570d1c34381b705a20c3417e87430e7e1bf4936822b03391e864ff86432bb628040a9c9650be254547c641079192022c0038229024a0d6408f82db057219cc1888943068e033c30689ff0c6a1e844cc86430c8e576c50089fb12ca13fc18c85f10a2a054c16881068f4300d422189ff0d0e23240db82e7067a0bcc17481f71246) (ReplayFast.packedGroup 6 0x239424e8c031f6643f40f588e682ef16fc2a74119a7a6143437f40dd9112220c443912b04de4282045c6cb0a660374095808b0c5d041e6b88d6f046635f205bc0b7115a021c40840b78112021440c408b816e037436583af011619cc30681070cea04640b2c12b0a4d046629c845b08be118c59083d5276e51b408491c9180a30346078c15082e41fa084cb7b1089041e04580dd0c1a19cc33a80b70d96041c463946d06222ac401a844302324edc0bb810912662604023897508ba12e42a2897902ca47ec2ad4177916a22b40e988d1238e22ec2a98545105e36c206ec0b70e861b2c1d78107011603740bb822b0cea19cc30b8245056e0b0c16c82db0aaa2bc402483ef020612f4452823508b6118c46191c9102222ec25bc39d010e2f621f7c0490aaa211443784bb046a116c22f846310c60e548e48b7d10b60e748f78c88845705dc06e80b70e861b2c083808b057a231c15e855502320fbc01a822b116a234c25d84b7115a074c8158547117512de165835d048a09042cd824b11a2150c29a82a7218508ae01a85550212260c25d822b096e24cc1ae824504824bd42c3859b04c625e44c0881d0a86021491744b785aa00d412784b70616146c3408373277226042a185351c1e08c483d451b8cee1fec18444b7849e0d1c16a8687036e110c349926b0d521fa4a5a8a5f103a118c4c0422b836e0dc41bd837505be476c340894f045624ca1f7c2bd02321554299814b06e20dec1ba82df23b61a040f681b7021224cc4c1894f04570d1c115890f038e3e046d282311f1d08ae2218539043608742b184030b7615f44c086430fe60c344b941ed916a22b415181d3033f3e040f8902a82ef037405b87430d960ebc2998107011614e4168835d06c64e0c217823f0b360af46c4809d0a9e231c05c8461016a052c1ca88cf06ea087408c819f021222ec46181771151067e4bc8975121e05de1ce8d3d15cd046647381091149037605b87430d96022c06e82d106ba0d8c9c1842f0b3602742a780b91e4624345bf40dd816e1d0c04580dd06ba091412093830b3e098c7658edb1afe155479181eb114a23dc042881481bb05dc05b87430d960ebc2998107000e037477482bd1df63b2c7888edb1afe0fbc02a8933126a22b44a48343059609bc179851b0976326c4978eb9034205bc37c81190db604c442540dd82ee02dc083808b0cea19cc30b82b705860b6416d855500922434452884511d6238c46f80dd238e3a8477240dd845607dc17987b10502037475d94f71ad905de05b874301160d4c0bb81ed033e25241f78617056e0b6c2aa893112050fbe7748edb046235fa0cfc17703da1b2c29c808b0c8e4f9405b8743075e0914552938311b227920bbc1770d96022c1a980b70e86041c168819f06c71a0412194370c2d0b4604d845d014107b60bb80b70e86041c0f68245033f4e0c0cf41ed820e12ec0bb850f0d9614e4045864727ca0d4c32180b70e860ebc22181ed05a2116422f8b910b4a0fbc34084ff0c2e50dc15b8a3705860b6c0248235108a2dfc99942d189761a1c28789d7117e067c49c84ff036e19cc1a38441241a02244e341ed820e12ec34381770d9614e4045864727ca0d4c05b8743075e13f40cf86730c2e110415b82db0aaa012448688a511ee3e5446f419f88da3c820bbc08b0c8e0d4c32187430d96110c0838007119a282450581b70a361a1c25d817713a21424298874f0d5a1a9c9b6896906420c0c0a781710342067ca8683470686020416c91db126505de083808b0c8e233428d8a090d9614e49f28353016e1d0c1d7845908be11844f08363013a2c849c188d8816f1d0c36583af0a66110c083808b000e14e431a80ff024a047c1ac82db057219cc3068177016e19340f6852f0d0a12dc4668a0912d206dc28d84bb26da0b442f887e70fc61aac44c85050ee227ba25bc533088613fc25b856b036e13fc28786850a621d3ca0786f30d4e19c49b689610916035c0788883063e55a2338c4ff13e625b4245831901ae03c4ab4889e896f234c45884bb06324db42f8923c816f14e49f283590c6a190c25b80b708b61174220809b15a2090c2c092d2890b00ec51140b7896e001c0ba853927ca110c59080a1090a118c56f807b016e23344f089b910662744492839d010a01a466040b7814235e405b88d3117e22ec46188110d0e13f40de86a2816f15ac05b868713462ddc0ab8b70890b14e49f28443090917ee2f48e02890b272c0508d79000e05d42b585fb06c602dc45f88bb1186234445684fd078e16345d586a2816f06dc05b8991138e055c19e84fd264102de0db8485126a24e40ab80b68bf7028450488d3129212144f244b78a724f94221845908be11845c88b21096e15ae25d84b9137d12de4e580a11af2001c0ba856b1412234c25b89e48ad702846bc800702ea0d8c2b588bb1186234440888ad0a820e740438df28ad712dc4c8882b1276278c4d78157010615046c744b7890a24d440c8157010a35ca242c1b7068e02249068d7309be13746fc4363919a27844dc8a0706c62512129c95110f507b62998443141628542878687097607b422c845f16420fba0f6c8d5036e275c27e940f282227d20bbc08b000e04941ac811f05b60ae4306867301fe1d0c3658443020e14e431a86410c8e350c25b81ed04a605dc0b784f507aa)))) (q (q (ReplayFast.packedGroup 6 0x4441ed836b0fa21a9c045835f203621ac152812b075e14cca1f854f072a122402386ab052e188416084bb11f91aae003813702420b6407d46218a9e0a5c16088e316fe188447c411186d61f5c1b381bd054a04ac4e5808b20360dd41bd85870a66110c29c83f10f0224644e989cd043a086c25d85630afa017c0888641286a2744040850f27661aac8f884fb091627223c0c7d70d921f343c28587088614e422c85a523b602043c0875311f91e061ba837b04b602ac056805f0076086c48a43f18f9e1fc43eb86c90f9a1e141b3808b06be406c43582a502560dd42c383af088614e431a825707e211645c885a523b6020405580ad00be019401a87b50f02069c0c9887b007622323dac9b5007623f23c0c2bd04561d4e47b810b11dd1d0e0af864c87e3081429c89d300f6160433289d70ace0c743d18657111e13fca0089d086d70d9c045901b0b0e0dac4fe93cf0a8226d21b5c3670116406c152837506f6161c29984bb06d60fc43a1821d0436158c519941d13a51d0e49393cf0a8224521f8c3750b0e110c12b83f1279e50749b585410ac619944e043f1888614e44e984590b4a278c4de91db073a0204074890086d70d9c152812b1396022c1af901b10d60dd41bd8587088614e431a83db06d61d0c102825700d20fc403d85810fee19943548b730156507468d8d0d010208c412089468e870f6c1ba837b09fa50742b28563043a199449544fd86ea0dec29c8927140e344c10e43f187b614e4102806900f616043328b73283a346c67e8a110412142432b436b87b606f41d784430a72136428784fd27ca1e9c3c0836b040a01a403d858119ee19943a98b73070a0fc21b5c36b0ac6087433285af924e1594495436b89fa14cc221941d124e086c02f83f1070a12244f8838713790d9e152812b1396022c1af901b10d60dd41bd85870a66110c29c8635106220d441b84bb1262205c10e821b0ac628cc2be88270c8220cc28784fd06ce1f5c82d87b50b5e0dac40c854123b64bd44d7808108410d9e09588370976272c22186ab1f6e0d9c40582db0aaa1d0c40a4931825620dc41a83750b0e110c29c820504b224c441c86650ac616042d984590f9a169441588230f0a476c040810a9263159c18e936b0f9e1fc432987a30be217bc407881b093e20b2435c46310d523ee0348087156a330a2fcc8fb122a24a448e89092292021c2fc8df691f70e5429c83d519ee1d4c38c839d138d1d4e0348ab50ea5236641888171056208c466c39d19ed22662a191a68de7001c090822b1206239c4228601020a2eba115c499121a08ac18889830de6260243bc007024220c440e88151016041448642a58116406ca0482a48f0f25dc4e9898d0f0e256a435c53908ba1bfc04985a490b3001c088864102e51dc629c8581142220e44eb877112551fee443811913091fa64b7895b12164dc444147d992f2278c4c8895f0f0f1a24303c33926e50a96045835f0572406c29980070c620a949d9943f029e0484303845b08be118c2dd85c3008e0c2450e814d030e05cc06b80790c82087c19a8b2702d21e1c4ff883713ca275444f8a150ad606f43d8c517242d1e1e02383af08861a1c3c384c50d961ec447d88268d9723f447b88f310f61b2c46d4787936a15ac3c347b1807623ec4ed4787935e26ac44689150d97145c991460781160d7c15c82a50a6618c480d83af0886181c37f86cb1302283c41a82cb0c021e1c97a89e3120226f425d839d0076151c3b647878a6618c45078947137a24040e987838a8e40aa365c6ff0a6618c415c85870d96260c41b8783129226fc48186ad84be074c16386ac8f0720dc97a8903137e2ddc0238545007632223bcc929106e14e44ea807b0b021dc6034856919ee1d4e6ac84951a8d1bfe29c845d25661692365c5330c621b2c2a18b7e8d9714cc31889cb0572161c22185390d9620740de93cf0fa21f4c35386ff0b4a11641ca897712ea1d4c16a88e68ea712ec30f848912f6140c1c387a70936436237fc4bb2a6250c448788e714be0a544a781c71f9212547da46cb89760b2c3008e0f205641ec30f82310fca1f4c9e785b51032092c1204607939625f44ff88fd059627f42c384430a72150c12e85b50c0e16944a1845d03a626d441886ad80762162303c7cf0fe21f6404593b306be0904a188263124620c4303899906725092303c08b0c6a190c0af8a01112e159c3d142a58a6618c4045835f0572406c2c383af08860204217852706120c2c29793cb0126181c4be89ff11fa27f441882cb151e150c37981bd0549181e35686ff1306283c41b86070d950a968d3922f054a4932365c6cb0e9f15144df472f8542502a37fc4430e861cbc4bc86ff13c51d0e16a881d106a18042a1825d176a40ac90090c28e5f110c39789750dfe26f2397c25b073a03a237fc6010de7150c365d02b1fb207a491746ad91ce240c47b86010ce1108621084fd0f0d19c64778b7f073a442a298c9ff11fa27f4418890d0a8600d4917452f885e14e404f84630b49149e217823f0176027a17dc08b029e0d7c15c863506ee0c2c17f823512fa26644ff88fd05960ce43438a8f07de0abc15582fb17024a0a1f7c3110ef23ffa188c2a71f4207ac861423581fe12641158d890e5e1e24153898312e6239c34384bb05aa0bbc0f581e50c3e2dac8f2422b81fe) (q (ReplayFast.packedGroup 6 0x27842e7804b022219cc045835f075e110c31a839508b20fcc1ff83670c42236415b8113008a1dc4a3391c9232a1a8c9d98081013e02b412186c306ee1fc433281230bba4f4a351c5cf01160d7c088867313c20d9c15b80ff157a012c2fb80070c6a053c3518b398c82190c0b94b2790fa242c06c884693b724042b488da8ddf223c377887c92a337f46f483e3198524c629c83d513b624c44a84b0193c204442e7860d01160d7c1d78533000e122457982d9052e0adc089948495e7001c07e936f008a0b0456ec81511de238c422803914a92af64f081110b9e1834025867301160d7c1d785330c6a01dc03c8a3315a211645c88401013e0d9c9d981c5008a094c0a7805f000e473491684892bde0b04481890511c617c455e49e18222173c306804b0ce6022c1af83af0a66001c230845d072a153c56e864115e6278403e80b5017e2b449d981c504a657bc24482c1120623bc47188f9291623ca4f0c1110b9e183456e86410116012c57984610a7215f42a7839508ba087c4f04af38a72118422e83d50afa0d7c16c85d9056e044c02484f5034e4f9c0624add809604442e7860d0a9e11841ca845d011614e456e857d0c9a2d2c03e947b13c30ebc2998007091203f49b7804913c12b76003804b0222173c306854f08c20e5422e808b06be0ebc299864302e648dc9d98aad1ee602d405d80b90612196c198832d091252144f0c2c10ee1223e447806513c1223e4078069111d2b4e5b7820b041a3362558c81d04de207a554c1bd15092a9641581bd0fb116b66468c8b0b5a3222547c90111ce23ac4718689285d2a2e2018a2900f50aee1cc882710460aec4164a6f873227344da82bb13d50a3e46f8815120223f447388eb11de238c47988f911fe0d040de86890a1e0a3c1628288941301ec5198664940f0edc0f4901293f317a464e48ed88b2027c121837703260fdc27a47438a7205843a148398a720f6c2be83950aa6011c41c89bd12ea270449b856503a6409c62481f11ef520e629c83db0afa271441c89f9106a251c4c0803b03a623b24fcc5450aca27be88283b7194d20e65088839130a252c2a2803b03a6311a4f0c6ef104d272602385530ff216bc5808485104d16be5b985ae8ff3343467e81e9178d1bbe545806b102d1a8e1d78443043e188446c81b902461a1428686ef1246247448a85170d451bbe67b80650dde2bca091c21f0246279a377c0651c3e1bbc37886a90ff202ac3d184190ace278a4d2c87b120a236c545831f134924c629c857d043e24c443e889119ee2dcc03489c8926314e42be821f151624c449589e719ee2dcc4e449318a7215f410f8931010209149d9814f26e22474043890893b714e42be8079043e209c4e989c713ae223c9ef8567151633dc4e4caf3082e3552498c21f151627e418f89a5124e244449885651551269612b8b731759254610f8835103220e440f880f102e07dc2b28b389263249c43e8a8b269123ee40b8039108d1fde1d780b5043e1dc23d8c17b1c3e2b4a310c87d225633da2e7c1110c2e012c0b24123940224ac46689c080970444339808b06be0ebc299800708b6117c23183f1013e4ecc0a7943f0f9a3dcc1848a1d0c42048c9db814d030e05cc320804b11fa205447988f711de21ec48284b9037a27e43d8404b8116118c22d835f022219cc1f8809f27661f34a1f8f7306120ebc31093b70a66048c0a6818708be01e4025821f0b8a173a310c46308b60d7c33983f1013e4ecc30681c50c41173e7b985330c66185a025c1110ce6022c1af83f10f9a118c22d809f287e4ecc22f83950a66001c29c85cf0b8a160c24486410c86196c0b983090d56012a2e7c45f08c601ec9db81110ce6022c1af83f10f9a116c04f943f2766053c1ca83af0a66110c00386350b9e23642aa81bd025618341848a1d024612240a680d7030e05cc32081690f9e00ec53789db0fee248c48e892b0f6221f23fbc45b075e110c67b8f4b22551f3e29c89150e3222349b889c08f9b118c22d809f08be0e5429c83d5075e522413485c90b9623649db87710f6a245438c89af11f624da3dac03b138a2b9c8f78a2318ae35d46448ca7188e325410883eb0a511e9e2a38ae70f03329c1068c5c8ee323f446d88f7119a23ba310c463008a053c22f83950a6614e418485550b9e158c32d858306520cbc8eb8489058213f647c890510f60afc47143f184ca090a1b3c35f06f60acc12182a5813e50fa088c08b06be0ebc80d82a506ea04ac435811108b6117c2df93cb0b762b7404f807b276e23642fc89ff139a26d447e89230f6a151c0348bc48223022c1af901b10d60a94095837b075e14cc29c811106ce0204a1f82410b4a11642a783950912011c48186ab07b30a5c1604367854a04ac0888a0f06ce0dd41bd808b2036161c1ec8929043a086c2b1805f28690f66152812b0222283c1b3808b2036161c1b583f1279e26fc1ec8b7e86d701a42b4943482230a941b3836b0fae1b24088862101021f34045901b0a5e10bc1ed87d3037a04ac4e5835f10d60dd41bd8587075e14cc22187810ee2017c03d868b040a278c27e851708411dc61ed81bd0a72233c10d86650ee214243d38517123a278c034868a8f9b0dd41bd89fd0d16017c034821b12451e0625d84c9098227f443489eb0d16122c02f806700d203c410d887c8c43) (ReplayFast.packedGroup 6 0x340c1418d5c8f9b170c13287cc95e7186c0258a9781161e661ba86650d970dd41b885390c9619240b683028c3702ec22f83950a72116c1ea846300960ebc2998443011617142e485bb16022b7c32d807b15e64d74309874102220e9c5bd837104864edc04f81b103661e640a78779026e122454b86ef0b9e0b043418d5d0c361b2a5bdc04b01761714045845b08c616ec5808af326ba184c3a0811108be2b7c03d865b0b9214cc18493b7029606a40c98b7295e7022c02580bb08b6118c2dd8b010cb617240038af3052a0dc416c82430242027c0d94b018a72192c1a88b0095e702ec2e284630b76172422f839508b6012c1d785330116001c5bd83710256090c172809f03ea1de42448af296f702ec22f846315be01ec32d85c50b9214e40258533011618cc184861306ae0d44088864f28022dce3778d5d0bb63532466c8cd10c52dbe7be8fb91fb63f0c7d68f8b1f963924019805d24f52d3e2a98b3d9aea09747be81ef1fa92ce63bc8a56960314e4325864902da264c96e809f06ee090a528c5390af6192c324835102da0e8a504c36f2b05223e67f8d1d041a3552377c88f0dde24620b2cad319a502ee0b280ba939f42ac2f4911291db106497747798a7205840af864e884f011429c858100f614648e487790ad50dae09583af0a66065c29c85870b4616842178427044a0d6c208845908ba50c40d9807b0b02154c02386310c32044c28c91c90ad60dac3bccc33178a2d6c653436ba39214e42c0839506d6266c4de451988ba011c5a7884486d701ec29c91c90a8a15acafa88230e32245402e8cf7237a0daa05dc04b075e022c29c861301761d0408885190b461684217842706b6116422e9431072a153c023879916fe0d8c507877913fd1e6603d907b1fb232b46a9911f1c1e0294878453593ca150c4f145198116012c30980bb0e82044429a87990c6a146458b855106b6090c1bd837715a209141d785330a721194023814b24ae0c0c32788ed00ee20ec4428b7f06c6285c2c48a0e910b442c815907b1fb232b46a981e90e2f082c38b483b80ee224441589af13ca278c48e80650a82354a28cc6130e8204443cc83af08b214643a7c099048914662a783950222184c28c902b201a405c1da858b938626f42c589368a330e5408886130a321d3c7d88fbd1f1e0ed411989368a33153c0888613218641ec119894d128625244a38933126e146416582a1264a50ca3ccd0311fc6154489b874f83d62dfa3a0c35725d51a8e4a1893b073a24da088c1110e8227fa32cd0cd1fc6443c75685fd8502450a2e7c9ff13ca25b45bb8227275914d622e84bb162e153c309853507ee576229ac54f0c2614d205dc04b0c260ebc04585390176118422e854f072a168402484bb162e125429ac907120623f45bf85fd226d12ee1ad9294892b35d424a449d800e04842a78613120621145bf811122a23c8a24acb871fa904463cc8a030bfe25f205dc049009602ec08883f786c61d3c50743638a86151c4de41118096012405d91c90aa2184c656811110d221cc2fe886e822330cc62381e518ba0ebc644804b0c2632b453184430116044450789ff106e260c24e8357057214d461782310cb10446656804b022220ec2fe8830822331746238cad14c6110c045811113fa25f41ab82bd057203fc61793c90462250a088c3af1912125464e40bb8aa2184c4838903102a23f44228b7f11de17f401c8cac80970ebc045835f022217dc339804b0b9e18343518363246e4ecc55680ff0aa2012425d84110176027c1218ad106ee064c0c8807b01ae0fdc2d68903108a2dfc3fbc2d7110916b68e4825d0ad6105c6208c8903d630b22b5cc952482310a12ecc351962312a05dc411009215441d784430a72118405a80bb01260e541ea8193031a0cac2c08b670fee233412e8b01082216b48a18a51082e50b225dc4bb01020ebc2218551009228244e7809f0ad6240c40a8901270a097c9e449cf848602641bb8abd01ae06422b5c081075e110c04f8459072a471429a8837106a208c4e7825d15ce15ac9a24a09816a02ec0c687a68ad7020422191c50a6a208c40c89cf167a311a29ac2d304b602b49e486c513fe1b6c2b58130897721a4437886d10c612ec22e80990a9e0114405884b04be21145be91c905aa35d459e853486c71a8c08885cf0c1a012c339808b06be0ebc3a18333141202040d382b706c650dc16c82db0aa22ce45b98b6f108a211c56b81c7109d2dce16d80490c1a154416c8743066619cc299818d043a017c03781850ac60d9c99d8489058220544808b7196fe4c1a5b7c2db0092183419985390f4e0d9c22c8b6b8b0219925a7c459270a4bfa3d3c5510a72118422e89af072a16044f288f7123a00f43d34b3985b60b64299800708220d9c23080b5072a4ce40ca4b01807a50544df854326892336434885b119a211a504c6a301161d0c199853902c24f9402581110ce60d7c1d7943f08823dcc1848a0904ce09ec2324abd93ca218c4f188f705aa150c4424aa99206205442288f311fe13245544a098d46022c3a1833306be0444a1f8f73061214cc55e80c114112af6351808b0e860ccc1af8111287e3dcc2e781c5009614cc0038539032a19942c083ff09125212351c1110b9e1834025854f0d4527860038b388d472af458086a31002087a351cb01157a))) (q (ReplayFast.packedGroup 6 0x143c36d856b193a31749e286e6910b001c1fc808b06e20dd40da82d902560d9c025837d09ae123c80e855500920ebc0d8837b25fa2dec21a85d3110921968e3900b132a247c0fb893e8fb725b4427896f12c21f6c441482d90ca23e401b882c8f7b001c07d896d109e238c48589611106563418d87bc943f307441448598fd220a448188f9102a21ec2f9806519b51bae75590cb05023f82365c551096e23e44f9893f13e2150c5888f791f1208c46ce44b796d22cd48058b1128ca07ac24ec23111bd0afe4278865107a0afc4384449908a23f447186eb10f50fe61b3812b06ea0dec0258007093a04841be82d909ae0fe410d95ef26b6123a1fcc12b06ce001c24e812105b2012c045837d096a0dec0d393fb06e209047b980ff0aaa01241d783f90ba6112491f8627108a23f447788f711be205401c84b68c4f053c0458a1f239216c4313874323ae29544b6854712ad189e1d785390c6a15d43208395133626d44df8719137226bc28b8687150516c61d78c89149a450a224c04b011610ec2cc82f10aea1b2a1fcc37d096a0dec9fd8371048204ac2aa80490ac60b0c29c8c2d2392519c90581310dba1f4c31385870b4a10ec1fc8b67089216c2313c43f0d022c5c12e449d8256155402483af06ce0dec025808b000e12741be84d70c4e0b6415e86730ba621644f08c0f2bde108c0668885910a30b2617c9f9232930b62aa8049108a238c4778b7f102a00e45264c0f891e4d6c921485986ea0dec29c87430afe15f48eb821b080a123a313c12b05ca0a5c045849d287e0dc409586170d02161c172804b06fa135c23884b50102155402483670ac60dd41bd85390c6a108c07a88590c4e3ccc2cc88770afe086c02f943513fa2e0c48046278c2e155402483af16e62ed442288fd11de23dc8a88626976b2434151924d055657a4153902b201a3e0480b927d25812dce4c1897512fa221c4bc898511971a1c465449d86ce0dc4025808b0d961de40d980070256184c15e82e5052e03e4088855500920ebc2118bb5012a2dcc24e91c9089232b25dac12b0c260af4172829702220dec1b88bb50126090c97b8b7395be15d43d48b72976b04ac2aa8049075e0dec91f809f25c2127458b84949757041476d8b79272a30744414ba1886a0baa5c8cf11272a450a5c3c98312fe25dc3438a8512f117f61d58499180604147888ecb1df617f45bc4367809604ac1bd8a0506cd1aae4348be909310d9e1b3837506f6087409583710096022c00385390cca1b2c3a192dd0322064c0d8923706fa06d432680d700be3dcc35584b52782121c16c84f50d024ed40388b7d102a211446d88e311de095c8104b83800e0484a1f808124ce161c30b85510de63ccc021822b10ed1bce04092670b0e185c2a885390b4a024c02186f310ed2e061d589ff137e21bc5bb803d19112df60248551110b47248ca89f908932e1c8f78b8286cf0d9c44282d9009611240454b6590da211c2b3887088930dd4332837d096a001c07b837b043a04ac02485550baa2a5c5bd8b6508912dee04a93fa952f04ac161890311c621ec4828b7f26a64b924edc9db11e50d9e045837506ce4b7444282d906f60874095804b0a721994365923727663dcc9578a05152d2b5e09582c3112627d44f9850d0be2504a54bc00701ee14e42d280930086112456c8a5523924d4a3f4cba122422192224c0771216220c471896b12de206c03285670ff10d9e003888505b203dc1ba837b043a04ac1b8804b011618d40a782eb06fa12d454b86130ce60acc1b3943f13c2090c2e889cb0fd22b5c4b2890b12be220c4b5896f0a2e11242b3930895af154456c880d26a62b5c0248b5f94aa04a441447e98aa21fa420580b116f62c4452a8b5f03e2236a5bdc95f125e238c4b5858d1ae92d7e56c81c7157d1fa62a887e915b22c442d789d513a6150c4794a978096022c095888506f60dc429c82bd034e090454b86810b4a28162aa85d4910b04ac172837506f608741b8804b0116001c1be81b5110a0bac5028b5f0092033403e8407090e0a5a5afc00702560b94579c0f9052d28160458371000e06d44428121036604ac30b837b013e090c1ba837b043a012c175807708161bbc1d5812b011614e42aa87710baa4e9442c89c8910b001c0908371011606cc040804b06ea0dec10e812b0c6a025403b8043140a03e433284230aaa103c2ea8884940b04ac4d2c29705c9221643b86ef139226944794867910a44da3e3c5371c41186e406861b1eea23947cb461b901a029c30d88e51c711e664b2894f0c5f300c24c461b904a203414288e51efd17e629c85a5075e185c0888b170cb1071634092ac8177218467c8b5f19e5012e045804b0c361e6405d87cd038a186c22f853908b60f5402585f90c96192450e84f48bf3118c022845f072a116c1d7800715be1994955807b06160ccc466877101ee1bbc31082d3238a1f1c5858a5512c1071605d87cd0c36117c1ca846308b6012c1d7853301162bcc4338adf0cca01ec1b7833311b21bbc50285bf0486027c0e286190c5e12242fc8111136a27344f583871a75281622f846300f6116c1d7935d276e1dc430987410222354c5e481f11a05219e57980bb08c6117c22d804b075e022c29c864b0c922c041a894791a0228149bf915d00f21bbc089935d10ce186408891431a62) (q (ReplayFast.packedGroup 6 0x8fc184830b05c20ca414b850d0b4a15fc049807708161bbc2dc84990fbe189c4c147df98061bce67382a71a6116e644b8a0112464dc44e6450d85c20a5c06b808b008606ac0a081a7056e185c340823f06120ca41858a1d02861d0c1d5814f279614c434385b912fa225c50089991286248c16581b90a1a0ce41268aaa8b730eac0458043034e06ac0a082b70c2e1a0411f8a1d05c20c2419493cb0a620a5c0a1830b0e860bac0a7804b0c6a126430282fb0b72189c3008657854e1e22313c0d7110e261448787fb26e217bc4bb897b0846101a302c6170756189c4b98933121e07dc77486051dc5189e1d58617093214c4300916d16d914c630b89ff130625244d18929093207dc6018ae31dd10b860a08043011606ac0d382b70c2e1a0411f8a1d075614c417089ff12da260c4d1849904de300c3c493948a63010c04581ab0282069c15b86170d02050c3a1804b06fa001c29c85a5012614c426980fd292514c6021808b035605040d382b70c2e1a0429c85a5012608fc184858701020eac2a782fb0de614c2170c08b0282010c0d581a7056e185c340823f009628140458141008606ac0d382b70c2e1a040a18743047e287418483352796027c5d283ab00960df431a856326ae28a417d936500920eac30b82e1096a134c09f839516e61e4c5c489610be227d211fc539047e4ada0a1c53913c20ccc1848665047e2a8a021c3ab029e012c1be8141011618d40a1835f287e010c26a84d3027604e40898397052e0fe42aa815f0e860b0419988e71206238c47c88eb06121a1c5ac824b0c0d010e0458143287e03fc1af82eb00960504003863502420ae42fb86730c1a010c313837d096a001c29c93e7052a0a5c8e685d30ba20c2ca6a832b01ae5214211853f0ac6160c48b924b006a195c434886f10c620f442d88cb10e1195e09687f70db2285444f87f10a1a195a3a0c23b046e471a313c04302860504045835f000e50fc09082b90ce6091417583ab009614e431a93e7052a51e414b91cd06560cb4a4284230afe101c2ec89310b9f012406640a7848a029c4f28863127617cc06f86eb1cca08dc6b440a7a75a029c113855b0dd611e42d8c2831c91156e20e841728ca366a210c4fb281d010e003808b028650fc090814106be0ae430686730bee03fc17583ab029e012c1be84b50c6a135c21080d72bde03dc211840902c21d0c0c383090cca156c5d18adf0b8e010c313890311ee1a1c554455b8a72153c2c0804904ce30b42d68abc8843001c0458143287e04840a0835f0572183433982eb0756173c210854f0092156c61691c906c616c22adc0070116050ca1f812102820d7c15c860d0842153c024804b06fa135c247839507560bac33985cf048a17dc0a784b527f6031c133807100be10144f082530bf20b541b1861f0b621f7c3f293bb23521f4c70f8a110ab6252a2fcc8e326a62b62210c0070116050ca1f812102820d7c15c860d00960df426b848f072a19cc96584b50aaa01242e692310c4e2b720a1c3ab00960df4045853b000e1de40a186190c26571426a862309a2012407c8297045210840aa92311601108600380f9048a0eac58b8253066e20a472a849d1acd0cde3f48c1d109d050e0a1808b0ef20bac025837d028214e48b483f903662ba419b836f06e60d6c32584210e820a54025837d09a214e42d4808b0ef2475c2fc85d10aea21261ca848e8e830df41fc800701f20a4c00380f90a7216a41d583970cb22c7c58b8adf2a364fec024886500fa1bbc52d8bc904662122210c4b509a632ac4da89eb112e280c4ef89430372141c223851d0b1e23021fcc3ab000e048426a84d3027604e41cb82970aaa0b0447e88e311de23dc43d88f9073a0384113934e8287022c3bc82eb00960df40a085390bee050c0b6864b22d20df41b385f70756001c29c8121022206cc53e84d107860dcc1ad87990b521fa41fc8b171caa38a44728e9a87f30df426887e9072e29f400383c302422b7ca8d93fb1a2e219403e86ef11ca332a1b3c5f709aa1d0408841438bee001c0b994bf12c6048426a811082830d9c02583f90282050c1be4141825615541d782df06fa134c0a082c087f30d9c025837d11fa0b6c473812b1206180409e8caa86cf04ac1ba837b06e2012c045800706ce0fe496e837d036a0b6402484d708424d6c21180cd15071b9c4dcd1c9102a4cdc42248859052208442d895701b22232410c03d15ce208442746e78aaa29544b688e312ae254c8ca854718ba0bcc61044218256012c045837507f24b741be84d706e2001c0da855500920ebc16c81af1ee603fc0d88081096a065c29c848f01ae03dc80e888509ea193c32686810dce108426e8a4d232a481c47744dda132493447744218b0e0ebc095855506ea4b74161837b09ba2a0c210884511fa23bc09780390dae20543c28b7b0ea51086095855500920ebc1bd91c916f601bc8f693bb17021a1c210803d15ce071c42344218a7226d442d87191372145c0dd844508412a0e0248a8303e207bc5738f2d238e0bcc4c44a8391de0ee41dd85e321b91376095855500920ebc1618a4d184630c45418845120623f44778b7f11fe06ec09786870b32137437093fd11ed2a0e2b5899b1a711b9e095855500920ebc161896512da213c471895712d21a1c0dd812f007a151c8cd89c5183e) (ReplayFast.packedGroup 6 0x20b443d85070891050e1d781410116037417d81ab056e010c04a8077029e012c1be85e502d2050c8d784450c322adc93b843913c20e5c1788297081e158c15f939909f9050e2f2816901ba010c04582fb012a01dc0d5804b06fa12d40a0800722d2094c26883970a6205cc17f8a1d0526092c1f786ef0b72245c20785771742158c340862d163e14fc2e3814308a616dc3eb86df08162eac44b892300ca20c2205c2c90f321fa468b8c37025e239472643ef808a01dc1f7840b0aee1e643f48c3719a914c6025837d0086022c06e82fb012a094c2688397028245a42f2804502d201dc27884090dde0fbc20585311a0e15de443890f12ea25ec40e845501b6141c01c8f4a8a63178467142fb8086012c003843b09e252fa129c08b04a64d340a0916902221794025837d09ae05a406e804300ee011452d82fb0526102c2dc85311d963bec3858e2c8a6314c42bb45b9907a211c032880a8aef32942f48c768a6304a42bb440b87de339c5e4812919b90bee00382ff0cb605cc24791d50729094e2f2804b06fa135c045814122d20374021814f0a7218d41af89e1287e3ccc3408077008a2e842cc82530afe153c184887708160bec3e786ef177600e41f7416981ba010c0a7804b06fa050404580070a7218d407b80f909a2111414a947922d20dbc185832d02e606cc32584f10d02025404c859900ee14c42bf93270c4e16e437781688bcb0374021814f00960df40a0808b000e18d426a84d3072e11148b482af01fa2e3c2aa831106ce0d7c4f0943f1e661a0403b8ba1052a245c17d8ced0b710c4626a8555195627fc4be89b511fa49bc2a38311205511160a088550c250abe025837d09a6135414b83970282022c8b48445093232ac1578cec888b27fc4be889713d62594070810b8be629a206ec04300960df40a0808b0ef21d0c286835f0612042c26a83af0cca111415b81b30c2e0372157c7990c360abc4728d17051a2b3c4bd444586fa069c09c843b2b1206521f7c86910a605a63ef849882ab06f40b4410b81161de41af81410a1a0c243a1815f02c2010c025837d075e042c0d382b704a6135c53e815484a70d7c93b80dd8d02166406e415581160d7c0a082b700960df429d800709ae03ec129859902aa2adc340425381160d7c0a080dd061105a60dd880a828727f443681050bc9042e0a0804b0116001c21f943f149645a409040dd812a02641364043829e012c1be81410116001c31a83ab05d6010c04081ab034e0adc06e84d509a20e5c1f7810b0612092c11f82350d022adc0249485052e050c0af8743032a00c402f80b316ce2a9443b868b0b5a06f43548a8e8287012c1be80dd09aa050400384d10116010c0d583ef02160c2411f8681290a0a5c0d382b7156e012411a839705d614e44f092270286245c2c1410b87de012c1be80dd09a20e5c26a808b008606ac0a081a7056e0bac1d5814f000e14e41bb850d13c203e422293ed0c0a101c10f816900f24d2c049810b0b4a154c1298337105221148a8844882170ddc0a0804300960df406e84d5088a0bac04581ab07de14344f08605043e13441cb840700f2024c02f800701f24fb418581a7056e02041d5814f0baa4b1455b85870d56188460e87b10dd21e14085897d140227ac4b285f514d1042e2fe8979021625d2310c8970bfa221a302c4d1072e135429c8a29122e15f402480cd0c56027a222c08b088a14361998742888b012c1be80dd09a20bfc1f784d5000e278407c829706690fbe025837d01ba13441cb84d50116010c0d58141034e0adc17587790c324d3453e83ef06ee0cc4193865b080e0eac03e88cd000e03e40248771019a0b4c8f486ef14aa419a1f7c04b06fa13441cb81410a720c2411a9227122e19942c085c70c5908d61338261013d050e00380f90756489c3b888cd143e188206ec08b008606ac0a081a7056e185c1d5804b06fa12d429c86350286044406e91cd046a0b842d08ad1162e443c79a8f2485c314e456f8269143a192a11ac617022227fc4be8a0313be23f44b282cb068a14749ca866d10060fbc353853f0c3d03760458043035605040d382b7028604443bc804b06fa12d431a80dd13fe25f444b8a0313be248c34382cb03720d1428e831b0cda200c40486a724d6187c12582590a7e111457b89fc81bb050c04580430356050429c82e1088a037447a858081bb010c04581430ef205040d582e1088a489c11f93e7034e0adc088861705d60eac025837d0a7255c48eb865901ba4dfc3248575162e153c25d8049185a16b441d40dd8756010c0a0808b0356111411f81a7056e185c088877900960df417592272ae2475c32c824b029e14e431a864b01ba15d40dc8af9162e153c3ec84bb009208d44aa8670888b14e450e83090cb6192a170c08b02861de402181ab0282069c15b861705d60eac0a7804b06fa18d4170840b244e01dc50e830901260c2c2aa82350c090b861d586170932044425a807d05c21bcc3778093088a24a444f806b13a9111603e83ab09321bcc25a86870596143448e887d12122464496851d03720d042c784450a16478a286c3ab19ee44ac0dc831b00d6271c49c89d90a3a0d042c7824d15c90b864c18979130e221c48789770d0e147422293228287022c02181ab0282069c15b861705d60eac0a7804b0a7218d434081430e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e0c8b4804300960df411384d7072e0abc09d85550dce0b0426e88e711d609bc47142278086012c1be808b000e14e4269848f02420e5491b8fd10c9d05a6113909f24663e4a07ac29710d221bc427885b10e2218c2f8839d044e427a06ec3af0c6a022c0a0804b06fa03740b485f701fe010c25a800704f60d7c9d9828f0c2e2ab414280d705220d9c20f864106c603d44df43638fee14fc210836316fd108629c83f10b9a174c13585751c66027a20fc043011609ec1af86350282012c1be80dd02d2001c1478617155a0a141bc829101ae4ecc2fb80ff096a14e432684f5078a107c16b87f7025e14fc36f87e708422704477936d06c6255c9f385d2884314fc2a08547120224142e9936d27ce238a20fc0d7010227fc4df8421025e1b5c36e87850d52107c3a78095129220dc22a80392955107e4df89e516ee111c28b841e88430b4c4814379800e0c0c192832101ed03d600380f520a603da07ac0d7066603d4184819312da092c059805f204220da1b3c08b06be010c31a814100960df406e8169000e0a3c30b8aad29090a4604580430c6a0504025837d01ba05a4003828f0c2e0d7c556837d09ae108c42d886f009215544228547233627145738367109e0a54a3c80f5239a4f9c185832d0486174c1484367949a0a0c1db9108850b022c13d835f008618d40a0804b06fa03740b48007051e185c556836706f221bc42d80490aaa2114414854707de493414082851fad0fbe96c919486f3022c1af80430c6a0504025837d01ba05a4003828f0c2e2ab426b835f06fa05a4003828f0c2e2ab49d980ff096a17dc024855507de23bc52a882923920364446819106f221221f7c3ef007a29521f7c90311fa295401c8815012a23dc1ce851709421e6c3cb86e10fba4dd49b6887b14ae24121b3c08b04f60d7c02186350282012c1be80dd02d2001c1478617155a17dc07f84b5052e25b4427895705ae0bec09886df0fce187c2a388e285f700f4471429190de212c42d883d108a21b442b8b650372114c19d87f2851f0d7c26a860d036909ee31a808b0282012c1be80dd02d2001c30c861302261344311839704a7521402482970456255c4b088e3109e402c5b48829112a07ac23b8481224908ae14b839714aa1374113822b1362208447c422b96d2563458883b911dd05a60039169203604841d784d509a604ec09c829706ce155416088f91206239c47e88e3120e18741a2928d14d90376021804b06fa022c29c9237035e55b4325836f06e60d5c1ad864f0c3203740b4827b25723f441158253051e42ec7ff904921423bec119849712850a3e045804b06fa010cab68539246e192c0d7836f06e60d5c32780dd02d209ec95c8fd104a608ac30c8f650116010c91b81af06ae1864148808b008606bc91b83570c322ebc8a58d8884a748dc30c800706ce04442688a7d01f606449be821b0dde0fba115c00701ba14e40458043246e55b40d783570c32192c025837d04563e8c1b3811104a6134453e80fb167109ee91b81af06ae18641ad8373035a0df429c885107aa47b4a5b8b1704563e8c129c00706ce04442688a7d01f21864115836702221e6426887e90bd23a6a115d0cd1dee42dc4728ffa82d3022c02192370a7255b49f940e192f224cc2c7898681bb14e40458043246e55b432781ad086613d2021c04b0116010c06e80e10e8609ec1788169075e10e20b4c08b01c21de41af814102d2069c15b808101ba0cbc184826704961d0c56f827b02be053c025837d000e18d493391af045613542688a7d146a05542a980fb0f0e21dc0ca845100be02ac3548a8f14de472424c9223232908ae04580e10ef20d7c0a08169034e0adc8d79267010203743a1815f02c2012c56f835f065e0c242a88587056e0984133824b04f60df48e686651452065406b8395008e094c26983110f3208ac47c89030be60a3a115c04714de08ac15d4253808e154400380fb185a11c45c18bb512f905a604580e10e86037413d82f10086012c1be83af2b31038607080dd0086012c1be808b075e05a42688253088a0bec0d584210d0210e49a682f10af648b2210c08b00860ebc070804b06fa05a4268825305f6026404a8141088a45a406e840b0b3201142aa91cd23ae30b45c1890d10d22d7c4b2440b8a720b842d1425380860504025808b000e06a40d38121087e4e0c15c4169875e038406e804300960504045800702d206a40d38121286210fc21d82b905e213c43398f3b0af24ab20b4c14101ba001c07080f927da012c1be84d7075e010c0a7808b05f606ac04a82b7008a094c30c8ab702d2213c4b092bb11c505a600380f90fd205a441491511089094e06e814101c2010c04583af05f606ac025837d09ae18b42a982e10b321a02070c0dd02824734070414382220c42070c04b06fa0ebc26984d501ba022c00380fd01c2111415740e189a613541cb81a9034e04eca188555058223e425b88e281bb010c025837d011603740a181a7075e10ec278825309aa134c09d8139052e155416088f911fa21ec47188ff01c234ba129c0dd000e022c0a181a70096010c1d7843b09e205cc17f843f035203fc0a7837d096a050429d8121057217dc9c18b090f6e13443118a7d0ae607ec022839716ce0554344816912ca255c4b08969103611542104169800e03e43f48a551052) (ReplayFast.packedGroup 6 0x13432684539a7e13d2026c043000e03640878297268e132c1be8045009a050c53e832d2556155414a856306e206c422981c123920fdc6308a2309af082c619445388b616ec1f8809e821f010c00380f7021e114c14284a18542123609584cd153d114e087800701ee050c02184cb06fa12441ca83ff15421142087c00701ee010c08784cb06fa117c24641658b36027a087c10f009a08140a185770592001c07b82850a2e14e40b2836f06a20d7c32586650aea1bbc430906682cb0a1400380f7009a081406c81b108a60df422d845f013e1bbc1f885bb02c9114e021804d021e0a1400380f7008a133422985551eed114e00380f7008a15541b1c85911c50c6e2aa804a854301142aa81d7905230b2026c0d9008a010c003804d043e075c1b180f706e609a40d781b10aa608d46318063099613341608c2c80c7001c07b837d08b222f42508448809b043c06c80450286010c003890f122a205c47d82c9098e115418d804d11b6096c14b80d7268e486426586ef06fa117c228855327ed013643e800701ee2c9c4858beb17722fbc5f98bed17e22c7418b804d00c60a8413793d70d350c6e46d8563102e245422a84c7059223ec021800704b60c6c14b80d7268e486409984cb0dde1b741be87d308be1a34493431b800e03dc18d4363821e03640228043000e14e410f81d704362cbc07b83750cb6192c68a86e723924dea087c155028618d4429885b101620f40878847043e158c0eb884f058a0c5c1b1821b165e196c42b88710672211434287a304b64b8a1b1c24b04c209a44228be91e6221b20ebc32927ce086a087c85b1016115441e804502aa019442291c9058e075a06cc045000e043c15780f701b2202c41e884f06c6019422991c910890d8e003810f055e03dc02184cd06c50366003810f055e03dc02184cd028603641b1c363269a1286095863306362b7c2a9431b808a245448588fb14a90b3e0958d1481b313341be8443008a055406c8957129e220c40d82fb059201940ebcb1b063503660a7804503ae0364446806510450366266837d040a1bbc22c845f062a0b3c00380f70886055426b84c701b200e403284a1096e3004448889d05420aa430581f31145036618a814f101e20d441580d90d12145c558816d1066140428887af02fd075e00380f7008a075c229803d2455114e2508bbd05022ee20ebc315059e25d4446882301b2095c596851719a20a843c8410f829e050c31a810f03ae114a28bccd51c7a082c72e44fd854e0aa43fb44d790a62074443894f01b21faa25bd1c7184a082c5df44a19852314c1058bc0891f0a9c154955688a701140aa890311ce23bc422881510f61a1c16b803908aa0c6c46d8453043d0c6e18d825700ca02bc5df872f1781114e2b18adf0af224144798509063e1e8c033941a83af043c02285392392155451181d708a6151c446882300ce019438c8b2b1229114e41b889f00ce01944ea8b2b12510a3e4c1854712e9075e02285552392288c08785ab02863174619820b03ae2074443890f00ce2cac4bb41d7808a15548e48c47232a050c021849314c60a9c0eb81d30c2a19cc4aa825d2b62069c644876517b9043e02281430086065c249854f051e11442b181c123920fdc8ca8a23188e317461981e70416123c229868d021e1f4443788530d4e0aa4a194453988e050c4ba891514c6074c528867308a624da087c4c70d1a043c3eb881d0dbe0a9c098448f988e050c4c0892714c6074c5288673128e114e1af8ad0821f131c34687d70d921b7c52e81310462043a0e0c0450a9e239c4778845102a2dfc48080390382311c63787d7054e1b7c6754451808a153c10f845111de211446d881516fe21ec01c80651789114610f854f008a47248ca8a2307ee3174653820f121e30cc107804f002e461a147c0450a9e0bc41ca8449043e0a3c37784512392288a228c8ef24564bfa224c0450a9e010c00385390afa160432d821b27ce03dc6168829050a037451c4445800e4bcc07d850d032910860b084f4883f04ac0218539145234541a881a927e50d9e48e89270b1224b21b1c12b1a2a010a19bc21f198a347444787f51a1d0abe53e812b008634549a6429186e20a52147c21f108e211442f825310150a163f48337110509ee305868084a701a455a87f8844f2aa447b41b586b6090a0a1c04327fe046c15e86110ef20d5c15b82db05b2475c024860f272601d41be8141811612b206ecb0b10021992045c42d075901d62aa84cb0946012e160822b11c5010e003808b009605041be804309aa13440da83af072e0d5c15c862304a5010e06e804300960df40a0808b270645a403a81b5027204fc91b8142836b0374021808b000e14e40fa8121246e55b40da843527e501d6045814101ba4e0c8b4804300960df411381b507f2064452b832500e906d629c9237159206ba03ac227052e0ebc045814101ba4e0c8b4804300960df400385390c9619341af9237276613d40da813b07f208fc9da84d3031e01d42aa83fd058217542fc422781ba010c0458539044e09ec325864d276610d427a427b844e0a5c1d7808b028203749c191690086012c1be80070a720d44ab6938f074606c40da813b086a025426984f500ee15543249571058216642c185f8844f010c0458a57044e0d44a244227852e0ebc045814101ba)) (q (ReplayFast.packedGroup 6 0x129c9558563088a123c09783390db226fc4f9829113a9123e5f4848e86731a1c0dd812f0db21b7c3bf8339007a151c2488a6312ed0ce64ba8989122a2b8419c830f06d912463d2803d0a8e298c4bd4445920623bc47b884511e623fc577844d0a221b1a18dc3350086059426784cb003202540038539063603e43a1849100e22914326431b8086059426584cd099e0cd49a58019012a0eb414b831a866b010c0b284cf0a66006419a804927e90cd60218165099613342e685b90a6628842678019012a001c29c85e506ea521414b8445050a0cd430d861f0c8e070c0ac858315a64f7c48a891f125221f4a45890a8bcb010c0b284cb099a17342998a21099e12d40a180070c6a187407c80d90c361794423890f1256247c494887d12160b242f8900b05521f8a2f2c04302ca132c2998a210b9a001c267861d01f2036430d82850c3e006429c8ad30bca15fa30fce3b166a54544b042dd85ba242a30ec7430325186e00380f901b20a1428b460586621b422e6c5cd0086059426784cb000e1814a4282968c0b006404a85390b72010c0b2835f099e132c049844513c248dc25386810b4a179602493648b9b006402181650a66133c1bd85ce8b73010c0b284cf009216e22e3c2a9252116f62f4851685bb211c49582dd123d145e28b934f123d16e600c80950a72024c2d4804302ca14cc51084cd0286097413584958aaa174a12ec6150a7216a41d6854f162e1254473890316fe241c2ff913682cb006404980950286010c1be846108c602d405c808b0a5e0e540b28b17091a153c30a8495120e239c4818b7f0bfe219a0b2c53900320254021837d08c20f54049852f011602e405a846306be09ec2a78165022a069c27a825d055e29ac326832d093f1b445b5448f82c6471a157c00701ee122c025425d80320df4230839503260cac244844482cb12b4021414188c6118429c8581072a05040b2825d10f623cc03588da84bb153c1fb89ef13890596231854f08c22d949a985af224e1e9c01e825d0b1a274a0a0c54f02822d949a9803d144505062a787f916fe353a00cc04300320454267837d028205920d7ccfd1a560a0c6ab416582ca010c00c84cf022a050ca1f931c82cb010c00c84cf06fa045429c8165035e06b4ab688510c9e10a427a40a981524c1c36189bd13e2274c148c77f0f4906be0218019022a133c0b2804d14fa1cdc003877901fa12b4ae68488809b4d34026416586be179406ec60b0961013629c92372ada192a00cc0430a72013406e832b093e006409584cd055e29f41be8a6b0c960d7c13d93b30a4e0c2200cc0dd009a0cac1488397008a03742aa89b9009a0cac13c81430a7200643bc861514d6064c0c881af0362192c327805f01ae03fc040865102ca0df425a848f232a16e40c78adf15ee3f4403d448f937221144778815025a11543ff80a882cb194402f8397008a26e40b285bd0b7223bc538848e8b7b117c56f807a8b7301144dc810f07ee158c2de4019872e01142aa89b9008614e400c837d0b8e179425586730b72117c22d85cd07aa16b44d745b986fa16e40b245e586fa3414045901b095206ca2e6c04306fa01144dc81430a72117c22d83d5075a12ac4cd8673188e16b41f8907e8b8f0e5c021837d02ca050c29c88ef11f229c4247845f08b60f5447983ad11ee0e1c2558c7d18f619cc20b8c8482cb465463788ef16fe4af49034019872e00640b245bd98ba30cc6408ca7003e51dca7e8bc5030a3082247c84511ce240c5bf82d7091e311a2dcc3f713f10596299804d01ba0cac0a1804327ce0a5c9558295290e1d0c8a28193035e17540b284a516fa4d4a00cc397009a03741958279008a050c021856327ce0a5c14a914502ca064ca00814f0e8600640e08227a3920fdc6174019896a14cc02281550086124c31a85750ba619cc2cc859b075a2e1c04f85b90032089c8e487451376021c40a4227875a011461c8a63044e17a46224227855207ac5948226803313746338c6918da2f0463a8c6f187a006423a91f68b7301142dc85bd09ba2f522dec2a92b4916e60228e1917ca381c6f78df71b4a472438e45b7997632fc1548cc882cb017c0c281af0362129c0408681021e16640b2418f95be15d403d410f808a07048e483f714c6313206ec04d008a050c0218007021e0ccc0c7877906be037407d844509fa19942b185b906fa16dc339923b05ca0c2451485bd04da070497a83ad058116e61728a8a8b6f406c022807489fb0d7c266827b0c160b3e68284aa81bb01340c7877906be043c1998143008628e433280dd01ae0b3c2b180450b6e153c0e091c907ee293427e896c8b6f1724172830889fb01142a781c1239246549058a4d188e13f44a745318a9e119428c83f7084d1406950894e831f010c0878007009a0ccc0c98a5701f6132c332935b0911043e0268743031e043a248c35106f24e3a0c7c04309960df43a18539031e114c324864d06be0de2229c4cb08a5063e02184cb031e290c248410f808a010c003853901f606449c783750c963454541404d8086001c026807900ee043c07b85010a6209a42bc845f259a15de1be8573899a1552298c285000e03dc25045018086132c1be84011615043e026807700f2010c06c84cb14664f9ca4340d9800e2bca026c043000e14e406c810f14d60a5c9a384cb06fa) (q (ReplayFast.packedGroup 6 0x89e510840883af0fdc06041bf8f3e018a0d6c54f044e30b20c5c21f00c615e402180070a66132c26684cf01fa153c142804927ea075a031c21f008614e40318adf04d22a24597818d06de192c0d6818b08c64d940d8d46306f906b62cd8ad0831714e4325864d0032010c04d818b07aa22f42cc837d087e128c340418b8032001c0b784f48307050c0b2c0b7118620ac041893a8287384c2ee8ddc80c7087c29c857d0662086c1bd86050086001c031837d14721334267844900cf52140ca4063843e14e42be833104364f9c12583730032233c302809b0ac60814221853302860e8c0c9804702ca019c0bd818300c6204440c8835103606dc19e87410d1206b2031c019016e158c0de8063067a020c43f892f128e0c5c166878b0a8a24da031c019008618d446888b111861a240318607042622d20c1c18b037a060c46888ad11621a243a0833b035b0b3418691a50b65062e4088151101d060e0a88a9482f722dc40f80831269019e10f85390afa0cc40c98373074618140bd81831972365c6ca82f31112207c033898c83074f9c0c185530fdd060e5ea8bd317c60bcc565417b9b062f340f48d8082cb229440a88df11e6240447188eb10f6020c18681510a16019c9a44159816e1d0449d41438a66087c29c857d0662086c9f3837b0032233c302804d081603b20a0c27317c103b604d80470aa618cc049930d07ee03043a0892f126e206401d8a4c81831fbc5ee40938aa6011c04983f71aea3f52049c5530136229440a88df16fe2502026c019000e190c32081748033010c29c8019012603045d1817d08c2013405ec21f0c0a15f2026c539009a00640218093018205f423083ad0a662e8c05e86350b0203b40a78161095a12ac08a81a927b64acc0a189e109fa05020a1c0190126010c05e804d018203b40be8533075a12b40d492b3174612ac9ed811502c214e423083d5072a050c9a68b170c2a0cdc53e848923ae0a145b78e9316b63a9a076c53902fa118452240c1809a02f400c853902b20df423083d50182108403e40c18a72013400c815906fa11841ea8395017e118c0498143018206b407681b12766282420f825c81830064037804d008605641be83ad018202f40a184ad095606a40b2864106621854095830882cb010c0ac804d00320df41d684ad022a02fc23184610a724d342be84fd0bb2153c1574159817a024c0218533099e05640b082910086050c049804d099a05ec02f801900e605920bdd329287e18520b2c0bd02b2058402184cf0996001c07c8397009a0bac2998407052e0a142b1814f099a12d404980190c6a03fc0b292312a3600d415f812d0db21fc48d4817a82cb0064049815903524acc02184a709960e5c02682eb0a66101c05e8161075a133c29c85a50afe406c0c541598086133c2998093003206c41b993fa809b024c05e89930032010c29c845d06fa05f402681ad01da06c49d98a41094a0dbc32581911fa210fc0c1807c809b010c00c809308ba05f4510837d017a14e42788161087a56642528f33009a51bc2d18adf2a3601f205ec0930032010c0038165029e056422e837d1442132c26684cf02fa06fca5f80f9017a12940659231250e22cca14854f04561ef20dfc0430032024c0ac845d02fa0df40b285390ef201c479983d7094a566205ec0430032024c0ac845d02fa02f40df837d02ca001ca5f8173094a0c9c21d94190cc906fe02180190126056422e817d06fa132c0b281bf099e133425a8a210a7218d49a6864d0e860d7c7998247143a036425384a5050a1a0421d859907ae506403982dd166a402c56d912704623594a228d6285bb26c44f8868f12c227cc2a08ad682fb0df4267833482b305940a780930032010c00385390c6a05643a1934d0c9a52fc1af8115256605f41be846108c621ac1d6857d04f62d2c03e81418f9e01240a0417d8032024c0b28159269a0d7c9598043000e1d0ca5f81150a72129c34084450b4905ee06c82bf050a001c07c82dd02fa1a3c0bd889282fb2da459a817d0412220c450889f0be6194a0acc5390386059400c80430636278419c846100e228e41cb81588673024c18d801906be010c9238339088b012491843d9a69e11e424090888673059418d89e10a1a006429c849f00860c6c1af801901264acc29c85a5287e406c253837d02ca278428680c1017e01bcae08664863714e40b280930032050c327835125660c6c1be846108c60e5419c80c1017e2874095825c8673006423184610a720c9c24f431b8032024c29c864f06a24acc02192470a660c6c19ac049018d0c6e0b287790126010c29c864f06a2491c2998a2115d212940e1818b05230124943418b8a7216a40038043099603e4299849307b6546c58b8297050a359c74991671d150596049853903624ecc1a8864e812700640218539012a024c0b28533144216e419a831b0c82070c0c580712a3627842d29237094e406a0c5c04302ca13342aa8019012a14e42dc831b0c82070c321804302ca133c2998a21099a132c25a86350316240c47788f7108a23e447588f311fe1a1c0dd8387078e2a1484382f32099062e0218165099e0cd49a581430032025404985b901660c6c321864103160eb426684cb07b1062e02f835f099e133426584b5000e035c07c80fb031647c4038806f0aaa0c2491b82c301fe) (ReplayFast.packedGroup 6 0x124c29c83692462032c054855308ba0eb42d28421126e251c46f8ae70a8a271450382ce88431d0459e88f7011222921b4c063010601bc03980190086001c16880a106fa132c26684cf01f20da42aa8421085720a406c82848843001c07c839510f623e442288ef11e6036c1c38e8117ea107c1dc84371cf9107e7278e850466397a1b4c06f000e03e40398395040a414449c8937127e212c1c380db17ea0d1e01e88de815301cc1ca806f04ce081429c9231019611745cf83ad0b4a02a4194893712760da446f8553018207bc4cd4329875a09a405b810f076e36a418bc2331b79043e6d582331b7d02de4de858d135d02a65f08da11b6637ac6fa81e922ea498444040838032010c0418533099a02a405b8555021d09a65e9823317a1043e112809b1226024c205874104a102de00c80a9044a026c0218083099e011429984cd0aaa26e40878261081609a42ea80b7247e059433989a884c331741188bdc821f010c04184cf008a26e42668555003202a4112809b188e2f440b2840b016f010c04184cd099e1554265853300c6001c29c8adf04d217542cc85790c92192c03c8d0128e60dc4a4240a98086020c2678045099a14cc00c80a9021e02dc2aa89b9062e311a087c0450aaa26e420f8c468153010c04184cf0a66288426684cb096a018c02f8019065202a402282050aaa26e420f8c331902007c1a3826115a209142e98a0906aa0d7404085630c2a043a20fc555066a09842e9840b87ee2dfa054c0430106133400c80b701520c5e18b833507ee167404e8338815302dc0218083099e01144dc84cd0aaa0ca42998a21099612d4031805f040a00642498c331902007c1a3840b0102027421a84370b3a32546449293037e0f6c1ee83e101520aea205c2610086020c2678045137213342aa8c6f067250ac2cf86150747178c65643478aaa26e40228c330136206449b893f1096237c5ee825b005601549249154816f010c04184cd099e01142aa80190822027419c88df016e0cd406043398a7250c44d9867715be168219ac9371292151c46f4329899e01142998a21099a0cd419485551372104462a83ad18ad0cd60228555137231746138c5503d6315c5bf826927790ca62678045099a15544dc8c5d062e2984613431791ee237c2ce8b7e831736541198d928107062c56f855301050c366e582331b690b8602e8602837f00cc4d6417b8bba17a48944143962e050a041c18b15be018c1028043010606fc170837114124734186935b02f60d54122835d273628c4255417b808e2cf41b8863307ee006404d80ed03ae0b3c32183590e8205ec926893304de24ba170c1bf15a2062c56f820501060b84186c019008e0562170c0190136011c1be8b3d08b20b843f78741103200ec49b42e1872a026c1678fa907ed0b3e0608c5d1866311c640801f29ed06fe0c58adf0032010c0df82dd28623cec16742dd945a02720dfc18b15be010c29c83710cee168c1aa86330c2a0b3a041c18b06622b7c031805f0032259c40a890104be020c130821d0ac615ec0df88f30b0e416ca1a87d3010250c48ed942b069e473454740839202115c12f8019114a18d446f808301561b043fe86f505ba190c32088eb11fe14540ab939085bb4c349a8890684a336c470582331b8906fe0c58adf1202205400c88a500c6017c0218563037e237c568824506e202043198b70837f240440a8083260e12345bf418b80c6017c00c863506fa062c22f948908b601e404e832f043a158c2dd85c5048a06fc16e8371057e4ee40ac8967120a23cc48188ef11ee094434284c528a1056604e8245167a05643f780c1179e07ac5e84251914a205446f890511e623ac128808306262eb216ec18b00c60df422f8079065e006422d809d291208742dd82450b8a158c02f8635145254349dc82e10cea0b74452881511be241447988e304a2020c18c8bac85bb027412282dc85c314e41ea864905c213d216ecb3d02b21fbc4d441bf86fa018c22f9489043a17147d4418b86fa018c00c818b141206fc22c809d28622a8422c85390b4a0aba0dfc063031628241be844300be0064021863500f20cbc10e824b06f6098416e82bf04f654340df42bf8a721924680864a837f0afc04d8551061a0c5c19481bf13aa256c2a1831a8653272c4688a0f106a25ac50881b7068e0b540558319281506fe0df896f12da15942a18e08837f0c6c2a18837037e285218dcdd91b3a0a0c7064317925e251c4a58819037e24e2186c0930e8224bc4a3894b1272252449b83f70a12159458642dd8032018c0c58079065e0874130809b06f6092c504837d00be010c00385390c6a50242d285a31e7610ac28d82b926ee12c4a86811d029a03c415f82bb03ae20e445f808312710afe452881511be2414479890111c6020c0dfc3190aca2eb20c5c539146615f2031c0190a72087c03185790af60afc0c581bf06fa22f404e85a5136650c20dfc18b00c6087c2bc80430996133c0d680d927ce06320d6c043099e011426681ac8317099c36881bf031a0ca40c542bf80c6010c15f88b328c606fa15fc063043e15ec00c80430a720afc22c822707a6192432683530d022b4404d8290857f006404e824500c6087c2bc80430aa636bc157c24701250a4622c843f04e7128c1be4247808e154404d815903ae237c480858d11ed)))) (q (q (ReplayFast.packedGroup 6 0x155403a882911ce020c534406580c6006402180070a7201941228b21013a0dbc1ae89b30cca029c0fe837c815720a45c5840b1622238a053c4632b6d019603180190142029c0a780d902860a7448488ad127624cc40c81b70686147c225825703461bec37a86a90156019443f82cb04de24bc18a82c524da2d4c5a18283167d0b2e49988ad000e047442583690202082c6b8429d81b200640508407053909be19583a68287036405382eb00320284003814302de0eb4054842b126624d4137892f052e4f9c1958295228a03bc095804911be4b840eb427b862e37aa0a1c0190142029c06c814f05fe050c161812b063609ec1d382cb02a610ae2ee829c880f02842ee8152859700640508007023a0da40318909115a24ec49982cb1292212c28f868702023f141048d7086d3364c6cb818b1d3235b218dc01901420364a5880d900320284031917d061b054c141829c84f700640508063125e257c458894f121625b40c581b70686147c126868727221bec37a873124da0c74104896f047a190c2c7897082870364053814f003202840319479143a09ac0a1827b053a062c141896b12be253c4c588e28317062c6d0429d861a384a13dc909115a24ec499892f11be251c0db83430a3e0b1418a8faf0dea068a0a1cd9702a645f449740d9814e0bac00c80a101b20eb405440d9803201bc0b280a70142001c06c82e704de05bc19c829727ce0cac1d381850092031206cc01900de029c03180d9115a24ec49a834305fe0a74165827b02860b0c162947906710b2e031890904aa237a14ec93b05d6107420d83ad21f109ee4848165014214e418e831512960ce495593e7074e086602495c082870064456851f036e010c31a8ae5129a572c32186470c16252c4a28949126e1a1427f8447098a1d4206cc01900de029c175874101b2050c46188a503a6407c20c83ad2029050e3a0801900de05940538063011224740a18219143a04ac47b855103a614d481442198e824f9c47b833903a6071c7be414388c609ac2e98a1d0256155206cc143116d029e00c804301b2029c0b2846304d60df42b985d2828702244c840a7814e006405080630286365c0a98d871b762424456893502ae083410589451bb632fc97e84f48287029c00c80a100c6001c2fd814304322424456893b1266147c137892f04f6471c6c282a702a235ac43f8ac3023909ee1a181b7061e0bcc6c18d811676068c14e8207251d086635782f30466360a0a1c9352b4a08cc35740d9814e0064050806301b2050c10c831b0bf609ec165891d127625e40fb91c703a623da18dc0190142018c29c8d971bba054c6c38dbb04f624244568157041a25146ed86410afd0b2e4e5831b11a2283c4938981128e06dc28f834305960c3c12681f706da471c37e82a703490c6e2c68909115a2524499830f04b206dc28f8343059609bc1b68fc5125e1bf44258297034603bc0a8887e84f7268449a858d1321086658b86151b2237746e48db3284238520a1c0190142010c0958d1502850366021848d0432010c053801900c6153c1d6806f02ca0284003840b01b20ce41d393e7023a47d49fd42198086029c00c8165075a0284031853906de0ddc18d832d065615fc325827b0a9e102c10c846106fa133c9fd42198a720f5403e80a904321d04484893b083a33da18dc043014e00640378063067212342a7840b01b303640c1c741105e41da06cc93522fa09bc7cc40a78032028403180430a7203640538183162e16041a9864304f60c0c190854f0816091c19c8741224e45f47e942478636094449741838142060c03e8ba302ca1bbc65f85dd198d060e0038325271e0c0c0c9837100f651e4231837d0996515a0bdc0a100fa2e8c0b286ef0b6d029e06c817b00320284021800703060df426584cd099e0e5c08e83ad044e101c05480a701c218541b4830306e251e4a428191048d0da60038321064a4d8c123c285186d029e2b18043075a132c26784cd00c614e41a9864306060de42bf837706420c942e982850a7e567c3ed855b014e27720c1c46108be2c5c1a9827b048d05ee00c8043000e14e41ea81c30c8e07f458b845f06f9036600c80a10086001c29c817b01b2070c32381fd06fa11840c141fd899a133c30a811d265103660bd83ad05ce00640508043000e02a42fd816508c20df411384cb099e01c406c811d01ee07f219cc92f12be0224458417b803214e41ea83ad014205ec05442198bba44d20fec2851cea39547318e291ace06e601582a703f9036e15482ab1dad01be45a8979011224ca031c06f00c60122041cc372b55018e031808300de02fc976804281534eb40a9893a80df018c04180a928d60ce405a80430aee01ba039c4cd06f901be0318083015251ac19c80b5075a01cc1ca806f04ce0064021853b000e14e406d92e115a20dbc1b88a09069e0d742b1816f091a473451c840b01fa0df437384cf050a22145ae89b681b7018c04180a928d60ce405a8073072a01bc021800706d221ec47788f303720df426584cd099e03e447c840b108a036c1c38e808373018c041806f01520da443d81b928d60ce405a807304ce010c29d85390baa166c2b18219147226da1b4c08328d60ce40318083016a01bc021800706fa132c26780f908550ce619c82448153018c0418073072a099c10280190086) (q (ReplayFast.packedGroup 6 0x10c026806b072a042c30882bf066619941ff8a20821712ac02140ab808602ac06cc4cb091502ae0218af50092013403592a90aaa0a6c24983970156238c481884511f2295406f85f31716395c7468ff51d0d02ae02182c100d7341425184a50579019e1cb80490aaa0a144148b8b11c623bc45289070fc223e443d8a4f16220ef453881b70a424d442839220809b018c0218007009a4aa403293bf00ce0dc41bd82db00d602ac15f804906fa03dc51c84b5050a155441485d3152d02ae035806706f60dc402682db06ea010c03292a900c614e433280d9021602aa0a1c95f0b1e24ba085c24300c6006402185390216028410c410b800e01249fd837d1472033407d83fd00ea10e463182bc81b3019c1ba866500d6013403280d90aea06b41be40d980ce0dec026806b00864aa40318539015712542c0406b80ce0dec1b88243009a0b6c1ba806500864aa403180190a7201242aa82d100d6199405380ab0b02116c4dc816502b22f3c471830d11bd02ae2ba8459055d01ae00c806706f60dc412182d100860134954855505b6012429993bf00ca018c00382bf01ee492c062848b050a299c414836280cf010c02693bf00ca4aa40318019000e14e4033837306ee50dc15c8117094e12a41be80d905ce0c0c0558665057e192407b84d909e2122c142806b113601f41cc85bc81570dcc29c80aa81b3013402193bf00ce0dcc15c9437094e0df41bb92a900c6006429c864b0cca02ae2e480a70b02116459082ae80cf01340318043000e14e40338309069a192c33280ab016603641d6845908b6160206cc53323ea0ad425540b386fa28e426794848157019c29c804d06120d3432586650c9e0d5403280432552018c00c80ab0322065427880b30b0201ec2aa92e0816715d40388403013610f415740ab95ea4aa4003816f01b20a140598575072e153c02480aa81b3114c51c40b38a72160457a92a9050a125429c807d014e042a033c04d00ca010c9548019000e14e41b782b70572045c253837d00ce0c9c199864f02de03dc27a848b050a01ac1ea845d08b60a82033c04d06de0ae402182b7094e0df408b80652552001c29c82bf0c92192c07b82ff091613d4142806700d7118422f82a080cf013415c8043056e129c1be811700ca4aa4031853907aa160c54e845d05410196021853927ce0b64a898a37052a1844196864a809b018c021800700ca0364033807b00fa11741be84cb099e013421e82f100d603ec9f393fa80d7010c0c88a5706de28bc15f404d8086019403180d900ce01ec22e837d099e133403e8007269601341b7832b06664d8c15f80750d010136033804300ca018c06c807b08ba0df4267934b016601ac0038019023a133403e8539009a0c240a182970aaa035c0c293e306f21604205848f25a21a042fb81c5121a070445d810112e9071647388a5120604043fb41c1807a25720a1c06500c60364033807b008611741be84cf099a0b9207ec28d159d022e003811d1162253c4b0884f02021e4a026c0670086019403180d900f611741be84cf269602cc03580070032047426684cb00fa14e41b88295290a064403a8555143a4f8c1b0848f0b0201342fc890d23d24b7c5af896080d7025c122406780d6019c9f3808b04864514a3f40678086018c03280d900ce01ac0a18395000e03dc07e84cf0911050e11186ef072a14e414b810b29020a14267837d0286116c50989610b022cc44ad8ab516ad050e4308cf9051a33ca085c6ef1f9d01ae033804300ca03640318019000e050c01a81c106fa132c26684cf171e047414b82851f9e0e540e2841f03fa2a34085838700d62452085c29712b625dc08589d483fb2a4444641c5921221fc0358938838314e4221845d08b60b443778581066e064c484887f128e206449c850b1e9615a406b8ad9052e24ba0c9c741197608cc65e414380ce0364021806500c600640a1808306fa117422d826c8107001c04141438286116c2bb93e2828714e42c08553091a050c205845d0dde35120a1c37d019a133c22840939f1608c47be4067808601940338069808e012422e92ec80cf010c03281c100ce13341df863280cf001c02180650382019c06c8063003214e42aa80690116026c0a1832b06662bac2c192990816024c3a082468287036403280630032064c17881428117036403280630a724e2c121858106de19944d94069808601942aa80070382019c06c839500c6006429c837306ee064c0ca82f1028609149c585810816199415f92f5038a022c21380f103fa272415d87b5135601a448a41fd91de236c47c881511e624140348584838b0df4251843880cf11741be80cd0996133c1bb806683830364032806300320dc41bd83750256090c0c982f12762050e2aa8539013610f422d85310b02102c049826f0cca091c3a08aea81b3010c0328019000e1164510837d09961334267814301b24bcc204840f07a6158c0ba95250602521407d837b228a090c2e98049081603344dc809b03820b3c5e284d718b903660a180070032010c032845906fa133c08e84cd099601c402280d9290a0a5c4dc855500ea2954458894f11c6213c080926e81b300641b8837b27ba03620a1c0070032010c032845906fa020e267811d01050366021939d05220f4c1fe81c48107132c267800701f20a5c14284cd0092) (ReplayFast.packedGroup 6 0x860108c0485ff00a40118bd085d7006c17542fd83d6006c8ab94fe85e3178c87542eb805e55fa16ac0d11ebd0b3e2ed90e2859b54d484442cb841a423215fc02505520afa161c5dd21b5071615381c484f717a4a8441f583ea09ec6d441f59fd208c411b9008819f12a4067813503e90afe00881e9232d0aee2e0855083e72ae44cf8d1105ee347a0edc04f176106f602781da808306f40f94027804e0102054c44101510a8e22d85188027004ca7d42a18056169a14ec0551fcd03a622a80e885230094912404d88e2013208cc31f02310a2e2258a9a82b7016c0ad426f80ba565a136c4bd233909ae01586ba84cb0344af742598a4257e212bc2651501095600f8a7484a7034c52c41ff80ba07fa123c05d07a1088e19395fa823f034c08f421980ba467a109c2f304ed07be1188419288646dc9824041877207bc020927083a3007c10687090e5245d40e8820103fe0b34127828305160cec3a341fd803e0f84106805d22c6454c26d87590ebe45343d69189040207fc2b8917503a20cec12783130caa0b3497141ed8bd240e20e2c2ab201907061408da0836f0d6c1aa811c835b0b2416b8982834b1e0461940b3857a21040598852832702cc45d418f938a281c5734085938e22fc042882682f722a448e8085102d054653d87f882170d3ca2340f390ea082c1068cc28183236c48a80c10fde266a06cc07b11be242449c8253103102ae62b8c548127020c118902d203e405410684191239020e3a0809280cf08940c58067032601ac48c895107ca0fac6f2406b841608446e340679c2237fc5ad833680cb0edc1da922e80c70bcc41f404d80d62e542f7896c8087132c8e04019809a018c00c8043000e14e431a8067052e4f9c03280d701060a54a3c836f06160cac196864b0ce6345405584cf01e60df406c80ff0216231445288d3116a235426085050bde0b1c0bd94130a862342085c443000e05bc2c38539021605ec2bf818f11b6240c475887b120a2afc47c81510bde3dba0c7c343036e068c16381a5031e519c44c8926831f06dc12a869324da0db43e986f50e7e1bc40c785430b69063e44e818f134105ee2cc859b08be05ea0d2c1b70346227c49489f31346285412a8505155d068e34286871429063e0a881a1033a0bf4291808103ee3ce4120887e821706dc487898311ce25cc443897b04aa1a1c16a833d0a0e2aba06cc043000e0064033829700ca020c29c8295065a51e4026864b0ce602ac267810a8157047425794848107019c14b80d700ca013400c8007058604ac16f9461023a0124041914501560364473828f10a645941d18c6e81b306dc0318343016623bc46d8903108a13143438101025e1b7c06c836d063a0c3c482864311d5036612c824d1202166c46f40b3921a0a8c080924d10de216c15582a70f0502ae00382df023a229445a82df1082451445d890d007a0a8a041c06705be0124003801900ca0474026812b28c20b0c14b80d70b0e18d404185250156229446988d7116a21042ff83450cd6200c36d95fd117502ae16f8521120e261c4398101228a49ba041c06700860b7c02480070032019408e804d025651841618371052e035c9f3858700c614e431a80ab01b202cc04082410b4616a4918845b144226e48a2837d0baa132c04182bf031e15d4979814f05e22acc21d8a65096e2fa492788e712ea25ec1c38894816718d4026858700ce019414b80d7058604ac16f80ab01b201240038019023a0dd41b880630a72068c0a7830301664b441be943b096a0694483898710e6040448641a5836e0d2c9a881a510061b6c0d6810122ca04ca0d6c845108e215c12a830f15c902ae033804305be0124003801900ca0474026812b28c20b0c14b80d70b0e018c31a88a9114a234c46b88b5108209542ff83450376132457291ab063a200c46a86a70db64aac52f812f2876234405581ec834703640d193d50686261a06cc6f90dfa1b6c4039351142e261c4398101099204ba035c5f51729019e00c8043000e01ac033837b01b206b4135804706fa288426584cf290a26e452a808a835b0364033837b00d60064021800706fa288426584cf290a022c2668049000e0deca428a5500320474021804d0aa6518420584b3265210dc58886cb16d2098c41640d980ce0dec035804d008614cca048d050c660362033c06b009a010c03384cf1a0a0df4a04935d01b1064602393b701ef02e437f40d9a8c212aa059c04d00c614e432586650b76168422c858080cf01ac00c8043000e047406c8067290a132c085406780d60364024800700320474026804300ce02cc1cb830902161334041807501ee06441d6843725ea1664365808a832301ac06c80430032001c08e810b099a012403a84b2821701340218d0506fa12c4a048673273503de19982be81b304ac17240b381b2010a033c06b009a010c33b80b301b2019a059c0490a72168424685510816168ca358615094226e461683ef14c6253a033c04d0cee0dc4035804300ce18549cd84cd1531019e026867706e20dbc003801900d604742c380430c6a4a14033819106020d84055c59d265101ae0268043000e14e4954855500d602ac1b8867706aa168c2d4845b016628e457a8049009502ae02180070156042c2a680f701f5042e024927f274103de02184cb0156001c10980f70912))) (q (ReplayFast.packedGroup 6 0x22b404a8818885f0064267946d02960df451884b106e210bc38d42d18a860d1c00c84a126960b442778a2107fe3fcc2f3901887ff132c00c8433044e13cc14c894507fe400a1a3c069068d154600c95d48a87133c226cb1906f90fb604b857300890d1e226801904ae0d1c299842f08b61164216845d09620e541f695af0c2a51b42ab43ed803224d449b8933103257cc2a8946d0072212a1a3c25700320df426783ed0ab610cc2a184f30aca24dc4258933068e493a2b2c01901323a8a2adc4b307db0df426784cd1442095c226801904e61854ad78935126e24ccaf9855b0b32153c760425780320af42a6860f07da09cc12b834d109a0c121f6c45b085a0fb2226c2e70a8615a415e860f0aee15e412b845b07db11742a789b90ac9095e2bc9437057a183c2bb801926d20df425a84cb07da11341aa85551372095c2b2444d857a17dc49b89491096206416b845500720cd43b643ed810207cc0a78019000e025c04a80cd126e2534456893f02ea05bc02f807127aa13cc49c82990dee0f1422685030efe0fb22bcc0490aef133c2a6837d0172011a2b4c2e70a8615a42b9c4cf095915a617385430ad20df422d845908ba0e5402285578aae01144ba8853103a00e44738553133632222b4c2e70a86157c266855b126625d442980970aaa011440e938b007215962058c888ab7156c04b809510960404456455f80323bb477082f51e25156e02285579372154663482a71819150e0f98019000e10cc518842d04e613cc26782bd02ea026404a84a1126e212c49988190072493a2a0c0190a7216842a786230cf914d648089070b1223da0a1c14312e114c600c84a70491132622d84c883e707cc292c0191e7d148e00c867f28d22562290c139052d147e2f38f2a8a37001c93c82bc885302841aa8b20820714e4ae8842908c2027a073c0070206039a28cc007025613444ca94850f25145600392770c2e04ac31183970092521414b850d8456022a284cf0d118e21a210ac03323224612081c9990206085227ec40b29a113e62a9935c85ef0bdc2c786a2846f08dc6ff41b7800e14e412281b71d0513de9b4811c89e314e4122953123b628f42d044e795e2250a218d4372855100e30c824886cb20a45fd8bf72bee2fd2186cd3312f10c1e4ca80df12a50be62a78045081626e463742f794060e744e14299927224fc1c3893683e7006427b84fd00320a6417b899d0a1a006414c82f7133a0d94186853907ae070c27e8f431e7a07cc4929367141618e45068a3b2b5e0c1c4a284350462361a17bc019053213f4186853903860be417b95af0c7a269a17bc2f9061a13e429c81c309fa006414c893505ee139c7fb8233046242dc21a8dd685ef0be400c8299126a10c44cc830d09f20ebc17b8f511e7a125c11882331d6a361c2018f5685f30c3427c853907ae070c27e801906ca18fc31d82f91e7a07cc2788a3b2b5e0c1c21a8d870462252c9b3890889e3006450c9367125907ce00c820b041a07cca0c84f089f313f47a184e7207d0c1e2188019000e19e433f945f06de0dc41ac835f09a2135414a9485072e0c1c0454431861a14e49f284fd00320a6428482f7086610c413984f88a1314e418681c327ca2884249841109fa006414c95d30a122674286c2f919c1142627390891f2e40fc7fb801f00b233ba17bc4fd00320a647a682f7212e139c4ce44f98cf2054c122894d128a18fc49a430d89fa006414c84f9061a1424ae9430d803213e414c8f4f0a1a0c344ce450d89fa3d3c17c903c8a0f26444f4863913cd0c1e1b284fd168a0be4283830686cb00641b28f828a132d546704507851a3d6227fc16912a502a629c85a9015113f600c90d3217913d68ab953289e313c427a8de31e9113d617a82f31ee113c682190c905f23d52274c10d02f23bf485a44e39cc2006c7c3444b889620fa101c05d0405136e254812489af10a41be423789ae08ec11b8fea89af36b41198dc08993118c04f44c1915e049225ec21d28e2087a255cbdb188608c462c42f785ee40ecaba8f4485ef12ac17b82f9214512ae7a682f51ecd128e36680e489430254022449f992204a47474495832e4a5a17bc2f705e64182248c3f506f912369b4944102390f3e3be875f079e11ac8a94449892e3bd21cfc011073d07c64458a53089207c480344898cfa09042d441b985ea06e2229c5db190d114614688248627082c189400d88a2005c0068c2a88a333d40088bc28897015402c8d8c889307a45294445a07237441188ff0887b314c5ea8231187903ce0f4872080d703cc65e806b1b2910ae107820d19e9109e1409540883f0f842b8440f84162c3a203c48b072d100e2af843524a613da1ffd00f09c640121fec0570d4100b6016805711d90fbe15482f30cdd0f4e012806128e909c613881e087a30aa41dfc2f50cdd0ef611d9577074f46cc01443a3803246b21bcc8e111be002a1b1c38109590d861d691f486b72114005434b898e12f45764317a6ae0cf42088316867b155c5cc433b854e0a7219bc055046244ba18fd441063713cc0ba431787b64c12189c313062e2c0c2fa8b06862f17cc2f88b0486272bfc57e85ef15f500a60298029262d0bfead98ff68043008401782fe804300846b7802517950086015802900410c3618690bd09d24292186c4e509ce42c2181d4af1bad) (q (ReplayFast.packedGroup 6 0x864dc801d0102012401c81f30032001c43b8021013606ac04c86170c3204ac5b0867f0b0e14bc1be9277290a0a5c52a894f11c6255c49786ad12d502664dc8155009200641a3944111ce24cc4ba898710a6465412782d3098e11543418349015a1b1436486db06da04cc18580d7060a25cc61d82e914c20ab2010c01d009200e400c95af01324e2c30c8509068e04bc609401d809200e400c80a51372007412295af0862167430c8553068e04bc0ce401d809202944dc8039003203a422d801d004215540d885091812179c60d41b18256001ca1f819f86fa18642688347290a0a5c52a894e80430074074845b009202944dc8039075e0674010831b068e239c147897506fa13441cb899a804326e40248955180e301424e8bca803b03a422d8049014a26e40108039075e001c15e82c706fa10fc2cc86130256188c26882b7033a0e5ca42829714aa0d5c0d8822914ee238c49781f7003a07c2074c049014a26e401c83af003214e42a9819f033a04ac074853308b218c41ca81b106360b1c30682b70b460d5c27380e7087a07d462881a518ad0c6e30c943f0a1106c64dc804912aa3034afb8c0a81d3012405289b90aa606740cf8039075e006429c837d087e168ca1f885d0a2a0d1c09740a580720ebc00c853908ba51ac065923106e650dc1be843f0366168c28a867c807307cc00c80070a7200e4052837d099a133c2658555009206c4a35817d019648c4a47837306ee099ca1b9429081606cc182848f033a05d433088b9260615f407485f8836300e4052837d099e01242668555003226e40cf938b033a0cd421e8c65087a0064a6981a5887a006411885e717cd067600c8bdd188e0674637419f937201242aa801905f2102c5ee8c47033b32bc62e81b91825029601c8a4903e60064003853308b6116422e819d0aa6011c01080a51372067c03c81a5043e22f4198821b06e6362a0cfc45d149200e4299845b08b2067405289b9008e154c0f9819f030a51c403d82050362095c45e8a09043a50c41bd942909160a643198a550956102c4ad827387c2329a12bc0190cc106c65eb8c81187e315461594a1054100768ca801d003220a40d8825703d6532a12bd1c717a2309402a94f883632f74623833b18b9067e22e8a49007214cc22d8459033a02944dc80470042154c0f98019000e06940c6832f06e6067a0d2c411054607c42b58a2304aa0f8c02888a6814b011c2a981f30032001c29c814b28da051c1b8837b06ea154420581b307d2086c2c08661016601a46538e09223641d47e980a521d9067e0d98305063506761be8425095902ce29c85810b5e46fa034c0191ab634ac6618d1b1a1a06e4672403980d20af430794370aee00e411281f3000e02cc1be84cb03260b6415b836f03560a4c04d948f0b9d064e2658049000e03ec03a40b38aaa012422d845d081626e406f406980d202cc2668a31095904be4ba88e70a8a260206fc01929a102ce0598039044a006430a855501be13f4080c019099216642e9837316c1037e2aa8257016600e41128a49137222e422e809504e6037c07488ef114a04047828ec081d300f448681011175037e2aa885b10de2fa44228547200e0edc80940b3833e00e4040842d06fa12d426684cf099606c42aa80e9034a0fb445c834101be02cc42240df917215540f9814f035a064c47c88a50202067437c86db025e035c06f84ed11c5064e01e819287db155400c834711ce0a3ca67919481d310b41be84cd0362133c01c8081012a26e4259839b068e239c12780e8868f493c1a38c3c81d325d44c188e701d22072172c5990cf106960f9800702ea0064259843309e5067e01c822506e204ac2a8819f034a06c621681b0834b07cc00c80070c2a19fc297843506fa133c250831a833f0fb40958257034a21bc42983710072089400c867d10e617fc2aa8be9108a067c62741a584ae1544095837506f607cc00c80070a720b942aa83ed085e10b41be84cb0962523c2e7821b137212cc21b93bd14ca102c9c681a4896320a447588e705da0ab2216c533085a12c2217c12b04ae035c4d243ed8256155412b855106e207cc00c80070c2a19fc5b08435081613cc0ba8095137253421a3d24f25923012176d1732b522de2156c2ad238e006462882f51dba04a472d42ad9d9a30f40948e4c80730d1c01c82ad04ae212c49b800706f20bb401e84cd06fa116c4a385530a8a311a176c937000e0de42aa8335007a311a163c551069a0ada156c347126e02040f9814f006a150c250884b115a131c12d85791265096e1a181010ede528a01cc0690926104401c81bf22f60d1c49b82571096096c22e809506fa22b426681010aaa243212dc03d098e06ec163808103e6006404d88190356115412d80ad0d8a1b2436d8131054e0ab463c8c53164a0db418582ed060a24d21a3c0390926104400c95af012e0d1c8bd81bf0536011c12b91c9249e1854266837d08b6154c8ca82a712190d1e04b8039073600641f682571372534c61e42578a9a10ba01cc03905a20ffc21983ed068e00e416883ff0866025c12b842f137231021ffc01909e50b4604c81f3000e15940ba4039868e07cc00c8007126e0b4412b8933085e212c01c8a31085a10dc13995172782133433c83ff12922534a4785ff1cb23b6c0948c4e80733b4462081010072) (ReplayFast.packedGroup 6 0x48407c91690c460124115829712ae213c485896f11062584471828505a600f418e8505243d093e10e80fd08b6116422e807b0dde27241514229978e320c1f18c96843b087403f84cd06fa116c550421d81fa01fc095801d03e600640038539075e047c090815f02c245a430685f7043a0f149f2837d0c4613441cb824f0092521411582950cc225944ab895312de25a44b088e312e208a48cd82ef08ce13aa127c07f03e6007407e811f02c214e410e93e506fa13441cb812b000e04848b4862302be094c1d783770312061c197832b2a6250f4022822b0129087603f812b01fa00740f9811f000e04848b4860d04a60ebc21d844108b60daa0c7c5390b460eec1db9107031e4c320f1c5390b46154c477858b1679065e1998660827b07d459e81af17c20eec4774137872e001c49b83790532271207ec92100fd0136026824f12c1025e3d98d690462395a04ac96112a624bc48581f7166901fe00e807f0a620252025c555000e03ec0254095812a01fc299801d03e60ebc04b8253087e1664076c6130201025e03f801d082204ec26981390a420e5c2aa82c1120623e44718b69201605a42f98a5501fa2c441e98e86812b01fc00e854f081602540238097075e03b426981390a420e5c16088f911c62c445b440ed812e025400e841103e6094c08f819701d9025e04a80470816153c03f8019099e0be44dc94ce812b01fc00e8019000e025c04a84cf094e123204ac097003a00640038095274e51040924095875e006404b95af00fe14cc00e81f3000e185ca2f82b5012a566409b804927f6047c063837704ce0c1409e91d900e205ca09ec1f30a720f5c0b0807c826f153c09d84d3027214841cb82c10d96238a04ac1f30032001c04a843509e6078c0ba409780fe007404b84a70c25025e205854f00fe00740f980190a7204dc9bc809718c604f40248253149206bc986858b031e32bc2ef8cac835f2cf465490ef199a441a09ec40b0a9e04ec26981390a420b0447c930d17f904de03f8533003a14e409b84cf02760ebca3585a3087d04de00e807f026e14cc003853900924feca3583730b460ae421f84a5024104de299837b027a4fea03fc01d082207cc00c807f032e06a40d3837d08b6116422e839501da045408983af02d6185c088854f0816011c7ec902b21e2442c65681e9199903b62a78019008a0be420589b9188e32bc62e8bdd04c20bd4015929680ff00740f98019000e01fc1bd83750aa205bc1be8ed908b611740d78137032a01ec33088bd043901fe0f9800700fe05bc1be845b08ba011c0d7814d030e03b20d7c0470816153c17c89b913f103b603f837d08ba001c0f9816f08b6153c023840b1db200640a68fa707d203c433088bd151202cc8998d4f1fa60c4c83a407f803a001c0d7837d08b6116422e807f01da047208bc37306ee0c12076c54f03e6006429c840b008e053408b832501de059c1828ea306a6168c0764117803201e408b8323165e0dcc182411780f214e43778581178a342c67d8d4f03d2276a03fc54f0032045c1a68045060a0c94191807f081626e43778bc4835f007400c8007024a0d344b1830504b6184c1928323064e286c5b088bd08b2117403c86ef016627240d788e284b700641908304849f01345ca85f113e506c6732904705023e320d0c01921a2450417a9082833f1e848e341338a122eba080c0190491029632b8498807327ec333861912fa006401c89990c7e435481b82a71e5500e64fd85130cce18644be834503e6053c00c815f0a123a8c4648ee91db606844a182331cf50076080801d007204bc09982db014904ce099810100721864539801c8267040401c8619003a04bc1d780190aaa0444099814706fa1ad422d83ed081613742f39138826700e400e8101089a04be26a84d30aaa184c1cb82bd02220c44655813f11fa27fc4da89eb052e151c4b28fd901fa3a92080c01d007207cc003809906de0dc41b9835906be0d4c0b78fa70202135426983970032001c0f9817509e64c0c29995af0a72155430b82e50cf2102c21a86610afa0874097813f07d2032c0598aeb20ea409c1188e08825f1b2c2fc850110c9040601c801d01320dc4052c37d1632052a04cc0190cfe02649d0816a81331354a36819106f9022ea2782bd0a12001c2688397290a0a5c0458793272a27ac4bd860913ed0086088851f1df5007601082c7286e0af400e8049007207cc00c8007013202940ba82d10356025415b812b0aaa184c080840b299e0be2052c039003a008415e9437058e026402483af0032001c279930309ae10d41ca945f0256188c26880df290a0a5c52a88e31336255a04cc049075e07cc00c80071372117404a80cd06fa05d40b783e909e6062421a945f0256188c26882930456255c17d884e80430074040804900720ebc0f9814f0042117404a85090132243442288e7114a0d2c12d80a50c32145450d40a5807223f447783af0c5e3c8c1dc8f10813300e400e8021012a142404b845d010201241d78555014a026445c8b5101d323f4434803d136902662848c0d180a02645f440a58c32188c50d4099980a301c0f9814f068e3064473893312fa22d424d82d3045e40041364021803a012401c8019137200842aa85530132026c28495af183618642ef8c188133116c09581f30032001c0d58b61033d))))) (q (q (q (ReplayFast.packedGroup 6 0x3d407d828f020a26644ff8a0100df25942f881a08097010c14b403980860a5c0108031008600641be806f2882058c01c804a80df064c30b404b896a007400c944102c60eac08880f5009606b44ff8a011406225c4b289fb0be218da01cc1110072012e00e83ab01ea17f41474021808607cc00c8007004205c40ba8ea30aa20c94a86830506a60d3430a811d0096058c099404b803a14e42d480a10382054c037821d05520ce40418741205d0086021801d004228e41d682970092012a0aad5451ced03b6076829705520bd40d8894e81db471c17a8ffc81cf0c1c42b407f8c2a0a5c00c807f05da260c4c28973130e253c2f886391d6101fe00c91c71cae393472d82f51525008602181f30032047c073807f0a12185c010861703e6006400393a902de05ac1b7819480ff07cc003807e81cf00c402181f3023e00741d5801901da0b1c14b80f50aaa0124096890d1052039c5af8129055a30ec8a18c892a7a4652096c297003a0eac47191d102d103b602181f3023e00741d580070a12185c076816f0aa24ea40888f111c5a3bec765828109da450a076c6170a12010c0f9811f003a0eac00c8167031203b40b58371052603f42af84fe81fb00741869143101a1f1c29b8c3681f700741d58b9081db185c28481f3023e00741d58031003204447888ee91e563bec17a850713120e744cc407f858e0af40b78613032a0d64426404383e6010c03f8161030a007400380490aaa029404e89b901da05948ed950d01f628e408f84310c2e09fa076c01917a62edc5ea8bcf17ce2f445ee80170416013c0f582f50d35029600e80c725d2028203fc01d000e07cc03f817500320294a20835f01da06cc9b0837d094e00c40218f73290a06140c385390386108c2048a890b062334184950d01fe12d433f80d70576012406388d9137204b436e87d301fa4e8c5758f3f087903f600e92ff08162d9c0598997131d03b600c80a5000e07cc03f817506be19fc1be94410a7200740e18043030a061c018823f0612086c076861724ee03ec11391450b0601242e789b90baa102c0598ca681db07cc0218185030e007400c80a5000e01fc0ba835f0cfe08fc10d83090102161c29c81c300624da416c83ab01f6108c20480490aaa173c4dc85830baa2364205922f16cd029600381f300fe05d407e80ed014a184c30a829906fa0b640c940ed800e07cc03f817524c605549c980ec82ab007429c81b70b520df40f98043030a001c09084cb02fa288407d8045290a45149f385d304b9029600381f300fe05d407e8043030a061c00e82bd0366058c1d581110072068c11a815504960dec052950d10a6260c4b9898712fe253c0dd87ec83470af410d81550f1202944b985dd0341058e00e932882ab00647958ee91df63b2c67382f50416244207ec1f3008606141b981ab06ae06a40648615008a03f203fc1f3008606140c3801d0032001c29c815f02ce0c14751837306a60d3405085a90436185408e80c902ca0da403f821d1bc236dc1538d7e80870df400380f903e6475c13c80d7003a006429c80432782121c0aa951307f2068c1b88551228a05ac0b98049022213cc15583d502c60f6c46e41a3aa26006414a947906de05ac08882ab175e058e0b195b52175058e00e82a70bd20c348814155a7ce4f0425a847104f200c40d1801d03e6006400385390c2649dc1ac8a3705b219fc0b78173056e0a548e684f301fe069c18595310b4a281400e853907aa0f6c2d2943b25fa01245d181551372092419a80ab02c64a94612416384920cd40b1812d0db6095c25b829f040e08bc16b921a84af24548f5889511b509265e28c3318ba320410591ea832f133c1c48616819b23e4477838711e500c600c80cd049e07cc0038031032e05ca018c01909e600c4066824906fa006433e826703e6095c1ba832d04da069c15b816b099e064a136c25706ee006400e853907aa0334124867f048253742d24249806200641368615049100e601c8a02855700741d58019238e12647ff903705ea2662151cf11202e0a9c850428f803a0eac4a7830d1d1e42841408fbc84db09b40668031051e0a6615c82b70236184a147c01906ea1982136c0cd04cf093c0f98019000e065c0b7424f80322dd210ec1c107f60aac083407f803a03844878cc504163722037c01d0142253c070806f00fd07064a689490bfe24ca07ec9b907d9033600c836f0cc102560f98019000e0d4c18f407f8382359a01ec01d075a0d1c1868c0c806329f400e81f30032001c29c86610cba0dbc1bb8333064e0cc40b9837d09aa13441e18397050a13cc1ea92fd0aea145c01885410c4619ec1218b17012a16c47554031803a0eb402480cd04cd00760f98019000e14e400e807f025603f401e821d06fa13341d78253023e0484330865d087e54c48b4860d283e00c42d1421d843a00f400c853908b611642c0865c843b00f400c91e0807b087407e807f025600740f98007007a093c45e837d099a13441d78253023e04841cb80f9087e06a48b4860d27da28a4a188623050a4fa4024826793720d92127c0fd00fe04ac00e81f3000e14e410f8a09049e0df426683af04a6047c090843f286245a430686232a42168a127c21d08b22e6a01ec03d117a093a01ec21d01fa01fc095801d03e6053c003837d096a133426883af023e) (ReplayFast.packedGroup 6 0x6a408981a70042006409a80310c3200f412080c9276e012e58b8748807b1864010801d003214e43e685a1048a2c5c01e82e302223ab4818913f1c2a43348408fe3003615b201eca27004100c60108019032219fa010c02100e601d401e801d014a0eac025802103e60064003853901321cdc30b80cb011650fc1be867d09a600c41b78353012a0a5c1cb879902de0f540b4819527f201c4186886502ca0aa41fd408b814a022a018c0a5007a008404c87370c2e00c42698297009a03ec1479033054e4342065c0a5007a008404c87370c2e012c00c91db02922ccc097409980e6008409f837c807b0294010809901960af401e86128197008403a80728133008416d807306b20adc03ac13b06f901ce052802100ea01cca3686130c2e0d649d0407386fa029404c801d075601cc01040998132008203ac02100ea0266269837c80eb007405283ab0096008401881f30032001c07382bd28da01d40a5814506220e5c08880990aaa5104599836f06e60d4c1f482950196086c026879902ca0304663840f1b4501d6018802101ce51b415e80a506e2154416f8075009a044465b8fe503422a1c81940e7814a00741d5802106fa01ce26a85210272155403940c9803a07cc00c853903521222063c01d003214e42d285a1288233a2052d2ed0041012e01092ed0095025e751817480df07cc003814b028e15441f4404b804200f40258021003a07cc003806f0c2e184c16d8359056e069c929926902de07ec1be818902760292037c01d03e6025c03781ab014101be04b835506ba01ba04bc02100ea01bc16d91690a3501be088806e80eb006433e406f806207cc92b80750096008404b899913fe01bc1c589eb0bde0682037c06f13fd025e0f99257004232ac1be4075803a0eac4f38a011382261404b8a148097012c03a807e812f0e7430082a28097012c010801d003202841a8837d012e065ca2040978aa207cc309896324ae04ba03fc039003a0d3c0da8b2080eb012c03a82c70c2e01fc045c021025e0df203fc01d003251049d48ea3014101d60258039003a0eac01081f324ae069c9298ce9146e184c2cd855306fa134c09c813b00e70b04096404b804200f626a837c8073006408b4021809600e4010812b003a07cc00383ad00920df426684d1072e01cc03a811f01420b1c01e862328f25214286407580e601240f98019069e3a8c12d816700e901ce02481f30032057c0b68abb00e900f6003802106fa1334025812b12c604842688049003a0eb40f98ae90a1200f44dc80e91172031c0658499291e098c5f494290bf9012e024837d000e07cc025817502e600e4010812b09a201cca42812b232613441cb801d075a133400c812d00fe510415e8b1f011605a452a830d01fa0edc0e2909081170af41cb801d075a258442787992286127c3c9407f899a188c073882880e7001c266801d075a13440f981750256006429c9263024221748b484f10c4616a4a428297025a08ac0a18b3c80970124010803900e6012c0f9816106fa001c26880f9052e01d600380f9050a01d40968e5703d2392a03ac00701f20a145ff404b804201cc0f9811f0256012c15b8509007201d41be404b804201cc00e8019009602841aa835d0805012e0f9802100e6047c01c804b06b20df4284807589a20e5c00c85191e523b9c17a8ef880970dcc0f9802100e6047c00e83ab00960d5430c850927f601244dc803c80970dcc1b7800703e605bc01c8021025600c400e85390b52012c0b2920f0192061403882930b060ce42e88b170dd5012e01c8ddf003a14e42d48373004204ac0f9804b07aa0df4266811f011617ec9c38b168097007429c85a906e617ec00e8031003201249fd89b917ce2f645ed84170a0d010e00e8da10316366c6cc8417127500e6010803909a20df201cc0210256001ca428039052e00c44b782970bd500e6010812b000e521401c801921a6345a01cc0210062035c14b803915aa008406b8039052e120423c845100420df400e84cd075a0e5c8a190d680731344245402180620074021802100720d5c03f82c7057a0adc2fb837505b2025c1be84b500ea013426593c10aaa012409680f5105224340948b5f12da255c2a3804a80eb12d42fb801d01da01d426593c10aaa012409680f5121a04a45af9143191d03b600c8e771cca395c7588e4b05ea268c42b88eb03d21f5203ac285032a4d2c03a80e78a4a00741d58ef9213e42e463a8497025221a204bc2bd272650fc309407f80860a5c01c8101056617dc0f9802106fa12d400e811b0756069c1ab8043006203d403f9531256628f402289b908162954025407f803a00e4010811b0756010c01880f500320d5c0f981010c2619fc1be84b5034e03fc29c85a5009204b491882d3239204c452a86dd12be24bc40d86a90515012e00e914312be25b44ab82d7088e1db201cc021008600c400e81f30032001c29c803901fe069c090837d0926132c25384a5072e510414b81b7009a16a4025816102be070c054807f01ce06840e080ed206a373c89e407f8032399472b8eb11ad20f44757404b852e01341428acd1d1a39947258e771d0e3abc2e3809680730084021803103e600e40b0837d009601fc93b804d050a055203fc04b004200e40f9816126fe010c0188019288204cc51c828500fd04ce00e83ab0222)) (q (ReplayFast.packedGroup 6 0x30fc6128c4117a2007c1da802c8063008400e81f3006200e4231845f075a0e540229269137202a404a80b7006e23bc40a88f7010e2f641da8bd6806f02dc010803908c600c4022801d03e649a429c845f07aa00dc2df89b90152025425585bb072a0eb40f8899b135e208c4d5808717bd02de0548095004200e42318031008a00dc2df89b9003a07cc9348261188d02a601b801d03e6008401c846324d200c42cd81b6812b008401c84630062011401b85bf137216ec00e853908be0f541ca83ad1096237c49c8937112a15ac4cd8272806f007429c80210072117c1ea81f308c649a40188045072a0eb41228037137201c449d88df0b5a17142e5807d897a0362038c74104d100de00e81f3004200e42319269048a14e422f83d5006201141d689b917c2323464c8037083220aa01cc031004214cc221801d03e614ec003853900e200e404a8461075a0e541ea8553016e494c58b807d158a025c05f8b3d035e078c026835b10f623cc48088f7120e102c26381bb0a161a2428e8349025618c42fb91e280fb00740388039016e2c5c0f99253012a154c29c802108c20f541d68019014e02a403e80bf0cc62cf49a9804d1c22024e049907c816f02540388031003a001c12284bb08520472054c021012a14e4053803100e2154c00e846107aa0e5402480a5967a026647988db13b629ec44740978042118429c80bc812b01c401c8031003a07cc9348245162e154c04a4037803a00dc49d88df254e323420c8c98806f0074043886311ee00dc625823118bd0256122801d000e011459e89b9102a23dc1bc808717c100e600c867f06be00e2045c01d08c901c6010801d0a7216842d2835d007201c4435846480e3007400c80210a72168401881f3000e118493480450aa626e404581210536217420582f900e2311c65783bf18b9022e01084610062007429c85a5008a26e42a985a100322ccc30584fc807300c40f98019000e13dc08f4031804200e4018804788c2011a018c395006200e401e8089803a14e41ea802108ca02e402185a10b4a0d740c840438aa6007402681f50086278c4d788f70a8a060c1284043809a154c00e83ad0096010c47788a5076a02240454043848a00741d68095117602dc0448db303d6010a04ac3b50a8a022c04488d0809b09142a9801d075a24ec4a3893711be1514025cdfb0096447420c91068097107420d90f4807b4edc010403980620084299801d03e600640038539007a118c22f8395013a0f5402584f302ea05c42a8803902160c947d3814d02ca0c149958353165e16a403a85c5009901d600e809d072a0eb40ac8137019a07d2039c01d075a01ca032c01d075a08dc0458269012a07d2025c01909e6008429981f3000e05d40b885511fd900f6018802103e6001c03a803d072e0fcc20083ff0c8a549201ec03d00960914018801d004201d423081650a660eb40f98007012e05d41ff8a2b0922087c0358909122a205c4938329011601940fa4097848a007400c95f1162e154c0f18be1031e37aa03ac03d0096091401880210a6600740f980070a720f541ff817502e2154401c814d030a03c4062818d073205942c0804d80ce0362025c031004200740f98019000e14e4929926900fe11847c28174807b00f40188021003a07cc00c80070a721694025926908c20f5427980968097007429c85a1003216941ae80210cfa182c29981f3000e4acc8ed8241286205340bb80390f5205d40b784f301de03c41ea84910cc6102c0268d511c1a3f5c83c820b02f500f60038031024a00741d5801900ea00f42fb8ce9018e4e9c0508b17009636846fa814123a101d616d801d0756008429c87cd08c6117c04e83d5072a50ac0b280750086026446f88190d4624dc01d8bd8813300741d581f5046e022c8e8814104d2025620b83b7135d022e0878df4810700740b2809d0756001c0ac837923a2043c09e4075a856008422f839508c6007429c874b0b7616a41ac830928e2087c039c06b018100f60038031024a0b6c14d80210a66130400e83ab03e6006429c803d018e16842d282b510ba05dc2058073285654c4a1892b300e200e43d4846502f605d40b780ef01e20e5c279866116ce0fd4091804d0ace44ca039c01d0a721694112802103e6001c29392690612118405a8187119e05bc0b8822104460b9c0598fd3194e353c83a81bd204d01c6205801d0756075c8e88df2807b001c018812505b6008429984c1003a00642148245007a0ad433f8b170096385c2f38ddc809700742a98421167a237a01ec01d085209140f98019000e258c28d93a707d20dcc58b80c502ca3852018c02103e600640d38113022a00c43e6803d2882031c00c801d048a012a01ec4f90c2d00c600e811503e606a408981a70042006412080310c32185c33f874b26b900c60f981a9034e0904018801d022a0eac08980192882032401e80711b6e36cc6dc8dab0cd20bdc4f4407183e6069c08981150352090400c9441019201c43a4403d807a01c40398075219e08c404182a918be07a44734075929a18a44994073996642045638fe280e300741d580210a722c5c070874108be253449d89430d460f5420d860921f500f600e83ab004214e401e8b1701c2117c1ea80a9055237dc6e682330d4500f65f08e151b4237740f482a911cd00c600e811503e6) (q (ReplayFast.packedGroup 6 0xec428783872646128a059c3b7294e0a443b040ad8066105c02e801b043211b492a40ab87c6082c29440a9880a4992053c3e1079d0296102822503fd0196a738064813b2e748a786730aba00cc8c29443053608948d791710b51026602e820d010d022602e8088812f009438f409584160e7a049c41700ea1dd4123403d803e11dc34a92a308da1da401e408ba7de1b3a030c1eb00660ed420b83a500c24c3c3b040898d3e5172043c1eb0466460c3928723173a1c04898931e810b11a48f94007800e54e2041c007250101fe00391f880fb001c8dc400b800e002a03dc0070a7900ee5a6875d007501d61198417008d01ce0f5806a80e30ed4a1c92f90eae10443d592c327b501be019801f0466105c033406b8d42456438a827080d31364123406780c24f62032d5071ed901361f0803b0eba1dec5a6838f270245dc23d847f088e14443ce404b8d22011e3e1838c80871ac4a2a4041800e0dfc8e5403d878e0ea201dc05d03a100e60038381239500de0f493348063001c8e54027a4fe012409d84068047001c8e14021876e4972007c00f0252009a00ec88124c203ca00cc02b1fdd00363398c16800f008400680470046007400c8539000e16942d0835d001a03dc01040238042006404540078032007429c83d5000e003401b803100420e5423280bf0172025c0538069048a242455a8938803300f40064007801a008401e80470072017c00680370042007429c80071272233c00c80c30172008a00cc05f27be087c00e81f300321bbc33189d7007602740af8161131a274431d8a7880774f7c01b893900620074a37808500d500e602f8021003a0f6c01c809708c900e61ed801d0042119429c83db0b02001c00e83d5001a00dc01080c301720e5453d8909004709149ac8240800f017c0068031004207cc00c80070ac6087c059865f0cc60c9c1b786ef02de02e40d9400d8062008400e8539007200ec231845f0b7e16ec2e183d5072a12f403d80230082010c1f283eb209a34247d2800d21c210ac780804f2561010e0208023004200ec231845f0072170c2dd84bd0b7e23cc48c820f033d0106010803b08c6117c01c85c30b7612f403d85bf0a72010441388f3090a1c62020c023004200ec231845f0072170c2dd84bd00f616fc1ca801d0a720f541d68ab5122a236c4f689c48047008401d846308be00e42e185bb097a01ec00e853907aa16fc1ca83ad004500ee00e8539007216842d2835d004200ec43584610dfe50241d683d5072a02d404b88cf009602cc011c02311de23cc46d822914f633dc1db8d36804700dc0188019033e243402081f104aa1fe402780430046076c41f82f51fbd012e0f98019000e198c127816e80770064010801d007214e42d285a1166600c4299803b029651b416d83610c2d010692691948077007429c80390b4a00c401d946f086226e40208108807726e4020803a80874654018890d033e00646178043054e534a021c01929a600dc00c802f03d630ec3874041803a14e401c85a1006200642a9890d232a533c00e83ad00620084299801907ee010406e885d10da260408289fc808300741d68031004214cc00c83f70a8a037442e885b12ea04144da403b804200e4040801d0a7216842c380310a66110c480881504be26e491780ad0d821e141d6840b0ea6037447e40398072154c01c80370042007429c846308be17142e58041072a0f5403e4039806e008400e85390072118c22f83ad072a0f54020893b1032237c49b809f0076266c02540418042118c00e81f3048a0fc40d5809c807300dc01880210a6600740f98019000e00e40218b3d06f2205447b8901048a01fca34809d035623ac48381b515a20cfc1bd943711b6052c473830f108a0b2402089b901b631ca021c037003a0064003804306f251a429a4043807200c40108533003a056402181b506f6052c4dc80df0c66102a021c031003a0a9458b4039806e008400e81f30032001c29c846107aa0e540268523016a025c0538039162e14d41b384bb00fe05bc33180b302a22a9a01cc0210a7200dc00e846107aa013405a8097014e0e5405240378042007429c8225006e14bc2648523013e02d40818b1708c2025c1ca80a7013200dc0108225003a027c05c84c90a5e148c58b8b4e806f0894010801d006e1d2c0a9804300ca00e403380210aa6118c4dc4065806e010c033801d044a00843a5803100321d040838065162e50fc33c867f06b21424305855480cb1d04021801d044a008401b874b0a72117c1ea839500c9019e018946d0aa9010e01093b70aa600de112801d0a7200dc01e85a5006e00840238043003a00dc0108465044a0074018943f162e00840d9836f0a720f5400c80bf075a0e5404b80a70cbe019c0598092808700dc1ca8088806f089401b807100de00c40108533003a010c23089b9029651b41b881b3055d010e00e83ad044a00dc038806f006214e41ea8395008607d4a1f818f03c501c60378031004214cc00c846308be26e41ca814b28da0dc416d81b30cfe185404184af00e901be01880210a66007429c85a50b76170c2d4846308be50fc4dc839502ca052c037807306ea086a01bc2250042007429c843d00e200e42d2845f006d00e6018801917c2312c62f8cb50372305201bc01d075a00c40ce853907aa0e5425580ab034a) (ReplayFast.packedGroup 6 0x33c0628029022a014c02280478bd23812022c0470022006c00f80530066016c00484190bd202440f580c7054e066409293150e2a1afc36a808d27d6028c0938045019b0e8c65040c78012558406380c98746577a063d3132b2a1c52048c0091d2e049406e404780a600cc02d804700e6039a023c05b00661a8438a8053001215bc9f0804680a700cc02d800900a6006c0488dd709ca530c24b916b027d024600d80090122550c85981eb018e02be1d190b68123006c272812b0892042a029c0531bae016c01986990dc61a8438a870927de1df4004810d0276056c04881eb29c24c7c8ac81cd058a0d0412680af28a6125c43c85db28b610548bf847105120e5c5a340918746382a029c09100a6106402d93ef0efa002408684e507960f6c1ca812c818f106c11d83a7262502be1a0805b0d321b8c2728dbb043207dc0ae85e10e7a33c2049c1eb09ca016c350869922b2467c38487150f721b8c2f085db039a4c7c0f0815b062a08e4116858d058a15242a58687098a11ca023c04705fa4c54aa340478c6a011c06e4091805642cc0f58337207d023eaf590be80a7016c01586950efa1d3409e4029811e014cad380090052032408d4029803600a420e83bd0bd2554a047c053003e048a029c08f0252014caf5802b0199014e01580530d421ca4ac7914720c9023e6ea805300561a8438a8132808f016c015869923621a543be83fd0f921c5411d841b018e56447ce81570122023c2c8859503ca096422788050d521f4c057876b131d00b606780c5022a00b402381052966006c2f484e500b60024049813f87463772049c03322d6125c0498d5e820b011c01694b300660e6c2f481048277105c88c410589ca016c00483a3275a467a023d5a7005b00cc0048053005a007c00d8105083204ec023813f0332049415391b50462044209fd561027e04dcaef413fab2a1ca48a39546808f04ec00f800921120e8c023413b8036139409584490bd2042e00483a329b50416aee802d0193006c2f4802980120e8c014402d80a600cc00486950efa03249f083a3005a485420c8105209d00b620c81050a7e41bc01693d10972106401980530d3246c434a877d0d421f2409d40c98012042c85285e3222e032408dc3a3222500a685590a51dde10740144115819e04540aa811b144a37b2097c3a321cd04b61d1908e822b033c062815302aa04540968a2504f604fc844412d822a006cadc82c30bd256ec04181250aba43fa08ac02b00b61a543be812d144a04bc1d78493022a17a478184a905e104be0979088825b00ac096856f20bd055e20d8a46825b4214096909682ab043400494bd006213a20a9c1530247048c51295a082a7002408690f302f200c4888415183d20094035414d8bba35a20a4d18b294d051614690ac824b106c1de41058056014c1188105107e055c8cf40cf819e0514a5940cf828a04940088149298e0314092801b028a052400f807d000600040a790df209e4a7c73f83ef05e6570c875866f04063c0c14d8725019e573c8c68de720d5052e38a8729029614b2023c41900060e54aca83db0e520f343ba8047046207bc0a5c1c903fd011e023906e829304940a2814780fa032a0a2c12500fa04fa0a1c4190462050a014c23b005246eca4e414385c2091c0e48775173a14b20a0c6730aba557209fc5e901e504e601195a0825717a42728011002e000c000874d0476106c13587750332066c8c68b9d0f86023c98991810b22115c0f381e5015e178439c86c0824b04aca598125018a04ac09c413dab1e42ca09cd5dd0066106409c959a82430484894413b8476022c9cb8591011e0f7c1f084e116c504e60a78231043204140ab844a826f1574041412b825652ba06dd08f01b6422a066d069019a4472099d0a72b0240f2095c0c5024a4f8435c40c9a6221f240198053083a08ec06492550aa60a6c24985ab0b261862085d3110e5204ac3b9810b2096273a023c23b008d04960928131804652f2094c5dd1c010496a578125025104beace91188253014c01586950efa03140948381023a1d34096812f22de54da097c5db074644ea096c8ab072904ae3b994f52b4504a6029802b0d2a1df4350812902561d341bf805300561a8439483a3221a53d482e412b8e5243dca7a90568253014c01586950efa52b42f4908522de426a092c0390725048eaad90868243177485b411f818a577408ec0c50d71046ea608df0822f1c7c65183c0822b0a9caf04113818642d2088c3a320dd043e0fc9442821753dc20e820d003308cc015805529ee04147b483370d22563c00c820906861f2c0f3918d28061e2c997410981a204e4129811d09260a6c10a410784164b3c847410580aa00ac11886bc82072cd495141018e524bea07ec0fb18fe121c1cb40fb827e4d2a07cc1e91f7e48d207bc01f2a1503d604e869081e7007ca9a40f1803e40e2077c497003600cc92a949f05d503b62f48e5c81d300cc00b86910d6207a41db839f0742004a073c5dd1c1903862f08d3081bf177489240dd8746448a06dc1eb013903661418096819b07ac19b40cb803e4222060d0b31a4e375c060903e8193014c00c40c783d2210c8bc40c58ac20e0c03d40c3841a53da060c01704160a8205fc41724aa11b48cf40bd9766080a05bc01f0066105ca02919f0116455492a869d0766)))) (q (q (ReplayFast.packedGroup 6 0x1d438490e724ea412c87240edaa6e02de02a811500f60304000814f01c20394076803d80ba00cc35085dd0e123a74140927529522cdc6a380b7007903b60728e6f00ba00cc3488075216e1a5c8aa904b2a1d039602e85e900664fbc05f80a7005239cc8258e7481c354bcacd40c18066038407280c1209e109c73f40c18066053c041805101823982072d089207e39bc1f1820b0b2e42e2070c5e900a200cc070903904164fbc35081db0efa1ca411282330402423c17380532989038602883e301ca02ee1f1805100664fbc951877d08d6204a03dc07b0261029601191008123008c84b407b822a000405285e901da015c000810100aa053c23b8091005e02ec01180b11dda069c934809b082201ec1ed9355044a457c932909b040a085c17082dd09b2090c18092628177348c66f942301c1024623b8001012252a405d4101804639aa076c5e90187008c81d40a581da02942f4805100be4214aeb80c328465312052c20b00a20f8c2f4810108ee4a8c3e280a50ebd04061f1820b00a239acaeb958b020239d2076c1ed00a20f8c07684770f8a1d643bb85e9243a40ea08ac0c52bba03140818001027204542f494a91a49045e8aa95672545045601981151d22109c852411580663a5421381452a81040eaa6903c807b412c6a4402988ee00f401440e58066040a071c02320b1024602e86950d3a455495186a10ebe1b3410483df07ba1c2492e80e301ca131c0c086ed022d0156048805500fa007ca5c4113a28e01d4392411186fe0442048c07d0121041e0f4803301660a0473392052896007415383e70a0611f4aac41058066105c0a4919881cf01646498151214900de1db803681bb0edc0f480331f8e077c13c86b30e2902460488055018a0194aee805b01ba413c031908881bb031403280550122031caee40cf881a087c48d40c780b600cc31a86a10f7e031cacd8063216a0834a4180cf0bda107a031c0330d421cd4394806300d653a40e981c70425033e02d86950efa1a843df872907c255bc106948327024a748bb8b971726107c18c841508260ecc26f939e818f00cc02d86912b3601d48258120818740e469081071dd50246048802300aa4402048c023012102968c486a503a9024602a9096810b031485240558bd201f407980c500ca54b402c802b27de1df402a957324121d6a02ad57300b200cc350872927de1df4272919f0eb604ec2f0804708220f6c847909300aa1574339908d0b520834914405780464212023c4e5008d01569ab80a50679011e019802922fe0e1c042402d82764112015c0232af500a601993ef233e1e3c3af846f073a497200cc0c52ae5000600c802900ca0004068802b003605346b0402b80320314014806500020344069802b1bae35946fc8d7b050200bc1538dc32b8e1a84384873504ee3d1c92d402ba95e0066062802900ca00040688019003e006c0158e7f2aa2289474480dd09c500ae00d801f01a2034c2f48e691cda38845128395012255e200cc0c5005201940008019005a0154015805720c500ae016802b00121a8438a95c92aee0442016c02b214a0ff4394903f29ea2c4c85a4019818a00a403280010bd2130c086802b00121a84394802d29ea011c51283a316264eb400c404780624232016c10d005a289481c402d81a640ec81e8edf092e4f42000c02d0002030c702400180fa011c00d801f005a031401480650186033c00080c6819f030c067804681bb08c4aca814a8003037473f800121bd037600b801f2a3d033e00f904e818f030c023801f0046435a046c041193d011e016808d008d020e019842700ba17a49f786a1000a1df43af87090d6e020a046c08d018d00368889117001a444a063d5490059030e2f4802c8183035c1f18102811b00b402ac23100aa00ac41f8275053901b600286b70d2a1f041f282110ae2455403682830231020e10583e310261c9c03687c5071e13ec141827d02fe12fc3ca8482805b03140148065005a01f40464001830a08c400084190286136404191f081230f6c24b9166811b006c00b801f000237448438d211cd206140119085083240e4222814309b205cc041c17105ce1252029c55d0ce6474c525402d8606014c016802900ca020c85981eb005602342eb903f04620a8498f82050e2a1c34388877b0e02453410182e7149613648bb80c121720f6c98d93311cdd023685981eb0056433c98f87150e1a1c443bd8701229a40fc10182e721724c6c04680c123e239ba046c4d9272e42da041c08303d600ac19b952c810700b4a784053805a03146ea90a703d600ac19b903c809715743399417028100b6025855d00a600b40148635011a2d045a18dbb1bb6377c0418dd701223742046c0530186014c046404b80a600b406280c707364eb40258ddd1b76376c1198f9b07b60f841ca8dd08187044c81f404b8096006606180192189012e86780570066012c82240c780a600b40638ddd1ba636ec6ed805d046609bc3948a252b263742063c02d00a60314867802321364eb481d8f9b07b60f841ca9084811b0234a96409188ea00ea046c0c30f19014e062802d2096014a03dd1612609014e029803908824eb42ac807b1bba09146dd82331279014e029839b088210642ac807b048a23a2029c045000f15640039096808b1564003957a805b0314ab54029805a) (q (ReplayFast.packedGroup 6 0x7c05d4015834e007c01980b124d2026c208822500cd004e02d8046801b1dec02a4007800e047c00680010026008400b801b002200a400a8057006201940688026806317740898137225100b600480c88053008400d801f000e003400a904f00520b5473f4029803e006cab08009229604ba010c0130066001c08f800d0002031401680150062019406980d1007a017401493ef00421df41ca805507b614ac208806324b608948ad809f009202e4ab8837c80c700241d18f6a807b00c401995bd1dc60a9c73381e918b60e541ed94a91a32014404581108063016c9f7877d00aa018c088402d8026001c08f800d0012000400a802d00ca034c06880c100ae0174014806d0062177401e90e880db1b4c01e8c1080af001c00a9510805b031ca8440158bd2001a009c00d000e17a40098a252201004e2f491010bba3bf48744007805a047c0068001002a00bc0038057002642e481f921100ba0a34a799541041a349c9ad90b4802703fc0a7903f01aa004c1cb80eb0091015e0038001001a047c0168015005e032c02b806501a2030485c903f2422422469383d900ba0a3408b808318d9015e0639088804f335ca548bf8800f00b40038a25212d001e0169089001a00b484b800709d10056a9f95430086053c06b8015211242e4146809718da009c06a40158086550c00d8015018e54fa00ad5432a7e425c512908921720a3400a80971a4e52a46364055a4124b9a016c11f001a002402a8033005a54b402e806d00ca0344a76801b10f2105c02b406d80ba125c019805f801213948b580578bb6015a016c055023e0034a9380330012139401694c30036176c10c841700af0e8c865402d806600241d1802c80ab0034026c04d144a55ea026c10d2a6900b6021952b2bca006c34a877d0059012e08690388087016caf3404180b2018a01bc233082e06fa018d25b04660332014c01103d24c0401980d919361a8434882250e2a453c8c2829b2b7e3c7a010cbf900361a8438492750119004e636837f015e08cc07c820d008242d2006c07d0026003400f95090bd2004e0068011003e532400680f7002e007c0789089018a000402a9087004642140058a7f030a03ec058810100ee0f6c51982050a521784847909300be0d8c8d79383286e189450e804a801b000402a80c5009a00340148037004a07a400985e921be413c02e802321ae4c047818045006234d2009c1e9004a015406280130bd201ac0f48025004641641db806d1a3200841ed9205071e09e43ab804304c9004e2f49063004643cc1db80311a82008406e83db002607e48ff40378bd2531a014c04d005242240628453210e015c81c805d073e00dc1654045834e0fa402282e7044a02f40ef40398e2e2e1484785e10e060274849403780ba0e7c9f78c9b040a1df41128233062e423a014c00d009a0314014809118da40fc8528039006e42d201cc1e9020a0452014c0550052009400c8039000a0072010c1e9004a06149988079040a028c95f9234800b01741db800523e611a43aa8020803b000400e8d1100db0144074401d83d2037411280451dbe125c51f80b7003901160d392530136104405a810906f900e6061805d008a0e7c1068023213500c60278094805301b40148ac100ba00cc9f780bf014e31cc8258c70805301540a78c5318d200e423a8c74801b013406280290156003486f8e7f209e31fc1408074801b031401894c7001a033c14080b3240a0f2404b40cf83d200cc730806b80ba01aa006ce9120c62ea45d3828101660afc7e38411020e08cc0064031818a531c0f480cf01c20a04a7f80970e1201743ae9059070200c48368b351699038606280cf1cc201740a840cf83d20094748906321e653fc1c08703173a466408d40ab805201340628c6d214a40fc02e8e6f010707a4012803b8d2e4562014c5e9009a00a401d8c67004a07a4734903900ba1a84384931b212101d602e8096807703141674029809a00ec03a85e90052039403dc1e91cba11dc05980210bc2105c3ab9049013a4112014c033158201740148bf280eb17a40628103006639b423b806d03d20edc14891fd0e1a043c002406d818a529201dc04d00da01d42f4805d000201540a7807b070253b423b8039004a07a493d86a10e2a4664aeb8031218900e631a8b25164600e4638803b03f901ee02e8c6902d2025a03ac5e900da013481d838118a639740f484770062410c1f08b49240501b602680c5020617a400080c5212a31ac1c0802503d200c4854820d246a1c0c5ce95d7233242aa026c00100aa00d403d8023023e013482a805d010602ac86b803300da34d407e80b102021ea41ed82050a52439c02f947d1e0501b602a807b0046013405590d70106047c82a80d7029e00cc02e86350d2201b403a90e52096439a055c5e901070134166405f834e0b72026c11f00020154070804d00be02ac0a780830bba52a46a540ab80be0294026405f8bd20136070811f0002015403d814f0c6a03b45cb8b9300be349c07d8101146642d402690b880bf008c84b800b018a017c10580ab07c6033c08ad04b216d03b608f80e101da01ea080c1852af903b602e8055000200ac01980bb27de029c2ed80bf218e03b40c280fb016228cc03c40eda09634b205bc471265901ee08a807b006602dc82a805d01da422473f86a10d22) (ReplayFast.packedGroup 5 0x2c4c78d401d801607ac00494ff0e0a45340128009000a031478a80d300ca451c00e4025801207aca7f87070e661c148a687090502002c002805d0d4200cc01080651ec6034c77e8a251e05008617987bb0425002e00580090bba004e0029070801700242ee81eb26020014062805d222900260048005207d00260098005000e000406280090006005c00880cb214a42cc6938c6d2bd642dc04c8087216a08140544009800a001c85980130012002c00280c5005e429404480ae803b002408d4013800a051c002801300fa4222009c0050016001c85980c5214a40fc02e81eb002600bc03783b5216e4cf407a90ba803301f473f401580fa437a007c07d209d002e0028007018a003c019800b216654fc852954303d6016c00d803a8017003c0038005216601f484483b503d623c4005400f800a001c000800f002640fc00a95eb216d0056aa1801b01ae54fc02d814f2166161c0448099010e009485a8205041631b42ac8d2701624994a4883770cb64e22009c0050121003e04280058bd2004c00c8497005e04740028009000e000400e8021004e006c007802b07464114639805d002a03bca94402b8026001c002811d0032007406280650042125c013800f003607ac068839b0002161c20b80ad24b206fc0258c5300a20894688915b267610e2013c1eb092e0024ac380370746578a010cf53208202b4047401d8032004c08e8005005e016c24b805e802717a408e80050012001c000804300320074009806529d654ac06980ad07463bda009c03303d6010c04084e50042006c350809322b21d8c2f087090e2a0a1c00981cd29c209341a082b1047a1cc439d4021abca009c085401d821a537c845801b27de1df402a808e80330134002401383d61a8434e919f0e121c543728411039a4c7c11281f70e560282002c5e900fa03cc00c801d0026176c8488005005e01742ed8691229e553c011909e8027007400c8005000202043968b8d2072030c24b80210026526458a803f1a22019472e83db0202314a00ec00729e1001603e8004802b013c27a40058056000400c80050042005481c8eeb1a42007400d80111cd2319c014c1352695009e019945d236e04ea00ec05d03d600cc0038001004e01940228e69015a0072013c0330126007634885e101b6424a00ac00503d600640158033000201840098065002a01742f08767229e2e74a2c94e109260a6c92b8ef7013a3bea00ac02b0032004c032801f000a00840008edf1a220054629801d00f5004e00f8012804307ac010803920710086010952c800b00640158033000e4104845801f004234a4013800518dd009ea5480008043))) (q (ReplayFast.packedGroup 4 0x2c008801b002e007c00480050002000c00c800f002a01f463f8f03005234d2001d5110036007c00185dd002a55840168013001a1ca48a340139d6e004a00ac2a7262a1c44389914d0e6653a40e5821280273a245128e7e8017002c003c009000a001c06f400b804200140629063018a0014010802321e60074748800b1e2a004c0f58001004a324c09a801521be0ed401381a704a64cfcae74027804200140628009004643cc0208064802b0e1400a4025818a0014010802321e6002c78a81eb006a0ee4073806511e201fa011c0130045008601080330026002400280a4804300740098009000a00847308025004e019403e904f2b5a018483783b503d6027403887030eae0f8c0e78391016e3462013c05b00e50096071802183d601aa00ec0c5000a0024aa580090026002c0028001003a019401080250066038a012c001000a00240058013003a01942f181eb29fe008477181a70e062e748a78e67263e0a6c112907309b656fc82c402183d653fc38387330e121dec2f1828100ba0bf4010822503b208cc13b82e7004a494c931841100d1009679080531e390086382914d0e062e740ee8275040500760f594ff0e0e1ccc382914d0502016c17e803301c6016c010401380121774009800b03d60024002801d1c6a0bcc02c869b041a) (q (ReplayFast.packedGroup 1 0xe2f48002800b434ca8240038bba3cfc8118fcd0003001c06280050012552c005801b003e0024002800100060344a8140038bba01f4874400180ca) (ReplayFast.packedGroup 0 0x500060002002c00305fd00067cf80010009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38655 : (runProg 6 (evenMask 217) (s38655,get4 s38655 0) p38655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h83 h84 h85 h89 h100 h105 h110 h111 h114 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s38655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R (R Z7587 u83 83) u89 89),(R u1 Z3 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4686,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1963,Z6762,Z1963,Z1963⟩,⟨Z3009,(R Z7149 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z300,Z4136,(R Z7683 u85 85),Z300⟩,⟨Z1315,Z5059,Z1315,Z1315⟩,⟨Z2156,Z6842,Z2156,Z2156⟩,⟨(R Z3262 u111 111),Z7251,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z518,(R Z4298 u84 84),(R (R Z7779 u105 105) u122 122),Z518⟩,⟨Z1508,(R Z5464 u100 100),Z1508,Z1508⟩,⟨(R u48 Z2352 48),(R (R Z6956 u82 82) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,Z7354,Z3488,Z3488⟩⟩,⟨⟨Z695,Z4498,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6405 u83 83) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2783 u114 114),(R Z7068 u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3675,(R (R Z7499 u82 82) u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4008,(R (R Z7614 u83 83) u105 105),(R u1 Z89 1)⟩,⟨(R Z1145 u85 85),Z4737,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2001,Z6787,Z2001,Z2001⟩,⟨Z3078,(R Z7177 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4182,(R Z7703 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1371,Z5176,Z1371,Z1371⟩,⟨Z2214,(R Z6865 u105 105),Z2214,Z2214⟩,⟨Z3326,Z7279,Z3326,Z3326⟩⟩,⟨⟨(R Z562 u67 67),Z4344,(R Z7809 u122 122),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),(R Z5977 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),(R Z6982 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3515,(R Z7381 u105 105),Z3515,Z3515⟩⟩,⟨⟨Z747,Z4538,Z747,Z747⟩,⟨Z1774,(R Z6541 u105 105),Z1774,Z1774⟩,⟨(R Z2834 u115 115),(R Z7091 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3737,(R (R Z7520 u82 82) u89 89),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z165,Z4054,(R (R Z7637 u85 85) u89 89),Z165⟩,⟨(R (R Z1195 u83 83) u85 85),Z4782,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2029 u111 111),(R Z6809 u83 83),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3134,(R Z7206 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z395,Z4220,(R (R Z7720 u89 89) u122 122),Z395⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5225 u100 100),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2254 48),Z6892,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3392,(R Z7311 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z607,Z4396,(R Z7852 u122 122),Z607⟩,⟨(R u32 Z1577 32),(R Z6125 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2645,(R Z7009 u105 105),Z2645,Z2645⟩,⟨Z3591,(R Z7421 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4582 u100 100),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,(R Z6720 u89 89),Z1843,Z1843⟩,⟨Z2873,(R Z7110 u85 85),Z2873,Z2873⟩,⟨Z3817,(R Z7541 u82 82),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z257,Z4088,(R Z7659 u85 85),Z257⟩,⟨(R u96 Z1229 96),(R Z4921 u84 84),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R (R Z6826 u85 85) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7231 u85 85) u105 105),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z478,(R Z4260 u84 84),Z7742,Z478⟩,⟨(R u96 Z1452 96),(R (R Z5330 u84 84) u100 100),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2310,Z6924,Z2310,Z2310⟩,⟨Z3439,(R Z7334 u85 85),Z3439,Z3439⟩⟩,⟨⟨Z648,Z4442,Z648,Z648⟩,⟨Z1624,(R Z6237 u82 82),Z1624,Z1624⟩,⟨(R u113 Z2724 113),(R Z7042 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3642,(R Z7450 u122 122),Z3642,Z3642⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4630,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1930,Z6744,Z1930,Z1930⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7126 u89 89),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,⟨Z3860,(R (R Z7561 u82 82) u122 122),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7593 u83 83),(R u65 Z32 65)⟩,⟨Z1100,Z4698,Z1100,Z1100⟩,⟨(R Z1972 u110 110),(R Z6768 u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3018,Z7158,Z3018,Z3018⟩⟩,⟨⟨Z320,Z4146,(R (R Z7690 u89 89) u105 105),Z320⟩,⟨Z1324,Z5065,Z1324,Z1324⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z6850,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7258 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z531,Z4314,(R Z7784 u122 122),Z531⟩,⟨(R (R Z1518 u85 85) u89 89),Z5592,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R Z6963 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,Z7360,Z3495,Z3495⟩⟩,⟨⟨Z705,(R Z4514 u100 100),Z705,Z705⟩,⟨Z1725,(R Z6433 u83 83),Z1725,Z1725⟩,⟨Z2795,Z7073,Z2795,Z2795⟩,⟨Z3699,(R (R Z7506 u82 82) u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4016,(R Z7619 u83 83),(R u1 Z99 1)⟩,⟨Z1151,Z4751,Z1151,Z1151⟩,⟨Z2007,(R (R Z6795 u82 82) u89 89),Z2007,Z2007⟩,⟨Z3098,Z7184,Z3098,Z3098⟩⟩,⟨⟨Z375,Z4194,(R Z7707 u89 89),Z375⟩,⟨Z1375,(R (R Z5198 u84 84) u100 100),Z1375,Z1375⟩,⟨Z2235,Z6870,Z2235,Z2235⟩,⟨Z3335,(R Z7284 u122 122),Z3335,Z3335⟩⟩,⟨⟨Z567,Z4358,(R (R Z7827 u105 105) u122 122),Z567⟩,⟨(R u96 Z1556 96),Z6023,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2460 48),(R Z6986 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3524,(R Z7396 u122 122),Z3524,Z3524⟩⟩,⟨⟨Z762,Z4552,Z762,Z762⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6603 u105 105),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R Z2839 u115 115),(R Z7097 u83 83),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3759,(R Z7525 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u67 67) u84 84) u100 100),Z4064,(R (R Z7641 u85 85) u89 89),(R (R (R (R Z191 u66 66) u67 67) u84 84) u100 100)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4904,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R Z6813 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3152 u121 121),(R Z7211 u82 82),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z403,Z4230,(R Z7726 u89 89),Z403⟩,⟨(R u32 Z1419 32),Z5235,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6899,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,(R (R Z7317 u82 82) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z614,Z4410,Z614,Z614⟩,⟨(R u32 Z1581 32),Z6133,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7018 u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3615,(R Z7429 u85 85),Z3615,Z3615⟩⟩,⟨⟨Z895,Z4594,Z895,Z895⟩,⟨Z1875,Z6729,Z1875,Z1875⟩,⟨Z2882,(R Z7114 u85 85),Z2882,Z2882⟩,⟨Z3824,(R (R Z7546 u82 82) u105 105),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z263,Z4098,(R Z7663 u85 85),Z263⟩,⟨(R u96 Z1242 96),Z4926,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u57 Z2086 57),(R Z6830 u89 89),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3222,(R Z7238 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z488,(R Z4268 u84 84),(R (R Z7751 u105 105) u122 122),Z488⟩,⟨Z1471,(R Z5357 u84 84),Z1471,Z1471⟩,⟨Z2315,(R Z6932 u82 82),Z2315,Z2315⟩,⟨Z3451,(R Z7341 u85 85),Z3451,Z3451⟩⟩,⟨⟨Z656,Z4450,Z656,Z656⟩,⟨(R u32 Z1637 32),(R Z6265 u105 105),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2750,(R Z7050 u122 122),Z2750,Z2750⟩,⟨Z3651,(R Z7461 u105 105),Z3651,Z3651⟩⟩,⟨⟨Z992,Z4646,Z992,Z992⟩,⟨Z1941,Z6748,Z1941,Z1941⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7132,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,⟨Z3864,(R (R Z7568 u83 83) u85 85),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3982,(R (R Z7598 u83 83) u105 105),(R u1 Z38 1)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z1977,(R Z6772 u105 105),Z1977,Z1977⟩,⟨Z3044,Z7163,Z3044,Z3044⟩⟩,⟨⟨Z326,Z4158,(R (R Z7694 u89 89) u122 122),Z326⟩,⟨Z1330,Z5070,Z1330,Z1330⟩,⟨(R (R Z2188 u110 110) u122 122),Z6854,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7265 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z541,Z4326,(R Z7798 u105 105),Z541⟩,⟨(R u32 Z1522 32),(R Z5666 u100 100),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,Z7368,Z3501,Z3501⟩⟩,⟨⟨(R Z720 u110 110),Z4522,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6493 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7078,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3708,(R (R Z7511 u82 82) u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R Z7628 u83 83),(R u1 Z103 1)⟩,⟨Z1160,Z4770,Z1160,Z1160⟩,⟨Z2015,(R (R Z6799 u82 82) u105 105),Z2015,Z2015⟩,⟨Z3103,(R Z7191 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z380,Z4202,(R Z7711 u89 89),Z380⟩,⟨Z1383,(R Z5206 u84 84),Z1383,Z1383⟩,⟨(R Z2240 u111 111),(R Z6878 u122 122),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3352,(R Z7291 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z590,Z4372,(R Z7832 u105 105),Z590⟩,⟨(R u96 Z1560 96),Z6061,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),(R Z6990 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3540,(R (R Z7400 u82 82) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R Z774 u111 111),(R Z4562 u100 100),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1819,(R (R Z6642 u105 105) u122 122),Z1819,Z1819⟩,⟨Z2862,(R Z7101 u83 83),Z2862,Z2862⟩,⟨Z3763,(R Z7529 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4072,(R Z7647 u85 85),(R u1 Z201 1)⟩,⟨(R u32 Z1209 32),Z4910,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R Z6817 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3158,(R (R Z7220 u83 83) u105 105),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z437 65),Z4238,(R (R Z7730 u89 89) u122 122),(R u65 Z437 65)⟩,⟨(R u32 Z1426 32),Z5241,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),(R Z6904 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3425,(R Z7323 u83 83),Z3425,Z3425⟩⟩,⟨⟨Z621,Z4424,Z621,Z621⟩,⟨(R u96 Z1601 96),Z6153,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R Z2676 u84 84) u114 114) u115 115),(R Z7024 u122 122),(R (R (R Z2676 u84 84) u114 114) u115 115),(R (R (R Z2676 u84 84) u114 114) u115 115)⟩,⟨Z3619,(R (R Z7437 u89 89) u105 105),Z3619,Z3619⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4602,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6735 u83 83),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2890,(R Z7118 u89 89),Z2890,Z2890⟩,⟨Z3828,(R (R Z7551 u82 82) u105 105),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z288,Z4114,(R (R (R Z7670 u85 85) u105 105) u122 122),Z288⟩,⟨(R u57 Z1258 57),(R Z4945 u84 84),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2136,(R Z6834 u89 89),Z2136,Z2136⟩,⟨Z3236,(R Z7242 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z498,(R (R Z4276 u84 84) u100 100),Z7757,Z498⟩,⟨Z1480,(R Z5385 u84 84),Z1480,Z1480⟩,⟨Z2341,Z6945,Z2341,Z2341⟩,⟨Z3456,(R (R Z7346 u89 89) u105 105),Z3456,Z3456⟩⟩,⟨⟨(R Z666 u69 69),Z4466,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1644 96),Z6315,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7056 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3660,Z7482,Z3660,Z3660⟩⟩,⟨⟨Z1005,Z4658,Z1005,Z1005⟩,⟨Z1950,(R Z6752 u85 85),Z1950,Z1950⟩,⟨Z2959,(R Z7138 u105 105),Z2959,Z2959⟩,⟨Z3874,(R (R Z7578 u83 83) u89 89),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3994,(R Z7604 u83 83),(R u1 Z42 1)⟩,⟨Z1141,Z4730,Z1141,Z1141⟩,⟨Z1990,Z6777,Z1990,Z1990⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7170 u122 122),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z346,Z4170,(R Z7699 u89 89),Z346⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5122,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨Z2205,Z6859,Z2205,Z2205⟩,⟨Z3321,(R Z7273 u105 105),Z3321,Z3321⟩⟩,⟨⟨Z550,Z4334,(R Z7802 u105 105),Z550⟩,⟨(R u32 Z1532 32),Z5800,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),(R (R Z6975 u85 85) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3508,(R Z7377 u105 105),Z3508,Z3508⟩⟩,⟨⟨Z735,Z4530,Z735,Z735⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6508 u89 89) u105 105),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2821,(R Z7086 u82 82),Z2821,Z2821⟩,⟨Z3719,(R (R Z7516 u82 82) u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,Z4042,(R (R Z7633 u85 85) u89 89),Z159⟩,⟨Z1166,Z4775,Z1166,Z1166⟩,⟨(R Z2024 u111 111),(R Z6804 u82 82),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3109,(R (R Z7202 u82 82) u83 83),Z3109,Z3109⟩⟩,⟨⟨Z386,Z4212,(R (R (R Z7715 u89 89) u105 105) u122 122),Z386⟩,⟨(R (R Z1408 u83 83) u89 89),Z5216,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2247 48),(R Z6887 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3380,Z7305,Z3380,Z3380⟩⟩,⟨⟨Z595,Z4386,Z7842,Z595⟩,⟨(R u32 Z1573 32),Z6085,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2517 113),(R Z6998 u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R (R Z7408 u82 82) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4570 u100 100),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,Z6714,Z1828,Z1828⟩,⟨Z2867,(R Z7106 u83 83),Z2867,Z2867⟩,⟨Z3799,(R Z7535 u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4080,(R (R Z7653 u85 85) u105 105),(R u1 Z211 1)⟩,⟨(R u32 Z1216 32),Z4917,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z6821 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3184,(R Z7225 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z471,Z4252,Z7735,Z471⟩,⟨(R u96 Z1440 96),Z5259,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,Z6912,Z2295,Z2295⟩,⟨Z3433,(R (R Z7329 u83 83) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R Z639 u9 9),(R Z4432 u100 100),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1605 96),Z6193,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2712 113),Z7029,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3635,(R (R Z7441 u89 89) u122 122),Z3635,Z3635⟩⟩,⟨⟨Z953,Z4618,Z953,Z953⟩,⟨(R Z1923 u69 69),Z6739,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7122 u89 89),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,⟨Z3832,(R Z7555 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4124,(R (R Z7675 u85 85) u122 122),(R (R Z295 u66 66) u69 69)⟩,⟨Z1307,Z4985,Z1307,Z1307⟩,⟨Z2146,(R Z6838 u89 89),Z2146,Z2146⟩,⟨(R Z3258 u111 111),(R Z7246 u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4286 u84 84),(R Z7773 u122 122),(R Z507 u66 66)⟩,⟨Z1486,Z5432,Z1486,Z1486⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z6951 u82 82),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3463,(R (R Z7350 u89 89) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z676,Z4482,Z676,Z676⟩,⟨(R u96 Z1650 96),(R Z6365 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2776,Z7060,Z2776,Z2776⟩,⟨Z3666,(R (R Z7495 u82 82) u83 83),Z3666,Z3666⟩⟩,⟨⟨Z1045,Z4672,Z1045,Z1045⟩,⟨Z1956,(R Z6757 u105 105),Z1956,Z1956⟩,⟨(R u57 Z3002 57),(R Z7145 u105 105),(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨Z3878,(R (R Z7582 u83 83) u89 89),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R Z7589 u83 83),(R u1 Z4 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4690,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1966,(R Z6765 u82 82),Z1966,Z1966⟩,⟨(R u57 Z3011 57),(R Z7154 u105 105),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z308,Z4138,(R (R Z7685 u85 85) u122 122),Z308⟩,⟨Z1316,Z5060,Z1316,Z1316⟩,⟨Z2159,Z6843,Z2159,Z2159⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7252,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z519,(R Z4302 u84 84),(R Z7780 u105 105),Z519⟩,⟨(R (R Z1513 u85 85) u89 89),Z5491,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R Z6957 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3489,(R Z7355 u105 105),Z3489,Z3489⟩⟩,⟨⟨Z697,Z4502,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6413 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2785 u114 114),(R Z7069 u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3677,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4010 u100 100),(R (R (R Z7615 u83 83) u105 105) u122 122),(R u1 Z90 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4738,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2002,(R Z6790 u122 122),Z2002,Z2002⟩,⟨Z3086,Z7178,Z3086,Z3086⟩⟩,⟨⟨Z353,Z4186,(R Z7704 u89 89),Z353⟩,⟨Z1372,(R Z5194 u84 84),Z1372,Z1372⟩,⟨Z2223,(R (R Z6866 u105 105) u122 122),Z2223,Z2223⟩,⟨Z3327,(R Z7280 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z563 u67 67),Z4346,(R Z7819 u105 105),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),(R Z5985 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2456 48),(R Z6983 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3517,Z7386,Z3517,Z3517⟩⟩,⟨⟨Z748,Z4542,Z748,Z748⟩,⟨Z1783,(R Z6557 u122 122),Z1783,Z1783⟩,⟨(R Z2835 u115 115),(R (R Z7092 u82 82) u122 122),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3739,(R (R Z7521 u82 82) u89 89),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4056,(R (R Z7638 u85 85) u89 89),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R (R Z1196 u83 83) u85 85),(R Z4785 u84 84),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2030,(R Z6810 u83 83),Z2030,Z2030⟩,⟨Z3135,(R (R Z7208 u82 82) u105 105),Z3135,Z3135⟩⟩,⟨⟨Z398,Z4222,(R Z7721 u89 89),Z398⟩,⟨Z1413,Z5226,Z1413,Z1413⟩,⟨(R u48 Z2255 48),Z6896,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3393,(R (R Z7313 u82 82) u105 105),Z3393,Z3393⟩⟩,⟨⟨Z611,Z4398,Z611,Z611⟩,⟨(R u32 Z1578 32),(R Z6127 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2646,Z7011,Z2646,Z2646⟩,⟨Z3595,(R (R Z7423 u85 85) u89 89),Z3595,Z3595⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4586 u100 100),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1844,Z6721,Z1844,Z1844⟩,⟨Z2876,(R (R Z7111 u85 85) u105 105),Z2876,Z2876⟩,⟨Z3820,(R Z7542 u82 82),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z258,Z4090,(R (R Z7660 u85 85) u105 105),Z258⟩,⟨(R u96 Z1235 96),Z4922,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R Z6827 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3208 u110 110),(R Z7234 u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z483 u9 9),(R Z4262 u84 84),(R Z7745 u122 122),(R Z483 u9 9)⟩,⟨(R u96 Z1458 96),(R Z5331 u84 84),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R Z6925 u105 105),Z2312,Z2312⟩,⟨Z3445,(R (R Z7336 u85 85) u105 105),Z3445,Z3445⟩⟩,⟨⟨Z650,Z4444,Z650,Z650⟩,⟨(R u32 Z1627 32),(R Z6241 u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2734,Z7043,Z2734,Z2734⟩,⟨Z3644,(R Z7454 u105 105),Z3644,Z3644⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4634,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1931,(R Z6745 u122 122),Z1931,Z1931⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7127 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,⟨Z3861,(R Z7562 u82 82),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3974,(R (R Z7594 u83 83) u122 122),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨(R Z1974 u110 110),Z6769,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3031,Z7159,Z3031,Z3031⟩⟩,⟨⟨Z321,Z4148,(R Z7691 u89 89),Z321⟩,⟨Z1325,Z5066,Z1325,Z1325⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z6851,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7261,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z533 u9 9),Z4318,Z7785,(R Z533 u9 9)⟩,⟨Z1519,Z5602,Z1519,Z1519⟩,⟨(R u48 Z2363 48),(R Z6965 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R Z7363 u105 105),Z3496,Z3496⟩⟩,⟨⟨Z714,(R Z4516 u100 100),Z714,Z714⟩,⟨Z1727,(R (R Z6449 u85 85) u89 89),Z1727,Z1727⟩,⟨Z2796,Z7074,Z2796,Z2796⟩,⟨Z3701,(R (R Z7508 u82 82) u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4018,(R Z7621 u83 83),(R u1 Z100 1)⟩,⟨Z1154,Z4762,Z1154,Z1154⟩,⟨Z2009,(R Z6796 u82 82),Z2009,Z2009⟩,⟨(R Z3099 u122 122),(R Z7185 u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z377,Z4196,(R Z7708 u89 89),Z377⟩,⟨Z1376,(R Z5200 u84 84),Z1376,Z1376⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z6871 u122 122),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3337,(R Z7287 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z586,Z4362,(R Z7828 u105 105),Z586⟩,⟨(R u96 Z1557 96),Z6029,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2464 48),(R Z6987 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3525,Z7397,Z3525,Z3525⟩⟩,⟨⟨Z764,(R Z4554 u100 100),Z764,Z764⟩,⟨(R (R Z1812 u100 100) u115 115),Z6613,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2840,(R Z7098 u83 83),Z2840,Z2840⟩,⟨Z3760,(R Z7526 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z4066,(R (R Z7642 u85 85) u89 89),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨Z1201,Z4906,Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R Z6814 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3153 u121 121),(R (R Z7212 u82 82) u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z404,Z4232,(R (R Z7727 u89 89) u122 122),Z404⟩,⟨(R u32 Z1420 32),Z5236,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),Z6901,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3399,(R Z7318 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z616,Z4414,Z616,Z616⟩,⟨(R u32 Z1582 32),(R Z6141 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7019 u105 105) u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3616,(R Z7434 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z900,Z4596,Z900,Z900⟩,⟨(R Z1893 u33 33),Z6732,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2885,(R (R Z7115 u85 85) u122 122),Z2885,Z2885⟩,⟨Z3825,(R (R Z7548 u82 82) u105 105),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z267,Z4102,(R (R Z7664 u85 85) u122 122),Z267⟩,⟨(R u96 Z1247 96),(R Z4938 u84 84),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u57 Z2089 57),(R Z6831 u89 89),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3233,(R Z7239 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z489,(R Z4270 u84 84),(R Z7752 u105 105),Z489⟩,⟨Z1474,(R (R Z5374 u84 84) u100 100),Z1474,Z1474⟩,⟨Z2316,(R Z6934 u85 85),Z2316,Z2316⟩,⟨Z3452,(R Z7343 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z657,Z4454,Z657,Z657⟩,⟨(R u32 Z1639 32),Z6269,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2754,Z7053,Z2754,Z2754⟩,⟨Z3654,(R Z7470 u105 105),Z3654,Z3654⟩⟩,⟨⟨Z993,Z4650,Z993,Z993⟩,⟨Z1943,Z6749,Z1943,Z1943⟩,⟨(R u57 Z2952 57),Z7133,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3866,(R (R Z7570 u83 83) u85 85),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3984,(R Z7599 u83 83),(R u1 Z39 1)⟩,⟨Z1119,Z4718,Z1119,Z1119⟩,⟨Z1978,Z6773,Z1978,Z1978⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7167 u122 122),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z334,Z4162,(R Z7695 u89 89),Z334⟩,⟨(R (R Z1354 u82 82) u89 89),Z5071,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2189,(R Z6856 u105 105),Z2189,Z2189⟩,⟨Z3317,Z7268,Z3317,Z3317⟩⟩,⟨⟨Z544,Z4328,(R Z7799 u105 105),Z544⟩,⟨(R u32 Z1523 32),(R Z5757 u100 100),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),(R Z6972 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,Z7369,Z3503,Z3503⟩⟩,⟨⟨(R Z721 u110 110),Z4524,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6505 u89 89) u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2812 u51 51),(R (R Z7082 u82 82) u83 83),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3710,(R (R Z7513 u82 82) u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R (R Z7630 u83 83) u122 122),(R u1 Z104 1)⟩,⟨Z1161,Z4771,Z1161,Z1161⟩,⟨Z2016,(R Z6800 u82 82),Z2016,Z2016⟩,⟨(R Z3104 u122 122),Z7192,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z382,Z4204,(R (R Z7712 u89 89) u105 105),Z382⟩,⟨Z1396,(R Z5212 u100 100),Z1396,Z1396⟩,⟨(R (R Z2241 u105 105) u111 111),Z6879,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3357,(R Z7294 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z591,Z4374,(R Z7834 u122 122),Z591⟩,⟨(R u96 Z1561 96),Z6065,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2481 112),(R Z6991 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R Z7403 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R Z775 u111 111),(R Z4564 u100 100),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1820,(R (R Z6644 u105 105) u122 122),Z1820,Z1820⟩,⟨Z2864,(R Z7103 u83 83),Z2864,Z2864⟩,⟨Z3764,(R (R Z7532 u82 82) u105 105),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4074,(R Z7648 u85 85),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),(R Z4911 u100 100),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3180,(R Z7221 u83 83),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z443 65),Z4242,(R (R Z7731 u89 89) u122 122),(R u65 Z443 65)⟩,⟨(R u32 Z1430 32),Z5242,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),(R Z6905 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3427,(R (R Z7325 u83 83) u105 105),Z3427,Z3427⟩⟩,⟨⟨Z622,Z4426,Z622,Z622⟩,⟨(R u96 Z1602 96),(R Z6159 u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R (R Z2677 u84 84) u100 100) u114 114) u115 115),Z7025,(R (R (R (R Z2677 u84 84) u100 100) u114 114) u115 115),(R (R (R (R Z2677 u84 84) u100 100) u114 114) u115 115)⟩,⟨Z3620,(R Z7438 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z941,Z4606,Z941,Z941⟩,⟨Z1899,(R Z6736 u85 85),Z1899,Z1899⟩,⟨Z2891,(R Z7119 u89 89),Z2891,Z2891⟩,⟨Z3829,(R Z7552 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z289,Z4118,(R (R Z7671 u85 85) u105 105),Z289⟩,⟨(R u57 Z1261 57),(R Z4946 u84 84),(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2141,(R Z6835 u89 89),Z2141,Z2141⟩,⟨Z3248,(R Z7243 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z501,(R Z4278 u84 84),(R Z7769 u105 105),Z501⟩,⟨Z1483,(R Z5398 u84 84),Z1483,Z1483⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R Z6948 u82 82) u89 89),(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,⟨Z3458,(R Z7347 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R Z669 u69 69),Z4470,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1645 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2762,(R Z7057 u89 89),Z2762,Z2762⟩,⟨Z3661,(R Z7486 u122 122),Z3661,Z3661⟩⟩,⟨⟨Z1014,Z4662,Z1014,Z1014⟩,⟨Z1951,(R Z6753 u89 89),Z1951,Z1951⟩,⟨Z2962,Z7139,Z2962,Z2962⟩,⟨Z3875,(R (R Z7579 u83 83) u89 89),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3998,(R (R Z7605 u83 83) u105 105),(R u1 Z43 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4733,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1993,Z6778,Z1993,Z1993⟩,⟨Z3066,Z7173,Z3066,Z3066⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4172,(R Z7700 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1360,(R Z5150 u100 100),Z1360,Z1360⟩,⟨Z2206,(R Z6860 u122 122),Z2206,Z2206⟩,⟨Z3322,(R Z7274 u105 105),Z3322,Z3322⟩⟩,⟨⟨Z557,Z4336,Z7803,Z557⟩,⟨(R u32 Z1533 32),Z5955,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2408 48),(R Z6977 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3509,(R Z7378 u105 105),Z3509,Z3509⟩⟩,⟨⟨Z738,Z4532,Z738,Z738⟩,⟨Z1765,(R (R Z6522 u89 89) u122 122),Z1765,Z1765⟩,⟨Z2822,(R Z7087 u82 82),Z2822,Z2822⟩,⟨Z3724,(R (R Z7517 u82 82) u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z160,Z4046,(R (R Z7634 u85 85) u89 89),Z160⟩,⟨Z1167,Z4777,Z1167,Z1167⟩,⟨(R Z2025 u111 111),(R Z6805 u82 82),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3115,(R (R Z7203 u82 82) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z389,(R Z4214 u100 100),(R (R Z7716 u89 89) u105 105),Z389⟩,⟨(R Z1409 u89 89),Z5217,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2248 48),(R Z6888 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3384,(R (R Z7307 u82 82) u83 83),Z3384,Z3384⟩⟩,⟨⟨Z600,Z4390,(R Z7843 u122 122),Z600⟩,⟨(R u32 Z1574 32),Z6111,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2520 113),Z6999,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3577,(R Z7410 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4572 u100 100),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1834,Z6715,Z1834,Z1834⟩,⟨Z2869,(R (R Z7107 u85 85) u89 89),Z2869,Z2869⟩,⟨Z3810,(R (R Z7536 u82 82) u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4082 u100 100),(R Z7655 u85 85),(R u1 Z212 1)⟩,⟨(R u32 Z1218 32),Z4918,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6822 u85 85) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3193,(R Z7226 u83 83),Z3193,Z3193⟩⟩,⟨⟨Z472,(R Z4254 u84 84),(R Z7738 u122 122),Z472⟩,⟨(R u96 Z1445 96),Z5261,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2300,(R Z6914 u122 122),Z2300,Z2300⟩,⟨Z3434,(R Z7330 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R Z640 u9 9),Z4434,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1606 96),(R Z6205 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2713 113),Z7030,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3637,(R Z7442 u89 89),Z3637,Z3637⟩⟩,⟨⟨(R Z957 u17 17),Z4620,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1924,Z6740,Z1924,Z1924⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7123 u89 89),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,⟨Z3854,(R Z7557 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4126 u84 84),(R Z7676 u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1309,(R Z5014 u100 100),Z1309,Z1309⟩,⟨Z2150,Z6839,Z2150,Z2150⟩,⟨Z3259,(R Z7247 u89 89),Z3259,Z3259⟩⟩,⟨⟨(R Z509 u66 66),(R Z4288 u84 84),Z7774,(R Z509 u66 66)⟩,⟨Z1489,Z5436,Z1489,Z1489⟩,⟨(R u48 Z2349 48),(R Z6953 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3464,(R Z7351 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z692,Z4486,Z692,Z692⟩,⟨(R u96 Z1652 96),(R Z6377 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2780,(R Z7061 u105 105),Z2780,Z2780⟩,⟨Z3668,(R (R Z7496 u82 82) u83 83),Z3668,Z3668⟩⟩,⟨⟨Z1050,Z4674,Z1050,Z1050⟩,⟨Z1957,Z6758,Z1957,Z1957⟩,⟨(R u57 Z3003 57),Z7146,(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨Z3879,(R (R Z7584 u83 83) u89 89),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3884,(R (R Z7590 u83 83) u105 105),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨Z1969,(R Z6766 u83 83),Z1969,Z1969⟩,⟨(R u57 Z3012 57),(R (R Z7155 u105 105) u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z309,Z4140,(R Z7688 u89 89),Z309⟩,⟨Z1317,(R Z5063 u100 100),Z1317,Z1317⟩,⟨Z2162,Z6844,Z2162,Z2162⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7253,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z522,(R Z4306 u84 84),Z7782,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),Z5492,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R Z6958 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,Z7356,Z3491,Z3491⟩⟩,⟨⟨Z702,Z4506,Z702,Z702⟩,⟨Z1712,(R Z6425 u83 83),Z1712,Z1712⟩,⟨(R Z2786 u114 114),(R Z7070 u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3680,(R (R Z7503 u82 82) u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u100 100),(R (R Z7616 u83 83) u105 105),(R u1 Z91 1)⟩,⟨Z1148,Z4740,Z1148,Z1148⟩,⟨Z2004,(R (R Z6793 u82 82) u83 83),Z2004,Z2004⟩,⟨Z3087,Z7179,Z3087,Z3087⟩⟩,⟨⟨Z354,(R Z4190 u84 84),(R (R Z7705 u89 89) u105 105),Z354⟩,⟨Z1373,(R Z5196 u84 84),Z1373,Z1373⟩,⟨Z2224,(R Z6867 u105 105),Z2224,Z2224⟩,⟨Z3328,Z7281,Z3328,Z3328⟩⟩,⟨⟨(R Z564 u67 67),Z4350,(R (R Z7820 u105 105) u122 122),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),(R Z5987 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2457 48),(R Z6984 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3519,Z7393,Z3519,Z3519⟩⟩,⟨⟨Z749,Z4546,Z749,Z749⟩,⟨(R (R Z1788 u33 33) u51 51),Z6577,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R Z2836 u115 115),(R Z7093 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3756,(R Z7523 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z4058 u84 84),(R (R Z7639 u85 85) u89 89),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z4791 u84 84),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z6811 u83 83) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3141,(R Z7209 u82 82),Z3141,Z3141⟩⟩,⟨⟨Z400,Z4226,(R Z7723 u89 89),Z400⟩,⟨(R u32 Z1414 32),Z5228,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),Z6897,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,(R Z7314 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z612,Z4402,Z612,Z612⟩,⟨(R u32 Z1579 32),Z6129,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2647,(R Z7016 u105 105),Z2647,Z2647⟩,⟨Z3613,(R Z7425 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4588 u100 100),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,Z6725,Z1871,Z1871⟩,⟨Z2878,(R Z7112 u85 85),Z2878,Z2878⟩,⟨Z3821,(R (R Z7543 u82 82) u122 122),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z261,Z4094,(R Z7661 u85 85),Z261⟩,⟨(R u96 Z1236 96),Z4923,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2079 u100 100),(R Z6828 u85 85),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3210 u110 110) u122 122),(R (R Z7235 u85 85) u122 122),(R (R Z3210 u110 110) u122 122),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨(R Z484 u9 9),(R Z4264 u84 84),(R Z7749 u105 105),(R Z484 u9 9)⟩,⟨(R Z1463 u84 84),(R Z5332 u84 84),(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨Z2313,Z6927,Z2313,Z2313⟩,⟨Z3446,(R Z7339 u85 85),Z3446,Z3446⟩⟩,⟨⟨Z651,Z4446,Z651,Z651⟩,⟨(R u32 Z1630 32),Z6253,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2748,(R Z7046 u105 105),Z2748,Z2748⟩,⟨Z3645,Z7455,Z3645,Z3645⟩⟩,⟨⟨Z990,Z4638,Z990,Z990⟩,⟨Z1934,Z6746,Z1934,Z1934⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7129,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,⟨Z3862,(R (R Z7564 u82 82) u122 122),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3976,(R Z7595 u83 83),(R u1 Z36 1)⟩,⟨Z1102,Z4706,Z1102,Z1102⟩,⟨(R Z1975 u110 110),Z6770,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3032,(R Z7160 u122 122),Z3032,Z3032⟩⟩,⟨⟨Z322,(R Z4150 u100 100),(R Z7692 u89 89),Z322⟩,⟨Z1327,Z5067,Z1327,Z1327⟩,⟨(R (R Z2186 u105 105) u122 122),Z6852,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7262 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z534 u9 9),Z4320,Z7787,(R Z534 u9 9)⟩,⟨(R u32 Z1520 32),Z5603,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R Z6966 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3498,Z7364,Z3498,Z3498⟩⟩,⟨⟨Z718,Z4518,Z718,Z718⟩,⟨Z1730,(R (R Z6451 u85 85) u89 89),Z1730,Z1730⟩,⟨Z2797,(R Z7075 u105 105),Z2797,Z2797⟩,⟨Z3703,(R (R (R Z7509 u82 82) u85 85) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4022,(R Z7623 u83 83),(R u1 Z101 1)⟩,⟨Z1155,(R Z4768 u84 84),Z1155,Z1155⟩,⟨Z2010,(R Z6797 u82 82),Z2010,Z2010⟩,⟨(R Z3100 u122 122),Z7186,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z378,Z4198,(R (R Z7709 u89 89) u122 122),Z378⟩,⟨Z1377,(R Z5202 u84 84),Z1377,Z1377⟩,⟨(R (R Z2237 u105 105) u111 111),Z6872,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3339,Z7288,Z3339,Z3339⟩⟩,⟨⟨Z587,Z4366,(R (R Z7830 u105 105) u122 122),Z587⟩,⟨(R u96 Z1558 96),Z6035,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2467 48),(R Z6988 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3531,(R (R Z7398 u82 82) u83 83),Z3531,Z3531⟩⟩,⟨⟨(R Z772 u111 111),(R Z4556 u100 100),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z6629 u105 105),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2841,(R Z7099 u83 83),Z2841,Z2841⟩,⟨Z3761,(R Z7527 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4068,(R Z7644 u85 85),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z4907,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),(R (R Z6815 u83 83) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3156 u121 121),(R (R Z7216 u83 83) u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z405,Z4234,(R Z7728 u89 89),Z405⟩,⟨(R u32 Z1424 32),(R Z5237 u100 100),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),Z6902,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3417,(R (R Z7321 u83 83) u89 89),Z3417,Z3417⟩⟩,⟨⟨Z617,Z4418,Z617,Z617⟩,⟨(R u96 Z1599 96),Z6145,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7020 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3617,(R Z7435 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4598,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6733,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2887,(R Z7116 u85 85),Z2887,Z2887⟩,⟨Z3826,(R (R (R Z7549 u82 82) u105 105) u122 122),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z272,Z4106,(R (R Z7668 u85 85) u105 105),Z272⟩,⟨(R Z1250 u84 84),(R Z4940 u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z6832 u89 89) u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3234,(R Z7240 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z491,(R Z4272 u84 84),Z7754,Z491⟩,⟨Z1475,(R (R Z5376 u84 84) u100 100),Z1475,Z1475⟩,⟨Z2318,(R Z6935 u89 89),Z2318,Z2318⟩,⟨Z3454,(R Z7344 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z660,Z4458,Z660,Z660⟩,⟨(R u32 Z1642 32),Z6285,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7054 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3656,(R (R Z7471 u105 105) u122 122),Z3656,Z3656⟩⟩,⟨⟨Z996,Z4652,Z996,Z996⟩,⟨Z1946,(R Z6750 u82 82),Z1946,Z1946⟩,⟨(R u57 Z2953 57),(R Z7134 u122 122),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3868,(R (R (R Z7571 u83 83) u85 85) u105 105),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3986 u84 84),(R Z7601 u83 83),(R u1 Z40 1)⟩,⟨Z1121,Z4722,Z1121,Z1121⟩,⟨Z1988,Z6775,Z1988,Z1988⟩,⟨(R (R Z3047 u115 115) u121 121),Z7168,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z335,Z4164,(R Z7697 u89 89),Z335⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5072,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2203,Z6857,Z2203,Z2203⟩,⟨Z3319,(R Z7269 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z545,(R Z4330 u100 100),(R (R Z7800 u105 105) u122 122),Z545⟩,⟨(R u32 Z1530 32),(R Z5759 u100 100),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2405 48),(R Z6973 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R Z7370 u105 105),Z3505,Z3505⟩⟩,⟨⟨(R Z723 u110 110),Z4526,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R Z6506 u89 89) u105 105),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7083 u82 82) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3715,(R (R Z7514 u82 82) u89 89),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4034,(R (R Z7631 u83 83) u122 122),Z141⟩,⟨Z1163,Z4773,Z1163,Z1163⟩,⟨Z2019,(R Z6802 u82 82),Z2019,Z2019⟩,⟨Z3105,(R Z7195 u105 105),Z3105,Z3105⟩⟩,⟨⟨Z383,Z4206,(R (R Z7713 u89 89) u105 105),Z383⟩,⟨Z1405,Z5213,Z1405,Z1405⟩,⟨Z2242,Z6880,Z2242,Z2242⟩,⟨Z3359,(R Z7296 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z593,Z4378,(R Z7837 u122 122),Z593⟩,⟨Z1570,(R Z6073 u105 105),Z1570,Z1570⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6994 u105 105),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3560,(R (R Z7404 u82 82) u105 105),Z3560,Z3560⟩⟩,⟨⟨Z777,(R Z4566 u100 100),Z777,Z777⟩,⟨Z1821,Z6665,Z1821,Z1821⟩,⟨Z2865,(R (R Z7104 u83 83) u122 122),Z2865,Z2865⟩,⟨Z3793,(R Z7533 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4076,(R (R Z7649 u85 85) u122 122),(R u1 Z206 1)⟩,⟨(R u32 Z1212 32),Z4913,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R Z6819 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3181,(R Z7223 u83 83),Z3181,Z3181⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4246,(R Z7732 u89 89),(R (R Z455 u89 89) u105 105)⟩,⟨(R u32 Z1431 32),(R Z5248 u100 100),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),(R Z6906 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3428,(R Z7326 u83 83),Z3428,Z3428⟩⟩,⟨⟨Z628,Z4428,Z628,Z628⟩,⟨(R u96 Z1603 96),(R Z6177 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R (R Z2678 u84 84) u100 100) u114 114) u115 115),Z7027,(R (R (R (R Z2678 u84 84) u100 100) u114 114) u115 115),(R (R (R (R Z2678 u84 84) u100 100) u114 114) u115 115)⟩,⟨Z3632,(R Z7439 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z942,Z4610,Z942,Z942⟩,⟨(R Z1920 u69 69),(R Z6737 u89 89),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2892,(R Z7120 u89 89),Z2892,Z2892⟩,⟨Z3830,(R Z7553 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z293,Z4120,(R Z7673 u85 85),Z293⟩,⟨(R u57 Z1267 57),Z4979,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2144,(R (R Z6836 u89 89) u122 122),Z2144,Z2144⟩,⟨Z3250,(R Z7244 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z504,(R Z4280 u84 84),Z7770,Z504⟩,⟨Z1484,(R Z5416 u84 84),Z1484,Z1484⟩,⟨(R (R (R Z2343 u105 105) u110 110) u111 111),(R Z6949 u82 82),(R (R (R Z2343 u105 105) u110 110) u111 111),(R (R (R Z2343 u105 105) u110 110) u111 111)⟩,⟨Z3460,(R Z7348 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z670 u69 69),(R Z4474 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1648 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2774,Z7058,Z2774,Z2774⟩,⟨Z3663,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3663,Z3663⟩⟩,⟨⟨Z1015,Z4666,Z1015,Z1015⟩,⟨Z1953,Z6754,Z1953,Z1953⟩,⟨Z2965,Z7141,Z2965,Z2965⟩,⟨Z3876,(R (R Z7580 u83 83) u89 89),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4002,(R Z7607 u83 83),(R u1 Z44 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4734,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1996,(R Z6779 u82 82),Z1996,Z1996⟩,⟨Z3075,(R Z7174 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4174,(R Z7701 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨Z1362,Z5158,Z1362,Z1362⟩,⟨Z2209,(R Z6863 u105 105),Z2209,Z2209⟩,⟨Z3323,(R (R Z7275 u105 105) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R Z559 u67 67),Z4338,Z7804,(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),Z5963,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),(R Z6978 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,(R Z7379 u105 105),Z3510,Z3510⟩⟩,⟨⟨Z745,Z4534,Z745,Z745⟩,⟨Z1770,(R (R Z6524 u89 89) u122 122),Z1770,Z1770⟩,⟨Z2823,(R Z7089 u82 82),Z2823,Z2823⟩,⟨Z3733,(R (R Z7518 u82 82) u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z161,Z4050,(R (R Z7635 u85 85) u89 89),Z161⟩,⟨Z1172,Z4778,Z1172,Z1172⟩,⟨(R Z2027 u111 111),(R (R Z6807 u83 83) u89 89),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3117 57),(R (R Z7204 u82 82) u89 89),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z391,(R Z4216 u100 100),(R (R Z7717 u89 89) u105 105),Z391⟩,⟨(R (R Z1410 u83 83) u89 89),Z5222,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6889 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3385,(R (R Z7308 u82 82) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z601,Z4392,(R Z7850 u122 122),Z601⟩,⟨(R u32 Z1575 32),(R Z6113 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7004,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3578,(R (R Z7412 u83 83) u89 89),Z3578,Z3578⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4574 u100 100),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1837,(R Z6717 u82 82),Z1837,Z1837⟩,⟨Z2870,(R Z7108 u85 85),Z2870,Z2870⟩,⟨Z3813,(R Z7537 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4084 u100 100),(R Z7656 u85 85),(R u1 Z213 1)⟩,⟨(R u32 Z1219 32),Z4919,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6823 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7227 u85 85) u89 89),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z473,(R Z4256 u84 84),Z7739,Z473⟩,⟨(R u96 Z1446 96),Z5266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2302,Z6915,Z2302,Z2302⟩,⟨Z3436,(R Z7331 u83 83),Z3436,Z3436⟩⟩,⟨⟨(R Z644 u9 9),Z4436,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1607 96),Z6209,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2718 113),(R Z7034 u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3639,(R Z7443 u89 89),Z3639,Z3639⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4622,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1925,Z6742,Z1925,Z1925⟩,⟨(R u57 (R u49 Z2902 49) 57),(R Z7124 u89 89),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩,⟨Z3858,(R (R Z7558 u82 82) u122 122),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4130,(R Z7678 u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1312,(R Z5057 u84 84),Z1312,Z1312⟩,⟨Z2151,Z6840,Z2151,Z2151⟩,⟨(R Z3260 u111 111),Z7248,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4290 u84 84),(R Z7776 u105 105),(R Z510 u66 66)⟩,⟨Z1490,Z5440,Z1490,Z1490⟩,⟨(R u48 Z2350 48),(R Z6954 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3465,(R Z7352 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z693,Z4490,Z693,Z693⟩,⟨(R u96 Z1658 96),(R Z6385 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2781 u114 114),Z7064,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3670,(R (R Z7497 u82 82) u83 83),Z3670,Z3670⟩⟩,⟨⟨(R Z1063 u17 17),Z4678,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1960,Z6760,Z1960,Z1960⟩,⟨Z3005,Z7147,Z3005,Z3005⟩,⟨Z3880,(R (R (R Z7585 u83 83) u89 89) u122 122),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7591 u83 83),(R u65 Z31 65)⟩,⟨Z1096,Z4694,Z1096,Z1096⟩,⟨(R Z1971 u110 110),(R Z6767 u85 85),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3015 57),(R Z7156 u105 105),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z310,Z4142,(R Z7689 u89 89),Z310⟩,⟨Z1321,Z5064,Z1321,Z1321⟩,⟨Z2177,(R Z6845 u122 122),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7254 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z529,(R Z4310 u84 84),Z7783,Z529⟩,⟨(R (R Z1517 u85 85) u89 89),Z5506,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,(R Z7359 u122 122),Z3493,Z3493⟩⟩,⟨⟨Z703,Z4510,Z703,Z703⟩,⟨Z1723,(R Z6429 u83 83),Z1723,Z1723⟩,⟨Z2787,(R Z7071 u89 89),Z2787,Z2787⟩,⟨Z3684,(R (R (R Z7505 u82 82) u85 85) u105 105),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R Z7618 u83 83),(R u1 Z92 1)⟩,⟨Z1149,(R Z4741 u100 100),Z1149,Z1149⟩,⟨Z2006,(R (R Z6794 u82 82) u85 85),Z2006,Z2006⟩,⟨Z3088,(R Z7181 u105 105),Z3088,Z3088⟩⟩,⟨⟨Z374,(R Z4192 u84 84),(R Z7706 u89 89),Z374⟩,⟨Z1374,(R Z5197 u84 84),Z1374,Z1374⟩,⟨Z2225,Z6869,Z2225,Z2225⟩,⟨Z3333,Z7283,Z3333,Z3333⟩⟩,⟨⟨Z565,Z4354,(R (R Z7824 u105 105) u122 122),Z565⟩,⟨(R u96 Z1549 96),Z6005,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2458 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3521,(R Z7395 u122 122),Z3521,Z3521⟩⟩,⟨⟨Z761,Z4550,Z761,Z761⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6601 u105 105),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R Z2838 u115 115),(R (R Z7096 u83 83) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3758,(R (R Z7524 u82 82) u105 105),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u84 84) u100 100),Z4062,(R (R (R Z7640 u85 85) u89 89) u122 122),(R (R (R (R Z190 u66 66) u67 67) u84 84) u100 100)⟩,⟨(R Z1198 u85 85),Z4804,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6812 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3147,(R Z7210 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z401,Z4228,(R (R Z7724 u89 89) u122 122),Z401⟩,⟨(R u32 Z1418 32),Z5233,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2260 48),(R Z6898 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R Z7316 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z613,Z4406,Z613,Z613⟩,⟨(R u32 Z1580 32),Z6131,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2648,(R Z7017 u105 105),Z2648,Z2648⟩,⟨Z3614,(R (R Z7427 u85 85) u105 105),Z3614,Z3614⟩⟩,⟨⟨Z894,Z4590,Z894,Z894⟩,⟨Z1873,Z6726,Z1873,Z1873⟩,⟨Z2879,(R Z7113 u85 85),Z2879,Z2879⟩,⟨Z3823,(R Z7545 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z262,Z4096,(R Z7662 u85 85),Z262⟩,⟨(R u96 Z1241 96),Z4924,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z6829 u89 89),Z2084,Z2084⟩,⟨Z3211,(R Z7236 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z486,(R Z4266 u84 84),(R Z7750 u105 105),Z486⟩,⟨Z1466,(R Z5335 u84 84),Z1466,Z1466⟩,⟨Z2314,Z6930,Z2314,Z2314⟩,⟨Z3449,(R (R Z7340 u85 85) u122 122),Z3449,Z3449⟩⟩,⟨⟨Z654,Z4448,Z654,Z654⟩,⟨(R u32 Z1634 32),Z6255,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2749,Z7049,Z2749,Z2749⟩,⟨Z3649,Z7460,Z3649,Z3649⟩⟩,⟨⟨Z991,Z4642,Z991,Z991⟩,⟨Z1936,Z6747,Z1936,Z1936⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7130 u105 105),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,⟨Z3863,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,(R Z7596 u83 83),(R u1 Z37 1)⟩,⟨Z1105,Z4710,Z1105,Z1105⟩,⟨(R Z1976 u110 110),Z6771,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3035,Z7161,Z3035,Z3035⟩⟩,⟨⟨Z323,Z4154,(R Z7693 u89 89),Z323⟩,⟨Z1328,Z5069,Z1328,Z1328⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z6853 u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7263,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z538 u9 9),Z4322,Z7792,(R Z538 u9 9)⟩,⟨(R u32 Z1521 32),Z5636,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),(R Z6967 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R Z7367 u122 122),Z3500,Z3500⟩⟩,⟨⟨(R Z719 u110 110),Z4520,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6481 u85 85) u122 122),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2807,Z7076,Z2807,Z2807⟩,⟨Z3706,(R (R Z7510 u82 82) u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R (R Z7627 u83 83) u122 122),(R u1 Z102 1)⟩,⟨Z1159,Z4769,Z1159,Z1159⟩,⟨Z2013,(R Z6798 u82 82),Z2013,Z2013⟩,⟨(R Z3101 u122 122),(R Z7190 u85 85),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z379,Z4200,(R Z7710 u89 89),Z379⟩,⟨Z1380,(R Z5203 u84 84),Z1380,Z1380⟩,⟨(R (R Z2238 u105 105) u111 111),Z6873,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3351,(R Z7290 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z588,Z4370,(R (R Z7831 u105 105) u122 122),Z588⟩,⟨(R u96 Z1559 96),(R Z6045 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2469 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3533,(R (R Z7399 u82 82) u85 85),Z3533,Z3533⟩⟩,⟨⟨(R Z773 u111 111),(R Z4558 u100 100),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R Z6641 u105 105) u122 122),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2861,(R (R Z7100 u83 83) u105 105),Z2861,Z2861⟩,⟨Z3762,(R (R Z7528 u82 82) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4070,(R (R Z7645 u85 85) u105 105),(R u1 Z200 1)⟩,⟨(R u32 Z1206 32),Z4908,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R Z6816 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3157 u121 121),(R Z7217 u83 83),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R Z7729 u89 89),(R u65 Z434 65)⟩,⟨(R u32 Z1425 32),Z5239,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),(R Z6903 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3420,(R Z7322 u83 83),Z3420,Z3420⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨(R u96 Z1600 96),Z6149,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),Z7022,(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3618,(R Z7436 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4600,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6734 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2888,(R Z7117 u85 85),Z2888,Z2888⟩,⟨Z3827,(R (R Z7550 u82 82) u105 105),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z287,Z4110,(R (R Z7669 u85 85) u105 105),Z287⟩,⟨Z1255,(R Z4944 u84 84),Z1255,Z1255⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6833 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3235,(R (R Z7241 u89 89) u105 105),Z3235,Z3235⟩⟩,⟨⟨Z497,(R (R Z4274 u84 84) u100 100),Z7755,Z497⟩,⟨Z1477,(R Z5383 u84 84),Z1477,Z1477⟩,⟨Z2319,Z6941,Z2319,Z2319⟩,⟨Z3455,(R Z7345 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R Z665 u69 69),Z4462,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1643 96),(R Z6293 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7055 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3658,(R Z7480 u122 122),Z3658,Z3658⟩⟩,⟨⟨Z999,Z4654,Z999,Z999⟩,⟨Z1948,(R Z6751 u83 83),Z1948,Z1948⟩,⟨Z2958,Z7135,Z2958,Z2958⟩,⟨Z3873,(R (R (R Z7575 u83 83) u85 85) u122 122),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3990,(R Z7603 u83 83),(R u1 Z41 1)⟩,⟨Z1137,Z4726,Z1137,Z1137⟩,⟨Z1989,(R Z6776 u122 122),Z1989,Z1989⟩,⟨(R (R Z3049 u115 115) u121 121),Z7169,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z336,Z4166,(R (R Z7698 u89 89) u105 105),Z336⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5116,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨Z2204,Z6858,Z2204,Z2204⟩,⟨Z3320,(R Z7272 u105 105),Z3320,Z3320⟩⟩,⟨⟨Z548,(R Z4332 u100 100),(R Z7801 u105 105),Z548⟩,⟨(R u32 Z1531 32),(R Z5764 u100 100),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2406 48),(R Z6974 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3506,Z7375,Z3506,Z3506⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z6507 u89 89) u105 105),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2816,(R (R Z7084 u82 82) u89 89),Z2816,Z2816⟩,⟨Z3716,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z158,Z4038,(R Z7632 u83 83),Z158⟩,⟨Z1164,(R Z4774 u100 100),Z1164,Z1164⟩,⟨Z2022,(R (R Z6803 u82 82) u122 122),Z2022,Z2022⟩,⟨Z3108,(R Z7199 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z385,Z4210,(R (R Z7714 u89 89) u105 105),Z385⟩,⟨(R (R Z1407 u83 83) u89 89),Z5215,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6881 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3372,(R Z7300 u105 105),Z3372,Z3372⟩⟩,⟨⟨Z594,(R Z4382 u100 100),Z7838,Z594⟩,⟨Z1572,(R Z6075 u105 105),Z1572,Z1572⟩,⟨(R u113 Z2516 113),Z6996,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7406 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4568 u100 100),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,⟨Z2866,(R Z7105 u83 83),Z2866,Z2866⟩,⟨Z3794,(R Z7534 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4078,(R Z7652 u85 85),(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z4916,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z6820 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3182,(R (R Z7224 u83 83) u122 122),Z3182,Z3182⟩⟩,⟨⟨Z459,Z4250,(R Z7734 u105 105),Z459⟩,⟨(R u32 Z1432 32),(R Z5258 u100 100),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2292 u100 100),(R Z6910 u105 105),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3432,(R Z7328 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z634,(R Z4430 u100 100),Z634,Z634⟩,⟨(R u96 Z1604 96),(R Z6181 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2708 113),(R Z7028 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,(R Z7440 u89 89),Z3633,Z3633⟩⟩,⟨⟨Z944,Z4614,Z944,Z944⟩,⟨(R Z1922 u69 69),Z6738,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z7121 u89 89) u105 105),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,⟨Z3831,(R (R Z7554 u82 82) u122 122),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4122,(R Z7674 u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4980,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2145,(R Z6837 u89 89),Z2145,Z2145⟩,⟨Z3252,(R (R Z7245 u89 89) u122 122),Z3252,Z3252⟩⟩,⟨⟨(R Z506 u66 66),(R Z4282 u84 84),Z7771,(R Z506 u66 66)⟩,⟨Z1485,(R Z5421 u100 100),Z1485,Z1485⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),(R Z6950 u82 82),(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,⟨Z3462,(R Z7349 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z671,Z4478,Z671,Z671⟩,⟨(R u96 Z1649 96),(R Z6361 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2775,Z7059,Z2775,Z2775⟩,⟨Z3665,(R (R Z7491 u82 82) u83 83),Z3665,Z3665⟩⟩,⟨⟨Z1044,Z4670,Z1044,Z1044⟩,⟨Z1954,Z6755,Z1954,Z1954⟩,⟨Z2999,Z7143,Z2999,Z2999⟩,⟨Z3877,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4006,(R Z7608 u83 83),(R u1 Z45 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4736,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1999,Z6784,Z1999,Z1999⟩,⟨Z3077,(R Z7175 u83 83),Z3077,Z3077⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4178,(R (R Z7702 u89 89) u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨Z1368,Z5163,Z1368,Z1368⟩,⟨Z2212,(R Z6864 u105 105),Z2212,Z2212⟩,⟨Z3325,(R Z7276 u105 105),Z3325,Z3325⟩⟩,⟨⟨(R Z560 u67 67),Z4342,Z7806,(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),(R Z5973 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R Z6981 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3514,(R (R Z7380 u105 105) u122 122),Z3514,Z3514⟩⟩,⟨⟨Z746,Z4536,Z746,Z746⟩,⟨Z1772,Z6533,Z1772,Z1772⟩,⟨Z2833,(R Z7090 u82 82),Z2833,Z2833⟩,⟨Z3735,(R (R (R Z7519 u82 82) u89 89) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z164,Z4052,(R (R (R Z7636 u85 85) u89 89) u105 105),Z164⟩,⟨Z1184,Z4779,Z1184,Z1184⟩,⟨(R Z2028 u111 111),(R Z6808 u83 83),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3121,(R Z7205 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z392,Z4218,(R Z7719 u89 89),Z392⟩,⟨(R Z1411 u83 83),Z5224,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2253 48),(R Z6890 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3388,(R (R Z7309 u82 82) u89 89),Z3388,Z3388⟩⟩,⟨⟨Z606,Z4394,Z7851,Z606⟩,⟨(R u32 Z1576 32),(R Z6115 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2628,(R Z7006 u122 122),Z2628,Z2628⟩,⟨Z3589,(R (R Z7416 u83 83) u105 105),Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4578 u100 100),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1840,(R Z6718 u83 83),Z1840,Z1840⟩,⟨Z2872,(R Z7109 u85 85),Z2872,Z2872⟩,⟨Z3816,(R (R Z7539 u82 82) u105 105),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z247,Z4086,(R (R Z7657 u85 85) u122 122),Z247⟩,⟨(R u32 Z1221 32),Z4920,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z6825 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3206 u122 122),(R Z7228 u85 85),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z475,(R Z4258 u84 84),(R Z7741 u105 105),Z475⟩,⟨(R u96 Z1451 96),(R Z5271 u100 100),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2304,(R Z6921 u89 89),Z2304,Z2304⟩,⟨Z3437,(R (R Z7332 u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z647,Z4438,Z647,Z647⟩,⟨(R u96 Z1608 96),(R Z6221 u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2719 113),(R Z7041 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3641,(R Z7446 u105 105),Z3641,Z3641⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4626,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1929,Z6743,Z1929,Z1929⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z7125 u89 89) u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,⟨Z3859,(R Z7560 u82 82),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4134,(R Z7681 u85 85),(R Z299 u66 66)⟩,⟨Z1314,Z5058,Z1314,Z1314⟩,⟨Z2153,(R Z6841 u105 105),Z2153,Z2153⟩,⟨(R Z3261 u111 111),(R Z7250 u105 105),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z512,(R Z4294 u84 84),(R Z7778 u105 105),Z512⟩,⟨Z1502,Z5441,Z1502,Z1502⟩,⟨(R u48 Z2351 48),(R Z6955 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3467,Z7353,Z3467,Z3467⟩⟩,⟨⟨Z694,Z4494,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6389 u82 82) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2782 u114 114),Z7066,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3672,(R (R (R Z7498 u82 82) u83 83) u122 122),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4682,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1962,(R Z6761 u122 122),Z1962,Z1962⟩,⟨Z3006,Z7148,Z3006,Z3006⟩,⟨Z3881,(R (R Z7586 u83 83) u89 89),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38655 ok38655)
