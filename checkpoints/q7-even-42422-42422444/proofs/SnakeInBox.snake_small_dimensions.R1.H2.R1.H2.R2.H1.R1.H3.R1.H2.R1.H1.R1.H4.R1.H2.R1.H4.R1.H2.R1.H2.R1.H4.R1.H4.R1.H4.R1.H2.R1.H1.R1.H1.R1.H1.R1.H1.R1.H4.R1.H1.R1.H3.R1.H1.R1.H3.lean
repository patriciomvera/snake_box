import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30706 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3473751) (lf 548875) (lf 548875)) (node (lf 3154485259) (lf 8043618171436002656284) (lf 3154485259) (lf 3154485259)) (node (lf 12322848423588720590862) (lf 108864805544006) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654017433774) (lf 1107994367903711252) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 8855337969871575646252) (lf 103366442524836) (lf 103366442524836)) (node (lf 1098997070630109380) (lf 1044909887320375304) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360920) (lf 1044942876025094170) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963870386017198226) (lf 963865983540813870) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107381) (lf 9371927891819419615318) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844703002650) (lf 1107962482066341900) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3219847) (lf 1099005860212703282) (lf 3219847) (lf 3219847))) (node (node (lf 52228882882575) (lf 9372026932528314974224) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 141297579147284) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 1071934784022134798) (lf 2105567) (lf 2105567)) (lf 3408159))) (node (node (node (lf 1188989886728896521) (lf 3309923) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318390243469) (lf 9372080982320913285148) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 141304022990970) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023635) (lf 7305604289999667413014) (lf 2023635) (lf 2023635))) (node (node (lf 9346855575561) (lf 981863889644314640) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287310998) (lf 9372026949020989390894) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 9002956938666584981512) (lf 135804250415315) (lf 135804250415315)) (node (lf 13946306041455445885018) (lf 9076870025646728658970) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 32437673631771) (lf 954865381221621818) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 141296371138568) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 8781596011980690964492) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 1108000970208362578) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104918) (lf 6715425574329711493144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098593320968) (lf 141303753916436) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528037642281) (lf 8560235084195285319694) (lf 66528037642281) (lf 66528037642281)) (lf 3326251))) (node (node (node (lf 900812294652559497) (lf 3506545) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16040583343) (lf 7600896314765679738910) (lf 16040583343) (lf 16040583343)) (node (lf 14027432137) (lf 1157562559563251828) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 1071964473520930838) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10403111059) (lf 783712101566103580) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 9371909859828724056118) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 9076437672385918910476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 1098986072224727076) (lf 16980599005) (lf 16980599005))) (node (node (lf 120407194820755) (lf 981902372551442499) (lf 120407194820755) (lf 120407194820755)) (node (lf 499761) (lf 725162012774154252) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 1107963581577723918) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 8781695123058330501190) (lf 3440913) (lf 3440913))) (node (node (lf 160532187643941) (lf 7600770212876601507868) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560262138234951729288) (lf 88521021210650) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255299691) (lf 945838390622994452) (lf 8255299691) (lf 8255299691)) (lf 3473729))) (node (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 9298140884738121613342) (lf 16174686381) (lf 16174686381)) (node (lf 120410953375891) (lf 107761266491400) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672215) (lf 738675004639838234) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252030385236410391) (lf 981871586225709086) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451705696443) (lf 9298140900131284402234) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 9002704739286475030540) (lf 16711885013) (lf 16711885013)) (node (lf 140203773386943) (lf 108864805060658) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85837127663781805736280076) (lf 7895909104260166680592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 1157560353560641548) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 7305604285601620901902) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 9224480053213180903534) (lf 3424537) (lf 3424537))) (node (node (lf 57727112224777) (lf 8043564128240474112028) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 1157552658589745188) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574767) (lf 13153746964) (lf 69826572574767) (lf 69826572574767)) (lf 3457357)))) (node (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 7181017099) (lf 9371783744745506291740) (lf 7181017099) (lf 7181017099)) (node (lf 16040730831) (lf 115461875310674) (lf 16040730831) (lf 16040730831)) (node (lf 111225898279995991730552880) (lf 1098993765584617492) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9961593097067841052682) (lf 702640711203520528) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134153036538020) (lf 9371756733043346669614) (lf 134153036538020) (lf 134153036538020)) (node (lf 48934106587207) (lf 891820487486259208) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 1126007669317910554) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 13745439023113) (lf 837768491234181172) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 9372026973210245202010) (lf 12685058205) (lf 12685058205)) (node (lf 14967070931) (lf 1044942875085570060) (lf 14967070931) (lf 14967070931)) (node (lf 3285391) (lf 1108016358136594482) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550798350) (lf 6641530511643681980440) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762355195970) (lf 17247387668) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105565) (lf 891820487888912398) (lf 2105565) (lf 2105565)) (lf 3227941))) (node (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992677) (lf 6862963501421172195358) (lf 12684992677) (lf 12684992677)) (node (lf 7583965263) (lf 1107994370789785670) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 7305649325995941199894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 1143993478645571600) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639541) (lf 7822239241346715402292) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 9076897037348888281096) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 107763145785380) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673615371) (lf 1116994970222878778) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325087) (lf 945844441561317384) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 9076870017950147264524) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 1108013064836268136) (lf 3178765) (lf 3178765))) (node (node (lf 270367) (lf 7822257240352062128152) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 1157515274254319638) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361844068098088) (lf 9224317870850037137422) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162419))) (node (node (node (lf 1812062219) (lf 3309941) (lf 1812062219) (lf 1812062219)) (node (lf 3288719377) (lf 8855274911780210950174) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 882782501905465352) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 7748524306153106620438) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 918820090991370268) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124059) (lf 7600959380553625829434) (lf 4094124059) (lf 4094124059)) (node (lf 8120901719) (lf 107761534926860) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345000124) (lf 8781541981979301953572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981871590655615122) (lf 1144046255204073539) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 96718788214909369626001440) (lf 1157515273583230988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 675618012786769934) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 9224444002425929318470) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063557) (lf 8855148809891132719132) (lf 99517145063557) (lf 99517145063557)) (node (lf 14631420108) (lf 945844442769276954) (lf 14631420108) (lf 14631420108)) (node (lf 16980517037) (lf 891797393312530452) (lf 16980517037) (lf 16980517037)) (lf 3211591))) (node (node (node (lf 95118293049477) (lf 3244411) (lf 95118293049477) (lf 95118293049477)) (node (lf 1378133375436881971) (lf 7822230227550390878248) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158293) (lf 882787999463686152) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783927) (lf 8781388854094412939290) (lf 17114783927) (lf 17114783927))) (node (node (lf 87421443301523) (lf 774711499381112872) (lf 87421443301523) (lf 87421443301523)) (node (lf 137451705688218) (lf 8855365006862502707272) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711884953) (lf 7305649320498383061004) (lf 16711884953) (lf 16711884953)) (node (lf 9445881518900173848766) (lf 134153572876338) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 990879889489084556) (lf 7526983229984559317008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9445588753034933305504) (lf 725164211931660302) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 738668407570071566) (lf 778333) (lf 778333)) (lf 3162395)) (node (node (lf 11879653541) (lf 7379508363183486566428) (lf 11879653541) (lf 11879653541)) (node (lf 1810637) (lf 13154656306) (lf 1810637) (lf 1810637)) (node (lf 13503584177088541573198) (lf 130849266090004) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3490127)))) (node (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966965370924) (lf 8043735265026314502172) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14966972615) (lf 141303217684590) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 1099005860212703252) (lf 16175194289) (lf 16175194289))) (node (node (lf 113810124972175) (lf 783705504496336912) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633258007) (lf 8855337970971087274030) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 1098986070345678856) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 9076689881661633511450) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107194376) (lf 1144013269854871604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 9372081032898448162936) (lf 16980091037) (lf 16980091037)) (node (lf 14698569883) (lf 1126007668378386444) (lf 14698569883) (lf 14698569883)) (node (lf 3350935) (lf 1044943978355294278) (lf 3350935) (lf 3350935))) (node (node (lf 122606218076311) (lf 7895909108658213191704) (lf 122606218076311) (lf 122606218076311)) (node (lf 13826064583) (lf 115459526115348) (lf 13826064583) (lf 13826064583)) (node (lf 1777825) (lf 1098986070748332046) (lf 1777825) (lf 1777825)) (lf 3457321))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 8043564129339985739806) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 1071972168693039186) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 107762206261270) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072136) (lf 810731500307120152) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 8043618184630142189620) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 6051171644292049518604) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663316666) (lf 1071946878650040356) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10404224882845128286218) (lf 1080976068271767619) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325175) (lf 1098966828892192776) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 693632409685622798) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 1126030761880666222) (lf 3162383) (lf 3162383))) (node (node (lf 1319071) (lf 9372080980121890029592) (lf 1319071) (lf 1319071)) (node (lf 114912455598217) (lf 945844442500841494) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 9076870019049658892302) (lf 136905372803241) (lf 136905372803241)) (lf 3309875))) (node (node (node (lf 15944059559947) (lf 3277175) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703081) (lf 8043681222930297585694) (lf 7583703081) (lf 7583703081)) (node (lf 1522263958689046594) (lf 639585917232857096) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69826975031351) (lf 8781596017478249103382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243022086335823893) (lf 1116978477548462108) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67624193450011) (lf 8043708259921224646714) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 5682272791614206427148) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 8781596025174830497828) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1286173) (lf 6346364587667236257808) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 891801246301208588) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 8559964868217642598414) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 9076843034835289964626) (lf 3326229) (lf 3326229))) (node (node (lf 98967322140804) (lf 6641584557038233780252) (lf 98967322140804) (lf 98967322140804)) (node (lf 1786062) (lf 1107974029354909722) (lf 1786062) (lf 1786062)) (node (lf 16913399980) (lf 1098962979258581012) (lf 16913399980) (lf 16913399980)) (lf 3342663))) (node (node (node (lf 918820095555379332) (lf 3391869) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482805) (lf 9371846801737359360040) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 9002704737087451774984) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 107762474696730) (lf 2039929) (lf 2039929))) (node (node (lf 118208171548823) (lf 783720897659125804) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124061) (lf 9372026963314640552008) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 9076536751577721241612) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056889) (lf 1044943972181000242) (lf 1056889) (lf 1056889))) (node (node (lf 1302559) (lf 7527055287578597376016) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 891801246435426318) (lf 112713432342661) (lf 112713432342661)) (node (lf 761937) (lf 8781388847497343172622) (lf 761937) (lf 761937)) (lf 3293467)) (node (node (lf 11879653513) (lf 9371756723147742019612) (lf 11879653513) (lf 11879653513)) (node (lf 14832738501) (lf 141302814277682) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735759) (lf 127556503011348) (lf 140203907735759) (lf 140203907735759)) (lf 3277139)))) (node (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 141303620337780) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 1126030756914511892) (lf 2023669) (lf 2023669))) (node (node (lf 113260302041231) (lf 918813493921603600) (lf 113260302041231) (lf 113260302041231)) (node (lf 16577405111) (lf 9298122879135705120814) (lf 16577405111) (lf 16577405111)) (node (lf 65426780905495) (lf 8781541966586139164680) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243630683) (lf 9076743924857162055706) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 7969822190145161576584) (lf 1135007169977540662) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341883) (lf 137449759055994) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 9002902897670079692812) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1126008771648110662) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 7822131139562495524888) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166964745) (lf 141303216979988) (lf 48933166964745) (lf 48933166964745)) (node (lf 876611) (lf 8560181040999756775438) (lf 876611) (lf 876611)) (lf 3195179))) (node (node (node (lf 756688309946753156) (lf 3408241) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11142328850567662002190) (lf 6863008537417445982238) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027448525) (lf 1126015366369067090) (lf 14027448525) (lf 14027448525)) (node (lf 16980549845) (lf 1125982378402398230) (lf 16980549845) (lf 16980549845))) (node (node (lf 7674566190327676371080) (lf 1116976278525206552) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622761) (lf 8043618185729653817398) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 7748272099076415275020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 891820489365307428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421711769747) (lf 1080977167783411779) (lf 87421711769747) (lf 87421711769747)) (node (lf 9371806279240076607646) (lf 725157614727577612) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 891790796242714638) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 8781596043866528170054) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 6715326497336932417564) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 1157559254720086038) (lf 128107668906121) (lf 128107668906121)) (node (lf 136355549880488) (lf 9224480000436622770190) (lf 136355549880488) (lf 136355549880488)) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 8043735266125826129950) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 8559928836122088685576) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537855774774) (lf 9003083047152732979222) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 30238650343447) (lf 837756396606275614) (lf 30238650343447) (lf 30238650343447)) (node (lf 8254873627) (lf 9298122885732774887482) (lf 8254873627) (lf 8254873627)) (node (lf 14564384969) (lf 882790198755409932) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 9076870031144286797860) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 33537051025421) (lf 8043465042451602014224) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 1157552656979132428) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 9224047654872394416142) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 9224444009022999085138) (lf 3293463) (lf 3293463))) (node (node (lf 1425576) (lf 6862963500321660567580) (lf 1425576) (lf 1425576)) (node (lf 1495245659191222284) (lf 90170758414372) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1957999) (lf 107763145670676) (lf 1957999) (lf 1957999)) (lf 3490121))) (node (node (node (lf 7527046286980976582788) (lf 3506557) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 33538661720085) (lf 9372080988917983051816) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 7305649318299359805448) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445145505848) (lf 1098962979258777626) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782145171) (lf 837765192699297838) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 9372081009808703979598) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185298) (lf 945832893065084940) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105593) (lf 1044950569250865202) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 9371783738148436525072) (lf 34636696870927) (lf 34636696870927)) (node (lf 954875284611965060) (lf 1107974028549603342) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 106390194915959185433296928) (lf 107761669390350) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473693)) (node (node (lf 15637749897) (lf 7379535384781250838556) (lf 15637749897) (lf 15637749897)) (node (lf 61028331806735) (lf 137449758998578) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654084813006) (lf 137452107808788) (lf 139654084813006) (lf 139654084813006)) (lf 3424597))))) (node (node (node (node (node (lf 17314627594) (lf 3359067) (lf 17314627594) (lf 17314627594)) (node (lf 7181033517) (lf 8855274910680699322396) (lf 7181033517) (lf 7181033517)) (node (lf 100949364644900102929432590) (lf 141300533329990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1126008766681628692) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 9372026947921477763116) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 1071931485487251464) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302812360888) (lf 1071964473789366298) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963870386419859607) (lf 981880382318731310) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107357) (lf 9150666042126304673878) (lf 12685107357) (lf 12685107357)) (node (lf 14832853203) (lf 1125976880844259340) (lf 14832853203) (lf 14832853203)) (node (lf 3227907) (lf 1108013059601662002) (lf 3227907) (lf 3227907))) (node (node (lf 86440483642843358226989070) (lf 9372080975723843518480) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 47834058006599) (lf 90170758299668) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 1098956382189010958) (lf 1826977) (lf 1826977)) (lf 3490079))) (node (node (node (lf 1188989886728962057) (lf 3342691) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686309) (lf 6641584558137745408030) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125265038) (lf 945864784204152902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056403) (lf 8781343815899115896854) (lf 2056403) (lf 2056403))) (node (node (lf 26939175854093) (lf 1080943082922860560) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655833) (lf 9298276001523035996206) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 9076743914961557405704) (lf 119311441748119) (lf 119311441748119)) (node (lf 13946297033705294348346) (lf 9224443978236673507354) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50029859676187) (lf 963872580610580538) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 725162012505718792) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9002956940865608237068) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 1126015368717877330) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843104910) (lf 6862999526919656341528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 137449758998548) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 8781596013080202592270) (lf 62129453998121) (lf 62129453998121)) (lf 3391789))) (node (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 16040452239) (lf 7822257243650597011486) (lf 16040452239) (lf 16040452239)) (node (lf 16174948557) (lf 1126035157578367094) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 1098986071285202966) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161207443) (lf 810733699330375708) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 9372026953419035902006) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 9224011624975863758860) (lf 1777753) (lf 1777753)) (node (lf 16980598973) (lf 1107993271479484452) (lf 16980598973) (lf 16980598973))) (node (node (lf 120409073901723) (lf 1117012562409111619) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 1157507577001721868) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1125977980355641358) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 9003056051943247773766) (lf 3457297) (lf 3457297))) (node (node (lf 160532187676709) (lf 7822131141761518780444) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262142083443769480) (lf 141297579343898) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909419) (lf 1071939182068416532) (lf 909419) (lf 909419)) (lf 3506497))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 9371927861033094037534) (lf 11879653521) (lf 11879653521)) (node (lf 14698569875) (lf 945830694041583624) (lf 14698569875) (lf 14698569875)) (node (lf 140204444672183) (lf 882795697253154842) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047977422454807) (lf 1116979577060089886) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 9371927876426256826426) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 9224065668171392303116) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 115461874925618) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85837127663781805736230924) (lf 8043483056850111528976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 1125988426924900364) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 9002704740385986658318) (lf 17114587343) (lf 17114587343)) (lf 3473689)) (node (node (lf 10920724719606218129416) (lf 9371729701549977747484) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14832738501) (lf 1098968479837356068) (lf 14832738501) (lf 14832738501)) (node (lf 62129856700463) (lf 108856349179924) (lf 62129856700463) (lf 62129856700463)) (lf 3490125)))) (node (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 7181131823) (lf 8043681221830785957916) (lf 7181131823) (lf 7181131823)) (node (lf 14027448463) (lf 141301338636370) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161131920359472) (lf 1108000964973576212) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9961593105863934074890) (lf 711647910458277904) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 8043618181331607306286) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587159) (lf 945863683014803464) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 7748524308352129875994) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 954862082686738484) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091061) (lf 9372081016405773746266) (lf 16980091061) (lf 16980091061)) (node (lf 16846151899) (lf 1071964472849842188) (lf 16846151899) (lf 16846151899)) (node (lf 3293443) (lf 1126030756914511922) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550765582) (lf 6862891440528599253016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757849154) (lf 13154656276) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810593) (lf 945863683417456654) (lf 1810593) (lf 1810593)) (lf 3260709))) (node (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611185293) (lf 7527046288075924013086) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 1126008769299300422) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 8781388851895389683734) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361882121) (lf 702645109250031640) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 9371765743541136310324) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 639588114242846732) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598971) (lf 891802890870865956) (lf 16980598971) (lf 16980598971))) (node (node (lf 50029859659787) (lf 1135009369000796218) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325179) (lf 1157540562082611208) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 9224443970540092112908) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 1126027463345782888) (lf 3195149) (lf 3195149))) (node (node (lf 270365) (lf 8043618169236979400728) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 88520752775190) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 9076842997451894620174) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195187))) (node (node (node (lf 122891) (lf 3211639) (lf 122891) (lf 122891)) (node (lf 3288702993) (lf 9150422816960100646942) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 7748263089678137262088) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 8781541974282720559126) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46731190542357) (lf 963856087936163868) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232283) (lf 8043681238323460374586) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 945832893064839180) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 9002902910864219226148) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952629915) (lf 1144050653250650179) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564861) (lf 88520081686540) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 882787999866339342) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 9224471024023693590598) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 9150296715071022415900) (lf 99517413499013) (lf 99517413499013)) (node (lf 14631420108) (lf 1157552657918656538) (lf 14631420108) (lf 14631420108)) (node (lf 16174915757) (lf 945840589646282772) (lf 16174915757) (lf 16174915757)) (lf 3227975))) (node (node (node (lf 112710479093893) (lf 3309947) (lf 112710479093893) (lf 112710479093893)) (node (lf 168228903354419) (lf 9371765736944066543656) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544200349672429731860) (lf 693629112761401352) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577650871) (lf 9002749782979330211866) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834835) (lf 837761894164414504) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548349) (lf 9371873840927309676616) (lf 1548349) (lf 1548349)) (node (lf 9150562459341049888920) (lf 7748371178268217606156) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105473) (lf 135253084520498) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224602) (lf 7895918111459421437968) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 581699) (lf 1157509776159227918) (lf 581699) (lf 581699)) (node (lf 778329) (lf 882795696447848462) (lf 778329) (lf 778329)) (lf 3195163)) (node (node (lf 12416524453) (lf 7822230220953321111580) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 17248583730) (lf 14832738445) (lf 14832738445)) (node (lf 13503584177088541573166) (lf 137447141163028) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3162451)))) (node (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966160048138) (lf 9150539909450900865052) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 16040714439) (lf 134153572876321) (lf 16040714439) (lf 16040714439)) (node (lf 16175145169) (lf 1126027458379579412) (lf 16175145169) (lf 16175145169))) (node (node (lf 113811198713999) (lf 810727102260609040) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437260579666835947542) (lf 9371846805035894243374) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 47834326425623) (lf 1107993269600436232) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732002907) (lf 9224263834251578359834) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 119307280507017) (lf 837769590745808950) (lf 119307280507017) (lf 119307280507017)) (node (lf 9298010295745849426076) (lf 88520082333708) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407855771) (lf 7748524300655548481548) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 1071965576119566406) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031887) (lf 8043483061248158040088) (lf 105014032031887) (lf 105014032031887)) (node (lf 14362935495) (lf 141301337702420) (lf 14362935495) (lf 14362935495)) (node (lf 2105553) (lf 1107993270003089422) (lf 2105553) (lf 2105553)) (lf 3506473))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719375) (lf 6862999530218191224862) (lf 3288719375) (lf 3288719375)) (node (lf 7583965257) (lf 1098993768604794962) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 891795194289471510) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849055752) (lf 837753098071392280) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 7822320306140008218676) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 639588116256112652) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1098968476816916516) (lf 2072701) (lf 2072701))) (node (node (lf 10404368998033204142090) (lf 1117004865827602499) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819226783) (lf 1157559253780561928) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 738668406630416398) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 1108019661906034804) (lf 3211535) (lf 3211535))) (node (node (lf 1319069) (lf 6198817663272125448220) (lf 1319069) (lf 1319069)) (node (lf 128107668906181) (lf 1157552657650221078) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 9224443971639603740686) (lf 132506789159081) (lf 132506789159081)) (lf 3326259))) (node (node (node (lf 24740957921293) (lf 3309943) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 7896125284738862252062) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157712302146) (lf 882783601417109512) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684415537923154006) (lf 9002956946363166375958) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1243039680132481045) (lf 1144000075715338268) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3959840795) (lf 9371873833230728282170) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 882787999732121612) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 9002956954059747770404) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15944730714125) (lf 6862873421732043227152) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 1157533965281181708) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 8781325797102559870990) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 9224416987425234813010) (lf 3162391) (lf 3162391))) (node (node (lf 98967590576260) (lf 6862945485923151052828) (lf 98967590576260) (lf 98967590576260)) (node (lf 1679437) (lf 1157560354500165658) (lf 1679437) (lf 1679437)) (node (lf 16107798700) (lf 1107970178647539732) (lf 16107798700) (lf 16107798700)) (lf 3375433))) (node (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 29140480991253) (lf 8855401018067335692328) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 9076491713382424199176) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393833) (lf 891797393312727066) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782161559) (lf 918828887084392492) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107771) (lf 9372081006510169096264) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 9224110704167666089996) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056881) (lf 1071965570347876402) (lf 1056881) (lf 1056881))) (node (node (lf 17044242358287) (lf 7822230214356251344912) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111478853765) (lf 945844441963970574) (lf 117111478853765) (lf 117111478853765)) (node (lf 729169) (lf 9002749776382260445198) (lf 729169) (lf 729169)) (lf 3375389)) (node (node (lf 15637815465) (lf 6863008536317934354460) (lf 15637815465) (lf 15637815465)) (node (lf 13758931085) (lf 134151224066098) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 130855037943828) (lf 140203907735727) (lf 140203907735727)) (lf 3293523)))) (node (node (node (node (lf 40133852274697) (lf 3195235) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009381) (lf 9298140883638609985564) (lf 4094009381) (lf 4094009381)) (node (lf 16040714383) (lf 135253084872822) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 1126034055449444372) (lf 2056437) (lf 2056437))) (node (node (lf 113261375783055) (lf 927820693310562320) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819292311) (lf 9150566940944269787182) (lf 12819292311) (lf 12819292311)) (node (lf 103366625961301253300994070) (lf 9002902895471056437256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827243630651) (lf 9003056027753991962650) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 972878685320454280) (lf 900822184887869498) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 725156514947497992) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 9076689873965052117004) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1044950575425060946) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 8043492068447412797464) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 134151224066068) (lf 57729259986953) (lf 57729259986953)) (node (lf 23757406274) (lf 9002902898769591320590) (lf 23757406274) (lf 23757406274)) (lf 3244331))) (node (node (node (lf 900803498022609028) (lf 3441009) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702671) (lf 8043600158137004769310) (lf 11879702671) (lf 11879702671)) (node (lf 14027448521) (lf 1157559260223012968) (lf 14027448521) (lf 14027448521)) (node (lf 16980549813) (lf 891820488425783318) (lf 16980549813) (lf 16980549813))) (node (node (lf 7674638256168252850316) (lf 1143997876692082712) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 9371783759039157452854) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 8559928838321111941132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227422780) (lf 945863684893851684) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 120407194837147) (lf 1117005965339246659) (lf 120407194837147) (lf 120407194837147)) (node (lf 516153) (lf 1157503178955145228) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 945833992576466958) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 9002956972751445442630) (lf 3326223) (lf 3326223))) (node (node (lf 29140078370853) (lf 6862900449926877265948) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 1107974029086474262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957033337000) (lf 693636807732150292) (lf 131957033337000) (lf 131957033337000)) (lf 3375425))) (node (node (node (lf 9887797121270329483274) (lf 3424633) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686383) (lf 8043744273325080887326) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 9076437670186895654920) (lf 120410819158163) (lf 120410819158163)) (node (lf 17114800375) (lf 9224443976037650251798) (lf 17114800375) (lf 17114800375))) (node (node (lf 47830836387863) (lf 918821190502998046) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 9371909862027747311674) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 7305604284502109274124) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824383) (lf 9224443983734231646244) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 51129237069837) (lf 5829873768000938803216) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 1098966829160628236) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 6051225688587089690638) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 9076897078030818508882) (lf 3326231) (lf 3326231))) (node (node (lf 1491112) (lf 8043555121041219354652) (lf 1491112) (lf 1491112)) (node (lf 1495245659191222284) (lf 107763146694692) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69826572574827) (lf 891802890870751252) (lf 69826572574827) (lf 69826572574827)) (lf 3539273))) (node (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9371765739143089799212) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 107761266737160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955257345633878072) (lf 1125984577425653786) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118209782210711) (lf 900815587818102830) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625000986) (lf 1044912086343630860) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105585) (lf 1071972167417741362) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915343) (lf 8043681215233716191248) (lf 52228882915343) (lf 52228882915343)) (node (lf 112163609419908) (lf 88520752545812) (lf 112163609419908) (lf 112163609419908)) (node (lf 1827037) (lf 891790796242960398) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 128104447385737) (lf 7527109337371195686940) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 141304022384690) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654084812974) (lf 945864778902454292) (lf 139654084812974) (lf 139654084812974)) (lf 3539285))))) (node (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 3959791627) (lf 9150422815860589019164) (lf 3959791627) (lf 3959791627)) (node (lf 12322920488879339913230) (lf 115461874925601) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856913489) (lf 1044950569250865172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036562613) (lf 9372080991117006307372) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716100) (lf 1098953083654127624) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812229816) (lf 1098986071553638426) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419851410) (lf 1116988373153112110) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 16846135515) (lf 891820487754694668) (lf 16846135515) (lf 16846135515)) (node (lf 3252619) (lf 1126027458379579442) (lf 3252619) (lf 3252619))) (node (node (lf 86441664234464075638292494) (lf 5829873772398985314328) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12027664488512367419458) (lf 141298250317844) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810649) (lf 1107963581577969678) (lf 1810649) (lf 1810649)) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3178857) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686285) (lf 6862945487022662680606) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 1157552660871446598) (lf 1712209) (lf 1712209)) (node (lf 137455464251602) (lf 9224065673668950442006) (lf 137455464251602) (lf 137455464251602))) (node (node (lf 44531361898509) (lf 1116971880478695440) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639543) (lf 9372062977818008420398) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 9224317867551502254088) (lf 135804250415303) (lf 135804250415303)) (node (lf 13946306040904549089338) (lf 9224470999834437779482) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50029725442059) (lf 981886979388497978) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325111) (lf 88519813251080) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 9076743917160580661260) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 1071984267817238632) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843072142) (lf 9150395792063801491480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 725164212468531222) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 9002956941965119864846) (lf 66527500509225) (lf 66527500509225)) (lf 3506477))) (node (node (node (lf 1812045835) (lf 3178869) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731410574) (lf 7896044219945569435678) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432081) (lf 5239505895649074839560) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 1107993270539960342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161240211) (lf 837755297094647836) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9372062982216054931510) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 738667307118788620) (lf 5973401685) (lf 5973401685)) (node (lf 16980549821) (lf 1126007669988999204) (lf 16980549821) (lf 16980549821))) (node (node (lf 120409073868947) (lf 1144034160575987779) (lf 120409073868947) (lf 120409073868947)) (node (lf 1056825) (lf 725164211797442572) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 5682272792713718054926) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 9003083073541012045894) (lf 3490065) (lf 3490065))) (node (node (lf 99517413531813) (lf 7895918118056491204636) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443753096) (lf 107762945310746) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1007723) (lf 84665750994964) (lf 1007723) (lf 1007723)) (lf 3522881))) (node (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 9372026940224896368670) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739747986) (lf 1098953083653881864) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775308983) (lf 7305649328194964455450) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033067543) (lf 1134993975838007326) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004373065261210) (lf 9372026955618059157562) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 738667308058443788) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 127556503011378) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386186381) (lf 6346391609265000529936) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 141296773791758) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 9076491716680959082510) (lf 14966972575) (lf 14966972575)) (lf 3490073)) (node (node (lf 10920940896786848227336) (lf 6715425576528734748700) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1679557) (lf 1157559255659610148) (lf 1679557) (lf 1679557)) (node (lf 69826438324303) (lf 115454224252948) (lf 69826438324303) (lf 69826438324303)) (lf 3359055)))) (node (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 7181131787) (lf 8043699236229295472668) (lf 7181131787) (lf 7181131787)) (node (lf 131405666967751) (lf 141302815031400) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194345) (lf 1126015363751493652) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961593105864873598986) (lf 756683906732064784) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499191) (lf 9371783754641110941742) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 1044942874817134600) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979499) (lf 8781541976481743814682) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 84628054252200188107210772) (lf 963869282075697204) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 9372063014101892137072) (lf 12684992669) (lf 12684992669)) (node (lf 14967070875) (lf 1098986070614114316) (lf 14967070875) (lf 14967070875)) (node (lf 3318163) (lf 1126034055449444402) (lf 3318163) (lf 3318163))) (node (node (lf 87421577519247) (lf 7526974227183351070744) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393167559) (lf 108862456250388) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 1044942875219787790) (lf 1777873) (lf 1777873)) (lf 3309861))) (node (node (node (lf 110511187370117) (lf 3211631) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992653) (lf 8043555122140730982430) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 1044950573076250706) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 9076536757075279380502) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44533509398537) (lf 711652308504789016) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639529) (lf 7822257255745224917044) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 5534662810227242549260) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 945846087204618276) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50031738740763) (lf 1144016568389754938) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 1157552656710696968) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 9224479999337111142412) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 1099009164116394094) (lf 3244301) (lf 3244301))) (node (node (lf 270361) (lf 7896125281440327368728) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 107762945277974) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 9224416950041839468558) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227955))) (node (node (node (lf 221195) (lf 3228023) (lf 221195) (lf 221195)) (node (lf 7583703085) (lf 9297996769550045495326) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 639585915219591176) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 9002902903167637831702) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801155093) (lf 981870486714081308) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341811) (lf 9371846811632964010042) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 1098955282677137420) (lf 8120901717) (lf 8120901717)) (node (lf 69827243729007) (lf 9076689887159191650340) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 981886983818403986) (lf 5756068777307456864272) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 107762945196044) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 7305586271203111387150) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 9224480031222948347974) (lf 3277077) (lf 3277077))) (node (node (lf 98967590600869) (lf 9297870667660967264284) (lf 98967590600869) (lf 98967590600869)) (node (lf 1687756) (lf 1098966830100152346) (lf 1687756) (lf 1687756)) (node (lf 16980222125) (lf 1044919782924828692) (lf 16980222125) (lf 16980222125)) (lf 3260743))) (node (node (node (lf 112711552966797) (lf 3342715) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171789875) (lf 8043618178033072422952) (lf 168229171789875) (lf 168229171789875)) (node (lf 102762974726248130400632852) (lf 7305604282303086018568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310192311) (lf 9076536759274302636058) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879251) (lf 918826688061136936) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 8855401035659521736776) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 8781388846397831544844) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 137452107808818) (lf 1056895) (lf 1056895))) (node (node (lf 8117414157133615939724) (lf 8043492064049366286352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 107762945212430) (lf 680003) (lf 680003)) (node (lf 778321) (lf 7305649321597894688782) (lf 778321) (lf 778321)) (lf 3244315)) (node (node (lf 11342749833) (lf 8043591149838238384156) (lf 11342749833) (lf 11342749833)) (node (lf 1679501) (lf 108862456250418) (lf 1679501) (lf 1679501)) (node (lf 13503521126143666798638) (lf 108864805060628) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3195219)))) (node (node (node (node (lf 882795696314450053) (lf 3514795) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1342130966965354506) (lf 8043744272225569259548) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 13893165199) (lf 134153573245044) (lf 13893165199) (lf 13893165199)) (node (lf 16175145137) (lf 1099009158747635732) (lf 16175145137) (lf 16175145137))) (node (node (lf 113811198828687) (lf 837748700024881168) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437512784544570728470) (lf 9150539919346505515054) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003799) (lf 1126007668109950984) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732002875) (lf 8781596019677272358938) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 828750302635278472) (lf 954863182198366262) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341815) (lf 141302814277665) (lf 4228341815) (lf 4228341815)) (node (lf 16846119067) (lf 8560181039900245147660) (lf 16846119067) (lf 16846119067)) (node (lf 3449251) (lf 1098987173883838534) (lf 3449251) (lf 3449251))) (node (node (lf 122606218076303) (lf 6862900447727854010392) (lf 122606218076303) (lf 122606218076303)) (node (lf 14362984647) (lf 127554154201108) (lf 14362984647) (lf 14362984647)) (node (lf 1712289) (lf 1126007668512604174) (lf 1712289) (lf 1712289)) (lf 3522857))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243471) (lf 7822230222052832739358) (lf 4228243471) (lf 4228243471)) (node (lf 5436416017) (lf 1108000967859552338) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 945838390623223830) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 79724190736521) (lf 927825091357073432) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 9372026952319524274228) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 882783601685544972) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 1107975676205875236) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10404369013426366930954) (lf 1144026463994478659) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325167) (lf 1107974028146950152) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 78068681179150) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 1126034060415549556) (lf 3244303) (lf 3244303))) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 119310502109321) (lf 1071945232067444758) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 9076897040647423164430) (lf 136904835670185) (lf 136904835670185)) (lf 3359031))) (node (node (node (lf 42333143965709) (lf 3342711) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 8043699237328807100446) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846519874) (lf 7305550239107557474312) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537923153974) (lf 9076743922658138800150) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1243039680132513813) (lf 774706001822973982) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8254873651) (lf 8043735281518988918842) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 6051225687487578062860) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711701987074490430) (lf 9076743930354720194596) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537051025429) (lf 7526956208386795044880) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548473) (lf 945844441829752844) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 9002686725987477143566) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 9003083080138081812562) (lf 3211543) (lf 3211543))) (node (node (lf 12282355881) (lf 8043537106642709839900) (lf 12282355881) (lf 12282355881)) (node (lf 182525104881741) (lf 1125988427864424474) (lf 182525104881741) (lf 182525104881741)) (node (lf 138554572898476) (lf 1125984577425457172) (lf 138554572898476) (lf 138554572898476)) (lf 3424585))) (node (node (node (lf 918828892453732493) (lf 3441021) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987412517) (lf 9150548923247225389096) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 738665109035188232) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943320) (lf 1044919782925025306) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 100615985488019) (lf 1080958476085649452) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 9372081008709192351820) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 107761535172620) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105599) (lf 1098987168514752562) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870935) (lf 9371765723749927010320) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747289221) (lf 1157552657113350158) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056857) (lf 9076536752677232869390) (lf 1056857) (lf 1056857)) (lf 3391773)) (node (node (lf 12416524425) (lf 8043600157037493141532) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 141303619682354) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 134153572876308) (lf 132507191861423) (lf 132507191861423)) (lf 3342675)))) (node (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020201997) (lf 9371927859933582409756) (lf 3020201997) (lf 3020201997)) (node (lf 131406606491847) (lf 141303754555510) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007251) (lf 693636809342795798) (lf 2007251) (lf 2007251))) (node (node (lf 113261375897743) (lf 954842291477438480) (lf 113261375897743) (lf 113261375897743)) (node (lf 16577454263) (lf 9298140893534214635566) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151126) (lf 8560235080896750436360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243499579) (lf 9076843004048964386842) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1269787) (lf 918836583665786938) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 1157502079175065608) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 9224263826554996965388) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 1071972173189333074) (lf 3383707) (lf 3383707))) (node (node (lf 7010483411371519295630) (lf 6641584554839210524696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12101532535098593321030) (lf 141303619682324) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1908841) (lf 9076689875064563744782) (lf 1908841) (lf 1908841)) (lf 3260715))) (node (node (node (lf 900812294115631236) (lf 3457393) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16040468655) (lf 7379535385880762466334) (lf 16040468655) (lf 16040468655)) (node (lf 16174948559) (lf 1157560359734657128) (lf 16174948559) (lf 16174948559)) (node (lf 16443416757) (lf 945863683954327574) (lf 16443416757) (lf 16443416757))) (node (node (lf 7674638256168252850312) (lf 711654507528044572) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 9371846809433940754486) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 8781289767206029213708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025498824769596) (lf 1044942876696182820) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 102814874558611) (lf 1117009263874179139) (lf 102814874558611) (lf 102814874558611)) (node (lf 516145) (lf 88520081440780) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 1044913185855012878) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 9076743949046417866822) (lf 3375377) (lf 3375377))) (node (node (lf 1315079681447624741) (lf 7379409283991684235292) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7969930299079227113608) (lf 1157560354231730198) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355079848104) (lf 107762206031892) (lf 136355079848104) (lf 136355079848104)) (lf 3408193))) (node (node (node (lf 9887797121271134789642) (lf 3449251) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879686313) (lf 8855419026968287068190) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 9224011622776840503304) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 9224470997635414523926) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447000599) (lf 954849988058832926) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610971) (lf 8855419042361449857082) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 7748326142271943819276) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388927) (lf 9076897052742051069988) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 51131384569877) (lf 6641530507245635469328) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515697) (lf 1157559254048997388) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 693632411296284686) (lf 14967038159) (lf 14967038159)) (node (lf 3375385) (lf 9076897093423981297774) (lf 3375385) (lf 3375385))) (node (node (lf 1491118) (lf 9297933718055750565916) (lf 1491118) (lf 1491118)) (node (lf 14027432133) (lf 141300398850084) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929839) (lf 945846087204503572) (lf 62129856929839) (lf 62129856929839)) (lf 3375437))) (node (node (node (lf 17043571204107) (lf 3359103) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 7379535393577343860780) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679573217476) (lf 891787497708077064) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456473) (lf 891820488694218778) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 819742003801809042) (lf 918829986596020270) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107757) (lf 9372081013107238862932) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185242) (lf 1071933684510507020) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3162371) (lf 1098993765584617522) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431771) (lf 7896125277042280857616) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561655931012) (lf 141297310679060) (lf 116561655931012) (lf 116561655931012)) (node (lf 1827033) (lf 945833992576712718) (lf 1827033) (lf 1827033)) (lf 3522845)) (node (node (lf 8560118009301034107016) (lf 7600896313666168111132) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61029271330831) (lf 108864805060641) (lf 61029271330831) (lf 61029271330831)) (node (lf 131957436039342) (lf 1071965570347876372) (lf 131957436039342) (lf 131957436039342)) (lf 3359063))))) (node (node (node (node (node (lf 1196164) (lf 3440987) (lf 1196164) (lf 1196164)) (node (lf 7181131821) (lf 9297996768450533867548) (lf 7181131821) (lf 7181131821)) (node (lf 14027448519) (lf 115461875572818) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132323012656) (lf 1071972167417741332) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9961448981879765196810) (lf 684626312694005776) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134152768102564) (lf 9150395804158429397038) (lf 134152768102564) (lf 134152768102564)) (node (lf 1761367) (lf 1107960283043086344) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 1107993270808395802) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1253401) (lf 1144009971319988270) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 9372081014206750490710) (lf 12685058221) (lf 12685058221)) (node (lf 14832853147) (lf 945863683283238924) (lf 14832853147) (lf 14832853147)) (node (lf 3260675) (lf 1099009158747635762) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798358) (lf 6346382606463792283672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468216364308684866) (lf 10804936724) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1810641) (lf 1125977980355887118) (lf 1810641) (lf 1810641)) (lf 3195173))) (node (node (node (lf 92918464454789) (lf 3211625) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 8043537107742221467678) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 1098987171535028294) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 882795696984719382) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 1134986279256612880) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639449) (lf 9372080992216517935150) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 8781695088973470040072) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114833147) (lf 9224480007033692536858) (lf 17114833147) (lf 17114833147))) (node (node (lf 50031738724379) (lf 1080966172667043898) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 141300398620680) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 9224317869750525509644) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 1099005865581510760) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 9371765728147973521432) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 738678859641421846) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361844068098120) (lf 9076743918260092289038) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457327))) (node (node (node (lf 106507) (lf 3277173) (lf 106507) (lf 106507)) (node (lf 3288719405) (lf 8043618172535514284062) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 630578717978099720) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 1126007669049475094) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 115459056910483) (lf 900805692213452828) (lf 115459056910483) (lf 115459056910483)) (node (lf 33539064487963) (lf 9372080996614564446262) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401673) (lf 76969169551372) (lf 5973401673) (lf 5973401673)) (node (lf 16980353213) (lf 7748524313849688014884) (lf 16980353213) (lf 16980353213))) (node (node (lf 837756402579759250) (lf 1117024657037197379) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1056817) (lf 738678858970333196) (lf 1056817) (lf 1056817)) (node (lf 8523604059) (lf 6051207674188580175886) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 9076870049835984470086) (lf 3522833) (lf 3522833))) (node (node (lf 95119098552453) (lf 8043492070646436053020) (lf 95119098552453) (lf 95119098552453)) (node (lf 14698537165) (lf 891801247240732698) (lf 14698537165) (lf 14698537165)) (node (lf 16980517069) (lf 107762474500116) (lf 16980517069) (lf 16980517069)) (lf 3547567))) (node (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 9372080983420424912926) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1125974681820758024) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 7748371185964799000602) (lf 17114783959) (lf 17114783959))) (node (node (lf 1252047979033116695) (lf 1144001175226966046) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 137451571470490) (lf 9372080998813587701818) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564270233) (lf 882795696313630732) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099197104318) (lf 130855037943858) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 846764701413228684) (lf 6862900443329807499280) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105505) (lf 725162012908371982) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 9224065669270903930894) (lf 17114587295) (lf 17114587295)) (lf 3522841)) (node (node (lf 89464347826477860678565896) (lf 6862999529118679597084) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13758931085) (lf 1157560355171254308) (lf 13758931085) (lf 13758931085)) (node (lf 69826438094895) (lf 127550328553492) (lf 69826438094895) (lf 69826438094895)) (lf 3457359)))) (node (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 1342104577880981514) (lf 8043708243428550230044) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 114912858267791) (lf 130855038361710) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194321) (lf 1071984262045827092) (lf 16175194321) (lf 16175194321))) (node (node (lf 96217938927759) (lf 774698305241579536) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161715) (lf 7600959373956556062766) (lf 65425170161715) (lf 65425170161715)) (node (lf 52232641470487) (lf 1071964472581406728) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979483) (lf 9002902905366661087258) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 1116991671687995444) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 9372081028500401651824) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 1107993269868871692) (lf 16846119123) (lf 16846119123)) (node (lf 3326211) (lf 945864786552963142) (lf 3326211) (lf 3326211))) (node (node (lf 105014032031895) (lf 7600761203478323494936) (lf 105014032031895) (lf 105014032031895)) (node (lf 117661570236615) (lf 141300532297748) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105561) (lf 1071964472984059918) (lf 2105561) (lf 2105561)) (lf 3326245))) (node (node (node (lf 110512261111941) (lf 3244399) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498580074636) (lf 6862972508620426952734) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 1157552661676752978) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 9224110709665224228886) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 783709902542848024) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 7896044232040197341236) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 5682236762817187397644) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114816699) (lf 1044925280483164196) (lf 17114816699) (lf 17114816699))) (node (node (lf 50031738707979) (lf 1144024264971190339) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819292319) (lf 1071945231127920648) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 675618010907705358) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 1108016363371151470) (lf 3293453) (lf 3293453))) (node (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 891801246972297238) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 9003083042754686468110) (lf 136905372803273) (lf 136905372803273)) (lf 3277107))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 9371783745845017919518) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 5534662808028219293704) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 9224263832052555104278) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801187861) (lf 1080949679992627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341787) (lf 8043699252721969889338) (lf 4228341787) (lf 4228341787)) (node (lf 5973385241) (lf 1107962482066096140) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227999) (lf 9224263839749136498724) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 981886983952621714) (lf 5829855753602429288464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564849) (lf 141300398653452) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 7748308128972945932302) (lf 6376054815) (lf 6376054815)) (node (lf 3293461) (lf 8781695129655400267858) (lf 3293461) (lf 3293461))) (node (node (lf 94569275629700) (lf 9371657643955939688476) (lf 94569275629700) (lf 94569275629700)) (node (lf 1786060) (lf 1157559254988521498) (lf 1786060) (lf 1786060)) (node (lf 16913400012) (lf 1071941381091704852) (lf 16913400012) (lf 16913400012)) (lf 3293511))) (node (node (node (lf 774704907479523460) (lf 3375485) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 168229171806259) (lf 7896107275837910876200) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544308438262711230484) (lf 8559982879317617229832) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1144050661371592886) (lf 9224110711864247484442) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100615985504407) (lf 1144006672785104936) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124077) (lf 9150548940839411433544) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278171) (lf 9002749775282748817420) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056893) (lf 945864778902454322) (lf 1056893) (lf 1056893))) (node (node (lf 990895282853224588) (lf 7895981161854204739600) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747322053) (lf 141300398669838) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 7748371179367729233934) (lf 761945) (lf 761945)) (lf 3277083)) (node (node (lf 15637749925) (lf 9150395794262824747036) (lf 15637749925) (lf 15637749925)) (node (lf 14027432133) (lf 115459526115378) (lf 14027432133) (lf 14027432133)) (node (lf 13503584176538449985582) (lf 115461874925588) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3227987)))) (node (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 1342130966965370890) (lf 8855419025868775440412) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 16040845519) (lf 134153572982900) (lf 16040845519) (lf 16040845519)) (node (lf 9445818464106941382832) (lf 1108016358136594452) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 95668115996815) (lf 900799095143686160) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416639127) (lf 9298113871936450363438) (lf 12416639127) (lf 12416639127)) (node (lf 65427317907479) (lf 7748524298456525225992) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727731871803) (lf 9002956948562189631514) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454294) (lf 1116992771199623222) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341791) (lf 134151224172660) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 8781541968785162420236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 1107994373138595910) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592731) (lf 7526983234382605828120) (lf 122608365592731) (lf 122608365592731)) (node (lf 1646665) (lf 141302814277652) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 7748524301755060109326) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468943) (lf 8043591150937750011934) (lf 7449468943) (lf 7449468943)) (node (lf 7583965201) (lf 1157560358258262098) (lf 7583965201) (lf 7583965201)) (node (lf 16980582645) (lf 1071939182068645910) (lf 16980582645) (lf 16980582645))) (node (node (lf 6493974569610265067656) (lf 1080947480969371672) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622839) (lf 9372080995515052818484) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 7305550241306580729868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227619388) (lf 1125990074983792676) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10404369013426501148682) (lf 963883575726948419) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325151) (lf 1125988426656464904) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 107761669144590) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 1126035159927177334) (lf 3260687) (lf 3260687))) (node (node (lf 1319057) (lf 6641539521041959993372) (lf 1319057) (lf 1319057)) (node (lf 128106595131529) (lf 1098966829831716886) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355549880520) (lf 9224470993237368012814) (lf 136355549880520) (lf 136355549880520)) (lf 3522871))) (node (node (node (lf 42334217707533) (lf 3375481) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 8043708244528061857822) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 7748272096877392019464) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 9224317875248083648534) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1237015) (lf 783713201077731358) (lf 1237015) (lf 1237015)) (node (lf 67623924949019) (lf 8043744288718243676218) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 693631311784656908) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889967) (lf 9224317882944665042980) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 51129237069845) (lf 7895891089861657165840) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548465) (lf 1157540562351046668) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 9076473702282449567758) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 9076870056433054236754) (lf 3277079) (lf 3277079))) (node (node (lf 12215238824) (lf 6641602571436743295004) (lf 12215238824) (lf 12215238824)) (node (lf 1495245659191222284) (lf 1157562553523453978) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16913105068) (lf 90163309215764) (lf 16913105068) (lf 16913105068)) (lf 3457353))) (node (node (node (lf 918828892453707908) (lf 3473789) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987412501) (lf 9372026945722454507560) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 882795696045195272) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950812216) (lf 1071941381091901466) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118208171532435) (lf 1116987273641484332) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 9372026966613175435342) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 891789696731332620) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 1126008766681628722) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915351) (lf 8043618164838932889616) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561924391109) (lf 1098966829294845966) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056849) (lf 9224110705267177717774) (lf 1056849) (lf 1056849)) (lf 3440925)) (node (node (lf 15637881001) (lf 9371765730346996776988) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 141303753916466) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773255855) (lf 135253084520468) (lf 140203773255855) (lf 140203773255855)) (lf 3391829)))) (node (node (node (node (lf 40134926082057) (lf 3260771) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 9372026939125384740892) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439662223) (lf 137452108128378) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056439) (lf 882790199426498582) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 963849490866397200) (lf 1187857) (lf 1187857)) (node (lf 16577388695) (lf 9371927869829187059758) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 8781596009781667708936) (lf 119311441748167) (lf 119311441748167)) (node (lf 67627146502203) (lf 9003083049351756234778) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 17044376608779) (lf 927843783054745658) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228243487) (lf 88519813005320) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 8560235083095773691916) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 1098993770953605202) (lf 3178761) (lf 3178761))) (node (node (lf 8191075032088930599054) (lf 7527046284777389129752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 135250735710228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 9224263827654508593166) (lf 66528037642313) (lf 66528037642313)) (lf 3309867))) (node (node (node (lf 900812294652502148) (lf 3482023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819226767) (lf 7527109338470707314718) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 1108019659557224564) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 1044942875756658710) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 774704902311346204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 9371900852629469298742) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 9002650696090946486284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599029) (lf 1071964474460454948) (lf 16980599029) (lf 16980599029))) (node (node (lf 120407060603027) (lf 1144030862041055299) (lf 120407060603027) (lf 120407060603027)) (node (lf 499769) (lf 141296639574028) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 1098956382188765198) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 9224317901636362715206) (lf 3408145) (lf 3408145))) (node (node (lf 160531650773029) (lf 7526983236581629083676) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560226109437932765320) (lf 1125988427595989014) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621220008) (lf 891795194289242132) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3440961))) (node (node (node (lf 86321394720901) (lf 3473785) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 9150566932148176764958) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 74770146295816) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 9224480004834669281302) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466222637210) (lf 9150566947541339553850) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 8781343810401557757964) (lf 14564368585) (lf 14564368585)) (node (lf 140204310257855) (lf 9224480012531250675748) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85837127663781805736280084) (lf 6862891436130552741904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 1107974028415385612) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 882790198889627662) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 9224471046013926146158) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 6862972507520915324956) (lf 1384489) (lf 1384489)) (node (lf 1712333) (lf 945846092506480676) (lf 1712333) (lf 1712333)) (node (lf 69826572574799) (lf 1107975676205760532) (lf 69826572574799) (lf 69826572574799)) (lf 3391821))) (node (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 8043618180232095678508) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716114) (lf 945830694041829384) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641238745) (lf 945863684222763034) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963857191877664914) (lf 954858784151855150) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107741) (lf 9298140915524447191126) (lf 8389107741) (lf 8389107741)) (node (lf 12765696388745191374874) (lf 1098955282677383180) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3195139) (lf 1126015363751493682) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 8043744265628499492880) (lf 34636696838159) (lf 34636696838159)) (node (lf 116561924366468) (lf 88521021014036) (lf 116561924366468) (lf 116561924366468)) (node (lf 1827025) (lf 1044913185855258638) (lf 1827025) (lf 1827025)) (lf 3359007)) (node (node (lf 3959808045) (lf 7822257242551085383708) (lf 3959808045) (lf 3959808045)) (node (lf 12322920488879407095878) (lf 108864805806150) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1144046262788145326) (lf 1098987168514752532) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p30706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187423e50138b260d9c1b28035017d404637d86f903de16e240cc8190b353e5e062847e8eeb1dd4439875e98831c5c41e4bf58df61be42dc80370b6d2f9637d86f918762f940fd85be958b19ec561c3a110be1f5e41f87d693e3033406589f0957f003c0034abd8012001a53dc71b0f2929ae37c86f706c20d6c323837f00260a024fbc0c1000d25d61298437016501b637a86f9158a1bec37b858f0b12173c4ba806d099a134455f8abd06de11f24d3c253086e182a3cdc2f90d7901b64ba86fb0dee173c2e886f50b120d9c1ad879b134e27dc036816e934f29ec37a86f9158a1bec56186f7158e1bac2c7836706c214b417f86bd158221c41a182ad055e1c4c53589a71072046c305803708662af23cdc6f50df22b1437b8ac70b1e162431386290f352b0617f852d0cf61af442c8aab90e621c24bac6fb0dee173c2e88a7b0dea1be45628ac3158e1bac2c4836706b62aac53582ad04a22fd4560867b10b2216c389871510e220ec3058571086e1af44ba82ff00ce3e5a560c6f50df22b142c7836706c2132426684d109aa2b0455f8abd134e116408d802d000d2fd637d86f70b9e1bd437c8ac5158e163c2c486270c522afc1f284849577164c1b3836500ce02fa555c6fb0dee174437a86f9158a2b1c1b0835b06a618743118283155618ac620901c94f729ec30e8a7b0dea1bec56186f9158a168453586f7158e0d842e88283155618ac808862318822aea5e7cbf520262f9253dc6f50df62b0c37c8ac50b3e2af437b90250ba2173c81383f306de1bdc37a8ac70df22b1455f8629179e29ea813c6f50df62b0c37c8ac50b4229ac1b0835b204e40ae0e2828aa0531c6c3b350278dea1be456286f7158e2aac3158c18a04b1bec37b85d1204e163c2c4847d0dea1be456286fb1586168453586f706c20d6c81250278df61bdc2e785d10dea2b0c37c8ac50b3e2af42d08a6b06c20d6c1b790258c8e408e0e28280a0430fcc038501f974219cc5cb501d85c22aea80dc1270d2e2f5a620cc4105aa2fd280ccfcb10b1405e43288189f670d941ad8fb2979f2d7437a9015179e27da80ac58906ce0d6c0b74f9782de27da5e7cbcf0dea163c1b3836106b603041428117173a2aac06489a6979f2f3c0a98b9c94f71bd42c4836706b62e740b789f7000e29ec37a858f06ce0d847cb800b157e046c06589a694f72d7437a836506b62f94117821d14f5404e1398b9ca0230d6c1a9862305c1403e16a8fa0a01b1bec37b85ce8fe31154383c0030fe220c4383500b831a0522804c5930b1e004400483c48dfb000c01186fd0e3f219438f5007895a0e52802c0c5000d400e13d81c2a00316c434449dda0020bcc17789dca003276417e8a069fff1bc426485430af13fde2208ff69fcb160437a8fe49ffb0d4c2c081a2827b04f40034ffb836605aa409c579102611ba7fcc309036604fc0b54ff5836614d47fa4ff786de0ef27fac5570b2d3fce26f847e9fe310ec2ab8feb0b2e0f1c7f7c4df06fd3fb630f82a09fd714bc298837e9fd31ef41a44f678b363d9c1094fe7838a07f27f2c5fb08453e7638d88168eab3e743aa4fe38e2a216a7f0c57908d6204e40687f790e61fda38cc719102615e23f1c2fd0a52087c1ed87a5102a1f8a43ec87f10f93f7e43387549fbb1394343476d909e1db25a4c5b50d112d1e12e8307038a2d245a383689fb7097418381c5045d3f660da8fd10b1e0da2141c1c5060e0a0a08ac1b5022906760d8819c9faf0c9416f4fd58ede3f4e418879c823306d427381189fa306d408c4fcf83620ca40ce46d5909e1cd2247c6ed0a9a1b52245c48f091615e27e6c6ed0da93f2e43987749f930d2441e883f0f81206e3f787fd909e21a23f2c87f0ff91d5e43f87e48d3f206c2cd469990621d5a34ac5890b020d9c1a981410a2e030c0d046938b260d9c1b2806701751a3637b86f50d1a1a5434d869f16151a3637b86f50d1a2b8c3498ae68d1b1a643468ae08f9f20243e74b038e061db23d0c6fb0df22c0a388c7110f411f26385879e8e031c041b587c907153efe1b68fbe8e67219c3994fc7801a0dea384c7af0e123f1638380029f8700340034fc186da3f02581c5a30b4a2c0a7e0c4911f7f0e2c22a8fbd8f92219c3f64fbb8dfa000a3cdc47f157d1c163cd81bf0e0a1e223c7c7110f1d3ee62e18f6e9f6f1bec37b8fa29f6b00441f3837e9f6708bc2e84fb18df61bdc1f385ce88a70db4229479783863e3c3cb4faf86c20d6c1424f7d80063df40e14769808a054c09a80d50ed21d2643287489f5b01140a981349f570db4315862904da3e7c22947f390121fca40fc81f0b353ea62cd8453103f207c7d3c8310fe13e9624383949f470f942e74fa186da11541378f9f8fe620243d84f9d90ce1eaa7c3c59b1f0e09ba7cdc011000d3e660668b9c9f2f163c2c4801309093e560a980d49f27207c2cd4f918f523e3e43287849f1b3e2c7c3859a9f1709d4136472990ca1ca27c4c2770b3609b47c3c81f1f0b20c43d74703909e1c0a7c1c70300053e06169826e8e1b166c410870b8e1a1c2c0014f7f8382000c7bec78510ca1bf27bdc15300b93de602682169eef0e2c7bac7c90e021bfe37f80029ee7206c7b8c8670f913dbe2cd8f67042d3db6427879a9ed71c1440ec81d0b353da62cd8f678f363d96427881c9ec710cc12885a30c11) (ReplayFast.packedGroup 6 0x3cc532806d06360d240c5807b0176260438d86fb0dea163c1b0833d049e028c53b818b006e29940788fd08e371bd437d86f9161a1a4c2688af109922c142b5875f01ee26bc15487bd0f021bdc58782ff0356018c3758b4301e203cc532806d06360d240c5824f014e29dc01b8b1c8d271bd437d86f9161a1d7c07b89af05521bdc587862b10b21bac2c7836706c219dc33d811b022e0a3c07680068b4b00c401985a4830b20343c086f70dea1bec587852d0356018c37c8b0d0dd6164c1b383650c9e01b40778a650a9e15e40c2807b014a02ec4c040ed8dea1be437d8b0d01da03ac582864f00d90a3e016802b0b4903de15481ab09aa032408640638dee1bd437d8b0f0df22c34027871b135e06b426a82af00c62ad434987b50d260a3c37a86fb01ee299438d89af035a16241b3835b02d6047409e8bcf000e2b94437813f062e1c74584877f0a92061a5e7c6f70dea1bec58786f9161a018c55a862b05f20a3c375813d000e2b9409f8b090a3e1a5c35c46938dea1bec07b8a650e3626bc1b0835301ae0bf606d80d9160a01b433582a0848f06b429680c9208d078e80f8b9c80c71bec37c82470b720d841ad82850df61bd4123859305fa163c34983c303b2076c0318a7706c20d4c81781b903c62e8630c82a0862b0dbc80641e38dea1be437d8b0d0e3626bc15784d5035a035c18a89810032093c08781e30ec620fc3c84315862a3e6c07c83948d27018c123828f0e360d841ad80391f5e02d41408247051e073c349863d14d5018e12382fd0dea1bec14786f9161a1c6c4d782af09aa013c37b8b0f0b26163c1b0835b078a005c01c8faf0502073c0318a1f0a5a0bfc3d180cb0c7a2bea3d1c1ad20790bf6147871b007e40c2123c28f0dea1bec07b8a650e3626bc2c4836706c20d6c1408285037240440f681c50c4e2a0c3d1824700da036430e861905fa03f4060816b0f7f0f9c03b42fd8dea1be437d8b0d0b1e16045de84bb2069091e37b86f50df62c3c17e828f01ee299437c8b0d0e3626bc15784d5035a1bac1b0835b06a60754550831f048e0d243df871510b619dc0ff864915ca0a844fb82de8f471bdc37a86fb161e2a0c17e80f714ca1be4586871b135e0abc0d6804f0dd6164c2c783c515e241141c88ba103aa2a8418f824706921ef438987a3043d2e8637b86f50df62c3c17e80f714ca1be4586871b135e0abc26a81ad0dd601b40ee80d906360c544c0824b0036215e1a4810f0f7e1d8642e8760862b164c1b38365012602f2147c6f50df61c6c4d7836106b6003c008828f05024072147c6f70dea1bec58786f9161a163c2c4836106b63e6207bc6fb0dea1bdc58786f9161a0d841ad835301ee0a3c15080f5000e003c0088281156a18ac80e8bce851f1bd437d871b135e0d841ad8315000e3e6c00782810c421be437b858f0b120a3c23e8646862b1bd437d83530b020d9c07b829f0342047432486f9161a1c6c4d782af09aa06b402786f7161e1bac09c80c5143e0a3c29682ff0c4e058480c867681ef1bd437d871b135e03dc30c8621051f1bdc37a86fb161e1be4586858f0b120d841ad828508fe30da07bc06d0dea1be437d8b0d0e3626bc15784d5035a013c37b8b0f0b120d9c1b0835b01ee001c007800900220a0455a862b062a035c147816b0f6b287c29680c9208e1dd4086428f81ae1bdc37a86fb161e0d6c07b800706c2003c1408ab505f21ed400486f9161a1c6c4d782af09aa06b4375859306ce0d940c680bd1302215c0868b8916ca2c843b0828f014e1c544f8c7bf0691215e37d86f501ee001c1ad8361001e0a0455a871b135e1bdc0648a1f00d201ac2ea4315a03a2ee45998109173903de37a86f90df62c342c7858106ce0d4c18a864f160a03dc25d80c503410c5637a86fb0e3626bc2c78581062a03040628bbd09763f9218ac58106ce0d4c18a81a0827316241b3835b027205aa3dacbf70df61bd41b0835b001e0a045f38ba104e62ad218ac0d70dea1be437d8b0d0e3626bc15784d50dee2c3c375858906ce0d6c1a989f102d6189c50f86770a5a0bfc42b88590e3a1c4c3da8871052a1ae418a868b209b0b8c57249f18dee1bd437d8b0f0df22c342c7858906ce0d841ad80c301820a1423f816b156a2bec4f8862b17393f9606e8b049f3312141458c3795f63e6455a45ff8df61bd42c98fe50bfd2f4e0d6811101661ede3b0885d0e811c6e825904f01ae1bec37a86f7161e1be458686eb01d2413407680eb018603045328a1f160a01b433784c90c9e0a9418d8bd3186e2fdc09181211f5619dc43182950e361eda827d04f000d414643f87b4a09f163c1b383610012046a826c58906ce0d6c82580c102d5412e1b383610b1e045a824c861206f20543b245a38b4640da823c2ff02c51e6e315879aa08b2c9c601839b181929c637d86f70ba1169637d86f514e2167c2d24a718df61bd45388af0a0870d941b08fe6a04b168481250418af240fe3b0885d101d1c5e38b8742a07b04443ba8162a07719643d5884b90ce212a81ccf9f04d516962d28a7694e316845385037803a2cb281ac64f160940ce37c86f70dea2c443278b06a0631bec37c85bf0dea2c344d78a7715e2169400f8b2c9f3318ac7cc502f86c20d6c140502d876e0dea813c71b0e8d409600c8b2c9ee73dcc2cd501d8df21bdc2c785890c8e)) (q (ReplayFast.packedGroup 6 0xdbc57e448b8dee1bd437c8b110e3626c426a83a9002e18740d5862700c61bac2c78581172e30bc33d80cb10b6218457e885d102a0dbc407876515ea043c217852b01ae122c25c8b068e370ea430e86f70dea1be45888063006e29e42d08c2f184a0c5430c8c3c862b1bdc37a858f0b02192424884b7160d0aa637b86f51442189c37c8b1100c61bac1b3858f06c209c4154901d0c8e1c6c4d8811b002e0c5438ec4330b3e1344562471b8df21bdc138901d0c8e1bd4588806301922e5c2cf8315862a2bca264c2a109922b1a2d1c5a315e501b637b86f50df22c442c7858106c20d4c25d82a1160e01b432780df17791a5629690470d2a1af238ac4ad01fd0dd637c86f706c20d6c003837500260a0432344ff801a0ea41bd40a3814629c2264c6f70dea40cc2648b068147028c1ad8365045e072c00380c501820d841a987150b1e160414686190976076c7ed900d09fe407238acba100d91c4e0d682af09aa0434824867a8d2b21e4349c8150ef5169637d86f90b7113fe37c86f70c8e0dbc1c941cb8396004c80e44c981ba2ef2051c0a306b60d4c16f418383062874504812d139d060e0c18a4f02462b8a051c5890b02028c30d828f8c3a145a051c61b0b120d6c1b3816d0dea164c1b2835309920a3c57182fd01763ff44bc8a4f02462dac040807f15a6028c209824485fb10541e8428f851e0b6417e44c98dee1bd45108a1d14121a5c14782fd85a62fea147cbd705aa2f0a0c2cfc90c1500f61d4803c8307049c0908a6281471bd405189e281e30b6410a40a38dee1bd45538a9f20362a32031c6fb0dea16241b3835b00c6028c0b78a1e81db0ea401d40a38146035c37b86f50df62c3c17f852d0df22c342c7836706c203c408e80ed002e060c57d8185099a06ac15780cb02221dd40af418381da03c437d86f503062c2428880a30b1e16241478fc308f90a3e28a80d70df61bd42c7836706c20d4c34a811714ca0bf44d740ed81e21bec37a81831612145405180d706ca0d841ad83531fb226bc076869505fa2992076c6fb0dea03c408e828f01da2bea147c6f50df21bec586836506a60d6c1b080a301ae3f644d784d50dee2c3c17f852d035618a4065815f0eee1c543fc846e81db001c37a86fb06ca0d4c1ad83610146035c7ec89af0b260d9c03180bf130203c40c18b090a220a3c578801b201a03b4593428f8b1e16241b9847c83071bec37a81830a862c1405180d70b1e16042a28af706a60d9c2a48a65034a105425c844d0dee2c3c29680f1023a15b403d8091130202545508249051e1c7440184ff0d1613b40628151029a0d6c170428f8146035c37b86f50df62c3c17f852d03560d941b0835b06a61cf43b980b102be005c0848fd9135d060e37b86f50df62c3c0c18ae50d2e0a3a0c1c18306b60d4c170428f81e2047437b86f50df62c3c17f852d0df22c34375836106b613f4401871d10de1ae4313862b050a2ad20c1c0a301ae1bd437d858f0b020d9c1b083530c3e188c15084bb00da2c1406e818481e3028c06b86fb0dea16041b3836106a6068453280f11612048c26489af01b201b40c18fed17ad060e37b86f50df62c3c1ad83530d161a5c82640f18146035c37a86fb0b1e0d9c1b081850dea1bec078818315f6032c5c040f18dea1bec1a985810146035c1b381a114ca0d6c0bb812115ca0a3c57d84c9135e032c078868b05c9132605180d720950a3e37a86fb0146035c1b3858f06c2060c0c2c117135d060e37a86fb06a6160405180d706ce0684532858f01b60364582806d08ae19ac25d40f18dee1bd437d8b0f05fe14b40d580630df22c34375859306ce0d9431484cd0d7221c4389875f101a15e480683c715ee10ac213898115e202fc8098033002e29dc4d782ad022103b637d86f5001a0dc41ba8af115f603b407840e98df61bdc2ea40a381461c4c43886f70dea1bec587852d0df22c3437580e90306189c7d741838df61bd4051871310e21bdc58782ff0a5a1bac35e40f18dea1bec2c9836506ce018c05f89810b1e0d8408d8b21003626ba076c6fb0dea163c1b383610196046c4d740e98f362ad2051c6f50df606ac03186f9161a1bac2c9858f0b120d9c1b2875f10b2028c4d784d5055e043c0868017019602fc57d898100362bc418a83c5090a189c2ce867a8147163c1b38361022e216403186f50df21bec58686eb0b260d9c1b280f1160a13240518981017e1694018803314ee16fc1568b59172e19e40a9818481471bd437c86fb161a03c458280a3055a03a453b40a38dea1bec0518ab501e22c1437a86fb0dd6216437c8b0d0992163c1b3836106b6046c076800b051e0a2c313867a81db0d8437a86f90df62c3426486eb06b6001c07682850c4e19da074c36706c2163c08d86f50df21bec58684c9101a1bdc587852d03561bac01b802b15e210d42bc854f14ca03a400340f18dea1bec3de86f7161e0bfc0d586f9161a1bac07880f314ca01b4152831b06921bd437d80a3156a1e040d580630df22c342c9858f06ce0d941b0811b0d261c6c4c08031017616942df807b172e2d640a981828e37018c37d86f5049e092c53b8fdb15051a4e37d86f5006600dc4c0824f14ed028e3de87810ebe1bdc37a86fb161e0bfc0d580630df22c34375859306ce0d9415480f7135e1a4c2b584c909a22c14578904b01e2) (ReplayFast.packedGroup 6 0x168453c81ed009e018c37a86f70df22c44018859f15e6168453c803713620aa41b8c06d0dee1bd41b0835b173a0a2c5c28ab704ea2e22154c06d0dee1bd41b3858906c20d6c0b7828b006728840648ab680631bdc37a86f9162200c4245803104a20aa41db80330dea1bdc2b9883d107e217c37c8b110dd60dc453c803703f626c426a848d0cf515ce03186eb0c150dc60ef85a4855b1bdc37d82190ba9019606585270f4500ce00b806d0dee1bd437c8b1100c60d9c2c9858f0b120d942b98571086e10bc4c18af5017600d4019806700ca013c53c89b1150a288415682fb0f46032c1b842a98062094403186f70dea1bac1b385930b1e0d945ba83bb184a13241548609086e10bc4c18af507ce02ea154c03100da30ec12880170dee1bd437c8b1106c20d6c41e8843107e1f1c3ca82a9136200dc53c82ad03ce06e4214cb97051609ec55b42a98ec6217c58a8c250dee1bd437c8b110dd6163c2c082af09aa19e408786490932035c154425180c61bdc37a825104a629e401a89828063005c37b86f50df22c4403186eb15e610cc2688429136203bc5ba8c2507421f6440a8841099218247b1825314f200c44c144c98dee1bd42c985810bb20fec2118af8885310a406b86f70dea1be45888af309a2018c2198017035a0abc08787670f8e1f6c1d0448d80da1bdc37a86f91622163c2c4836106b60a2c2428ab70c5a2bf2214c6f70dea2bcc00b83670b020d4c0d28a67209626c424684291765123637a86f7209626c457980170df61be42df81fb09921bdc37a86f916220abc03680630dd60d841ad828b156e123438e44c98dea1bdc82589b10b020d4c1b381a514ce2bcc00b84291751123637b86f50b020d4c1b381a514ce09ec5be84298dee1bd437c8b1109a2018c2cf84330dd6163c2c082af01b62c1c25f8649158619e21b8c48515f9061e40a874481ef094c21b80ae80db01b42ce86270dee1bd437c8b110df61bac0c3837101ee26c415784d50cf6216c42e883b0852404c2dc44298b3a018c37b86f50dd6269c4c140f780da2fd407b4375902a21044d3437180da03dc37b86f506e22fd44d84371809e03dc00b806d0b3a189c37b86f50df22c4403186eb035a0abc26a867b10b621743a0837112ea260a1b8c6f901ee01b40c386fb006a16e2154c4bf160d03be37c80ee81ef01b42ce86270dee1bd437c8b110dd60d9c2c9858f06c20d6c08d89b1030e0aa406b871301ee40741de80a306e2003c14043718dea1bdc4d883670b1e16241ad89f702d628840658afd08fa0c56061800681ef1bdc37a86f916220d9c1b0858f023626c426a82af0c4e01b42ce86eb0cf6218440a8765035a0aa406b810f030e216443987df0b2616241b2835b062a0dc41b78af506ea05bc05f8a21130603dc00c8ab714f23f6c074437580c610bc37b86f506ce16241ad804f13ee05ac510852b07ad0dc637b86f5030e0c54375862700da16741b383610b1e046c4d886f916220aa406b87130b120d6c57e837f019628840b580c106e90c561b8837314d50aa60c386f70dea1be4588862706ce0d842c7811b13620abc036859d0dd6135433d885b10ba20ec18a83a70b4a0aa41c68af900c610a480e806d0b3a1bdc37a86eb06c20d6c14081c5150a093430542a98dea1bdc1b383610b1e046c15489b0862b1bdc37a836706c2163c08d89b10c3a163c2c084b90553186437b86f506c20d4c26441878df201b4077c6fb0b6d01b637b86f50df22c4403183670b1e16241b0835b01de05ac0b78187023626c40368af30b3e2e5c596801b0212260c5d9805f13ed01b637b86f506ce0d6c2c480ef02de05ac804806c830f0d6c2c4836701de05bc0b586f70dea0024036c007018a04e40608a670c3201b2079d02514f103be37a86f70df22c4403185930b1e03bc0c383c501e50a960e48006830f03bc37a86f705522adc37c8b1100c6164c2c781870b3e16845798a79077600bc01a80a306c20d6c811806e830f061c37b86f505522adc1b0835b03da0a020c3c6f70dea1be45888627030e0abc26a86eb0cf6217c41f8791002e0aa455b806306c20d6c53c825103ce06e4140418781de1bdc37a86f91622018c4d88187006e29e42d08c0c830f1bd437b80ef0df22c4403180f395e6167c60640ef8dea1bdc1548ab7144206ac31386f91622018c37583670b1e0d8430e831515e610cc2cf84d1172e30bc33b80170e3a0e8419d8343054a0ab415787d30fb21f545638a79136221fc40a885d0062045c3bf88610e82260c06b80f301de19d40598b0714ce054c24681868cef018c37b86f50df22c442cf83670b26163c1b2836102362cb44d8801f003629e44c181fd208602fc0e487be862b1bd437b82a9156e288431386f91622018c37583670b26163c1b0831502360f0c4d880a3055e1354027801107ce2bd403b842f0a56410c53c85a10cf6216424bc8730fbe0f5a18ac6f70dea1be4588831509170ab41578a79006e26c218ac3a9002e187431386f70dea1be458880630dd6163c2c0871b1362135424585a114f200d44c18253086e1dcc33b8649096e2c1c24b8af506de2bf40658b93062a2e3a24bc1ab0a56015405987470e861f1c41f88170ec615e424b810e8ee7018c21b82530dee1bd437c8b1109aa06ac42d886110ba20543a087650166044402a80cb15ea))) (q (q (ReplayFast.packedGroup 6 0x6cc0b740e985fe1aea05ac00d205901e626c855d0876165a036c1ab05f6014c0b1406984ea09ec6f1404f80062c0c0984033855e13542bc903f021900c60348079006201ec37b86f500c60d9c2c4835b0066005c05a80071306013c0d78253086e02c4510873d02d604f409c813f10fe04745738a6716161dfc18b8549031100ce036836106b61bd437b858f006616242428afd0df22c4415486f50dee0d9c1b0858f023626c403680330b12121457e807906b62ccc5ce80cb021228845dc89f702d501e60198009001e0dd2034c6f70dea4054510804f806601b437b86f50b1e16241b0835b090a2bf402780cf03c5013e37b86f500da163c0198589090a2bf437c8b1106c20d6c1548b9c806700cc03686f70dea1be458883670b26163c2c4836506c20d6c0068011002605bc05f828b023628844c18ab7136203245ce8b210c5a006c57e837315e500ce003803300da1bdc37a86f916220d841ad8b9d00d20ab2019c0330dee1bd41b3858f06c2013c1db811b136201a457e80cb02fe2882034c06d0b1e162422e847e809f03bc019c03100f601b437b86f50df22c4403185930b1e0d841ad8033009e2bf426680690b3e16845798a79078600d401b801704a2260c4d881af086e02c41578743107e1d8c08880cd03c501a637a86f7009e2bf437c8b1100da01e461d404f86e200cc018807b00da1bdc37a86f91622018c2c9858f0b12167c2d08af314f20f0c1b78373006a005c1288af5000e260c21781af01621d1c3e3881708fe116422d8b07161614747ff403380c61bdc37a86f9162200cc579859f00da163c2c4806900260df40038f9700c61bdc37a86f916222bcc2cf8bcb17e21bdc37a835b06a603a2019c3a9009e004c003806d0dee1bd41b3858f0b120d841ad80330182031408b80f3050a11fc0ae89b0806701b437b86f506ce163c2c4836106b6046c079816b050a00cc4d840e985be03a21b8c06d18761bdc37a836106b62e5c1428bf104ee2ada074c2d315cd013e37b86f50df22c44031836506c207f453c85a100d100c6027803101d20dc41d783a706eb01b437b86f506ce163c2c4836106b60a2c08d848d090a2adc4d8837517390dc6074804f006201b437b86f50df22c44031858f0b120d941b0835b051601a455b85a114f207f41d4803706e212144d88375819a2bf2074c04f0dee1bd437c8b1100c62bcc2cf80ef00d301b461d8be10dee1bd41b0835b0851013e0dc803100da1bdc37a86f91622018c1b3859306ca0d841ad804f130602f405d800b00d22bcc2cf8be501d20dec033828503a501a603686f70dea1be4588806307520ebc01a80e914f2168461d404f806201b437b86f50df22c4403183670b1e16241ad8069009e05bc510837507520ebc24280e915fa30ec5ce8b5d019e16840298ab714f2071454243758dee1bd4034801700c610dc01883810df22c443758af30b3e13441cf83750fb1013e00b8063086e094c0d7803107021bdc37a86f91622013c05987470f8e1f6c2458af30b3e13441cf448b806201b41d48c1901d31bdc37a86f9162201b42c78589090a2bf403cc36106b60aa2034c03100da1bdc37a86f91622163c2c4836106b601a4027800f01d22bcc03c8b9d01e60e9c24282ad95fa0aa631681e3850a2ada079c06d173a1bdc37a86f91622163c2c4836106b6078c1428ab70c5a2bf4310847e80f31bdc37a804f01d22bcc1b383610b1e046c4d8809f006201b437c8b1100c616240bf8a2101962bf424283a700f203ca074c6f50dee0d9c1b0858f023626c437c8b11055a018a034c6f50dee0d9c1b0858f023626c40dc806d00c616241ad816f0552288406580c915fa2adc242806900a601545428af5038a0dbc53c85a50b4501a637b86f50df22c44031836106a62c74156801915e629e41b78b4701d100c637b86f506ce164c2c7858906ca0d841ad8031017a260c034811b02de26c451082a901962bf42458ff72019122e03486f50dee164c1b28367006202f44c186f91622018c579859f01de2dd459680a116b10aa659f8b2101422d92034c6f70dea01a4510859306ca0d9c01880bd13063ec415442ad89aa10dc12981af0b3e006c05983a10e8e1f1c3ed42a98dea1bdc1b383610b1e046c4d8806d0b2616241de848515e62bf400d80cb164101a637b86f50552001c0358069055a2a12154c6f70dea0aa4579859306ca0d9c01880bd1306001403686f70dea0d9c2c785890b020d841ad811b02d626c44fb80c5027e006c23f84b916162cac57e844f160d0aa6018858f0b260ef4008817f0dea1bdc1b28367017a260c2c4858106c20d6c1a9811b16422d945c7816b1362006426489f714f22e640d28b7d0bfe299c06c81d5158d05fe03686f70dea0d9c2c7858906c20d6c08d816b1362001c0628ff3050a057657e80cd156d00c637b86f50df22c4403183670b26163c2c4858106b60d4c00b80310b3a167c2d08af314f209441dd8037006a00bc4d88983035a0abc26a8437055202cc5e987450e8e1d0c40a87c7107e1f0c40b8763021e035c0d28a6701b62c1c25c815d00f240140b5407980da1bdc37a836106b6288406580c915fa2adc1b7828b038a01e20aec6f70dea16041a9836701ae069453386eb0b120d6c59d816f02fe0604510834902ba15e2154c6f50dee018c37c8b110062) (ReplayFast.packedGroup 6 0x3edc5938c1106b61bec37b85d106ca173c1f6822f0b02164c59384231f6e07640e3800704320d841a981dd03da0a3455d809701ea0a8430f8b4f17d6308402385c305aa1e52593c6fb0dea17ea590c5f70dd12c7615b8686962b004c1bd4b11848a095c0ed4b0f8666068a586c037057e046a585cb6d16de165a2d4c6730b512c2604e8099160f096405f485f8462217a582c3c50afe12ea264c23103fe1322581c491071526c624a89b09603137408d4aff95563fa257ec28d03b52bee118828d0ef5132626481dc86bb0d5c1ae828495f30a4413741339f8a1dbc0994af7860e09541b44af596ae2d541b44af3896e03fa578c27103a12bb607e84dd096d2bae248838895d310f41c84ae783de0762572c15100b909462228250941309dc5044ae3872e121c1c947438e86077256dc2910ef529ce1db8a7295b3103453c4ad7856e1a123c4c7891eda0852569c2150eea09b2563c3a9072518c63598630958b11d41bf4ac380220dea560c00506fd2ade0fb8ab5852e076a553c39706ed2a863e78388951f07cc0ec4a8d88d21142542c7130f3d28861488a2095070abc3c84a7987460e4253bc237042529d611b8f6694e700341be4a6f9fbe039a535c7830691299e1d3839294cb13b422a4a2184ea09aa50fc39708ce0df24d3c397134e0df250ec39b07112826148826a93c70a340ef81da8c6719cc3194817902e166a4e7cfbd08a126c608480e50d323f124d7c70b0f6209aa4d3c46708a1260e0ee81d90326260615982a092eb0b6c4ba427d84fa07ac0e8497984ee09aa4bac2dd06d121fe2a0831101dd21ce11e81e903b121c63d9826a90d30cbc0d2486788d23762432c1e1037d217e14681dc90bb077c0ec485b8fe61e32428c24303b1213e234827720721142423c28d0e0b07740ed823103be1c12422c23104251c163828212907f180c2fe483d8486116a41dc0a11f061cb402d483184ea20be135882d9f22070a413c1bf0426077c412c23103b1208e169882184da0854138821903a5207e33986578d3e212c32b481b80260dfa40bc7f308a1205600981d290231bfc407cf7107111d56135875501c9203636586529017181c34acc410f9515ce1b68572855310d41544033835a00ca0d5c1ab0d2920263778ac080cb133c03242ad899e0ab201ec00d007903a637780e88f371bc43cd47e98df240023e3c6f9169119ee378867a82c306ac0b0415f8356057a0b1c1ab02c51b4637686d08da71bb436946b78dde1ada1c2c36b07090e261b58388816706bc05940af835e02ba305c6f30c1504460d68110821b06b4086410b835a042a087c1ad021d1ae637786b88d7b1bbc35e46b58dde1ad235dc6ef0d75181e37986068efb1f1c3be47d9902a1fa23dcc8150fb11e0e40a878280071ee400147b38f721eca3adc7b90eb51d463dc87508e4f1ee4393477190121dc23acc8090eb11d3e404874e8e5f2024397472590121c923f3c83f0fcd1f8641f87e08f4f20fc3d347ff90ba1ffa3eac85d0fa920164398804900721fc40147f99062211a3b7c8310edd1d36418874c8e5b213c39647df90ce209a390c8670e411f6e43288448fa72194412459b9042166a2bcc8170af11f2e40885788f8b203c2bc47c3901a15e23e0c80b0af10d263e183488e1f1f041a440038e1e000a228c36d08a111561b68454816306bc058438b86d60e2a0c5c1a9031504e637b81388f7f1be47ee4251836e09420aec1b702b91ef600890208f77004c1be40f7835e03da3dac6f3134d1ebe26f8ff685070ae414140bf836e02fa05cc1b7017102de0db80b6817b06dc05e40bb836e02ea0b4c1b302d1059e0d9816682db06cc0b641a5836206920d0c1b10341185e37d8616823706d408d4117836a045a344c6f90d111ba637a86e88d0f1be434346858df21a12341c6f90d051a0637c8680833f06c40cf41a38362068a373c6f50dcd1b9637a86e48dc71bd437146c98dee1b220f1c1b703c51e8629a8ff88f2b09bc3ba82148f230d242bc8f9d0f891e163dd83488eff0d243e387c48ef709bc10b87759fa61eba3b9c18d01311d9e21083948ecb03040c6814e8e8f166c7b2882e88bb170422e47459ee21e1a3a1c28d04dd1cee00683c28e73170436685be8e6b03f433580fe870f3dd41c3471d84ea06f238dc7b90e751c4e40487388e0712641c5436780920d9a375c6730cad19e628883d08ceb195c3e685a390622142214c6f90cea1be42d187a1085119de1b583868ceb168c57785a114dd19161b58c028c5b070c2cd90170f090f0630487ca86e31bec37a837086eb1bdc37a83c106ea2b6c3478ad88c13213c41745ff90ca1e140df45d58d9a1a921e0c6f70dea0f0456b45bf8d4a3dac43445a38df6168a2d2c4930919168e53987a115d915ce352881b08a91346060818d0209133624c848c89930a347c3448d86d63dda245c81f08a9117636685ee88b7063404e445990ce20b2214c59f14e90f0657f869116010efe411859a86eb1a7434b803080c7179c2f1806286e702040418a3086e32a3c57585e115d10d9e0b9808d00061c0c39a42ad8356032c15581108553006c125805317a505be2c88585061205ba128c25f0175078e2258267017906261df858d078105fe22085310b2d05ae379860882bb112405d41398c8a14e436440f38dee0af4320868481df)) (q (ReplayFast.packedGroup 6 0x1c527e4c1b70362025a7dbc76113e12c6e0db81b503be00640208b1a97f710fc5fd4fb385720ac40ed4fb1860e0c2c2eb4faf801e08ac0e94fab89ee11527cfc1471f3b14d407747b7856207420b5c253086e05aa260c2af09aa043c3db80b0897b13042be84bc9f33136425b4f978862148c3e24f918ace06927bbc4f708a53dae26f84d70725089e114822305cd0886110822705cd3d9e198855f0cda1ba27b2c40f083e01e417483a507253d8e00983e5162a0dfc2e785d3074a0e8c29c863904520ba436484110d520f2261ec415079901e61c68079162a14dc3dd4ae9979e2ba430b4c3b87220e5426c83c4986f096c5b58bcf072130be20d83cc984b1c7c0104c218536077260ec49308a102de43980b68073002c0f68645152221cc0e88241007200c260cc557084530460f6800b15ce0744322866b83b60cb415880308073002c01c815d856a076a01cc03902ba19aa606c3c50725302e19b85670345300e0f782b703b52fee12c809301752fde27284e10f752fd619a8b2097e3158c5f5c3310dc92f9e19586e480f301e42ae87bb09ae0ba25f2c01306fe0f3c58a84df0aae14bc21d82e882ff15540bf4be1888a02fa5eec53f01dd14ee29d80ee97af0f3422185d0979f111c30b4bcb801607b45dc4bc3848607725dec53705d12ee60e7830703a12ece0f781da9753158c3734b218ac62c825d0c2bf01f92e761cd8b998212008a586c4e716192d765ae80e4972f07e40ec417f89b205fa5c9c65f163915861f183a505d103ee19780fb0ac206925c7c5650ace18025c4c1ef0b792e160db81b5001607b401c4b818096000a5bec4931f7d2dd617081468273004c18585c702720dfa5b7c5d10ba60c2c29e86c896d710f42fa825b0c2d110e221861696cb15840cf4b6181ce0e2c5aec75b0fa12d662ae82e88def171437b41438652156c0a181a096af0c347fd4b538cbe2b5a5a7c66515ad1f1e26d868685830b043e341618a5a2aac7e586bb05b205825a4c55f066219b437244e987ca0f32161c4e90586046a5a3c267017d2d0e26c84e70201002600480ee94d312d41ca499d933a29a406589d0967f0ecc2de4b3b8a1e0f3a561c3f315852bde30685fc95e301dc038825f01792bbe30685d283ef07dc14c81da806300c457b4975806225d20bfc03102fd01e601880788b2f00c47f8436980623fd2174c0310b2d0b9e018836885130b9c1a582e8850f0a241aa82869533194422a4a0795322982424c123140d18d631a84530fe6212242dc85b08a52b36388821095930c8c3694a2d941a29540908ace8a2703142898148945326d4516812714511d0e1188742954b004c0e74aa38012401254fc2d9042d2a761cb867695371c4410a4a9995c2048450d436580920d9254bc2d50ef52a56399808a8e8f1d1c22e4a899f262a1e7c2826a950b0f4c27683c88ae71b342b9448b892a122a538c36b0e19293e28883ce939f2a1404649b1948a28e406e89948f931a3c52746fb9592177c56646f987ce0f3237bc2d51f0d195e14886568deb1924368466b801607b401f464580161912329c7db103119160f681ce8b271f24596458f84f607022c0ca9d04d910a60ef8af086a7220430341fb939e0e2a0e5c49108a900c659f81cb1f6e0d4c0fd8c0d1806163c2c983bb006208c437d86f90dee16042e785d107da08645a786450b8a3084311861f181612dc60e84910ce610a457781ed20890dd6339865286cb05cc046435380620dd47db85930b1e16041b283530dea2cfc122841520220e441ca83c503da002c0ed80070cd603e425d46f580620dd41b28353048a10541ca858988be0f421bac6fb0dea104c2fc43618f9e19da1adc1df043206fa0e5ca8713621a2c7db86fb0dee16242c0836506c20d6c1a98a710b9e187430c83ed06ea08bc1e88517203a072c0e289f70d1b0a840ed437580620d941a983750826105412243758dee1bec2e783c70d160d6c1a982e10d1a0fb453883650c32187410c8fb7006208c42c7858106c212dc1ba864516a62bd42488b60950f3edc4d8861b184126c67db8c188c5f012438540f581ea0682227caab0f85028e32a85a31f2500c637d86f70b9e0f94018406386da26c2018c06303b200c454f86fb0dee173c2c9858f0b1216041f68b3b046e2c2a018c6f70df6173c1f2806303ba0a340ec8a9f0df61bdc2e882190b9e1be42c785890062028c60c844f183a1b345448c211546188c23d8283152a18bc543444f98321bdc2c785890c42187c3358c0b08f630845f58395078e2a6c3478a99089e2a5a544c0a3183219cc606901117d620c45ee40a38c36186461086cd183900c603181d90df61bdc2e885cf0df21bd40188aa5151230641f680a29513189c315828315112cfe37b86fb0b9e0fb47d94b3b882a026c80983909077010c41d4b338bb6166a593c2d5008e1e5254fcb271f6e304254ecf9f08a52a6e37c86f70dea2a7c54d8a9d0d223eaa595c69f0fbe16b255dc6770e4f1c9c3e8488198822202549c61908fd2a460f681d886e30fb41e6406383f62aec7db8b270df61bdc2e885cf07da07641ad8365045e163c2c983bb03da411460886fb0dea0dc40318a910bbe2a4a322c64516552cb602382129657011c7b341fb9f6e1bec37c86f70b26163c1b2835b0b6e17442e785b9077a0fb40fd822e9577) (ReplayFast.packedGroup 6 0x15429581bd0ef2058c17b80c915610bde1af8359050906f60db8977086e05663f083d882ab1f240d88a47023e06dc4bb81b513560cfc1a082fb02b20bdc0aa82ff14fe2ac457085c915ba18ec00c81bd14da189c141463b836e25dc21b81b5135616440598bd3030e133c26a884115aa28e4305859d206506f653f8ab1036e25dc0da89ab124a0064536870b038a1e340de863b17c541fe35e8431089d0616129843703092cde0d981b712c628043e4824b04a6276c2e4897a966b06d40d989930c7218ec50889ed019a2e1a35ac5c714991a5621b86950f69125e2188055092e1f0a055c1b103661f2430d8a5d08da048c56f81830a8e1bb40db89670a42262c31381a70c7e19045218a33099e032c15380aa88db1f2452e898b0c36189c0db81b1034e06cc4af89bb15be15240c186ed0d6a18fc32089ff13ce146c26782a7019a02ae5d184f708da298c3fd87f7167a40a43e180ab02211ad60d881b313760c8c2a481b712be262c2c8835f036a2124526851f0d6a21bc43b887d18821b4436986490bb21a1c2ce87b5140616c42d78b3713a5297630d86270f9216441af81b7036206cc0da8127025a256c4c28adf03061a742a3831914ba273417986b710de21dc43e8c410da21b4c32485d90d0e16743da89c90b6216bc59b89b294bb06c40da81b3130a18fc32089c3136e285e0668ba292f706c40d98a170242297200fc1b103661f242c183510dca060c2c8835f0d0e41540db81b50c1a16c42d7804120fa2cd400c801f12f541f60d881b313aa048451350718c3241c283dc019055602cc0ac877ea0e316441af8687036e25dc0da89ab0c1a16c42d78a6d166f010400c8b35966e2cd43668b2e95bf160c1a8907094731f2451c8ade940f1f240d881b3140d41e618c86d0957316441af83590b16032c064828508fe2ab252fcf950e923eea51cc1b10366297a4f9c7c9036206cc55c8a39024627ca83bc1b1036a001407f50758b22162c23f50738c1a41bc35385cea0e31864372506f8c1a17ea836c41b07a141ae13b8b7ea0d30a14558506784a6181a405c253086e202a541c4d515051966366865894c70fb41e747c9836206cc0a583cf07ca2f1234bc7c90d2e1a4453147c98f92291a831c1b3036206d44c284cb09aa271433089ca9eeb3dd41c24ac9a052409c831417d8aa62b2207bc17d086e094c3c8834902ae056c0c3903701ee05cc086417d84a605f2168c25309aa0abc17f906702fb05f40bd81770692061c81b82d0a0cf0bfc296843704a6135415787910af205e40ba902701ee054c01950618362291c0d983230636060c3318ab8a06b40dc0c384d320c93ede2c881b105560a9c5138a370c860b0256bc59106be06c4442887b0da2192434286270c7e419a330c5910b060d7c1a88661206a1a12367c66303051ae6155824f00320d247db818720c105ae0d881b30242198c0c181b712da10dc178859106be069c079868715ae415c53086b10b3a189c62186b910ee21e462087190d9e05aa331c5910b060d44331903515ad419e35c8a60a0cb006c21a9063822241860a980b29f6f00641278fb70221417e00b83c2a0bb190c508449d8f8a1ffc24e505b836206cc09681270d2e273282cc1b70362259c1298a48943706c40d98a4b02462812424c1b10366212250cc1b70362259c21b842b149217c4520498b836206cc0da898b02462652168c0f702a60432165c1b7034e06cc0da8a01143628644b18993142e0b2c16886ef055e094c21b877f1086181a52fca190242297a82bc1210a5a298282ac1b1036606d44cd8121132529ae06c82a314d6062a829c1b103661a743488a06949b06c40d9868f10932124526504f87ce004437c83cf0b2e0dea826c4911519412e7b582e890cf219c7604b578a6a2d5a824c70708a5411e1b68c8aa08b08740df504386da3c6a81fd01d181940f611b85c30bd940e629a816ca06b186c3725033857a190c344503184be02fa817c049000540b623b847905d140961f283cea0470134001501f853e2f0a80ec39308760e5280dc30f04aa08ba4e7c9cf042d40661e7843907a1405e1ef8a4e86f300341bc5015887a185a809c22b1f5e0fcc09cc5d30272175a808cfc50e9a3e1406a812704d9402e002900aa01b159c37250058b86166a800c21d1f2a070c3a6878a9ff313a42ab83ce9f530db47d44ff5874e16ea7ecc1ef0b752a767ec844d0b22162c2768ff507ea0f1c7fc900108ce401422987ed1ee211f454e837a8e031c043f650019fea0f1c800837f200b00147fc83811fb211342c88583036206d480280ff201303f414f84b6a00b011c0db81b320021ef47fc8ff507ea3f642768b7d168140062768fd91fea0f1c7fc804707ea06dc0d98fbf090e124c8008071169940060d881b5000a03fc5d64ffd836e06cc00780709ff33fe47fe8fec9fff08c422e4ffd9fb63fda7fcc1b703661ef47fc8fdb17fd3fe60db81b30f7a2c2a7fbc04716a13fd60db81b101320dc47f64ff1808e2d027d0c4951f4115ce2e085729fdb011c0258b389fcb12442498bba961716442c185950b16012c5854735836206d406087349fbb06dc0d880989fb706dc0d8841501313f6602680471fb20d7c1ac836306a22bd42888b449fb306dc0d987bd178a14446034fd3905a09b27e5c27304d91c560d881b50186)))) (q (q (q (ReplayFast.packedGroup 6 0x1a440c180af141e02042a88a6b150627d43318a38815f1a2c2c18351036206cc3e48a07003e280434881830dca1b9c2ec80af0cb60b2a0aac1b3003e280417986ef021a06c44e38317036a264c3e4859106be069c35d886f10f221ec43e877f05460abc15389f5147227b433181830aa61b4438c8649099e4174342410d8366007c50081b1138e0c5c0da8993036e258c3e48591034e15dc2b88431086e10ac516897b141e172c2e38a0713ba02bc35d887b0efe0aac15182af13aa27d451c85b1172502be3e48583036206cc1a8868b0d2201b60c185f10dcd007e3e4806d015e0434167801e821b06dc0d887c900da04844b681b30de61bbc4bd8a610b8e172452a807500aa2c4a057c1b703621f24036812112da160c1a8824904a628c44bd8247036e06c43e4806d024225b4129897b0366092c51485c9140e1ac434b82d317f1007e0d887c900da04841789055034e06cc1ac858b003e15ac2b784cb099e13542698a5b14b228e452886611f6e060c3bf8ad70d16414c31f86c8803f06c43e4806d024241540d980af05460abc1538a3b147228dc331818301ee281c82b86b120a603a443c886f10fa04342a68a5b0cca007c0b5897a821b06dc0d887c900da04844b681a70e3210dc368897b0c92007a07bc59106b2162c07986410c3e1b22057c1b703621f24036812112da0bc482a8591034e06cc2ca870f0efe3fa41a487e1188221ec81b903514a203dc35c80af021a1e4482b852b02ae149c516811114b2171c00b836f12f60f142ce8184821b1f2403681210362289c52881b712da0bc42ca83630ad20434303897b0b66185c0aa8a070d761a5c2f885f306e6295a0aac1b703621f24036812112da06cc2e485c71452295402983da821b01ec0d887c900da04842c181b30b2a0d442ec83fd14ae108c1c68a5b0a9a087c0c140af834e01b41788fe901ee1dfc43d870f18821c5c0db81b10f9204844b6858303660d4416880af0ad2014c02a8a29145a17342e58a0712f61aec833868b0d2e176437340f7836e06c43e4806d024225b417881b3086210dc516897b0b8e172c5038a2900a60582036c7c9036e06c40d381b30b2a0d8c0da8a47135625dc0aa806d021a06ac51c86f109aa056430d8adf03060c8c07b8add037a167430b85d9068a2b445b58a8b049201fc38787a704710d160d387c90362291c0db8977036a26ac0d58a390de2135408681550366056430d8adf03060c8c07b8add0aa601b4215808105a2092c53f85c9140e14b438c88790d790b4638787910e2e056c0574159836a26ac0d58a3909aa1bc40868155036e25dc0d88a470f92069c0d983590b16056456e82d101ee2b8419186c905531a9c0c141598362291c3e4858303660d440ac8323063e060c54582478be6087e37381638c3e1ba20acc1b5135606ac51c84d50de204340368155036e25dc0d381b30b2a0d8c0de859d0c2e058c3bf815910f629fc0298b5b00ea171c503852d0d79058e0da89ab035628e426a86f100da05540db89770362291c3e481a70366092c1248a7f1516058c2e585f3140e2b3c0c1852d0d7a10c42a9844e837b1bc4404867b15c2218c2e4877f049629fa0d5c10d00da05540db8977036a26ac3e4859106be069c83081ab162e1a242ce818515ba1fa42d78a6d0082006459841ab8f924184086806d02aa06dc4bb81b5135606c452381a70366186c56f81830dda06ac56e825301ee1dfc2b784cf10f62b5435e863f15c106ae0d881b30f92186c56f9071030504360368155036e25dc0da89ab0362291c3e481a703660d1415182af054e27cc51c8ab10cc6060c2a9810d0c82190c5038ad50a5a133c06586bd035621e402980550e3229fc51684370b962b72086c1b513560abc51c82a313e616445a9406d836a26ac2c8862700da0a8c15789f316a628e2036c3590b16189c0de8ae10d9206d44d5859100da032c56a862308fd01b60db8977048e29fc1258155036a26ac3e481a7021a15d42b784d500da28e43499061069104361ac858b0c4e06f457086c9036e25dc1238a7f036a26ac3e48591036206cc1548acb021a14ac2938a2d15aa0dbc311847a821b06dc4bb81b51356091c53f82a91596014c125862702aa06c452387c90b22069c03687a30eee1a4c00c876114da0434160817514721bc41a441bd837a28e43148ad50c562ac40da89ab055e0f640db8977048e29fc029824b0c4e05543e4859106be0d642c5828b090a06e41b7821f159640d43d241bd8c4e06dc4bb824714fe092c0de8add0dde05540da89ab0f9216441af81a70d1241843f485af14da2b2c155903506910f6631381b712ee091c53f824b037a2b7402981b5135616441af81b3159e01d41ec8a390d121fa42d78b1b14d90f660db89770862091c53f80530496189c1af83590c562ac414581b90fc5091e31381b712ee16441af835902c6281c0ac824f04a629b456e87e9147218ac8158ab082b3058c503852d036e25dc0de8add0b962b3c218805502b206dc4bb8163140e06f456e85cb159e01540da89ab06be0d643bc824720d106f629686ef02aa06dc4bb81b5135606c452387c90b220d7c0d381b305a210dc51c868920c216743da8841108631040c3877f20f60a8c53689f30582198c565818309a6154c3e5416382aa06dc4bb81b5135617242e68add159e) (ReplayFast.packedGroup 6 0x4a421b8435140616bc4fc4129836e06cc4af89d30032093c09480b0821706dc0d9895f13a6006412782ab036226ec1af85910d1216740d3835900f605cc040817913fa056450186f30f6a06144208843206e29ec08581e7037209e414589e682b3160c0db8595036a16bc306804108462c8c0aac4b5072504a60db81b312be274c00c824f06be1644344859d0e82061c3ea88410c16280c2d789f90223134c1d0410d86be164400f846d0d12167407986490f9206dc0d881b3036a04b44ad8985021a26cc155824f003204444e485af0c1a01044de8b2f02521e4c0f24129836606dc0d8895b086a06d44c284d30b0616540c387b901620e7c03d838107f6108c4e04111836206d40d987c9003e04b44c281b712b6006412782ab117a04bc0d386f3086e1ed441b8841108621f40c38a7b0166079c7e28f830e9a1cb4088906303061a7483c4111a06e0aac38c81110a3a146c7ca81bb00b9029e3e4801f01ee0d7c2c8846d0d12167405382c102aa06dc0d9898b12be280c09489f882ab0d7c2c8801f08da1a242ce87c9036e06c40d981b5025a256c4c289c9137a04a621b87b509a6006c42087b90741043600f87c9036206cc2a38543030619844e240f7836206cc50d812d139503ce00f859106be11b434240a7803e16441af81b3014e281423687e8814f007c3e4859106be06c40d9812d139629743f4401f8f9216441af81b70366007c500896301e6093c12989d512f6029c51c87e90b6202be30c8686814f007c07987c9036628040db896304a625ec053824f13aa09244f083430362271c0da899309aa02bc08780d902ed02be00f80f3166e281c0d981b712c6092c4ed87c91402094c4bd85cb141a14a42188341068e06c44e381a70ebe1d8455587c50d7615440578a0e815305cc0bd9041021d029e0d981b712c6093c4ea824913c2092c4ed81b513260d7c2ca8363002e006c05480a7141616cc0fe86170456090c59c40f3836206cc00f89c7036a264c0db896314021f241af835902aa03cc0b98129067e0bbc16382ed13b627b407b8a3909aa0434087801913aa071459a828a821b06cc00f815501e601ec0d889c7036e258c03f89e10102283c0ab8a0102520bb44f680f714721f2417789db0b9225ec0c1816102f6043418b875d0ec621f462081ab0c16168483e4129836206cc3e4801f02aa03cc03d89c7036e258c03f89e10102283c0ab81830dda05840bd817314020c5c0da89930b220d7c0d3812902d628e40ac878513e221f43b086d1021e192426786850c7e28420b5c4d5055e215a0abc36306a217dc122412982c206cc00f81b1138e06dc4b180f300fe27843e4817b02aa28040948317036a264c46681a70032006c4ea8a0b0e16055c51c86f1055e1e144f8887d1fc605ac15481ab83661b44326817783aa27d20b0c1b3003e06c44e387c902aa280409488cd06b2162c0b040f382aa06cc00f8a010f9206c44e38129119a0d642c580f302c31a2c3648adf03061a6c38640f38366007c50087c9059206d40d9801f132605540db896301e600644ea801b1416055c51c82af0de228043e481b1138e04a4466870b062e069c1a4878513e21e0c43e8fe302d61a9c0d9801f140206c44e38317036a264c3e4835f034e0d440c1861f0aa6062c53580d702c105ae0da81b3003e264c4ea8a0b02ae28e415784d5105228040d889c7062e23343e483590b161b243138adf0cf6060c2a986d3166616aa0abc1b50366007c4c985910582186c320863f13da285c50840f382aa04340d9801f140206c44e38317036e258c2c8835f034e02c40c3815702d628e4342815901e6186c4f68b1905da0d220b5c1b3036e007c4b1810d0362271c0da899306be0d4426080d701b2058615089f482af06cc0db801f12c60434058873d10fa061c50081b1138e0c5c0da89930f9219240ab8a390982036406d817713ea2854368866d0305055e0aa81b3003e28040d889c7062e069c0ac816106920bb40ab416183661f240d886ed05522c620acc1b50366007c4c982a702af03dc4f64155821a06cc00f8a010f9206c44e38317036e258c50381550ad214a42928a2d1422055c0ac81830d6205840d580b10e7a05ac43e86f4835706d40d98993036e258c00d8a0b02fb0dbc60f416b82ae06cc00f8a01140e0bcc37781b1138e0c5c0da89930b220d7c0d3873f030e2aac1a486b7055e189c3428a3882c3056435881b103661f240aa8157003e281c2928a110a5228b44e381b712c616442c185950b1601ec0b98081177e283c0b084230e2a0f9423e4161803e06cc0d889c7036e258c0408a0f00fe27843e481590306055c0868a010bb217d40be835312f505660d981b1003e271c0db89630b060d440ac8a0f02c201fc4f085f71642187c3734161803e06cc0ac8a0f140e05542928a1103621f242948a2d0ad2280417986ef021a271c18b81b5132606dc4b181a714d627d43318a39055e1c3c1a487170f0602c40c580170036036c5058a15071a1eba0acc1b3003e281c0aa8525142206c43e48529145a15a450082f30dde04344e38317036a264c0db8963034e020453589f50cc628e4157870f0e2e1f9c05880170036282c3d783810801055e0d9801f14020b643e441558366007c5008a0705e61bbc08681b1138e0c5c0da8993036e258c3e481a702aa)) (q (ReplayFast.packedGroup 6 0x6c44dd8549015e280c19180a9086202ac35a89fa815f094c21b80a880db06cc3e480330c36007c28e84f113f60f9460f4033814e1f2400f898b055e135437881b7034e06cc01985490246257c0368a0304a610dc05789d9016202a428f851d109217344fd40b18366007c3e48033024602bc4ec81b712be01b450184370a92029c4c584d50de2069c05888490b9a27ec28e80e98f961f841ea40b1803e1f2401981230366262c0db895f0032274c00b80af13b201b4501843704a6152405382af09aa1bc41af81a706c6147c34a857901d216743bf81fd05f207144f340af8366007c3e480330246262c1ac858b015e147c28e851b09de21244ff86c901ee1f2400f80af0066048c0d9851d13f6146c4ff81b712be01b4501843704a6231409580a713160abc26a81b1016201ec0b9807f0102043c4ef89fd0ec6055c62081830c0e176c38640f7836627ec0db895f003627e41b78623180d02c60db81b312be10dc12985910b1602c40c388410f6a167c242836f13f102be0db81b3003e1f24019812312be01b4501843704a623142a4812b014e262c15784d50de2069c057880b0f821c644e9905101d20d2417a80f313be177438640f38366007c3e48123118a04ac053898b055e075438589f30f620364136829281d3029c3e4801f131613540db81b30066048c4af806d140610dc3788549034e0abc05789d3063e0c6c4ef81d513e501b60db81b3003e1f24019812312be1524053898b055e135437885830362069c1a880e900da274c07987cb0e321f8443c812913b2092c08889fb0b8e03dc42489dd0d161a3c3c88183063e1b9c2f989de825303a40d9835f06b21724424879b2056279a088c1b70366257c02b83da81ef03a40d985cb0b8e277435d884881e7007c3e48033024606cc03689d3036e257c053898b055e1bc40d88431085610d44fd89fd13f2172c2d989d901e6092c0c18323022202aa036c7c9003e048c07481b70366257c2a480a713160abc26a86f10b0606c40d38351015e10c421589fb13fa171c42480f70d161a3c03640f7824606cc0db895f034e262c2a480e9015e10c44fd85c71092172c4ee8019049e02ac35d817510ea1d8408740e98366147c28e88490b8e27ea057c019049e02a60548579204e02c2055c1b70366257c0d38571086227ec2e585c713ba21243bf887b0d7500ce05387c9003e262c1578591036e06c40d9858b12ce26ec0578a25003202ac0c18033022210c421b8a3f1492172c2e38a290d620bec0298b6300ca0fcc2428a42815706c40578a25014e007c3e4858306a202ac50c821e8157262c0d881b712ce006412781b31376148415784d50de2069c1ac858b159221ec2bc84f5015502be0d881b712ce1f240d9859506c602bc82c824b049228a451785cb147e10c401980f70be6185a057c01f036206cc4dd8521036e259c05387c913160abc26a86f1034e02bc0c18547021a28f40858111006610c421b842b147e292452085cb0b8e2dac5148849145e0bec35d832115fd00ce3e4801f036206cc0c181110a8e26ec29080a71316135437885910b060d7c0d383590b160d440da871910f203a442486c90c3e188c55c803301ae0a8425d89b082230d642c5868b0d922932085c1b1036e259c0d3859d0b66042a086c01b086a02ce5648578815f007c0d881b3137614840db8967014e1f244c582af09aa1bc40d380af0166167407b810b8d2a292207bc58306a2183410f40b3836206cc4dd81b712ce16440d3859506c602cc524861701e6176450c85f314821f042bc8a2f0eae409c8148ac90106100c832801707020f0c51e40b38b06069c1a8880b0bb2087a057c1b10f92007c4c580a70b060d442b685450a86290452280af01e6292405981b1036626ec0db8967055e13542c885950bb2104c8338841108640d4564905f147903ce2ca83630be2185a057c1b10a8629142b6858306a21674057860b14921834059c6670dd102be0d884f5036626ec29083590b1620e455580ab81d2212435386c8814f007c3e4859106be06dc0d881a7036606d405381230a42049c4b38995149602cc05582c10d121fa451e859d01e6292482c84d30de61ed442090350e320a8c2a386cf13e502ae059801f0f92029c09181b1024e292c29081b30b2a0d8c313861b15be02ac0c188490a8e293417f86bd10de21f4057833d20b21b4c2d885d90c2d02be31380a70f92007c09381230362292c055884905fe148435e8877188221bc43e81b30c362b7c0c18a4d0a8e02cc0db89670b220d7c057833b0da21924343859d0b6203cc3058a48815f189c05387c9003e049c09181b1149602ac42482ff0a421af443c80b3036206d44ca81b712ce16441af9035147a16d405740b3803e1f2405381230362049c52581b5132a06dc4b385210366289400c80b30c4e186c56f80ab0306212452682ff0d7a21d43b082ad1486190c51980c9174502ce3e4801f014e049c0da81b1024626540db89670032093c525859106be06cc342868901e603dc059805300aa28a451f85cd1092196c32f865d0c3e1a5c4d88103177d03de0d881b712ce0d7c2c8868901e616740da89950032093c3a081870faa21043058a490b5e044451e40f3886e10d452485af1479029e00f87c90b220d7c0db81b301ee11b40798689014e04344c5895f0216) (ReplayFast.packedGroup 6 0x135624987011839134e19981a0899f11a40bb438989260e22260c4ad0725125e0f382e9080e0f32242c3d1079a15542988516890710440f342bd857a1a221fec309060e0ff41ab8309060e02f40374481879a155c28b446f8b8a2062236c7450ced113e42d81c0881b1e8403b44038b860efa200c29d048207721fec077088a01ba1edc32505cd079e1f081e687b307744c081d886870c941a143a186960d5c1aa82a103fa076a1cfc6730cad0e361d6839286e70c0c7fd436f8f1e08c442e81c0860b1ab418286c886a70b4c136434987a240645ac4347852e2e840ed43459fae0b7c1a1c32703b90d062bd857d09090cfe5578a3301b6268a19ec55b033d0cee384826c822f0ad408b431f8666069218dc40d0c1e17f218cc25901790b3e1678d3f04e6360a18bc49f05ff0eac1c942fb8462075a17cc1c105eb2a1c3c542f3866a1b9a177c22d044a0b9a176c78f0f660b22168c27505910b3e13a827b1a690b2e3c687b1059307040ef8afd04d500fe0fc803e858f0eac2538392855f14bc29b83ce855b13b453142ab8ab217e2154c4ed079d0a9e20483e107990a560618d2e8527041c011428b89da3efa13cc38b04a70fd453283d0849f0ebc1c9424b890616142404249809a0b4c123c7091f1508e61fa82310c01079e1f582e883cb145c00f41bd85ae13dc2c041bb882606b61c88395079a06ae0bf83d0834f15f428b41878a1e298a0c2c0d52006060e0a8821900ed05f6026882282f306b4541417786da205a0bac04b139d05ae0d78f96816f02dc01ccb85007105861d1856082b32f941e640af887202ba0abc36b000504be15987b682530f947fc412786d61c0a092c3372019044619b8f90821f2e14608410d89ca0b02085c4db169d03de2258b4681e70f9427f40b38c1a16e2058c27f039902be21d837a815b11a47d440ab89320e22054c29f03b9029e29986c880db003c11581ce80cb043c14a90510eb900ce2c88595072a0f0a00fc583036206cc1a887c9003e00cc093812d00ca060c054806d0ad215b42a289c1014e273417986bb10ee310410f81b3036e06c44ad85d90be2419c4e440a7836206cc3e4806503061a9c1ac858b014d02a61ac858b0d16416c053cadf0d9101b63e48033059e06c40d987c900ca060c053801f0066049c0da812d130a13540db895b0de2160c1a880a9108602ac51482ef049601b42b8851f0a3a27344df85c7139202b4303406d90f606c40d381b30af21aec03689cc815706cc0db81b112b6069c0558579086210dc4df85cb139102ae0d881b3015d02a605387c9003e00cc09381b1036a06cc0968985055e06dc4ad86f1034e02ac51480a9015f147c28e89cd0b9a26fa054c7c9036606c400f8033025a069c05386f1024e06dc4ad81b5130a0abc0558a2900ca060c26a858306a202a44e685c91392202c056c5d90d4e1b9a055c2ef04961dfa054c0a70f92007c0198127036206d40d9812d130a0abc26a81b712b61bc40d382f30d761dfc43c825304961c644e48a290862172c4df4065814e1f2400f8033024e06c40da81b3025a261415784d5036e256c37881a70d3a151c18c8065139a147c17986bb10f221ec38c877f086210dc12589bf1392172c514406580660c6400f85470d3a029c3e48127036206d40d9812d130a0abc0db895b0de216440d3859500ca147428d89bf1386171c2e689c91452094c17781850efe16742cf8885137a1b4c368836f0bbe192c1dd89c1071a2712032c7c9003e00cc093812d00da0c642a3869d014e06c40da81b3130a135409786f1034e01944de87c110fa200c36986d10c92192c4e280a9089a13e2054c1b1036622f42c88583096e0e344e085e50e1901b60d981b70362256c2188437137e171c4e4406580660c6400f85470d3a029c3e48127036206d40d9812d130a0abc26a81b712b61bc41af81a706a2006c21a87c10af221f481486d1021e192432680d7054226e2019c0a70de2007c3e481b70362069c0d9898b09aa0abc01986270c3601b4091852112ce2b7c0c1854700ca006c21a810d01561c641a0824b10f21af451485c91091019600f81b103661f24019861b00da048c56f81830a8e06dc4b38521014e262c26a86f1034e125c00f87c900da048c0d881b30066186c56f81830a8e06dc4b381250a42189c053898b055e13543788a3f015202ac2e58a2905f6014c3d180c91466019431e8a42815706c40db8967034e292482c8437016502a60d88a3f147a23640db896709aa1bc42c88595002e0064512870b021602ac1e2885906de1fdc52180cb08dd01b6019861b0f92007c4c581b70366257c036801b13f202a428e851b09e227ec0be89fe8153007c3e481b1036626ec0db895f131601b409588c50e16006c00c80330c362b7c0c183230a92189c05382af09aa1bc40d380a90156218443187190efe10c421b89fb1406172c2e389dc815720a415784d50de2069c33d85ab1666202a054c1b3036e257c3e4801f131601b400c89d3036226ec019861b15be060c1918549014e135437881a704a6092c12480ad140627644ef87c10e321724828887910921e6c079406d836206cc3e480330c362b7c0c1801f137615240db895f0c4e029c4c582af09aa1bc40d3806d015e280c0548341049627642e585c913f641fc42440a98366069c4c581b712be))) (q (q (ReplayFast.packedGroup 6 0x2aa44d080cb13c905560d881b502aa12d407f4a3d846e1cfa51dc493093230d251cc0db091928de27687f0946703040a44a3185221ee2289c1b103660d641a880c50a262dd2517c5c314ed28b600f8a2986b20d441704a27809a012c5b44a2589da0b1400f42bd85be007a086cbf7021a0e9c15e8a0094371b342f44a198aba12ea50bca0f03ba0ccc17347498e921d7a507c1db04ae077208bc4e3022d0eee1dd83c3001a0dfa506c263017d201616c82d51cc11f0e1978101033d13f63e1880509f9282e12c824493c707c411d81d88e970c34117413f827e001a225c44b13c503863a58fdf01c10f6e18480ee85630ac41ed4a0786da1c2a380c7010fe1034e234827701a625e20dec469037928161208c208ab314bc2ac82e883e708f40f981d6901301244044a03a096108a500c01303a1275615789d493ff116422e4995932a039a0d3c52f034e11fa4fec3f509d127ee25e84bb13f313641c849f58896185a4f9c3571ff527c6077814c93c7099c05d49e184d61eac7b880aa84b70cb412d82e693bf139434049dd8ba6173c4edc30f13b314e436449d589ae0d221c3c39b070d274e29784d70aaa0ba24e7c37d06f6135c5de49cd8ab605324e5c4150c0d27260358bdc8443003c11049c386d61c2a3f8c36d0fe127061b583868f731714593469b8d6a1a6a078c5c501e1125e2e287b881db00340764483892e143424149bd8b8629d224bc4830a0e125a4ddc4930ac115de14885769373104c1ca43af875e16f24d9c7b11f0126c61fa83c8935707e40ed49959fbe1fb422a4981882a0e524bdc60d0b6d25de1e385d2881b001420649638b86087431648778c3e377a0dfcf8f051a21dc0df48cd8d6623324afc28d03ad233610c85d68aef15dc57c48219eda3e1441048859cca0304714422183a2074c0f5822090fb0a7411f81dc90f70e5c1c44879892211423c0c4910ae51af63c08aab0d7921de0ef81d690eb0a447d040f1809a03c2437c5c50b863d22431c5c51c9d218629985168d431b34350440d94c60fb4115840d1f5d217613180bc8e07157c371431b88421d9c12187030722136418d83c490b3170c2e28e5a90af18342dd485189da3eb2424c3ed0bad210e19b86e88bab17042ea48418d8a191a3d0c5c10f4120e630185ec8ef318343bc4837808e330a411c7b30e22001402682d304de09b4146827103ba074c1188219041d039608480e4902f07bc0e740d38cca034a405c5c50b863d62404c173026d1fee66f85c119c51fde15f8fd08fd308dc10b47e3880e104417483e90f93141c1e741e586a2162c1ac82e303c905560608154837b09dc0de47c58f660b5413647b9809a2a7a2f9c01918950bd617a85f28f6f0bb41df47b59c1a03146ea47af9c0e03146e747a79c1603146e947a587ea3ffa37ac04902e61bd47e247a39cda030471647a19f26168c32c462b85a618aa3cdc23702e91e465c2879082fb1fbc0be87f48f273d3c61681ba8f232f2c54881ed0c8a076c0e88255065a3ecc17347098e122be2335cae703de074433581ce8f17110461d40319f6600c2195c32b0dd11de621082430bf905560aa80a90ef229a42b28b0e8f0b20741df817d9eda1ecc0be478385aa2be23bfc77f0182030c745477f9c420314724477d84ee3b2a3bcca6902aa025405445f7866a17dc5d447778eee03040618e948eef388c0628e508eeb077c57e826e8ec70fd42f647619c0e030c6e14155853e12d40aa81db161a040a3afc10901a51d760f085f28eaf1df43fd441f8962107c1ca47478a2a298a321c64304dd1d16258841d883a0e523a0c515079d06161f681848e7f17043a3473d8b86132238dc4830a16141424b47198e3620d238bc11102951c3e16a826e8e0710841218851013600d41c8470181be09ba37ac76f026d120e1e88483079d195e33984950cad06ae7ed81aa89933da4169856f09923de22ffc7eb03be17fa379c2910cb11bc61d586ef894a0e4a0d5cc3d082a0e440d583948dcb02b477446d388d2114a367c32903411aee71880c11ce11ae675d80c31c4d1ade71380c11cc51ad606280c11c791ab63f087ca8d3739fc0618e1e84d31e343d881c113c609a234bc2d30ade1dd47c54695809a29c2349cdcd018a38122b7c04d0add19ee349867b018636ea349c11d018a19ea348c047009a335a317c1730c5d19d633a80aa8d0f011c10e8f7c8cf737040608dca8cdb010c6ad4667843a400a332c7490f5114a602485288cc709d4169821d1fa519861398ccc8cbf11a460e456b892615aa32ec7330111190e09b87710f6119063d8826c8c7f09dc1a9420786d609d4025870b1efa1ec47c582070b3518ee1b5804b0e1518be24c80e68c5708dc0b981748c0f14541e845f384e607022f2c0490e191776025870c8bb700141f583cf0a6a01da2dac36b0c5d167e74482d31dd915e60ee82b303b115de53787aa8aeb0dac817457183da21422b7c2d304290a2e1f683cd07ea0a2c1e7456d83f215122b5c36b0ad3000c2b0c7d10fea09e22a1c4930a860e222a8c1d903ba0acc0fe4549852240ea2a2c29f03b5150e7de84548a5b09dc069452b8f6621b21bcc3b506f114a600190110fea114a292c04d1abd147e0f08f7e8a3b0e6c55d851c89eb3dcc27a451d873607845cc44f589260e2a0c2c00504f60612145c4930515) (ReplayFast.packedGroup 6 0x2e9c009861912ee08640e98b85102e187431e84bb06fa00cc20983c292ef00640958bb7174e18645dd80130e6a2d9c0db81b512ee2c8c0768baf02ae1f443fa898f176225bc4d38aea931f0064095861d176d25de00c8715168206dc050883b07ca22624b8c0190e6a2d9c11b85d900321cd45b38715168206dc1b18351036a25dc5d7833b07ca03b459180a1048a25c24bbc019036e06d41b583fb00063e0c3e886d50cee022c1cb80a1164600ec0068bac8e6b00640db81b1012e090c5da85c301320fd4118899900061c2c41a879f0bda085c1098603058a08644bb801e8e2b00640d981b70f7a2eb217bc1b103661c540a4412b8256189c17b412b82560cee00c8bac825700640db81b3131e006419d8bb1025601142898ba48257268c00c89a116f61cd45b389990256119c52f8ba4934b00640d9801f13ce143c5d582d7177d26762879024933300641b58fdb175d1cd600c8b7b133201ec4ce812b08ce00645bd81b30e6a2d044d18ba51f2a054c3a688c31f89268e00c833b1762144481247898cce08743c4499d80322d9c0db81b30086263a095c99d00320cec5d88b7b036a2eac13b812b1352032c4d289a2935306cc4f389a580322eac28982d3174904ae1ac8351025522c606588b0934300644cc8b7a933b006419d8bb116f606dc0d881b30f7a2d044ce8153174a03142888148933b00645bd81b313d6266613b8baa92e70e5c3dd433b80322eac00c8b7b08d2162c3138591089a11fc13b81b313d606dc4b9833b00a2263e3de8b40867709dc234836d0e0e0db422984ed003e0b1419d498b80322f145b686f51759262613a82f892fb0fd4246496f80323f9451d8bb092c300645d2849917a125765e38823971a054c5a840198032007c0d881b306b20d4451982de90231fc45b947cd92c225bc02c897c8033006406087158a2214544f74019803206dc0d987150f7a2fa238ac01917d200645a5871517de160c2c5851709da1f3410c821d17b2004c1f281d31036175c13884670d661afc31a8bf28f9b00643e68bd907ca206c4d290748f9b00645a5835906c606e411781b900322f041af81b306b22e1c140815313ae09ec4d28bf28e2b00643e68b4b00321c545f68bc10a1e2fe416c836b17822a742768b87101f3eb43b68f828f9b00645f48735836e06cc3de412d86b20d44287812c82ab144c5e3401982aa006439a845f20ed1cd618a8018868b203c3d542f584e60bd20aac01906b20d44096c01f0257144c16f412186d6204208fc3e506f5006600c8735019f187c0f24019819e00641c085910b0606c42c581b5096e41dc081828d023e030423f812b07ea04b40aa8c3f182a12441be8397070a1f347c28fa704de28940904155825a162c2c8847f02aa09bc4bc82c51716007c1e3837e82ab0d641a887b10fe60d14090412d86b20d7c142858b0b2211fc61989e5172104ae067859100320e040da81b10b0612dc081811f01820a340db809902562f245b98c33172225e42da87b0825700641c081b5036216442c184b70206047c060828d019e0f442768121025a06dc0d9826f02561ec43de87f30242301a096c7f50f6609ac169906b179904ae1af835906c60d4413787b10ee21fcc0908bc915ea3eb45c8412188aa114c2488c3f08d22e7a067c0190702269406081208033006406780c11349048630c811f8b22160c0d881b515e5033e51f8019934216441af83590b1611fc1428019171a2e6c0678b7f023e04845c58013000d04860028b8b0f762804095839703be2e540aa8b9f0ce616b4411882a823f2e6c1ac835f050a06dc0d881b306c606d45c18275171603b458f8121000a04ac5ca81fd03c2288c4e881c1023e281c3c6412b874e0df2090c1b5036e03b458f8b9b04ea06c407e80ff051a042c17c81df03c22e541d385bc819f06c40da80c101fa03fc1468487036206cc06781b103661fd43d9826f058a051a00cc019024209cc13b8be3182a004c4fb4121818226840d881b3036a03f407f828d090e09ac3d887f3019f115427681488033268400c8bc7179a11a41b6835906a20b7c7ed801f144e13b482440198b16164423f89a103620d641a881b5003209dc613812b0192033c4cc812105be26a2095c27704e62f8c2c5859108fe0d641a8812b025a0d1627682bc825b06cc1b68a1108a62a74383412b8b16164423f81b7036206cc0da80cd182a25344c2881b0256264c1e38fdb131e02045bb412b836a06cc0d8898506b204b41a2898a80330d641af82850b16164423f836d036e06c40d98363036a28d42348c15184e03b45988a41131225744db8019003626744f483a703fa206c4f6812d02560cea4f6c1b313da2a741e38fa50fe129060db81b302a61ef45ad4a35836206cc4f58a35024604842c049a18b220d7c0d883590b1606d461189a1051a03f406081e51722186c619847f050a279613b8bc903660d641a881b505be0b4c4d18aad0196279a4d0cc07172206d40aa81b1134203fc24389e5147f186c4f7c1e5036206cc1ac835116e9279661a859106be30cc34289790f561ea44258f8f0dd630b41d38b890b7a2f7c0ef858e934303044d089a58c3607962c181e49343055461a859106be06cc1ac858b036a30cc23f82850d0a25e413b87a90fb6268407c8a67185a19cc31989ef019626924d0c1b3036a)) (q (ReplayFast.packedGroup 6 0x4c4019805d023a055424a8c29171a11a430c8c268263121c027839314ce0e544dc8fdb00ba144c0da804f036e03b400c835f06b2162c1b18351048a07742a880130542187c170801f078e0dfc30c8ff2819f017408e80cf02aa013c0d981b70f7a3fdc3f840cf819e013c0d981b70f7a3f6c7f6805d0a2604c2067c04f036606dc3de8fdb1fda06d4076805d0a2600cc3f882f7019e2dcc5aa8b91014204244ac8515028a30e416a895282631fc45f7412d8f622be2067c7f11651032601981090192032c19d405d80ba0794067804f036e06cc1ac83510f7a04b46218bd118522d7c1b580451f061db45cf82e5003e0b64428412d809e06cc0db87bd026204b406785910032160c0f284bf006606c40d981b512ba22ac45e80db119504b609681e5009e06cc0db87bd02622d440228f831eda12ec02e8583009e162c14790248977079402e8131185604b402783590b161b241f285d7043203c2098c033025a013c24c804d0d1904b602781b3036e1ef45a28047019e07945e389610d1a013a02ec131019e07945e3896106d6013c0d981b70f7a01740968569179104c602781b3036e1ef402e80cf03ca00cc098812d097630d4614849312fa3f7225dc0cf025a00cc02781b3036e1ef402e84bb14761a3225dc1e5025a013c0d981b70f7a01740198c23092a308c02787f1057b13b48124131809e06cc0db87bd00ba079401981b1097605cc0988701057a208c45e42bd809e06cc0db87bd00ba04c415e87018066013c24c868d93fa1232098c04f036606dc3de805d019e0794614836b026112ee019804f036606dc3de805d019e07945b88b7906d61264001848d07ea104c2b08b728827143c1e8413196be2de45cf815302610176026805c857b07945e3895d02622dc20f2c0cf009e00642c8858306b20d4416f801f03ca0af453341e5836a013c0db80ed06be0794009836303fa0d4400c80cf0d190af622f84ba83cb0d641a882bd03ca143c00c80c7000d07960f287010826117c1ca470186a2033c7ed801906be0a841b18714867f0f94027433b9652160459240cf8c42033a02ec0471689013e02e804f09da007c1628033036e06c40d9804d178a05242898005180e2c2c0238fdb012e026420d8b4d17fe08c4607806f0926170c10c8acd0ac1017601981b1036601745a6833b06da0cfc6038fdb0a262db45e281730e010cee02784ed003e0b14019870b0f622e2c5f48af904da306c13b86191829013e0278c07025a28b419d8b6d1fb60cfc0278c070a262f1454e850f1f921c2c60f82310f3e125a19dc04f180e00cc03d8513178a05cc39a898b058a0cec287801e8e6b013c603851303620d641a888e10a1e0cec17288d88e031dbc45e404f809e21d422680190b22160c0db81b10e023f6c5ff84b9013200cc24981b703660f1c3f88a1500a225fa380cb6d009e1c041e3894e8e0321d40218033089a007c16287350e022fa24a7c875008600cc3f8848709260e545ff487580ba2d3239ac1b30362271c0da899b0b22162c5c5847d01962962380c36d1f8a3e14380405d87da013e02e8741178a21d410c895516da01240278b4d1ffa2cec5c58bdb180e281c3c690030c363052027c03300ba1d045e2895516da05cc024894f09da007c16287351716301c0a9836d009d253e019805d0e822f144aa8b6d02e606c44a7836d11c2143c603494f92aa2db402e8741178a01244a7495580ba2554019487580ba1d045e2803310ea05cc5b689559fb63f741e78b3b17fe0fd42768b7d180d254602c8950929b06dc0d981b50266261c02b894c929f1dbc0984875836e06cc03a847b16991dbe0a98b8a826300cc7e2876f02611cd6311805c8e2b09140ee447b8e2a11ea099c1b3036a26340db81b5133e014c4aa413182e604c451281328e2b06dc0d881b30e2a26fc02989688e2b06dc0d881b300b2015c4ad4697932e253c02a89848b2b12543f8447b836e06c40d98a2b136a01544b24461836606d44c38055133d05560aa8c22867f0dac5ff433b978a0b6460f428182e61b34473413382e604ca095c4930fe101761af835906a20b840958be9050a0a0419d81b3182a2f145c5827700ba054c4f3433b85022fa409581b7036630545a68bc5183e01d47fe85c504321a5c5ed428185020bda171c21d0d2d0a06095835906be0a04142835105c2007c23080c5006606c40da8be9182a2e2c02e8277067d0a061ac835105c216441af858b08f62fa41428c15183e301c5c582d508d209dc556412b86b20d44170861d17d2007c2768033183e301c16a88750c32306a02ec2d305aa2f52019c019175a00640958bb700660f4c1408005158a2ec41bf846706b20d44063805d08a613b400f874105c1017600c812b176e00cc1e98281000a2b145d8836d00ba1c1a140c33b00321c545a0803307a604ac5db835f06b20d445d5859508ea144c59d8b7b10362e941718ba70502054c13989a48c7b114c33b8467154d165600c812b147e2eda02ec03307a606dc0d9805d00e2004419d405d80323fc2019c0190e2a3fc400c8bad00321c545a08033043a006438a8b41036616545d28b7b02a601743968f8307ca23222cac01902562edc289861900321cd45b38715168206dc0da8bb106da000c41d8b2301da2ebc4b78560806700640958bb712e22ed42c885830b2a) (ReplayFast.packedGroup 6 0x3224dfc55d079926e625280c8936f171c2db48cd9bc211a4771477d87be0322330c77d1dea01a4755426784ce27d21d3c8cd0cc20e9c672477d8efa09cc13a8dfe8efb1df46ed432b8abe0caa4dac25d1fcd19fe13086168c1719fc30b45558a621554064448b86da122a126c24d0866182a4d6c5570a0a101c06449a986d60fec51e482d905a3e2a4d3caa1130d240e14e829900f9228628783c884b3240c450844504b126961f28fef023d2336330827704ea3312173c00505ce0e4a42dc5c10fd208dc4ff879886b303c416c83588c6b18d4466885b20051176007840d000d0d861cd8361130d02ae24c810907362d7405543c1878211724d1c4e507790e1e1b583869343045c1bf44d38132134c04d499b9c8638f42348dbc8ca3148c4cd431d8ca20c724cfc3ed01750ffe1c1842707fd266e21683d493331b1403e499786d63ae21aec35d0399123e6ee8e0904ea379218ec31d091d1986677866119fd1ab629186ac8da30c8c3684993861227224c8c0130375263e26c84db12f512e62bf858d097126361ee80c893171b147d8864692ab02f44aa826303b113d61b684f4930f0dac2cd4985880e29e24bfc12902c2102c27446538ca618ca31ac46904f618d2407c045101d25f61f183dd0822045c37780c892ef01c45ab807292eb102c1e64973872628641c849718aca025418f496f8186128c089810092db1db43b2830301dd25ae288846492ab10fc4aa47538e3e1d4a336c1db03a219b40ec4969847e30824b2c29113c119d63398499052219d2254c0fd0952046a1e0c3c1071525862ad895d0a2e025429883cc92bb156c587465d8086028432e86fe8fcb0e5480e85570a5e3dac06447078b82166a147c301051d1a163e087e509351146272868485cf157417343b78e0e114201fc3b7001a29cc01f80068fd3012c3f4495b802620540e7827103be1d7c5cc846712e52566002866a92af053c0a4830317b925560498318905f09d410e882e92a719cc595469788421a5c07b85fc88db0e6c236886480f30e441c9843900f125467d881d28b23025c2c8809c8667308414d833301f90ca60a483290299253e14b807c929b3b1c13a8f3a90eb06440a4485186da01147e2476f866e1dba159c265056601f21d4c3a90c463e62411c58d09b60e4c211466586960d5c122425984b202ea068c27704da199406848118b9e406c2e947e39582119239dc37f0e760dda3e6c2650b662f3a3e1c2d51e3103a62a680e88cff19fc06447bd8ab6068a194c32903491dbe2b381a08edb402c4fb47358a6e1c6e22080c88e2b1aa4053470186020c9c03e46978842026a346c01303b2076c500866d839e006619680188bf318342fc466b89d24094067811e8b2f11c4064459386d63dcc5754591887e28322c5c0450cd9160e80c84ad036210542088465055e089a2a4c54915f115a6272843b0191156625883948a833b94289c39b1dc112fe21e80c8897708742c944838f86068a23dc8671d7511862f88ba8874f09ec66343858a0a0f3a1b1c2731c110d7e6e882731cf10d663cf877102690d461a8827304f63c021a8ce1104ea379a1a4cdeb04ea386a19fc60d0b9d0cee19d8d0305a6338a19dc2d905aa335a17bc395203a155c06441f5831a03fa070c75f021203820f8c1f103ea01f2177c54106223fea174c2e9190a09ec62f42e984ea09cc632403189ae12da00cc01900610b9e00c89ce84b7006412d42e58032275215ac01906910ac600c8558855300644e9428f80320ac2113c0191405088600c8a1683cf006424141e5803208820ddc0190cd506de00c87e2835b00640d641b580321c6a0d9c01903cd06c600c81ba82ff00641774161803240b20acc019209d055600c8f64828b00641134133803205fa03cc01900f104c600c8f62822f00640b040ed80320562075c01912e9033e00c859681930064174407d80320b9a02ec01907ca0ddc1d383a5074604a40dd902505d214cc2e785d704c22f3a01fc9ab007e03ac08b4051844609940e7404f832a2c22019c18d09a2007e07f82b50235006602781b3036e1ef419f805d00fa03b400c851316e201440198b7309260f3c276881080330174289801916aa03b45a880330926014451b83ce803303b402e804f003216442c181b7036206cc1ac83630a261d041e784b909da007c0648219045e13a41fa80cf026204cc52989c500aa25aa099c033092603740994131836e06c40d981b50d2d033e0278b15072e06dc0da80cf028a04c44ab41458066124c06f813398721ee45f74131836606d44c880551359033e1b580510066036c7ba40c9803e0144019847b019e020451c80c8819f00cc23d80cf01b606dc0d987cc81db0e04154801e819f06dc0da813312a22532064c13300ae118203ec05d00a2013c0198591036206cc2c585130e823f741fa8a2d09da007c1b5807d028e0014001837f06f61f4423f83970c3228ec1c2407d80ba1d045144051809e2a74812401f819e04c454e805d036206cc0a480c5000a007c162804f006606dc0da814501da01f406d89c712da01440649021167901f654e81b1036606dc0da89591336264c03e8051009e06dc0d987bd1fb62ce20a2c1b30262013c0db87bd1fed04c6067813102aa000c0a2415580ba04741b68154828b1fd4067813100ba04740aa8453019e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117e79b8f351c8e3654339817311c50c7e3be89ff063e0f3215ac2b508590fbe0c0836d1e4603640d88f1d07de1b3432487031cfe0b6421dc28912590fbe1b6818101b206c478e803b0b320bc4790877d096a30f471e8d8b046e10b473f82d902e60fbc0ba84ed136110b60db83cc87df0b6424b8fd510110ad61f483df0aaa0ad218fc40710450bc60c080d906da12c42558f2085cb3bb43668ee683ff167433986811295060609d80d882bf0424443405382be014c02a88f282bf232402b88be827701744c282a92049036601d836d06d6036478783e5137e12dc09d8e8b204a141c0648a93019904ee06c836b06da3c3c0ac80d906d60db401d8f0f07ca26fc25b86191e763bbc2cc8d1301da0b8c76340d986d6036409d83df12ea362406c836b02be38ec06c836b095e3c5c09d90171cfa0f7c22f83d107ea102478989fd16763c620afc07b01b20dac09d90171cfa0f7c06b817316ca057c46c818111420a220c0c36b0b320fd42048175046e3c4a0afc36b05a63b8209dc03b1046275c09d414385a615da09dc03b01cd036601d83e501b2039e41183ce81b30f94066845705c903361bb843b0799027e49f80cd019624441ed88d280cf0fbc1d88fc68077136426b803b07ca0dda01dc4dd09ae130c1b684a1093e129c2528f2103623c7404f803b00ce047428a8f230e061b3449f88e71176050c09d892d11a60bc429380cb08d61d5c0af40678076027c250849f094e135c26d857d0b0a145c03381ab16c9019e1b6861b1e3e237447186290d52239201dc09f06da128424f84a703623c7471e84a51e42137426d84d90afa121c53183d105fa362c03388e3007639fc11b83f506ca235c39b8bf50d32239c32680e680cf0c7c07d81dc80770db41e78d8b07ea000401d808911161ccc0338bfb0f32235446b81ff0fd1027e1b684a1093e129c0d88f1d1c7a137426c8171085a298c1e882fd1b1605cc73f83cf0076027c44b8bfb046e23ea04fc4a1093e0db425381b1085a298c71e82fd1b1605cc73f84d909ba05c41e883cf0076146c0c083f51e3a301460484a51e42135c26d84c306d60364345861b1e3e13ec280809f100e24f43ea86730739146e1b683cf05fa362c78e823704b1027e28d84fc80770db4683809f0142411c01d800512ad13ee1b682fd1b1600042198435046e40f438c808a81b30db478e8c0518123c8426e84d7098616642438f230e061b3449f89451176146c06c84fb0cb2200c42687c10c1210cc2f4442d86da128424f84a703623c7471e8c051812129479084d709b2130c2c48415078e362c0b981811cfe145479187030d9a24d449f892f085a1ab4328458993f212861b6836b1e1e16242be898f06d60db478784a11e2e128c71d84d709b613642438623149e144478c861d1dc23c5414889151692245c78886730dd6252c4a188550d3a1ecc57c491786d616f45c481df13123ae248ac36b122e245433986291e2226dc48c498f931e106c1b58f1306da3c3c2508f170c463c64381859f05121b34496498f86d639f41b68f0f094638ec2508f1709b616346c48423033e05cc4c788e31e2219cc30e8f14948705dc50f8592947b407451e83929483141c1e846698cd22faa411c50910451df61f4877c8b3f167c16c82d51ce114960258524947f012c0268d5a8e370e441ca84b30e3528f61d580c8947709cc3434a3987ca2bba51bc00500fa0ff40f24a3583d207ac03e4827843a011c3c78711104d28ce1f289a5204a0dfc7f5897f08fd28be4a98ae3103d28b61c48a1f183928ae3138277091d137e15784df019128a60b98cb68c7718ec4c3455d8aba0262513c491130e1fcc7d54a2596922fc41ca4a2390fe05321dbc49108d20eda380c4910ac11a1616287e885bf0c9c33282de8573136c222855484a30ae4380406780ce09421c1c54b0706131c34244498052112405f4a1980f6047402480870daa3e0c4458b0f1121285e1398eee942b011c38640a38ce6028a508c6c30ba127fe80c89ff079d1be67da8ac30df20abc26f8a0388320322500c77b099a179c2a449ff87d203222acc6ef000a0e442ac811701923fac1e549fd85b2216a294c4690a5127d642f870e8a530db429449ef809a011c66d49ed882e0322377c3a50ddd057615f815c93d707742bc8551069e0a82106ce09018a3742104c20d04123f4a4f4ce83036239f24f3ce4501823a1a4f2c4950522039a4f0c4690b01275e1f482b493ab030473e49d388b217b24decfc50e9a1d7a4dac04b1f71208e28180c88b0709d42c142b189be0ac207ac32f01e91c5e06087168c1f0a7c082447d819211f41f7860f0b9d02be0578a788b0707840e044bb808e12ea151c0c30b05019615180648f13012c4de465786da195a1acc04d06b11a862728822875315ec1d445138a2631ea019c0c10065013e2bf804e8ae3011c3c44139827220521ffc54b07fd0c8e2e086a0807315c401c418b8646062a421c2b913691b462a986d08fd3170c3f44791809628ba0fac0c103e9014600980508017002c3c8473589be1cd2182c5330609159e2b38842866f159c19b86e70c3e210a42ecac307e608ac03687cd0ba518de31b85ce806b112401a885c93a330dc0ec43b786da0eda25cc4b90551273e22480b8939315742af8600938f0b4c7b7418b8aa6062a4e2c4d90892) (ReplayFast.packedGroup 6 0x8c41b68d050142225c44d888b084e152c0b9849b07062004278815b0fce096444483ff2072176433242db807600241ca4117801200ec1ca82db08820024178858507a20dc408b42f1801205b40af42db807600240af83df071e0dac1f2816d08263c6433c8e7d1dc20b5c0d0828d12de38ec14882818c423c5a0d0c231000216643bd416d90460f4208bc3e5001200ec0af84130cf21104284882309ca0dac7708621022d058e2cf8289124d057e1f2836d001200ec1b583951e1d054601d8980827b11c44114125913e24dc04088de8247368c6d486cd1b4d035606a82d305b23bda06ace7305aa3a4a068c15306b10026004812901a100260688419082e00241e383f500760db41b585991e1e3c4c6c48ee101aa030c0628e3b0c5639f206ac4650c3a0d02068c009078e0fd401d836d06d616641f28f0f1dc20fb41f4877d01a2188c31084651e323c5c30e84670e6a138478a8ded04ee045c4ab812501aa05440a682c504da1eac3d484590fb618cc788897b0b6e3c4c3018a1a81ab09dc06a84250e9e0f6c3d8890f121a193c4bc411786d637b478b8f191a0a39f40b4815305ae10945f388c481a30dac682836d1e1e3b8406180c51bda05a471d8e7d02a6232c3118f190c3a0b5c78a88c501a21b3c06d88bc813f0db41b58c971bf6344c745816902a6232c46988c70a9a045c24d88010fae027c1ce411781ae04240d088ab069a045204fc433086a233c07b888880130f1c01d8411027a002408b8123014900261e3813d054600ec00484110362027c0af862102c60bfc71f41638b0a28f434586e3071a3c946468f290d9a0e4c27388bb021237c20afc3c7027a00243458411036210e401d80c90a6e119406286210dc60bc204fc439007616740b18c0d02c60f1c09e82a3001210440d88439007605b404f8e410b3a1a2c310861d07261b8c72289df1c861b340af409f8b3a06c404f8c8f0c4218746f983931e5e277c796810909ce19cc45c409f8b0a1a2c20a841103620e4c11384e708ca0314310819f0dc60a04531809e82bf19cc4a5409f8172027c0af86cd1a1d0a066e382811bed057e04f86cd192602840af409f813e22ea0b6c585078e04f401d80090d16105420881b108720fb465a86a1044e1194062862102d234dc6af86e31b26054c2124163807610441c6877c827b104401d8393027a0eb43be413d882200ec1c98117027a410c1b681b11e3a10546c58237072e10e41fa8001207e411c35083ed1a0e02e40508891011622945b5873111461c7c2d08020827b0db40d8841100760e4c08b8f1d082a362c11b80090d160f1c21c824f147a411c1f5853d1a0e02e4050851b1122229c179868f115100261f28008824711c406c84648013105420881b1078e00ec1f780090546188c18b86a11ed63cac23280c50c421874744819f08bd00261f7841506da06c478e8f231b16048c11b8585027a1b2c1b681b11e3a0fd42cc85ef106a1c440048e7f06da166407d8f7880130fd4000841506da362c2cc81b11e3a04f436585ef10661c4c0468171106a1ecc1e38009029e1ad47718def0c36187c78f8a091e4104f620a836d1b1606c478e83c707ea058c00486b106220fb4077400980020db416282db046e1fa43cc8733011604f403580091a0e02848234163878e0dcc358831114c605b2091c123078e0db479184151b1606c478e83f502c60eac3578716875716640a68149058a05c43cd416380760fbc1b68f23082a362c20881b11cfe302c1d581731c7a0e4c27381030662058a1d5c3c707562382091c03b07de048c2728392824711ac01d83c7082a0db46c58f2303623c7400085990c3e0fe479083ab084a048c73f814b02920b1435a8ee3046e2b6a1d5c3ab117911ae01d83c707de16141b68f23082205c41c985690c3e0fe479083ab084b232c469864b11a10fe64a2894106da250c30f864b1e410eae20a836d1b16302460281b11e3a0fbc261841108720fd401d80010b3214841c9823707560eb40469043208e1c4c41985ef0bda0fb42a386051a0e02e427e80a114310fbe208877c87ab09ec46188b112150df66d180a1193d0cae54b8ee2863f134c4e2839085e30f3c29e859f051224b4495868f12490b8e0728753173107fe429875901c906d647a88f70b4223a20c0c4b1137104ce1bf813306f9050e1d880c881b300141be40a587c6263201dc31f0076186c052403b863e00ec2af877d167600ec06c82b50abe1df461e8c0b063e06c47b3818106da3c7473f8d8b046e050c25a86d91c7a2c440b988d6828700ec06c855f0efa06041b681b11e3a30f46c58237056a39fc374832b066a23e407dc2d31dc5029601d80d9056a06041b68487014a1df41ef8555095612cc17882fd1cfe362c71e817302863b8a052c03b01b20ad461e89bf014a03ec58781dc814b26fc06c8c3d00760c7c0da81b1030200041b682e3167607fc78e8d071b1610941fc80a5046e032404585050d821ccc35887990d090b8e18f86230302092a0ffc0d900760c7c15a818106da2cec73f861f06da2cec0d88f1d187a362c11b8f1f036a341c00085991e4207fc78d8ee305a60b8c3bd8ebb051a2eca0ffc68b03620db42ce867303fe1a0449988e3127a154c4828523186e0f544a387dd0bbe200c49d84f9135a250a18fc03b01b20ad41f784ab063d)) (q (ReplayFast.packedGroup 6 0x2c3c2a686ed11b20c5c350839303522dac49484e702c6192c459842f01b6127208bc3c901cf10244f640df81be002452780e706d639f430e836b1e32007424b879d1f0a3b8478a863f1bd9039e0048a4f01be0dac30e828901aa039c40d82870cc22422073c0df00120492065c43d09d101667d1902500b2174a010c40b1405007600e80211f46007401082310012174c18780ed02b208bc12e81d8813f174c2e78059861e029a029c0531132222402c888e80ff4054274401d807608c40ec801d0bb21f341c9802100122c54132823106da0dac274843d202a2b0c2ce80b506ee03dc0ee8467055e0f3c094828d0192089c09e81610986025c64b8ec71bf63cec0b8833704f6027c070818d1c91008600e85d9046201fc065802103b2077414682650f9a0dac1b68f0f001225d430b85b10c3a3b8448b8f14819701fc00e85d90462076401d87cd072501fe00e8009019617842f3893901ce105403f8623149e058a073c01d01960db41b58f0f01be3c643668280819700742ec800906da0dac0658f0f0042037c3108a4f0b3e0a241e6892d08321b8a065c231001230f4042807f082207743118a4f0cd2167c21d407f803a0db411b8d8a804300741b582371b110076010836b003a3c4c1b68f1d010614242818511011e02142038823093e363c741850f1e6213b4118800103b207741c9828d006a0b6477382890c8601fc44a408f882a2604803831e803b06c41b582311dc200741b58a9103b207744cb81df051a0bd46f6408380120f3a00ec009079a10241e7855706da06c41b58f0f01be293c2cf8e7d1e3230bc6c4828912aa007403f88d90346281419e40218012008404780e7185e020c40d817906ee3ed406683cd079e18742ab89cf06da0dac6cb8c971d8e37ec68980a101960da406488890a0e045a065c89d06da0dac6fd858509ce285c443889301960f6c44441798012008404780e70106206c617823102f2293c1bf8005079a0f3c04485570c4200ec1bb84e70766120c07f89ea82f30024041881b06da0dac7638f3b192e30bc6cb81591bf60674689827b01420a1c44940838012020c23880888107020c0ac823106d60db40048c2f1a2605e40cec0b9033710fc274417986da0dac64b8009185e365c05082af00120db41b58ff308fe2c542708ec712f608742a881d904ba223a0afc57b0afa11fa041c009185e08c41b6836b08ea11dc23c8d97192e056468980a10c7211f47d18417171e03dc041889a822f054c74540e78042057c08b836d06d63ce423a847101be00244ee844701cd045e1b5815f06da3ce4004881b1d9205b430e8f4500761f8c52780cd1f6a37f4143882302d2045a0b6c503079d057e004837706d600241b68f3901be0496238847308ea13a409484bf13b9037e0048b3a811f0084004800d01be0dec1b5800906da3ce404783b101cf0dac004836d01ce3ce206fc009001a0dec1d8800d001208c41bf83cf0562033c300408f88e20de2044c3cd079e1024411402180420e94047402182be00ec11880df024a0e4c1d1839700122b1c0b6800106da06c44c08c31193e368c1ca81d907ea10440ac81df161a28340648e071a4208cc11a851906fa226444f88a30042221c21787230e421c9408486d50f0e20a47288089208a16b4610854f1da205e41758a3483330874068416d86da1e4a0afc00902b7056c23883a506ed056e4c280e6803f007c08241258462021406f81b1202a09940ec411789ce0f5206fc03b14cd037629b8596811f00ec1c9408580760e52040c5310a6e119200dc263088a018401380be8013006c004803b02be104c33c83e5011e02042cf828901b9020e0428083111503761b588d911f2247c04283951b110206047801b0012057c209867907ca0204144859f18160dac49688f9123e179c80386011e250206047803b0012057c33c801b08260f940cf819d1f9e02042bf834f0b3e23e448f8083133e2252047c01b0012026c00d8009088a027403d801b001200ec0af84130cf20f9404080d7033606640b684c305120db41b5859f11f2247c491854b093620043f384050bb2179c373892c81030dac3b782890b3e23e4496891f12460c842f3854b080a1f644418fcd063a1924325891312520cbc15b82a08037002401d815f082619e41f2836b022e0b6c73e8f19003603742228b07011e018477082d70102068449188d901be001c0618e3a81bb006c1f2800902be104c1b582db1e3219e473e823100023b8416b809902e2125c3cf8771026e13b41e84081882619e4144401d85b2225200dc3e5001200ec0af836b05b619e473e81171b120bc400d8441077a0f44273895d003a222c0b98e3b018603fa00ec03b0012045c17883e505b60dac6c4815f0cf2006c1e8895d024a39f42098f191dc20b5c22083bd09ce02040d0836b051a03740818e3a8037045c17883e506d60b6c64480090076057c2098f190cf239f46008bfd06da056c2be850901aa0a2448f89251246246c44a842b09e2007400d838311d622cc06b87f682b7045c17883e505b60dac6c48c89007600240af8679161e049412c81b31a0a056c05084c7112d0966004815f0cf22c3c08b82f104b10206456808111690bc6222831884b30024261837102b700ec00483e505b60dac6c48125022e32240af84131e3219e473e8c0117fa) (ReplayFast.packedGroup 6 0x1ec21eac291066d0efe3ef8234876b160c3c7825e87630b541d6c1af0c810eae3938b98873f09cc0a1439d8e22097a135c27304d500060008a2e871f0004329438d800228ea1c1c00114290df600086fc86f3000423740a38002028a1b9c0010a3d0dbe00089bc86db00041cf436b8002207a1b4c001138d0d9e000880e86cb00043834359800219721a7c0010e110d360008952868300042df433d800212ea19bc001135d0cae0008f6e864300044b142478002091a18fc0010e790c7600086f486330004201431780021e82188c0010f090c3600084c885ff00042f242f380021e22178c0011ef90bae00086868493000412442df8002408a16dc001205d0b060009004856300045c0429980021cfa149c0010e710a1e00086fe850300047dd426380023e0a130c0011f89097e00083be84bb00047c9425b8002206212cc00110390956000859a846b000434f40038002000a119c0011075085e000836683ff000431641fd80023e220dac0011f0d06ce24887f0835f000438541a980023e320d2c27506bd0686837803b15ed067e0a28b6f102906761cd85928337004c2488a4280f301e458a417b8a8a0a7c08081df052505ae24a816a82f3000416a804b048d05d63a487ea82d707fc32c4163800217720a8c0010f6d050e0008a88824b000437b41238002170439f836f077d04664bd85f90ce2203207dc3b5028503a611b80011369036e1cd8d0481770d3c1ab82e0816b0c04170408f8c1a108a045c2e101073e7c0a74057843a1ee2029ce911e9a13dc79e403d890603fa01dc5630cd100762e180098e1a0006041836b06da0004787803d00a6095410c803b1a2600740048599165a1e6422c8057011603b4117405781060dac1b680011e1e015c7d18603003a00242cc8c2f1e721d8c274408b81060db41b580011e1e015c7d1803d0cca17d427440578002020c1b5836d00ae1afc3608053007a00ec78780092036004c40d89a508fd015e02985c901060dac1b680011e1e00f401d80092036206c02ac63913b9014e041800106d60db401d8d1300aa014c43f80090bad014e004805280ab020c1b6836b000200f401d8bfb09d23c3a01ec08300020dac1b6803b1a263c3c00e800911fa00f405a805511e2015c44880f70ba50156041836b06da00047878009007a02d400e88fd0076344c045889100aa23041868f9d2049022e0cd9030807b002400e88fd010600041b5836d0076344c787803d1f46174c1e6887f11820154448825f087e40c405d800d146500f6041836b06da0004787800901da020c000836b06da00ec6898ec7043a0004041836d06d63c3c0658009003a23f401d8d1311e219fc1308c2f0896224402a874b118100ee041836b06da00040ac8f0e8003054401d803d0002023c0d88a670116077450780db01bf07f41a68b1081b7023c01d800103ba299c0d88c37026102e63e68130811700040ed403d811e00ec5634001811e0564004808f09fe022c1b68083000232946d48985003a349c05c80a111220754004808f09fe022c1b68083000232946d48d270142261405c888d0076299c7a981e10d1a3b5a000c001011e022c0d88083130a056405c80db007607543468a2506da0e4c1ca8a67074a2dac58e803d01be227c45288a3115222342d0864b1ea100f61b6803d193a23bc4a485a11295037e1b680e90142368409180df1add03a61b68d251a42347c67586cd01bf078447740db811e26140ac80b90002022c512836d0362020c00e85790076241c448839314ce2404091803d01421efc692864b120900f664f86cd194500060d8829d000200f450581d8807b00ec01a83928003023c377815905320a7c14e864901160db40d88083003a0024000803d007607541c98ac7072a407447e8901112204642088ba9035e10c445781a50192241c26588d70a32153406d86ed093900f6004836d03b223b44468665048a0b8412a88eb11d2015c16a8cf88003023c377815905320a7c14e828d0362020c0ef81d9007a19941228fd104b609547fa800101be186434440df81d2077c004836d036a22e449980df114903a60ef800906da19c42d081b5114624c445b80df80ae17ca000c01d00020db42cc8a971df1023e01d808306da022c7918d8b03623c741ca83f50822023c790885b05aa3b8a047c39306da3c8c04781dd03b617dc33786190d420b02047c01d00020db42cc828d0655022e01d839501be017420883f501be00243a0803b06da06c40418f1d01d20db473f8d8b1812301478e868b003a00240008599024a05ec07d82c5042e1e643cf873308b21dc404585ed086e0b7c47f8901098a23f41b68523011e1f2c3e087e110060f5c27c8fac81f70db46c58e7f024a05ec06b8c09003a0024000836b0b3203ec4908923123a085c262879909361ccc3ff816b011503ee1b680fb1cfd04961b68d8b003a166407d817481d30db473f8d8b1812301400e80090b32067c71e817306ca236c46f88dd0e26148c26288330bda17bc21780e881bf06c400483cd055e02162038411044d020e06f803b072a00ec04180df080e104426f83928107037c042800901be293c59d815b0b3e020a047c36d0a463f82041c0091676020c28480df0362140c20388230c421b8c527808f02b6127c261801d00120db4144892111f22474491892d0a46))) (q (q (ReplayFast.packedGroup 6 0x2192048c09100e90d962e185c503623cc21a7ca9b04bd0ad610c895a8547011c2cb4269824a3cc2113c58f1bc102060d5808082b70b4c091c4050369020615180810c46089c31081231aba35946b384371a89048e0d880810c46048c1b28d86824702040d886230c420c7c6d882691aa5021636685488103056c042862302460a8c0d880811c4a38742b48e228247188c04281b10246047415a834f095a15e480e90070982002c0dd8411078a139c061803c869f012471b849f1c710ad63118049010a06c415a80c3069d0ad608e8623010a06c409182b500920d3e1698859082610fc72d42b5895a15e480e90070982002c0dd83c5082212e2042c621069d02060d88511149e031415a867901020214232434f81ae06c4113834f1e5e0bfc743434f81ae089c31181b1069d089e0d880c5044d0d3e2cf856300920d3c2a345639d12166c73845478b123b9a1f5c5c507d514fe19587b113e9048e0ad81228547030c15144f185b21fa224fc8590ac50ad624f82b488af171400441238362048a203c3d704dd085e02585b08247048c0028217080e115c2bc8d4888af188c6c380d7044e35741b2c04d06c9101e10b812308ae101c2bc8e36880f048c00284070af2089a203c457042e048c27885c10af2101c70e44f18c4615e471c4457842e048c23e80050c463c2c06b8381044e13c42e282d907060c741568cfc880f01242b142178246115c10b84070af2354a203c62108ae085c3118db104d30a440928db2842f115c0918621042e3b6413485791c5509a6311859b1db5085e0918457042e0014203857904d2089e2888a4f035a4064208822684d3388c02482d7035e09a41398dc2880f188c2bc8e5a842f115c0918217000a188c06b86211ec216647508511149e18740d68f5d0822153c19481af00d6010c69442178b36048c002862308ae151c31180d7035a0fd42038411042e14fc75142178092085c105834e8a8f097412d8f851f1e151a22bc12308fa115c2d685791a8d16b63108d750522188c0928d7688af11f409185ad0b6e17042bc84568b6f188c2bc8d588b5b11f409186210c4616dc6dc85c10c4216b22dbc2910b6e170418b8143036a121c13a82d7000a0e4c1ca901d0822187426f896b1ac516de31185c307f2350a2bcc005054712b480e84c1200e104415185110972208a14cc3f5053114fe2888a4f044f0ca429f82270192127c2324563846e158a2a5c26d1f0a097214ac2731be9048e31182951d52048c77343158b8a14da091c47d1b0e06b41fa86210c3a36141678122852b15e42a58295062a351a2b7c04d087d0a562a58579052a0c546a942958a9615e4311800701860a542b78d588b431ecc31f454b8a9615e422686b9000d152e2bc8623089a1684003854b0ec21ddc139804905ae06bc13445b18b8a10fa2cbc5c50b2d16862bc8623000e152c2e0844d07f219ec024843e8a97030c0628e25009218742a545798af235ac2bc85a11b1d015e14880568b4318843118579000e36542e080c50b4216b61fc8d408b43170414883f9036a0b5c698459d87f234da2cbc21d0e0a0a343dc45798c4615e42cb85690c42166c76c45978c4615e42cb80070c4203142cc8ea10b370b54025834e8b33012416b81af04d20d3c1398e168b2f188c2b485788b13167c0744579800e03142bc8edb05fe39ba2bcc0c50af23a8c70c804904e60f543108f608af31884062844d05fe1ed4753827307aa0544231804314c61fea2bbc5c502c515be2e083f88ad30b5407440df941e037c0ed456385b20caa2afcb6f03990df6084837c8aab119c31844b989ce00f222bc3f91a5d0f761f289dc80b30f9402c42a38546401a066c3dd01990f8e1f285d682db0f8c0b6425788ae12e2128c25704a1154e234863486d301341b4454f84ea0b2a1b2c3651b01153616c82928a9710bc72e4547859209cc70c453d84e60d221b2c1af06c914de413825e8a631d9c30089c90dae27ea207c40f14f1148e6638f9b1bc114864e187b08a3f199c774451b95ca0532223c4470add14661248f2c8a1f09d4416450b892214262498e4487570eac1c4450391021b42280c7cf143913fe10e8f7a89fb170c1c144fb984a0a020adc3e502b513e64fb806b0ed913c673981b11ced13762498b6089b70f943a044d98b863b9a26bc047195d134e3fa87d10965132e6b681b11ae1132630f8ecc898f01140248cb0898b261c13cc7f30f9e124413c44c3800a28ca25fc3e50ba512ee1fa84f4870b394c30c8e54817b0f3c1c280bd12ed0bfe2e182fe896b184c21140bd95e227cc05e44b387ca409427484ed07ea18f2258c61f1e6512be81284e909da0fd47e041178a16045a255c879143e2baa24ec3e50939055e0ab8700894b0f9c4ba86f889431984136449d8c1a2044839449b92fe0dda241c00d0cd511f6158831888e74114665446f802a001a235c5c308bf0134004444b88e6045a1cfc291073d111e0d7879e88830a440a1443f85aa1014092443b852206d221bc291024907fe13d81fe886b0ffc21344338ce607842d64431852209d40a1423b84762a3a217c275085706bc165442786be0542212ca05156e05fa209c2370655101642f832a880726ac57d8b9687ff097c3c7825d1f0a0b421fcc27302a10fbe1fa839702310fae16a832a875f07e41d743d7835e) (ReplayFast.packedGroup 6 0xecc2dd8b3f0c16189222dc32308b6163401944c79306027204cc09912c20f4225dce47024a38c225bc4931329006e04d801b03b10ebe2298b7d13350c0e0a7814906060d0c17042d785ae145c2bf8419161105be0b780b5028d0b5e2bd8585096e007a085c5d902150af63018b6e849f13dc2a6410b8216188c15e410b898e056c15e84bb1d52170c0858ebd0c36187c16b410b875e093c30d810b1355131e0fd8eb90977120c0ad44a988fa35a2132c9d104ca2ba20adc4a902b60af4309860707ea1d1c29582371ad512a60ad82bd02b2136c263801c894f0c7c6ad43cb846e12ea1cac27706dd0b5e1ca8ec282b706ac15e815b03f635b416b82ff1cc90b5e26d8eb882b707ec2e18eab057a0b5c732804d02b63aaa16bc1fb05ae3ae2191c18d053e183c1a384a885af04740fd8ec718f2376c16b88850c3e12947668ce9008e018a16bc1fb1d8e31e46ed8f9b19d2011c16b8e2900c6132216bcf9b031a0da215ec1fb057a020475c8573057b0f2c0d581bd83f63ae40fd8eab1bb63b3c76382bd1cca06f476584f70b820b5c2538ce91f5a13a43b587710c320fd422c886b06463b32253c1fb1d56376c7678ec7057a39940de8ecb09ee0b5c7da84670c323ddc76687ef0ffa17520aec15d094e0a5c080452b9ad616fc63b42bd857a0f2e1e581fb0a56165e09d90250fca01722c0c13b14cd14ae7558ecf0ad235b215ec2bd035607ec75c445b8b2e116a15ec1fb03563b3c4ac81ab1d560b547638ddb1f863e6c63c8ce9008e0af430c8ecd00c638a40c68347006616142be896d07c213b414685d50a561c3a15ecddb1d563b1c765866105aa11a415e85808083044c020458b87660dda263c4c70b163352203c493080d17de148862e8b7f12ec673459b89d204a402c80cb084512ee021859a880f1bcc13c885283f707ec311840688d7170c14884991401101e1d38ebf074e07ec75d861f1d8609e416041fb83f60e9c2d684bb018a16fc062840708d63982203c62101860314203880508be1adc0428e6c880f38bc76f8e6f05220134169840689770e9c75f83a71d5216b418683a703f63aec2d686b7003a011c67384bb06e1021624c808483f70e9c0fd8ebe89f313e42fb4613947e0072300c49908f517de288818d12ae293a02fc18d0eca1db4181805f05c20c9c04b41fd8a22298a0fdc1fb074e188c75485c31d8a0b546ec81fd0c3a3b0227cc51109f2293a0fdc1fb074e3afa2f9c009009635a215bc9ab056e07e42de455d8c0e02541b4453f8462257a26ac04b008e32c2237c18d01fa041408980250aba12da199c29f015215142378a0f00560ccc0c6824488df0a7c2a2802b01f90da63a0851512ad07ee1d381fb157a13520fdc3a71d7e07ec1d38ebb1cc6013450387b10b863aa41b482d30e8507ee1d381fb08dd13562e1838319cd11ee16a808488df170c75d8e2708de12ec303446f9d76389c2498ea90b863b1416a80851d8614fc673837107ea135430c8866878312441e043e1831a2bb426841fb874e07ec1c0800708de11ec1e587410a2a0f840358875084511ee30383cb9d523b142b48d6a83f70e9c0c685c3003a011c67385f707960fd475d847b03f6121c30785f2879727dc23d877300c20f2c2768fa91d7517de00e804719ce18144fb83711d760fd430085f68c0b1d0428a84f88c0308c41fa8ec50c3217cc1e08ec28bef063405480970be6017c7df84ed201511160c6809d0ee62c1c22289748be73aec2488ec2899f124c267459b81422a5414343a7874e3ac41f2859b133a293c2d68edb1cd2201402681228b370e9c76884af1db2187c1d38eb102b233b42d68edb0a7f0b5402389c30a7d0e9e1f283a70b362cec2b9459ba04a13b46eb8ead02b233940238261095e3e9c75a86190da63aca1d3c3a7133a15ce30e83e509d2409402c80cb104604f41bb83b30f9a13f65b581d8874f05641f28573074e187c3a084fd19d6399c81282d30b36377227ec15909fa12bc67844fd8b86056427e85f28a430b4c3b444fd808e270c25787b11bbe18fc73643a78ae605641d38ed31dae33ac16a80471456148413643a782b213f467982d519de40941d38cc509da27822b9c61b02b218642e185731dae3b54675902505aa1b3402384ed0d4a270c435457382b2186427e8cf319e20b5424882bd0ae517ce1c18cee8067063408d801f0066106425b4033831a00cc02790088bd30b540fe43d7809a0f5c31f45e78f8a097a2f2d02500b2141c065807f0cfe0d5c36483e289cf139c0fa45e187f62c0a2efc047138517761fd903c8b7f1a5473443238d9a17a419186030d663e8a2dbc5c51d6d12ae3fa84aa855f0f9481281290a2e16142c382af0e7516b62e285c31db50d9e6ef8edf1cda33c42d684f706cd16b676f82d91cd9094e12a87f30926094c27a459b89da0d9a2ccc3fb009227022cbcb070ee51626010877d079904861cd81208af30874569416b852205aa2b1c3d30a9708741194547996a08742a340638522018a19ec23706791526139842a871f11a41c743b180960ec22a3c847105d14c64fb8cd2895b0b542564215843a08521cac3951d81130613a82ea872b11ec6ec838f84ee0e3a0cac0810ee60e5404c819513f512b612e8fa7036a2a641a04421884214c224fc2730a95104e1398e0c880b08741e2c1af0f1a)) (q (ReplayFast.packedGroup 6 0x298c276805e811707ec531837109da0fd40fa8b7d00be3f042e08e5e805308ec00a8b97135608fc1508355056e08bc1dc80290132106401089ff0efa14cc2eb404184763e6c812812907ca145c31285330a5e3e8c1f18377045e16bc4c5402d8056013c4b48ab7000e006c0fd802d000e006c405804100c309647b6825f002a16fc5cb83f90462372c24b8e0c805b25a455b8007003607ec01680610082022c052c5c51e150186003801b03f60184020808a80c33c2c7848a271ced00b62e18969156e00b4020c3ed014900b60038015046a097422c8fa7004b2e5c11881f9000e0104276896108aa121c07f8025005a02642dd83f5107101061e783d107d20102027c02b1f863e6c812812907ca145c16b85330a5e25847d183770b660762018cdbf015a3932017c1bd1d9100ae003801b005600bc0188ec91e823bcc7a48dfd05aa09cc13687a91f1e070c3ae821d19322af468b4031805e00ac00381fb0062045430c85e5009e381c0308efa809f3b9c0458a6309da03846f9403183f600ac0278ee70062024427681651c0e202c7ab839f1ca105960e581138b8a3cc2045cd0b05463cc2018c02b009e00c4773406190160fe2018c04f005600c41b8841907c20a341344031831a0d1c027802f000e0054181846f0a1a141c14d8589011605bc0898030809f00bc7cd8fc302520f9427485e5009e0e840308384822b0ccc19140e184e60bb43fa84550da6124c72c4091860613241e8402f8056001c017887d03ee006c0708ec91de621bc7a48dfd05aa18640488f450ae2345a070c007003600bc0fb887d0056186404882b902ca11cc812812907ca016402784ed0dce03dc1d9867d06ee16f412b81df0cde0a340ea809702e2038471b84b71df5038607081fa8037106c121801b185d038617a82f904ea3852017c02b005e038431281151e250386017802b03f6189408a816506e20fb453183f5083213b40f881f51df6202c07041f59f823cba0f8cab707c20a6c0524165800e0ae42398014822b3e6c7e183e5009e25fc2c5403387fe0fe470a402f8836090c41e84c68057042c0158f9b00660454017409186e20fb4531861902fe175c182871502ca02440a34115821600ac55e8f9b022a00cc191837114c618641fa84ed08920ebc78d8def1c7a147464541158bb207c4405802b157a00cc1918f9b03ee045411a8f7114c6143428383710c3216241fa824b0cfa0e2c33b8487072e13aa0f8c02b157a00cc1918f9b06e2298c30c83f509da11241d74033806600ac7cd8abd03e205ae7708f0f1bda3c646448e3b02d63c5a0f8cf9b0216298c27685c300bd03861fc854d09ea36f202fc1cb0afd00ce0158f9b157a042c003805f09da14341f0828d00660dc41fa85c301c2049677083f9036a0b5470140e18216170c07081251df20d8463f40e1846a3dc40708b031dd5038612e8fa707f211542488df680670a6c14b805f00660f1c052c17f0bae174c30a89990c4901867cc84e680671dcc03083cc8057042c21b80a51f8600ac017c6190cc2176443781511dc100ae21b80330bb221bc12f87b300563bbc79f8f3d0f063922015c033097a038421b80a51f86176443781f10b1e13b47d4846704d6163c2838021078e102c00389e303ea185c017802b0c6e13aa0f8c5d910de097c3d9878f07a213b47d481f104d7266c2458f1683e3176408589e3098e08fc1ad81f103b60a34770826b1bd90d6e1aa86c505422f5c1ad81da83eb076c0ec823f012a0a841aa808a806307d401887c710821892070c4370216001c15c8473002a013c1d984e9204a0f94276837708ce11dc27082570cc2189402c8b3f0c9221f407b846103be19bc14681d5012e05c42278eef1a2620bc07042b9800e0634181845b13c60ae222dcab7000e0054191845b009e0f1c1d9849b0c4910de08585d9006602947e1852b086e186425d880b04be16fc1ff83f91c1112ee1fa8449075e13b41818171012a077414684dd097510de2c784ed0a123b8c2ec880b04b21ff421b8e551cae0b542ea45bf904e33e22c7c4c9060514ae2ec8033014a3f0c08583d109da14ac30c858f1016123e77183f9091e05422c7c44908a61154249899a8a5717647e1852b101615fe2a68ee2886f3c8421b8f228a9b0fe40928e0b05223702295c3d109da14262e181cb84aa1fcc0e5447388e6142420c80210a0e27fa284ca4107a214342c44473972e08fc4d581f907720adc2de867d05410296019810b0bb2001c00a804f014a13a42f2861907090e8623b8376870b27ac1d0823f012a022a052c57d0bb20ecc81283e506ee119c23b89dd09c2095c31280f7167e192443e81df0dce19bc14681d5012e05c4052880b01c2097c3c7858f08e503861c28ca11c123bf413980e0814b4094276844908a5013e0278419004202943e4404f809e02941e6412587f2049470641cb8396142422a44c9832602541ec403382161764003818d060613b4286850700660ccc7e1846f051a0a5c14d808b06ae0ae42c4811302de07d424380310f8e21042248455101614ac77144498fe60b0215cc507172e07e40208773079a112401281f5057216f2020c02117f60ee40204033831a0c0c283850d0bb2001c00a832307c20a5c14d845b0066022c20583c706ae02fc04b81d509922dac408452b828606d416a853c8993) (ReplayFast.packedGroup 6 0x186c2e1851880d700ac06c8025026a39c400385150c0e1d0430283f500d605240b8809503ba0a3426e8e30826b034473840d9813200ac003801b026a00943a380d8826b00940158099026a034630f80d0826b001c00d80d981b203d62e18e8281b3186c21a40d186d215740c689828133001c00d809383f6042c764407b9e0e154c6f440578d220022015c00700363f0c0158025000e006c81283e502521aa4276850512ea0f8c7d18589043219fc1d9837708ce138422985ff167d00ae1d3815b1d9100960d58025013a00aa017ca6307da13b402b402b805e04dc015807b009a39fa03dc02f00f500ae01781371dc60094017813701c2202c049802b023a0b5404c81a907f2186410640999e3a0b5404c80851e41026621d8f3c805703040154093805e3c8a03dc80b001101de1728eea805f06ac017407182163b6a030c46710f6036202bc00505b201340788183026900be02b802f004a027403085c5026e01dc2cf80711dc239c477384f70f023bac30c8ee91f5211a46f040718b8a01c422f8e7c80e30014531837107da13b420c85170bb614cc29a8225045a173c038809303b20774159828d12060a6c285900e80ef047403b8ee105161aea03bc2d50b8a0014531837107da04fc03b80710432024c04c406180ae00bc012809d026e3cc47768f190b8601842cf81a904aa3cd43f98a6309da186422a84911e6d0186060828b1c8d015e02b802f00c204dc03d8e7119ea13dc0cc8de080f71714151856f19b1015e02b8025018200bc03085c5026e034403d83ff0c32343203dc0d1008e087430c807a81a30344770407b8b8a0b54569850f05290186012802f013a130c7988eed1bf2014c6884057804a027407a802f000a04dc02b8cf50a62341468786011a15015e2e280571dd637dc16a807a80af03040308ee700ae3902030c0c100c238ec0458ee080c3030406885c501820b54203806104e636f209bc4c3004903d601280c1005e00145198eed1bf2344479b8e4704e6011c1ea402f804a00bc04ec243178641b420d809d02822e3c07a4125809a111a08ac2d5009d03fe00d800681c307ec76340d19c6233d4023856a8133096c0df81b48117125423d402f83f600ba03dc27300c3011c2bc4031808e00c2012c1ab0049010613d83208057395c71a8dc105aa127a013c39b134d0096003801b004e0094437802f00563bbc30c802d87fe3cea015c00700360094017802b00820354003801b10de00b41578ee08083009c43e823b03ee01f4012802b01aa001c00d802f10de186404c86610082378c77a857119ed01064f782ed15a6100c4368219043a00541f18cdb1a3a1acc27b86a2805b0fe4091804d1b9100960158025005a009c15780070036202c0fd8619091d00ce1fc8dcb063e381a016c02b004e001c00d8025101600b4003801b03f621f411d81f700fa202c04c8060805b001c00d81fb1f3600b47ac8efb05463482016c619204a0f942748059034e0ddc1fa86030b6620940204025804a009c0158007003607ec016807b0b8a00cc1578ee680f70abc798402d804a009c0158007003607ec03d85c3005a0b0412c87710fe63db43fe8033055e39c402684f705b23ddc0788341026a04dc351812b119a086c0c585270d7900ce00483ff02a2013430c835e805b170c12f802d05be39ea016c5c307f20c7c6ea4025800e006c013802510fa07dc11d807d03f600ac01685c50c323c2c70c8ea31ebe14f404c8469200234aa016c87d03ee08ec03e8007003607ec01486190132094c01980150ada38da012c5c3004e21f40fb823b00fa00ac003801b03f608d412e825f08b23e9c016861904a6022c04c8015004a266c7bb882719a10266531837102fe212420c86c70a2d022e12f82df1d1100b62e1802984ba3e9c11a8f710965009e0158007003600a4013886f005e00b479f8e8b1e7a3ce436682d906320d0438884ed01e208745318d12805b001c00d802d055e3c4a016c02d055e3c5a016c2af1e32093c73e40278056001c00d8027101600b422f8e94805b001c00d8027101600ac016845f1d3100b601680070036009c40581fb00563c8c0458a6309da0a4c16c8e7e811709647b6808b01e20874683408b8a6e3372029c2730641009e003801b005600b401380531ec2171404540538226014a013c02d0056009c2e1808b84be0b7c743405f843a03c2013c5c3092209747d3802714ca298a013c02b000e006c0fd849104ba3e9c12c872d04be0054013805f08aa13b41e783d3009a37e427f8d10804f0c5c14681db03ba009c11882990131017e4138ce280a73cc45138e82809f011c10a402d805200ac15740298056001c00d8029005a013c0298f3f1d163cf479c82d9055a0a4a029cabd000e006c029816b1c963d247a38e8d09ee01342ca4053956e25a4531837107da05fc20c88610bad013e003801b005a005401489ab051a00bc4378124805b001c00d8029005e21bc0158f9b005a3cfc7458d1305b227bc018c21d069d00b60278f9b000e006c014886f047600ac812812907ca13a4276851707ea14cc2978fa307c60ddc3018219045e0c1c2d785b3005a21040ec80310462125422a87ed0fde11647b685ed1e9203c4746402d9d22014c7a68e0101a2346a014c02b005a00a2020c9d3046900a6003801b03f60104014808b1016)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6029801d036201c2029c05301c2007477b85c502c635ea070c053003a03846cf82d50b8a127c69c4073822a08743cb4035806a01ca070c0ff0c3a038209ac5c50bcd038607f80e100a600740ac81351c06298c30c8dfb09da38042e284ac826b09cc1d88f1881ff014c00e80e102b203fc0bc8f1481ff03fc7a540e1803a014c02585b11a3a0e34701405380a6038400e813502b235e209acd8701e70c5465940e18aee014c00e80e11a06056477640e1843a06c41798f0a80a700740798053026a03840ac81b105aa363c2d885251a6e3f2c3d68a630ffa079c27686f10baa364a070c1b1054632f42c080e1036232f416a85c504b206d4304828d0c3207740d687a5198104d62d880470b8a04d40ac859c826b06c413280551969014e079801d1b2a06c46d981591986014c6a14113809610fa079c01d08fa03cc10b81b10b023cc2079c04b0b6206c413280551e61024630c8d9280d3078402180f280ab0f9402e80551f4500ae0d8802a803b01a400e8eab036212a47584069812200747708091003a35ec025815919ee186c77a821d00d20bc2048c1b1003a02442cb8d78812300742cb804b09b2002200ec01d012235b408989591b11044e089861b1b35044e0898cb702b23622089c275043a070c3c6872f0a1e011c16282d31ac214543a083d30a35024600e80910226256475c41138c3600740898159009610bc78a41138122187c00e811300963c546828f1704ea08741ea8fd31c760b4c4ea411392b2024600e80910c363ae4765804b035e1ec426d8e650c7e376a048c61b012103ce05084fa8123024400e80f3157a34142608f1481e73f0c04840d1843a1e343cf87b1208a083c13781df0a7d024600e80d10bb202440798113026a1d1c4f44135809610bc64d8e8f1a32158c3a041138226183453183ed0d52173a089c2d3009606bc124878d0f6234643ba904481e7056424e4091809603cc0d7878d012103ce089813502b2012c079827506e60bac68a413589b631b2089c159049203ce0258f431936101468c40d1809600242e180f30e8e034474640f38b863d142608d1681a30bfc1248f44803b00740688d6b036235c426d84a681a30074068861b0362363c2e182cf02a103862e18cb5008e151c6c840d1836203cc0ac85810c36136c13280d1051a03842e181351062044c0238cbe826b086425f411390621e541698d6281c336bc4178cbc803b007407040ff809610ba070c0e10362042c75f40e18096152430d804b085e37d206fc27708d225e4546852d06de0a342438107020238b200ec0f309b606c42c080d1051a186c02580df003a06bc4d98e6881bf012c21781af00061ec413782d306323a7a068c0df03b902960028985035a104417384df134102466448f110b063c52035c02d0c42006a030c5410ced00ee2fd803b0bf9015e0c68146805b006c311801b005a03440208061018a118c531805680c3170c052402d812200b400d806b01a2018477685c500c23bb412f871104b63e3c07f827b1b8a0b6402780e081ff07040ef81d90462125c73840e184f6148a068c02d0122006c030827502a2010404ec5c302250246016801b013a0244231861d14c63c3418a8cfe8123006c04e802d00820314048409d8036018404e861d1dd10276016801b00d60104048c61d0122170c2e28f5e812714f41364091861a109a035c4f90a220242030c0410ae500b60168041813a03fa016c01b0102024a00dc1ab0035000679080011e3500ae0858eb0804b0d8c136401b80360274016802b00363bec75680250b86186c77e825f0ea21e3c6f2804119f2129446681848057006c04e80250c3e00b400d80e100563ce40128f3d0b8601ac18c84410f660d4c3bf402b804a187c0028061005628cc026801d1e3900ae012802b1eae3d6c3d38e9900821d1c692402b81a209cc0a88209005503463d7867b041a170c21840618c360092016c01b013a00b400d800500c228cc7704061805a006c012861f12b2136477582550fe6378430d904d1dd100ce249825502ee1f3c030402d8036024c012802d12b23c4c2e1861b1e2a09d40d4832105a634143a38e7c805b009430f809312b200b42e18f2f0c363cb40198a210f661c02019ce411be603048268e830b421fd2016c02512b2186c12f87b3005a0b4c13681a9052900b612a82530c3e09e44f3402b93860b2a00dc025000e006c01580e1005a001c00d8efb0c363bf47718f9b1bca010467c402d805600cc012800700363ce401680e080d7186c4a6402d8b86186c0164033800e006c01580e100d60094003801b01a21d1c01980d98b863c72068c007004a006c30d80d1091e170c6908f550cc63a52035c02b000e006c7cd8fc30252009481285050b12186c27483f50a2a038403580d9026a11b41c3821d009a337209acc63193e312c0208ca081b33d3c68f8351064102661f1867f1f4501ae28a84ed07ca0ecc354837707c6119c2708219167e077c0358a2b0e3a3e3c12d85c31c0e34848008e9480d738246918e9704e61482015c099005600940358ee1000e006c06c8f130b861d1c1868e7c81b33414003801b1e26014c6f6406b8056001c00d802500d6036426c8de114c6186c27686e481b301ac04c802b000e006c012861b1dce378467a80411dd101ae03580990056001c00d8025061a) (ReplayFast.packedGroup 6 0x9cc6fa861b0b8a37e2021c043023e26941f283bb1046112a021c99d0c3a047c4d283e501320eec29c86c907ba0d5c03f402b809a135a014c483004b00a4012805f1af1009602f8029004a016c63d86230a22293c7768a6307a633d402180a1043a00ac1bc405b80be0074014807b00b631ec771861b0c323bb477585c50702164c12a825d00d2150202dc01d004a00a402f807b00b631ea049c5c51a05016e02d8ee31dd2095412f825d04a61f3c3c785a31c6203442a281df044d016e02d80918b8a3bb202dcee30e821d1c1e98cf50096028410e805b0e56187c7b8884b01a101a63e785a300d101ee02f8029004a136400e8ee31dce0fec08e825304aa38c435d87cf07162c0c2438eeb0c1e0a7c054818f1621017e02f8619003a009402f861b00f600ee0ac895907ca04a481284e90a0e10240b080c906ee0ecc272898b007627ac2fa8810807728145a1829700fa08f4308803a80f70e0409484e90846033406586391f4501c63e884aa80c308f40d081f280571ca402d402980c218740158061003a00a46c5861b00e2131404840718b8a3652014c02b00c200a430d8da90546056465c402980c200ac00e861b0c3200a42e284af1b7100ae030861d003a0184038802a80e70b54791402b8c360ac4313825f0b8a00aa038c01d00c201c402589c30f621e34158861b04be171420982c880e30ac4269406989222c0c1f78aea80c3009400e805f00c214440348d9114c609d43118d9500e632d2034c1fd009601a44e1854e80d3012c31189c30f3e01c2030c05f004a01a403d8d9118a636542e282d505460ed42878f8b196a363410c87b307da2bbc030407b9b2209d41758747196901866ca80611b1d01a600e820700d101ce2e2807280d3012c034805f08ae3cd2038cf3501fe3432034c01d040e00943a083d300be00743a382b100d2152c686406999421c0430f8ca880bf007402f802480c3170412f405f8702136c018c1130b350096012803118d639c46ae804b00be115c73d405f803a357402581af058239dc0ac849d19ae01a473a4031804a01c402f801d0c3a35e40268d7d00061fd43e880610c36361c16c8f770062119c7da8cb280e301c430e805e80e3017c012801d00e201ec026808d88ae3bb203dc61b00bd01c62ba87f50fa2117c030c5c50c3612cc77f405f804a01ec0308d79009a098c7b6899d02b2361c02f8cb280c301ec012801d00e231ec1c085750b6a1e7c0468093030e01841b88a6307da155c0748219045a03c438a833f1e1503a62e98aef096901863e8838106e20fd4030409381d2188c2cf408d8b6a1e7c3c6804d0c46042c08c821d19e901c600e807b004a01c402685b50f1a1e7c0468623022a024c08cc2f101e2400c1a440938432087404980e902b228e467e411582b2042a046c5b50f3e013408c8115078a03c404641158aea20ac10e815919f604543108d0082333c04034815919fd02363118f0480e30134038821d02b2311a03dc02500f635e4012807b003a3b8c0268a070aea214c3e88c7b011a3b9c068811906e2298c1f683f509da0e1c0958ee51c6210945774119809a187c67a859f1dda08742e2834e821733fc02f8f0c81a30e04775849116062bac1fa83970232150203dc04d004a01ec6288d7d140e1e343cf82c11b020564659821d10ca03c46bf849d1b0d01ee012807b18fe00742da879f01a23bec0ac8cf9043a01a40788ef9093a3bfa068c5c3067a034203dc01d026e0234026815907ca13a481283f509da0e1c03d81130c3e1274085408d809a0a1c39985750fa2281c419879f07f6170c11b859909e21e442ee85e1070e17bc0468503049904de00e8575009a281c1608c83003a1c04643861f022504561cd8432822713a402c86110c1a17d42a8410b9e0612bc77c4069873601a2068c15919f101c617482f0804b0094038810b1ac6186c6b385c505aa00c4068410b84ea0bac068ccaf02b2357a038c0710c3a01c4012801d0c3601341308263035e3e147b680d11b52362c0ac80ff19710346169826d04e6042c0688d94821712bc30c8d4080e3009400e807105a6013412382631b223db40ac899d197e03fc6db407185a6013412381af00a603446db4053849236446d284af0c3e36d2012c0250c3a014c01280711d0a05e43118e8880e3012c311807104ea091c175809382b20cea038c2631eda3a9407f815919c1014e012801d0c3a16d416987b101a2188c0494025804a014c03840ff8b8a0452038c04b085e3a1410b861b1d11014e00e85b5004a014c03882491e3e186c12a80e18b8a3c8a038c5b50f620b6c3fa87d104920b4c12a826d0b8a09cc03886190ac2124430d8f3680e3304c60b807109623cd2068c5c504a9014e00e85b50f620b4c12a826d0b8a09cc029861b18cd014e3d8805280e301240d98b0315d621e427784f307ee0e644094025803a0094068804b00e209cc30d84571ba9034601281a500e3012c2154025804a16d43d8807105a6095413685c504e6186c70640718b6a1ec402482d304da09cc0688619095e056466740258b6a1ec4038824905a60092038c5b50f620124169825504da171413980d10a7a0564257861f199d014e174835280573cd479186190e023cda00ec05300563aac00e8ecf042e35b2015c053005601c4029801d036216b4089810b0995)) (q (ReplayFast.packedGroup 6 0xf941f1899d0ba61b0c00d80cb00a206944c88616805f054c07980d903620104311800d0c3e11740c581a50d861744301802b01ea000c0af81571e2a39f46f68f0f005e3b820afce871dd637dc1eb84b082af20ac0d087011e363c7c339839b0b4d03d66c58d8902ae364a06cc0d90c3e03cc26c80f5089a006c22e85c302be37cc79681ab005e363a0c8c1d50b21036631180d8831f138c01e408f8342005c0d8861b011d054e311815308ba006a0a9c15302b6001c0e381db02cf0a5c0c9415382b608a4002819902a5057e08c815e82a7063c00281bb0c3e03cc0b380ed0c36076c12581eb0d06170c0a98f1c82bf057c78e418f940a28d40ed40f381e6042c079815b013a0f940bdca4f0035042e085800c82b7188c00d410ba03e00b2079c0f30182001c22e81b30a2a181c0ad8369203206340c8818f02f6108c08582650ba221fc355814c82f721cc075807d0d8617442f886b082c7011c0b180411a5503ce2e280c101da11740d0809d06ca344478c8047037a3c8c0ab800305023cdc07985610e3e00e4243817b07363caa0dec1a10c3a19e401c83f5070e3caa0adc00f0182088c114815b028906ce0f58ab483530e6c33a41a787ca11c41bb41a1809203b40d040398362117401c81ef10ae02cc60184e508a20ef432d84090bf1068622e81a10072069c2e28c9481d307bc07441a78342117401c81b11912187c0d0845d0072186c31180411916324464980bd076e31820d2ca05146a21cc4a781da8343002c07685c3191d00960d880248317187c0c54199825e064e14d814481f30204005801a80bf0c6c3b38bc30486017c34b80f91f35062e0f7861b01d302cc60180e8830f004c13e8145154a205413f8a3482eb004c089827d00f22b641d28873019210744e48241028a05d403e4185879e30641e6416189020f3a02ec985007e04a40b0805c83070e0c65d417f873a084a0bcc04701e105de30c8d2c82eb09fc40a415b81d6056a0b7c2bf0399045e0238116806b003c036822b07e600d456141539d06342c7968df31e4a3cbc0a984690ce6284a0afc15f1be505ae1f2801106fe276c09c41658a1615820b1c04b106d057e7968f13076e3cba0adc18f010505460c9809682930984143834f0e9a1c8415a40678026019a0a0c46902ea197a09fc53b17ba0dfa09dc145027100c60188c48826f187c6ce412b84e204d2078c5c501e1047605e8008811f28cc1f289a5023e0dfc23f815f0b0e3fac36083c30792023c7d1402b809600aa08cc04d008e336201dc39b0699009600983e5134a00ec08f802506fd045e13b83ac822b0b0c4bd8b0d0165044e1f8847906fd03b61f280ec82170b1c21681b707d21c6a07fc5c51e3103ee2e28e4681e7186479b40f184c2098c16a882081d3215c22880b281bf06c477340db83623c72068c04b008e32b205ec04b016f011c65a40998db61a9c0a285d0811b1bbc3a28ad9019101fe1df85aa80f700445e783570d9101ae20f86ef081e0322034cdad05aa35fa033c23504ba3e9c7b88a2c80cb02044b940578182015a02fc0810841016e4c2855880a702dc006404f818213e2024c06b001900b6016800c8037006c006404388d20e5201fc1b100ba04ec1ee8a6700fe00441ab89d88077183402c4037930e1264280403181b63422012c3c30196277200ec9cd10d100467d180cb01310036008801d004a003431d8d688023003401280110c4616da008c011001a00947544011801a00940088eb70b8a17ca008c01d004a00346b48ead02b2004401b8c74802307ec15887d1093a187c7578eb509222872006c00d004a00446bb8d6b0b62056426a4011801a00946b58037004a0074311800d1ade186c6b9801109aa270c3d88031009234ca018c63f1a6500a624c834515f100360128029001a085c76240298c460074012800d0096000c75d87010c3e3b0a006c01d070200ec018800d007e00a201dc483007500de00e802503f6187c033803f001a0e040ac811f134a0f9426d89590776013c2bd85050a720ea4021803d07923e8c01b84fc809f045c07d404387ca187c01f85050a720f241f18fa30c222dac117834b07b100c601d8043003a18740184043933a00ee0ac803a8023007401281fb00220f9c1538741017900ee02180250076085c76b403b803a00940fd84af009e186401d8366809f0074018c3810061010e0258025003a186c4e187b100863b4c6ee863f09b6399a021c01d004a010c25788768087270c3d8861b008601261308fa70e9a0124826846912f2197c13b8a8d0a5a09b424482cd0c3e01943d180de8093136c73540438c7e187c2578edc805f09dc294402980ce010a012c025003a0124029805f0052361c2e2898704b21dc47b6802f1aba2a8c079402f8b8a0b640278cb3005e2af2014c05f009200a402d405f8c46014e0248029003a35e4029805b9b2a17142ce405380a61d1c30d8cb50bbe017a029cd5f00a636546af85c50619014e30d8052809300a4012805b00d2012455186230c3a3ba467a8eed1bc208742e281fe809301a402d80291ce20124311808c80d3016c0148ee300b600740148de100960ac403489c30e020fd43c68eeb06e2186428f8cf480d3000c3e88b031dd600242e2861f1dd9017e3d8878d05960b4414a405b803a00a402589c300121e343d882c905a2) (ReplayFast.packedGroup 6 0x36246c6861d005501861b083f5107e01fa015c00d00163ebc00e800903be314c69b8d8b00b2352c0548d93092202f4090401d801a00240f58241028a007440a81e50462004405e8d7907d6365200ec00d001207ac1208145146a0c2c2e8860304fe004413881ef03d2077c0d8800b005628dc0128d891af202f400e402b801a0a94004401d8006007421f8c5c803b0a1c1d687df00d20e6c2d540098012186400e800d001200ac111890303b500ae0e68fb3050900760048545001a01b41148bb9154a073400282711f62264c18081db051a00ac00e8146805700ac19b8d7880130274008800d001201840598857180611440a280b100f900260ed8003001a0274036801103b208f404f8005012608a405881cd16de2dac31286790011024e00681a505c2024c04188690af6156c4f8409f977204bc03e409d84820762049c003001102466cf8179196d01fe001807e811f1e2c1c8408d83d63ecc0e64089800605fa03ac625011a0fc409c8229028a240c11083430dba090419c4011800600340c58623001600446be8da118ae06c4048861f0736369c6c580130c36007c0d4834d04b2353c0ef8f6d011100460d88010804f000c11a40118c3e188c0088091001a062c0058d9318a6000c03a85928023000c048800d0022002c0c5861f004e36146bf819d18a1009e008800d0122002c001861b003e003430f80350316023c001800d006a060c0018491004e0e3c626409180060034008818b1b2e35ec6cc861b026e007c1c78d38802300440068d89006a021c65b40118c3e0042044c003001a01b40e78cb90432066417d8b2c802300340448d8b1b4e004c0dd80030c36007c0068da10ce609743fc83e50022155440d40898112364c001800d006a023e1c18cc08113003404481ef0c3601b400f8991017a0edc69b40898006124400680891b1a186c00f802706d60964629828d1eda07b432281d700da086405e88448113000c0cd800c810f011c00a407b8006096a03ac39b1b19011614880aa803f000c00f8da51b22056465f83e5149e358c02286231b6e10fc6c1403f85221d5200fc003003e36dc6c8800d0c3e36d400983e509b6165c1bf8d631b36119c43c817d1b05007e6c8868b007e3554033801303760f9400f816a80cf113400d403f801a000c345803f1b36019c6c8403f807e364202cc39b0755014e0018a70807b013400a40098056002200ac0090007000c0d8859709b2170c0018081003600f42cb81ab08ba02f40d8861f002a068472080db1e5e018c6f9403d8006020400d81b1013a1a3400980b9023d00e60e881d3045228d2001c03900a6056c00a861f01da01642e18003009a01d40d784d91c8200f4797407581da187c22e80410c46013400a82df01ea059402680151a0e01ec71e40038b8603b430f845d00ea188c0018e7f0e023a1a03ac02b008e010466f405988ba27bc07685c313d2170c076805900823c4a02cc0ed002a38ec22e80591af601ec67b40598b86187c22e82d300ea016457c87ab1f0a3f7c4288a2913c901667a380591e2d01d630f81af0f622be43118f3c80bb0e6c74040538072012422e85c500ea014c02e80ed1d11017600a85c500ba03b4723405d88ba01d40d787b1010e01742e281a1002e01046c382d315f236e430c80251b29021e0d085c50b86117400b82871fbe01ec0498d2b0bee05dc0128d1080f70a1c3998173034202841ac808707ea080c1058233150a0c72029c0150092117414481a101aa21bc4318d1d1d2601040298d9f050e02840b9873312ce0d64043811104710176076809c807300e402e804908ba01d62e185c502c5017626d8747017a01042e180471a1500e601c83e501da05ea01cc05d00ea00e403a80fe8073005407d809d0ad60384310861d03420a1c7b880490c4a00e433c83f5070e049c7944075802a188c30383f50c3e01d403d8e3d099a3c8203dc0150a16123203ac6230c3e00540d08f0f1c763c5c0318dec80bb0244311860707ea3b8402e85a51dc5017600a8e3080b3004c4ce808e807b0b4c096402f8ef20c6a011c08100f2006a00fc1a50452254200ac0590082016401780f3003e030c02e801507be0fb401580231046128c2cf81af0f6228143de8105051a09bc0484023802a0fa40798059003e030c1e8841701ce128c0c78464802b03cc02c801f0112128c06183cd082e00f40d08017005e007c02c80c3079e187404f81e301e601742cf8115020e06c4003807b0b920bbc053830b00ea0d2c01580150f7a0a1c0d78051039a1c843d8828d03be008c137854080f70f3402c802f003e0f3c30e809f0bea175c006816703b9017606183e50252022425184b9034d007e0068059005e03cc0d0801708ba28140d28355045201741f4816900f6174406585f507a212143de85170afa046c00f8103000a075433640cb81520a24312827f062501ee017805d07d201640d28229140a03cc0d080170b8e0c2c0e981cd000a01ec1e88417034601440ea86690bf501ee1e382ab0a2d017602c83cf005e03cc0b085330036069411485d680b300bc02c886f00ba027202cc07b005e03cc1c0809d07ca13a40c2843d0b0e033402c847502c101ee017809d005e0f940768975003640941f2861d02da04f4411805906ee0ecc03d405181fa041458082bb02dd00be0a9861b005e))) (q (q (ReplayFast.packedGroup 6 0x430f80648003006c22e8f21007a3b8c0008f0f093211ec7918d07008e11ac16980111cfd007600d800503763c6c0008f0f0016322c1cd8ee3007a035c790801d0052186c03940018036007c000861f005601967918005081a05e4683402b9dc6007e00f861f0001007e000801b0056008c1d1801f00ea006a000c01b000a06ec01e80011ea23c843468e0b00ca011c03c4001803600140dd803d12b201fc7718f1f0522000421480a680ff006c0058959007a035c00281bb00c2161413e8059018e01fc00c827f039e28d41a180e70152052c20680ee8153006c4ac803d01ae002c00281bb00c209f402c807f0032163461d808f803600140dd83c7036209942e9407f8036002c7b5803d01ae0014063858d03a60744323821903d20c3c51a8faf017e038400682f301b500ae00d803d01ae031c01183a3074a0114002811302ea061c064885d06960d0c09f802a80f305646924019838a076c00c81d8807b256401e80c10186006c00a840d0231011601183a3074a00147f5804480d7001433681eb0102031c03c8005037609940578055003f1bbc00281bb04ca008c30f810d011e0fc403580c900fe1b7c00f408f8c3e00144ee837e80ff01ac0c0801f053a19ba03cc4db01e603841f8813a805b18840164075800a19b40f58873010205d403a405f8486002c02f90130d2d00f64ac803c80b70014011805b019e25f41e7403d9c6202ac723807f007a01e40d88e41187a02da01ec07f007a1a6c6de83cf0c3213b40548e4280ff02ac01e869b089a006c00281bb1c7e03ac0058c69011e38ec0c4839b089a006c00281bb1c7e36f471886190cda390c4cd824b03be09dc559807f05060af2047c03d0d36113400d800b0156391c00281bb1c6206c404740eb8156391c01e869b089a006c00281bb1c6201e40d8800b011f39040478415016f15a46a54079807a1a6c226801b000a06ec71d80b70f9e01e40058c68815700f40088e1e81330014056804881271c8401340799c7e38ec2858a1c80df002c64640658036077c0f68ca3050e3c843908b99072e0e6c03c8f3c80c7086406c401d9c7a3c8478f80b91e350046008861f0182145430d801d05fa00be036800c8023188c00d861b005e187c3a080110e8e145400e80631446019200ec6230c0e0fd426d801d01423e9c0378e3d133621e4722406f804e3dc406981271e41007626d801d1dc10196358814f0ace06941aa80990be2181a031c1b301d500be11181e906b9007607a808109b6186c07c801b0e82004400281bb0cda07ac01d822b1f5e0a14184834b07fa01bc00e802f04cd00ee0d580648023020400d861b0022062c4e5803a8023020400d801106ae08a436185d10362110a008c4db0102006c55f80f9011e186c5ee8515035606c40db8411029a0044194815d03d203aa021c7ad1eda024a001c003192637dc79980431c89000e0018df51922018c7214003800602ac6de40f58e8203ec2e5815b0c46136c30d83df0c3e03d408781ef1fb2268c2dc40fb82b6188c26d80fd0c0e14543a0861b0c3e03d440b81ef176600140e6835d051e255c0a6856510fe174407d86b10be2087a07ec45d02b503ee16e86b106620cd40ee40f59e2a3c446f68f0f00063c5a079c1550329039e1a5832f0441038611f81508173126405c40dd98fa0374719400380060e3a06ec00302910366001834e81a7000c1294033800600ca000c003000103460018124819b000c21d40cb8006048a051c003014502e6001836c816f000c4c340b380060d32058c003065502b600183108157000c32b40a9800602b2053c00302850286001825c813f000c2f5409d8006084a049c0030421024600181b480e3000c12f406d80960052034c10901a50196001811c806f000c01b4061a07e2c1403240598f8e1efc1c940558c360152022c2f7055204ca006c045002a00340078013016d011600a800d08ba19ac05e403b801a07bc008c01103b500ae0cb814a803f003434681eb00f21f340cf401d83d628d40a28a10802300340ec832d048a088c1ae4009800606c40048d39002200ac6cf801f0bd235ea004c0030056007c00e800d001207bc0ef800b007618840548045189a315c2678c4e808b02a40228d3d1b4235440a082771afd011600180448077000c00e800d001207bc0ef800b007636ac62d80458736018201dc00300560044006800903de007c00e81eb03be002c01d8c59189a261c1a680450fe60e5c301904d18a6067c2fd85fd18ae004c1bd87bb0dc210e406e403b80060164015801f0012077c01d800d1f5e00240f7806880b300ac008800d001207bc00f81df0016210c5b78603008a00946c6404580060efc2d4402b801a00240f781df03620044005861d005609c442181c904fe069451a84010122011462c8d3d1b5636846bf806d1aa101160228da718b6350402c8d56808b01c462b8d3b1afa01146a74071812631446298c4f052221c403840938126352c1f2813881270e6c4b280591a6902466cb8c551a7235ec6a68d9d00db042424a803e80571874006800903de077c0d8801100163ebc30c802b0026061c40a8a05043201a4049809d013e01b40488d7a813f36a465c81791af9027662e8c5b18a228c4622409381a235240788d5880db000c02c8383195501a600181828057003400481ef0362) (ReplayFast.packedGroup 6 0x3c00b81af0f3e0274118801d038e0762011c003001e008400d8017000a013450380d10f3e02741188ae7031215044e0801d07ea088c1e68be10135007611889c107ea178c04d80f71501002e024800b009211746248047003a008622e803a800b001422e80871a0d002605d81ef15ce2ecc193828f00120b8200ec0530037001400d80ed002a011c0314019800a03b400d400984520732002c02d002a00240028081008e117467b4013831a075c000823f04520b84011400d838e06440004009805e18740028623010200a402780d500260f3c1e883e90042128c00c84e300720072002c0350c460014024806d001a117400480871a21002622e8029009e00cc2d840058c3a00d400280490c46028401385a308b200245d9828d0c4201240f78ee71dd601dc32a867103b216e41188603013d002601a8ee90092020477286211dd600240ef81ed0055002601a8ee5000a3b9c311807b0fa602842d18ee91dda01240408eeb00ee26a43398375014600342438499051a38c401e84d103ae002400585410512167c2b3809503121bec2d34005809200d431180810c3a18840058ee91dd631ec03d87d301d23b942a080370ce602cc71885a703be001430182290abd00f60058c7a806b03b4016402b8a2602ca009c02d0c4213b4015804f0006004c02086231dce167c77582931dd900ae0208035009e188c040802b01aa01c43d984a080730a3404840358056188c027808108ba27bc06a80ca8057013c01581fb08ba00cc00a402b83720122014c04908ba00ac0238028806703b408c4029805200ae029802a8053000c01580490052004c05e86230082344468582d5010a1884687402b80520204043802b0c46347416a8081019a188468d402b88ba00b2014c61d0092000c00780130c46390c7238dbd19a60b5408b4025852e0a6c03e400180020142011c0010105007e0008956803b0004080401980021192004c0010209001e1b88444800b06940854003800e00060048001089a006c001803d01ae00a400c83d9069600140ee8325065e0114063814b027e00d40118003807a035c004802900320f640ee8001089a006c005801f00c21634032832f0006025c2068a0c800700640ee828d003a00ac0048001089a006c005803d01ae00a400f806100ca07ac7b58059003a00140e980030c8e186c2e683cf1f5e13b405e859501e23cda001c001089a006c001840d0179000e0148001089a006c0058025003a00f406b800280330004226803d01ae031c004801f0036002c01c802900c2163461d89710b0a019401982510032023c0a5840d07b500e601c80238012008c1d18001089a006c032800b003e00f406b805f10ba283403540398002113400d8009007a035c01c8665018e136c03a40398002113400d8009006601940f5801f146a09041328055050900ce000844d003600240328231003e00140e98219006628d411f824104ca3ebc09880bd011100ce000844d0036001411481d2805318640148001089a006c004801d000a06c430f80331e5a3cd40bc85691a1a364443e812b03c900ce00481b10c3e000422680290066006c005801d04ee00e409a8f3080730004234801d04ee00f416081350e9e1d7c64a40338052021c6648001089a103400d4025804a002400f8033014a3ca2019c067003e007400280290c3e3cac0bc840d1a1100a602d8008804b0004226801b004a00f400e829100021254004801f00ca077c01480331e56008c1cb82e31c2500ce004803d003a0a440008495003e029430d8f27109e37c2014c009003e029403740258002113400d801d000200f414884950012002c23d870f0f563f7c0d8803d003a0a440008495003e383c0728ca680132564000844d006600240148f188013002401989591e260004019844d0036007401e8005011604d42b48f1704e2362443e80388013019c004828d007d00260338001089a01940ee8241146a002c5e18231007a00cc00e80d7000a002401c804b018e09fc00880250f8602c2033c067000100fe01f861b12b200cc00e80051e3205e4031c45d1a0900fe005895900660074000803d1bda32240348f14806700f40698000805300f406b8011018d0076014801d0002113401e801f003600cc778868d0046002c0ef8397190200fc1be804702b233ea01fc01d003e379a019c03d000200cc014401f80021134002801e80530074000844d000a3b9400fc1bb0035007600e89591d52007c77080df001631ec20681ab035a33d46bc83f50795007e01e80010702256400e8ea9004e3dc41c4800b0a250076000844d0372006a000c0050052012405680630002007400f802900e600fc0328048807f001402481bb007a03140f6807918de3a740848499007e09dc30e8e9a80f301240f681df007a031403c8093173901e663980b90c3a31c2039c62100010196002866c80c70004062806300ca18846e94065800a000400e801f009206ec0318693005200f405c861d0419018e04c8028805709c405340298002007400f804900020314029845d0d21007e0628081003e378c7398eab009a188c06a802918fa018c3224029807a035c00b80dd1dc1007e3118049018a020401e80d50c4203340408005018a02b4748401d800206e4016400192b23b8c0008f1d0082007430f8d8b042e3c8a000c01b1dc6)) (q (ReplayFast.packedGroup 3 0x11c0208d0a8003008400d80050002086400a8047040a0804001800f0232004400381ef15ce2ecc11d8009039a0cb4046828d19ea01f413783090f66015c4dd8cd2800f003c0088d111992006c00b8031003e334c0c68007001a0fd42a283c11a1d0006010801b002e0014001800f0046004c000839b00ba00c400880471e56036416a854080272b9c5d98231051a0224023811919ea0044688870f05aa010a000c00f002e006c0c4801d008e046466480111a22007c669818d002633d4006800105aa073414d80b514f9007e08484931376150c3ad84ed01c60f3c0b8801e8027071c11482230022003c0128012803b) (ReplayFast.packedGroup 0 0x64024800b005e0004001800f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30706 : (runProg 6 (evenMask 217) (s30706,get4 s30706 0) p30706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h69 h74 h83 h85 h89 h101 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have good : Claims4 f s30706 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3721,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 Z1045 21),Z5143,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1999 u37 37),(R Z6535 u34 34),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7263 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z5469,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2186 u74 74),(R Z6833 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3099,(R Z7447 u34 34),Z3099,Z3099⟩⟩,⟨⟨(R Z562 u67 67),Z4399,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),Z5856,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2321 u37 37),(R Z6990 u89 89),(R Z2321 u37 37),(R Z2321 u37 37)⟩,⟨Z3320,(R Z7720 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z742,Z4900,Z742,Z742⟩,⟨Z1765,(R Z6176 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z7124 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3773,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1133,Z5192,Z1133,Z1133⟩,⟨Z2022,(R Z6568 u34 34),Z2022,Z2022⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7298,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨Z354,Z4031,Z354,Z354⟩,⟨(R Z1409 u89 89),Z5583,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2218,Z6866,Z2218,Z2218⟩,⟨(R Z3126 u57 57),Z7484,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z621,Z4527,Z621,Z621⟩,⟨(R u32 Z1581 32),(R Z5964 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z7018,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R Z7752 u34 34),Z3352,Z3352⟩⟩,⟨⟨Z773,Z4979,Z773,Z773⟩,⟨(R Z1844 u34 34),(R Z6228 u74 74),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2646,Z7152,Z2646,Z2646⟩,Z3525⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3831,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u83 Z1192 83),Z5260,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u112 Z2067 112),Z6708,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R Z7358 u34 34),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1457 96),Z5697,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,Z6899,Z2241,Z2241⟩,⟨(R u118 Z3192 118),(R Z7528 u34 34),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z657,Z4675,Z657,Z657⟩,⟨(R u32 Z1633 32),Z6038,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),(R Z7051 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7783,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5065,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1868,(R Z6306 u89 89),Z1868,Z1868⟩,⟨(R u49 Z2692 49),(R Z7181 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3617⟩⟩,⟨⟨⟨Z286,Z3863,Z286,Z286⟩,⟨(R u96 Z1242 96),Z5305,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2122,(R (R Z6754 u34 34) u74 74),Z2122,Z2122⟩,⟨Z3031,(R Z7400 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4235,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5745,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6943,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3257,(R (R Z7688 u34 34) u89 89),Z3257,Z3257⟩⟩,⟨⟨Z695,Z4762,Z695,Z695⟩,⟨(R u96 Z1654 96),Z6096,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z7073,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,Z7851,Z3434,Z3434⟩⟩,⟨⟨Z1005,Z5110,Z1005,Z1005⟩,⟨(R u101 Z1954 101),Z6380,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2796,(R (R (R Z7238 u34 34) u74 74) u89 89),Z2796,Z2796⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1052 21),Z5147,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 Z2006 101),(R Z6543 u34 34),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2865,(R Z7275 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R Z322 u3 3),Z3979,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5520,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2191,(R Z6839 u34 34),Z2191,Z2191⟩,⟨Z3104,(R Z7452 u34 34),Z3104,Z3104⟩⟩,⟨⟨Z567,Z4427,Z567,Z567⟩,⟨(R u96 Z1557 96),Z5865,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u101 Z2332 101),(R Z6995 u34 34),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3324,(R Z7728 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z748,Z4908,Z748,Z748⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6192 u74 74) u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2479 112),(R Z7128 u34 34),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3491⟩⟩,⟨⟨⟨Z180,Z3799,Z180,Z180⟩,⟨(R u118 Z1139 118),Z5211,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2038 48),Z6594,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z7311,Z2958,Z2958⟩⟩,⟨⟨Z365,Z4047,Z365,Z365⟩,⟨(R u32 Z1426 32),Z5591,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2225,Z6881,Z2225,Z2225⟩,⟨(R u121 Z3137 121),(R (R Z7512 u34 34) u89 89),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z632,Z4543,Z632,Z632⟩,⟨(R u96 Z1601 96),Z6002,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z7032,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,(R Z7757 u34 34),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5005,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,Z6240,Z1848,Z1848⟩,⟨(R (R Z2650 u50 50) u51 51),Z7157,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3848,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1209 32),Z5264,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R Z6721 u34 34),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z7363,Z2999,Z2999⟩⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,⟨(R u21 Z1474 21),Z5709,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2248 48),(R (R Z6907 u34 34) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3207,Z7535,Z3207,Z3207⟩⟩,⟨⟨(R Z666 u69 69),Z4719,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1642 32),Z6048,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R Z7057 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3412,Z7793,Z3412,Z3412⟩⟩,⟨⟨Z923,Z5069,Z923,Z923⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6322,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u118 Z2775 118),(R Z7193 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3644⟩⟩,⟨⟨⟨Z290,Z3869,Z290,Z290⟩,⟨(R (R Z1275 u9 9) u17 17),Z5345,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2146,(R Z6769 u34 34),Z2146,Z2146⟩,⟨(R u121 Z3038 121),Z7407,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z539,Z4255,Z539,Z539⟩,⟨(R (R Z1518 u85 85) u89 89),Z5764,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),Z6950,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3262,(R (R Z7694 u34 34) u89 89),Z3262,Z3262⟩⟩,⟨⟨(R Z719 u74 74),Z4775,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1658 96),Z6110,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R Z7084 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3441⟩,⟨⟨(R u83 Z1016 83),Z5117,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u118 (R u101 Z1958 101) 118),(R (R Z6494 u34 34) u89 89),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R Z2808 u51 51),(R (R Z7244 u74 74) u89 89),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5173,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z2014 101),(R Z6556 u34 34),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u118 Z2870 118),(R Z7280 u74 74),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z335,Z3995,Z335,Z335⟩,⟨Z1376,Z5547,Z1376,Z1376⟩,⟨Z2203,(R Z6845 u34 34),Z2203,Z2203⟩,⟨Z3109,Z7459,Z3109,Z3109⟩⟩,⟨⟨Z591,Z4467,Z591,Z591⟩,⟨(R u96 Z1561 96),Z5872,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u101 Z2339 101),(R Z7000 u34 34),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3328,(R Z7735 u34 34),Z3328,Z3328⟩⟩,⟨⟨Z763,Z4915,Z763,Z763⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6206 u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R Z7134 u34 34),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3512⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨Z1148,Z5230,Z1148,Z1148⟩,⟨(R u48 Z2045 48),Z6639,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7343 u34 34) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,⟨(R u96 Z1440 96),Z5603,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z6887,Z2232,Z2232⟩,⟨(R Z3155 u117 117),(R Z7518 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z4607,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1605 96),Z6018,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z7038 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3382,(R Z7765 u34 34),Z3382,Z3382⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5056,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1857,Z6266,Z1857,Z1857⟩,⟨Z2672,Z7168,Z2672,Z2672⟩,Z3560⟩⟩,⟨⟨⟨Z249,Z3855,Z249,Z249⟩,⟨(R u32 Z1219 32),Z5272,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6737 u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3018,Z7379,Z3018,Z3018⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4179,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1482,Z5727,Z1482,Z1482⟩,⟨(R u48 Z2259 48),Z6917,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,Z7548,Z3234,Z3234⟩⟩,⟨⟨Z671,Z4736,Z671,Z671⟩,⟨(R u96 Z1646 96),Z6066,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z7062,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,Z7821,Z3420,Z3420⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5075,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6342,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7199 u74 74),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3651⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3874,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1307,Z5381,Z1307,Z1307⟩,⟨Z2164,Z6790,Z2164,Z2164⟩,⟨Z3052,(R (R Z7434 u34 34) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z545,Z4315,Z545,Z545⟩,⟨(R u32 Z1522 32),Z5785,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z6957,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7699 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z724,Z4817,Z724,Z724⟩,⟨Z1751,Z6134,Z1751,Z1751⟩,⟨(R u48 Z2462 48),Z7091,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3447⟩,⟨⟨(R u83 Z1021 83),Z5126,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u118 Z1967 118),(R Z6512 u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2821,(R (R Z7251 u34 34) u74 74),Z2821,Z2821⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z158,Z3765,Z158,Z158⟩,⟨Z1095,Z5184,Z1095,Z1095⟩,⟨(R u101 Z2018 101),(R Z6560 u34 34),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u121 (R u113 Z2921 113) 121),(R Z7289 u74 74),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4015,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u83 Z1395 83),Z5575,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2209,Z6852,Z2209,Z2209⟩,⟨Z3119,Z7472,Z3119,Z3119⟩⟩,⟨⟨Z616,Z4507,Z616,Z616⟩,⟨(R u32 Z1576 32),Z5951,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z7006,Z2348,Z2348⟩,⟨Z3337,(R Z7740 u34 34),Z3337,Z3337⟩⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨Z1827,(R Z6220 u74 74),Z1827,Z1827⟩,⟨(R u49 Z2500 49),Z7139,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3519⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3827,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1173 u19 19),Z5247,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2058 112),Z6650,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2978 121),(R Z7352 u89 89),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z401,Z4111,Z401,Z401⟩,⟨(R u96 Z1450 96),Z5658,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,Z6894,Z2237,Z2237⟩,⟨Z3181,(R Z7522 u34 34),Z3181,Z3181⟩⟩,⟨⟨Z645,Z4635,Z645,Z645⟩,⟨Z1624,Z6030,Z1624,Z1624⟩,⟨(R u112 Z2386 112),(R Z7044 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3388,Z7778,Z3388,Z3388⟩⟩,⟨⟨Z883,Z5061,Z883,Z883⟩,⟨Z1864,Z6284,Z1864,Z1864⟩,⟨(R (R Z2676 u114 114) u115 115),Z7172,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3613⟩⟩,⟨⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R u96 Z1235 96),Z5293,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,Z6742,Z2113,Z2113⟩,⟨(R (R Z3025 u51 51) u57 57),Z7392,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4211,Z518,Z518⟩,⟨(R u21 Z1486 21),Z5741,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2273 112),(R Z6936 u34 34),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,Z7562,Z3250,Z3250⟩⟩,⟨⟨Z679,Z4746,Z679,Z679⟩,⟨(R u96 Z1650 96),Z6080,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),Z7067,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,Z7829,Z3428,Z3428⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5091,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6358 u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2787,(R (R Z7205 u34 34) u74 74),Z2787,Z2787⟩,Z3658⟩⟩,⟨⟨⟨Z299,Z3878,Z299,Z299⟩,⟨Z1324,Z5417,Z1324,Z1324⟩,⟨Z2179,Z6797,Z2179,Z2179⟩,⟨Z3077,(R Z7441 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z554,Z4379,Z554,Z554⟩,⟨(R u32 Z1532 32),Z5837,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2316 u37 37),(R Z6985 u89 89),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7712 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z4858,Z738,Z738⟩,⟨(R Z1760 u97 97),Z6162,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2471 48),(R (R Z7118 u34 34) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3455⟩,⟨⟨(R u83 Z1025 83),Z5138,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1987,(R Z6530 u89 89),Z1987,Z1987⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7256 u34 34) u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3733,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1046 21),Z5144,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2002,(R Z6536 u34 34),Z2002,Z2002⟩,⟨Z2840,(R Z7264 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨(R Z1355 u89 89),Z5505,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2187 u74 74),(R Z6835 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3100,(R Z7449 u34 34),Z3100,Z3100⟩⟩,⟨⟨(R Z563 u67 67),Z4403,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1548 96),Z5857,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u101 Z2326 101),(R Z6991 u89 89),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3321,(R Z7721 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z745,Z4903,Z745,Z745⟩,⟨Z1770,(R Z6178 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z7125 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3774,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 Z1134 118),Z5195,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2028,Z6574,Z2028,Z2028⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7303,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨Z356,Z4035,Z356,Z356⟩,⟨(R u32 Z1419 32),Z5584,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,Z6867,Z2219,Z2219⟩,⟨(R Z3130 u57 57),Z7485,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z622,Z4531,Z622,Z622⟩,⟨(R u32 Z1582 32),Z5966,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z7019,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3353,(R Z7753 u34 34),Z3353,Z3353⟩⟩,⟨⟨Z774,Z4980,Z774,Z774⟩,⟨Z1845,(R Z6230 u74 74),Z1845,Z1845⟩,⟨Z2647,Z7154,Z2647,Z2647⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u83 Z1193 83),Z5261,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u112 Z2070 112),Z6710,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,(R Z7359 u34 34),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),Z4139,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1458 96),Z5704,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,⟨(R u118 Z3193 118),(R Z7529 u34 34),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z660,Z4699,Z660,Z660⟩,⟨(R u32 Z1636 32),Z6040,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R Z7052 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,Z7784,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5066,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1869,(R Z6308 u89 89),Z1869,Z1869⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z7184 u74 74),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3618⟩⟩,⟨⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5306,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u121 Z2128 121),(R Z6757 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3032,(R Z7401 u34 34),Z3032,Z3032⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4243,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5746,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),Z6945,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,(R (R Z7690 u34 34) u89 89),Z3258,Z3258⟩⟩,⟨⟨Z697,Z4763,Z697,Z697⟩,⟨(R u96 Z1655 96),Z6098,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),Z7079,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3436⟩,⟨⟨(R Z1010 u19 19),Z5114,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u101 Z1955 101),Z6390,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2797,(R (R Z7239 u74 74) u89 89),Z2797,Z2797⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1057 21),Z5152,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z2007 101),(R Z6544 u34 34),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2866 u54 54),(R Z7276 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z323 u3 3),Z3983,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1359 u74 74),Z5537,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2193,(R Z6841 u34 34),Z2193,Z2193⟩,⟨Z3105,Z7454,Z3105,Z3105⟩⟩,⟨⟨Z586,Z4443,Z586,Z586⟩,⟨(R u96 Z1558 96),Z5868,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z2335 101),(R Z6997 u34 34),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3325,(R Z7729 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z749,Z4910,Z749,Z749⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6194 u34 34) u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R Z7130 u34 34),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3493⟩⟩,⟨⟨⟨Z181,Z3800,Z181,Z181⟩,⟨(R u118 Z1140 118),Z5213,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2039 48),Z6598,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z7316,Z2959,Z2959⟩⟩,⟨⟨Z366,Z4051,Z366,Z366⟩,⟨(R u32 Z1430 32),Z5597,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R Z6884 u74 74),Z2226,Z2226⟩,⟨(R u121 Z3138 121),(R Z7513 u89 89),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z633,Z4547,Z633,Z633⟩,⟨(R u96 Z1602 96),Z6004,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z7033,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3373,(R Z7758 u34 34),Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5007,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,(R Z6250 u89 89),Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),Z7161,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3555⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3852,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1215 32),Z5265,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z6724,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,Z7366,Z3005,Z3005⟩⟩,⟨⟨Z472,Z4167,Z472,Z472⟩,⟨Z1476,Z5712,Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R Z6910 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,Z7536,Z3211,Z3211⟩⟩,⟨⟨(R Z668 u69 69),Z4727,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1643 96),(R Z6058 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),(R Z7058 u34 34),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3413,Z7795,Z3413,Z3413⟩⟩,⟨⟨Z926,Z5070,Z926,Z926⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6328,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u118 Z2776 118),(R Z7195 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3645⟩⟩,⟨⟨⟨Z291,Z3871,Z291,Z291⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5362,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u34 34),(R Z6782 u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u121 Z3041 121),Z7408,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z541,Z4271,Z541,Z541⟩,⟨Z1519,Z5767,Z1519,Z1519⟩,⟨Z2292,Z6952,Z2292,Z2292⟩,⟨Z3264,(R (R Z7695 u34 34) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u74 74),Z4778,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2457 48),(R Z7085 u34 34),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3443⟩,⟨⟨(R u83 Z1017 83),Z5120,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u101 Z1959 101),(R (R Z6496 u34 34) u89 89),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R Z2809 u51 51),(R (R Z7247 u74 74) u89 89),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5175,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z2015 101),(R Z6557 u34 34),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R u118 Z2878 118),(R Z7282 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z336,Z3999,Z336,Z336⟩,⟨(R Z1381 u19 19),Z5550,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2204,(R Z6846 u34 34),Z2204,Z2204⟩,⟨Z3113,Z7460,Z3113,Z3113⟩⟩,⟨⟨Z600,Z4471,Z600,Z600⟩,⟨Z1570,Z5879,Z1570,Z1570⟩,⟨Z2340,Z7002,Z2340,Z2340⟩,⟨Z3331,(R Z7737 u34 34),Z3331,Z3331⟩⟩,⟨⟨Z764,Z4916,Z764,Z764⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6208 u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2484 112),(R Z7135 u34 34),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3514⟩⟩,⟨⟨⟨Z185,Z3824,Z185,Z185⟩,⟨(R u21 Z1151 21),Z5236,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2047 48),Z6642,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7344 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4079,Z379,Z379⟩,⟨(R u96 Z1444 96),Z5610,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R Z6890 u89 89),Z2233,Z2233⟩,⟨Z3158,(R Z7519 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z640 u9 9),Z4611,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1606 96),Z6020,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R Z7039 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,(R Z7766 u34 34),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5057,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1858,Z6272,Z1858,Z1858⟩,⟨Z2673,Z7169,Z2673,Z2673⟩,Z3561⟩⟩,⟨⟨⟨Z261,Z3856,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5279,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6738 u34 34),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7380,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4187,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1483 21),Z5731,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),(R Z6922 u34 34),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3235,Z7549,Z3235,Z3235⟩⟩,⟨⟨Z676,Z4740,Z676,Z676⟩,⟨(R u96 Z1647 96),Z6068,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z7064,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,Z7822,Z3422,Z3422⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5077,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1924,Z6344,Z1924,Z1924⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7200 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3652⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1315,Z5404,Z1315,Z1315⟩,⟨Z2167,Z6791,Z2167,Z2167⟩,⟨Z3054,(R Z7435 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z548,Z4335,Z548,Z548⟩,⟨(R u32 Z1523 32),Z5788,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z6958,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7701 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z735,Z4831,Z735,Z735⟩,⟨Z1753,Z6142,Z1753,Z1753⟩,⟨(R u48 Z2465 48),Z7092,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3451⟩,⟨⟨(R u83 Z1022 83),Z5127,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u118 Z1969 118),(R Z6522 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2822,(R (R Z7253 u34 34) u74 74),Z2822,Z2822⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨Z159,Z3767,Z159,Z159⟩,⟨(R u21 Z1100 21),Z5185,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2019 101),(R Z6562 u34 34),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u121 (R u113 Z2924 113) 121),(R Z7291 u74 74),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4019,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u83 Z1403 83),Z5578,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2211,Z6853,Z2211,Z2211⟩,⟨Z3120,Z7476,Z3120,Z3120⟩⟩,⟨⟨(R Z617 u74 74),Z4515,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),Z5954,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z7007,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7748 u34 34),Z3339,Z3339⟩⟩,⟨⟨Z768,Z4932,Z768,Z768⟩,⟨Z1828,(R Z6222 u74 74),Z1828,Z1828⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z7142,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3521⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3828,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u83 Z1180 83),Z5253,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2061 112),Z6664,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2979 121),(R Z7353 u34 34),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z403,Z4119,Z403,Z403⟩,⟨(R u96 Z1451 96),Z5662,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,Z6895,Z2238,Z2238⟩,⟨(R Z3182 u54 54),(R Z7524 u34 34),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z648,Z4639,Z648,Z648⟩,⟨(R u32 Z1628 32),Z6032,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R Z7046 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3390,Z7779,Z3390,Z3390⟩⟩,⟨⟨Z894,Z5062,Z894,Z894⟩,⟨Z1865,Z6286,Z1865,Z1865⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7173 u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3614⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3860,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1236 96),Z5298,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,Z6746,Z2116,Z2116⟩,⟨(R u121 Z3026 121),Z7394,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z519,Z4219,Z519,Z519⟩,⟨Z1502,Z5742,Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z6937,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3252,Z7563,Z3252,Z3252⟩⟩,⟨⟨Z680,Z4751,Z680,Z680⟩,⟨(R u96 Z1651 96),Z6090,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z7068,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,Z7830,Z3430,Z3430⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5097,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6362 u34 34),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2789,(R Z7206 u74 74),Z2789,Z2789⟩,Z3660⟩⟩,⟨⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1327,Z5453,Z1327,Z1327⟩,⟨Z2183,(R (R Z6829 u34 34) u89 89),Z2183,Z2183⟩,⟨Z3078,(R Z7443 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z557,Z4383,Z557,Z557⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2317 u37 37),(R Z6986 u89 89),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7714 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z739,Z4863,Z739,Z739⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6170 u74 74),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2472 112),(R Z7119 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩,⟨⟨Z1031,Z5139,Z1031,Z1031⟩,⟨Z1996,(R Z6532 u89 89),Z1996,Z1996⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7258 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1050 21),Z5145,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z2003 u37 37),(R Z6541 u34 34),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z2846,(R Z7272 u74 74),Z2846,Z2846⟩⟩,⟨⟨Z320,Z3886,Z320,Z320⟩,⟨(R (R Z1356 u74 74) u89 89),Z5508,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2188 u74 74),(R Z6836 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3101,(R Z7450 u34 34),Z3101,Z3101⟩⟩,⟨⟨(R Z564 u67 67),Z4411,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1549 96),Z5859,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u101 Z2329 101),(R Z6992 u34 34),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3322,(R Z7722 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z746,Z4904,Z746,Z746⟩,⟨(R Z1787 u3 3),(R Z6180 u74 74),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2477 112),(R Z7126 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3488⟩⟩,⟨⟨⟨Z178,Z3793,Z178,Z178⟩,⟨(R u118 Z1137 118),Z5197,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2030,Z6580,Z2030,Z2030⟩,⟨(R u121 (R Z2942 u89 89) 121),Z7306,(R u121 (R Z2942 u89 89) 121),(R u121 (R Z2942 u89 89) 121)⟩⟩,⟨⟨Z357,Z4039,Z357,Z357⟩,⟨(R u32 Z1420 32),Z5585,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,Z6868,Z2223,Z2223⟩,⟨(R Z3131 u57 57),Z7487,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z627,Z4535,Z627,Z627⟩,⟨(R u96 Z1599 96),(R Z5986 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z7020,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,(R Z7755 u34 34),Z3357,Z3357⟩⟩,⟨⟨Z775,Z4988,Z775,Z775⟩,⟨Z1846,Z6234,Z1846,Z1846⟩,⟨Z2648,Z7155,Z2648,Z2648⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3842,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1198 u85 85),Z5262,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2071 112),Z6713,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,(R Z7360 u34 34),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,Z5706,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R Z6903 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3202 118),(R Z7530 u34 34),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z663,Z4707,Z663,Z663⟩,⟨(R u32 Z1638 32),Z6042,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),Z7053,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,Z7791,Z3397,Z3397⟩⟩,⟨⟨Z920,Z5067,Z920,Z920⟩,⟨Z1870,(R Z6310 u34 34),Z1870,Z1870⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7191 u74 74) u89 89),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3619⟩⟩,⟨⟨⟨Z288,Z3866,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5309,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2131 u97 97),(R Z6761 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3035,Z7402,Z3035,Z3035⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4247,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5749,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),(R Z6948 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3260,(R (R Z7691 u34 34) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z705,Z4769,Z705,Z705⟩,⟨(R u96 Z1656 96),(R Z6104 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),Z7080,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3437⟩,⟨⟨(R Z1014 u19 19),Z5115,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z6392,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨Z2801,(R (R Z7241 u74 74) u89 89),Z2801,Z2801⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1062 21),Z5160,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2009,(R Z6548 u34 34),Z2009,Z2009⟩,⟨(R u118 Z2867 118),(R Z7277 u74 74),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3987,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1360,Z5541,Z1360,Z1360⟩,⟨Z2201,(R Z6842 u34 34),Z2201,Z2201⟩,⟨Z3107,Z7457,Z3107,Z3107⟩⟩,⟨⟨Z588,Z4447,Z588,Z588⟩,⟨(R u96 Z1559 96),Z5870,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u101 Z2336 101),(R Z6998 u34 34),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3326,(R Z7731 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z761,Z4912,Z761,Z761⟩,⟨Z1796,(R Z6198 u74 74),Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R Z7131 u34 34),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3495⟩⟩,⟨⟨⟨Z182,Z3820,Z182,Z182⟩,⟨(R u118 Z1141 118),Z5217,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2041 48),Z6630,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z7318,Z2962,Z2962⟩⟩,⟨⟨Z372,Z4055,Z372,Z372⟩,⟨(R u32 Z1431 32),Z5601,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,Z6885,Z2230,Z2230⟩,⟨Z3141,(R Z7515 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z634,Z4551,Z634,Z634⟩,⟨(R u96 Z1603 96),Z6008,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z7036,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R Z7763 u34 34),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5023,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1853,(R Z6254 u34 34),Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),Z7162,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3557⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3853,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1216 32),Z5266,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R Z6731 u74 74),Z2083,Z2083⟩,⟨Z3006,Z7367,Z3006,Z3006⟩⟩,⟨⟨Z475,Z4171,Z475,Z475⟩,⟨(R u21 Z1477 21),Z5716,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2254 48),(R Z6914 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3222,Z7537,Z3222,Z3222⟩⟩,⟨⟨(R Z669 u69 69),Z4733,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1644 96),(R Z6062 u34 34),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z7059,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3417,Z7796,Z3417,Z3417⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5071,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6338,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2780 118),(R Z7196 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3647⟩⟩,⟨⟨⟨Z293,Z3872,Z293,Z293⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5368,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2159,Z6784,Z2159,Z2159⟩,⟨Z3044,Z7409,Z3044,Z3044⟩⟩,⟨⟨Z542,Z4279,Z542,Z542⟩,⟨(R u32 Z1520 32),Z5775,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z6955,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7696 u34 34) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z721,Z4779,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6130 u34 34),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2458 48),Z7086,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3445⟩,⟨⟨(R u83 Z1018 83),Z5122,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z6498 u89 89),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R Z2810 u51 51),(R (R Z7248 u34 34) u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3763,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5178,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 Z2016 101),(R Z6558 u34 34),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u118 Z2879 118),(R Z7287 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z346,Z4007,Z346,Z346⟩,⟨(R Z1385 u19 19),Z5569,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2205,(R Z6847 u34 34),Z2205,Z2205⟩,⟨Z3114,Z7470,Z3114,Z3114⟩⟩,⟨⟨(R Z612 u74 74),Z4487,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1573 32),Z5930,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u101 Z2341 101),Z7003,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3333,(R Z7738 u34 34),Z3333,Z3333⟩⟩,⟨⟨Z765,Z4926,Z765,Z765⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6210 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R Z7136 u34 34),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3515⟩⟩,⟨⟨⟨Z186,Z3825,Z186,Z186⟩,⟨(R u21 Z1162 21),Z5240,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2048 48),Z6646,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7346 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z380,Z4091,Z380,Z380⟩,⟨(R u96 Z1445 96),Z5649,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,(R Z6891 u34 34),Z2235,Z2235⟩,⟨(R Z3179 u54 54),(R Z7520 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z643 u9 9),Z4619,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1607 96),Z6022,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,(R Z7767 u34 34),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1859,Z6278,Z1859,Z1859⟩,⟨Z2674,Z7170,Z2674,Z2674⟩,Z3572⟩⟩,⟨⟨⟨Z262,Z3857,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5280,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6739,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7381,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4195,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5733,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),Z6932,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3236,Z7550,Z3236,Z3236⟩⟩,⟨⟨Z677,Z4742,Z677,Z677⟩,⟨(R u96 Z1648 96),Z6074,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z7065,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,Z7827,Z3424,Z3424⟩⟩,⟨⟨(R u83 Z967 83),Z5083,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),Z6346,(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7201 u74 74),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3654⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3876,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1316,Z5405,Z1316,Z1316⟩,⟨Z2170,(R Z6795 u89 89),Z2170,Z2170⟩,⟨Z3073,(R Z7438 u89 89),Z3073,Z3073⟩⟩,⟨⟨Z550,Z4355,Z550,Z550⟩,⟨(R u32 Z1530 32),Z5816,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,(R (R Z6982 u34 34) u89 89),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7702 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z736,Z4848,Z736,Z736⟩,⟨Z1756,Z6148,Z1756,Z1756⟩,⟨(R u48 Z2466 48),Z7093,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3452⟩,⟨⟨(R u83 Z1023 83),Z5133,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1977,(R Z6524 u89 89),Z1977,Z1977⟩,⟨Z2823,(R (R Z7254 u34 34) u74 74),Z2823,Z2823⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨Z160,Z3769,Z160,Z160⟩,⟨(R u21 Z1101 21),Z5186,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2020,(R Z6564 u34 34),Z2020,Z2020⟩,⟨(R u121 (R u113 Z2927 113) 121),(R Z7296 u89 89),(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4023,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u83 Z1404 83),Z5579,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2212,Z6863,Z2212,Z2212⟩,⟨Z3121,Z7477,Z3121,Z3121⟩⟩,⟨⟨Z618,Z4519,Z618,Z618⟩,⟨(R u32 Z1579 32),Z5956,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z7008,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R Z7750 u34 34),Z3341,Z3341⟩⟩,⟨⟨Z771,Z4939,Z771,Z771⟩,⟨(R Z1839 u34 34),(R Z6224 u74 74),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2628,Z7143,Z2628,Z2628⟩,Z3522⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3829,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u83 Z1181 83),Z5258,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2064 112),Z6668,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2982 121),(R Z7355 u34 34),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z404,Z4123,Z404,Z404⟩,⟨(R u96 Z1452 96),Z5671,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,Z6897,Z2239,Z2239⟩,⟨(R Z3184 u54 54),(R Z7525 u34 34),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z650,Z4663,Z650,Z650⟩,⟨(R u32 Z1629 32),(R Z6034 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R Z7047 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,Z7780,Z3392,Z3392⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5063,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1866,Z6288,Z1866,Z1866⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7178 u34 34) u74 74),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3615⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3861,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1238 96),Z5303,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u121 Z2119 121),Z6747,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3028 121),Z7396,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z522,Z4227,Z522,Z522⟩,⟨Z1508,Z5743,Z1508,Z1508⟩,⟨(R u112 Z2275 112),Z6939,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3255,Z7564,Z3255,Z3255⟩⟩,⟨⟨Z690,Z4755,Z690,Z690⟩,⟨(R u96 Z1652 96),Z6092,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),(R Z7071 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3432,Z7849,Z3432,Z3432⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5100,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u101 Z1951 101),(R Z6364 u34 34),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2791,(R Z7208 u74 74),Z2791,Z2791⟩,Z3671⟩⟩,⟨⟨⟨Z302,Z3880,Z302,Z302⟩,⟨Z1348,Z5454,Z1348,Z1348⟩,⟨(R Z2184 u74 74),(R Z6830 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3086,(R Z7444 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R Z559 u67 67),Z4387,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),Z5852,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2319 u37 37),(R Z6988 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3317,(R Z7715 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z740,Z4870,Z740,Z740⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6172 u74 74),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R Z7121 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3458⟩,⟨⟨Z1041,Z5140,Z1041,Z1041⟩,⟨Z1997,(R Z6533 u34 34),Z1997,Z1997⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7261 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3737,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u21 Z1051 21),Z5146,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z2004 101),(R Z6542 u34 34),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2864 u54 54),(R Z7274 u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z321 u3 3),Z3975,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5518,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2189,(R Z6837 u89 89),Z2189,Z2189⟩,⟨Z3103,(R Z7451 u34 34),Z3103,Z3103⟩⟩,⟨⟨Z565,Z4419,Z565,Z565⟩,⟨(R u96 Z1556 96),Z5862,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2330 101),(R Z6994 u34 34),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3323,(R Z7727 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z747,Z4906,Z747,Z747⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6190 u74 74) u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2478 112),(R Z7127 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3489⟩⟩,⟨⟨⟨Z179,Z3794,Z179,Z179⟩,⟨Z1138,Z5203,Z1138,Z1138⟩,⟨(R u48 Z2035 48),Z6590,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R Z7310 u34 34),Z2946,Z2946⟩⟩,⟨⟨Z359,Z4043,Z359,Z359⟩,⟨(R u32 Z1425 32),Z5586,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2224,Z6870,Z2224,Z2224⟩,⟨(R u121 Z3132 121),Z7488,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z628,Z4539,Z628,Z628⟩,⟨(R u96 Z1600 96),(R Z5992 u34 34),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z7021,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,(R Z7756 u34 34),Z3359,Z3359⟩⟩,⟨⟨Z777,Z5001,Z777,Z777⟩,⟨Z1847,Z6238,Z1847,Z1847⟩,⟨(R (R Z2649 u50 50) u51 51),Z7156,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3540⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3847,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1203 32),Z5263,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R Z6720 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),(R Z7361 u34 34),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4151,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1472,Z5707,Z1472,Z1472⟩,⟨(R u48 Z2247 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u118 Z3204 118),Z7532,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z665 u69 69),Z4711,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1640 32),Z6046,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2404 48),Z7054,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,Z7792,Z3399,Z3399⟩⟩,⟨⟨Z921,Z5068,Z921,Z921⟩,⟨(R u101 Z1899 101),Z6314,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 Z2774 118),(R (R Z7192 u34 34) u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3620⟩⟩,⟨⟨⟨Z289,Z3868,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5312,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6763 u74 74),Z2136,Z2136⟩,⟨(R u121 Z3037 121),Z7404,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4251,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5752,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z6949 u34 34),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3261,(R (R Z7693 u34 34) u89 89),Z3261,Z3261⟩⟩,⟨⟨(R Z718 u74 74),Z4773,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1657 96),Z6106,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),Z7081,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3439⟩,⟨⟨Z1015,Z5116,Z1015,Z1015⟩,⟨(R u101 Z1957 101),Z6396,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2807,(R (R Z7242 u74 74) u89 89),Z2807,Z2807⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5167,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2010,(R Z6554 u34 34),Z2010,Z2010⟩,⟨(R u118 Z2869 118),(R Z7279 u74 74),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z334,Z3991,Z334,Z334⟩,⟨Z1373,Z5543,Z1373,Z1373⟩,⟨Z2202,(R Z6844 u34 34),Z2202,Z2202⟩,⟨Z3108,Z7458,Z3108,Z3108⟩⟩,⟨⟨Z590,Z4459,Z590,Z590⟩,⟨(R u96 Z1560 96),Z5871,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z2338 101),(R Z6999 u34 34),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3327,(R Z7734 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z762,Z4913,Z762,Z762⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6200 u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R Z7133 u34 34),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3496⟩⟩,⟨⟨⟨Z183,Z3821,Z183,Z183⟩,⟨(R Z1142 u85 85),Z5224,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2044 48),Z6632,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z7319,Z2965,Z2965⟩⟩,⟨⟨Z377,Z4067,Z377,Z377⟩,⟨(R u32 Z1432 32),Z5602,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,Z6886,Z2231,Z2231⟩,⟨(R u121 Z3144 121),(R Z7516 u89 89),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z638,Z4587,Z638,Z638⟩,⟨(R u96 Z1604 96),Z6014,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R Z7037 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,(R Z7764 u34 34),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,Z6258,Z1854,Z1854⟩,⟨Z2671,Z7167,Z2671,Z2671⟩,Z3559⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u32 Z1218 32),Z5267,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z6732,Z2084,Z2084⟩,⟨Z3009,Z7369,Z3009,Z3009⟩⟩,⟨⟨Z478,Z4175,Z478,Z478⟩,⟨(R u21 Z1480 21),Z5720,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2255 48),(R Z6915 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3228,Z7538,Z3228,Z3228⟩⟩,⟨⟨(R Z670 u69 69),Z4734,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1645 96),(R Z6064 u34 34),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z7061,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3418,Z7819,Z3418,Z3418⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5072,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6340,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7198 u74 74),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3649⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3873,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5376,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u34 34),Z6787,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3050 u115 115),Z7410,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z544,Z4311,Z544,Z544⟩,⟨(R u32 Z1521 32),Z5776,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2302,Z6956,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7698 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z723 u74 74),Z4807,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1749,(R Z6132 u34 34),Z1749,Z1749⟩,⟨(R u48 Z2461 48),Z7088,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩,⟨⟨(R u83 Z1019 83),Z5124,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u118 Z1962 118),(R Z6506 u89 89),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2813 u51 51),(R (R Z7250 u34 34) u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5183,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 Z2017 101),(R Z6559 u34 34),(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2891,(R Z7288 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4011,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u83 Z1394 83),Z5570,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2208,Z6849,Z2208,Z2208⟩,⟨Z3115,Z7471,Z3115,Z3115⟩⟩,⟨⟨(R Z614 u74 74),Z4503,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1575 32),Z5943,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,Z7005,Z2344,Z2344⟩,⟨Z3335,(R Z7739 u34 34),Z3335,Z3335⟩⟩,⟨⟨Z766,Z4928,Z766,Z766⟩,⟨Z1818,(R Z6212 u74 74),Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z7138,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3517⟩⟩,⟨⟨⟨Z187,Z3826,Z187,Z187⟩,⟨(R u21 Z1164 21),Z5242,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2050 48),Z6648,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2973 121),(R Z7349 u89 89),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,⟨(R u96 Z1446 96),Z5652,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,Z6892,Z2236,Z2236⟩,⟨(R Z3180 u54 54),(R Z7521 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z644 u9 9),Z4627,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1608 96),Z6026,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R (R Z7043 u34 34) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3386,(R Z7768 u34 34),Z3386,Z3386⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5060,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1860,Z6282,Z1860,Z1860⟩,⟨(R (R Z2675 u114 114) u115 115),Z7171,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3579⟩⟩,⟨⟨⟨Z263,Z3858,Z263,Z263⟩,⟨(R u96 Z1232 96),Z5287,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z6741,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),Z7382,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4199,Z512,Z512⟩,⟨Z1485,Z5738,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R Z6935 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3248,Z7551,Z3248,Z3248⟩⟩,⟨⟨Z678,Z4745,Z678,Z678⟩,⟨(R u96 Z1649 96),Z6076,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z7066,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,Z7828,Z3427,Z3427⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5089,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R Z1946 u34 34) u37 37),Z6348,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7204 u74 74) u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3656⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3877,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1317,Z5414,Z1317,Z1317⟩,⟨Z2176,(R Z6796 u34 34),Z2176,Z2176⟩,⟨Z3075,(R Z7440 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z551,Z4359,Z551,Z551⟩,⟨(R u32 Z1531 32),Z5834,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R Z6983 u89 89),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7704 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z737,Z4854,Z737,Z737⟩,⟨(R (R Z1759 u97 97) u114 114),Z6158,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2468 48),Z7094,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3454⟩,⟨⟨(R u83 Z1024 83),Z5137,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1984,(R Z6528 u89 89),Z1984,Z1984⟩,⟨Z2833,(R (R Z7255 u34 34) u74 74),Z2833,Z2833⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨Z161,Z3771,Z161,Z161⟩,⟨(R Z1121 u54 54),Z5189,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2021,(R Z6566 u34 34),Z2021,Z2021⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7297 u34 34),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨Z353,Z4027,Z353,Z353⟩,⟨(R u83 Z1406 83),Z5580,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2217,Z6865,Z2217,Z2217⟩,⟨Z3125,Z7483,Z3125,Z3125⟩⟩,⟨⟨Z620,Z4523,Z620,Z620⟩,⟨(R u32 Z1580 32),(R Z5962 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z7016,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7751 u34 34),Z3351,Z3351⟩⟩,⟨⟨Z772,Z4957,Z772,Z772⟩,⟨Z1843,(R Z6226 u74 74),Z1843,Z1843⟩,⟨Z2645,Z7144,Z2645,Z2645⟩,Z3524⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3830,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u83 Z1191 83),Z5259,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2065 112),Z6702,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R Z7356 u34 34),Z2984,Z2984⟩⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,⟨(R u96 Z1456 96),Z5692,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,Z6898,Z2240,Z2240⟩,⟨(R u118 Z3189 118),(R Z7527 u34 34),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z651,Z4671,Z651,Z651⟩,⟨(R u32 Z1632 32),(R Z6036 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),(R Z7050 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,Z7781,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5064,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1867,Z6290,Z1867,Z1867⟩,⟨(R Z2679 u115 115),(R Z7179 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3616⟩⟩,⟨⟨⟨Z284,Z3862,Z284,Z284⟩,⟨(R u96 Z1241 96),Z5304,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u121 Z2121 121),(R (R Z6753 u74 74) u89 89),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3029 121),Z7397,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨(R (R Z1513 u85 85) u89 89),Z5744,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z6942,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3256,Z7566,Z3256,Z3256⟩⟩,⟨⟨Z694,Z4757,Z694,Z694⟩,⟨(R u96 Z1653 96),Z6094,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R Z7072 u34 34),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,Z7850,Z3433,Z3433⟩⟩,⟨⟨Z989,Z5104,Z989,Z989⟩,⟨(R u118 (R u101 Z1953 101) 118),Z6374,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2795,(R Z7213 u74 74),Z2795,Z2795⟩,Z3672⟩⟩,⟨⟨⟨Z308,Z3881,Z308,Z308⟩,⟨Z1351,Z5459,Z1351,Z1351⟩,⟨(R Z2185 u74 74),(R Z6832 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3092,(R Z7446 u34 34),Z3092,Z3092⟩⟩,⟨⟨(R Z560 u67 67),Z4395,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),Z5855,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2320 u37 37),(R Z6989 u89 89),(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨Z3319,(R Z7717 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z741,Z4889,Z741,Z741⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6174 u74 74),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R Z7122 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3460⟩,⟨⟨(R u21 Z1044 21),Z5141,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1998 u37 37),(R Z6534 u34 34),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R Z2838 u115 115),(R Z7262 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30706 ok30706)
