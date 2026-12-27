import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s13442 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 9002902905366661087258) (lf 17314136068) (lf 17314136068)) (lf 516153) (lf 3416479) (lf 10805788698)) (node (node (lf 14295670941) (lf 8187887666) (lf 14295670941) (lf 14295670941)) (lf 999913480378695822) (lf 3227987) (lf 8658042998)) (node (lf 1315079681447600132) (lf 122610245066907) (lf 6420178592157042720796) (lf 11006820388)) (node (lf 31339638579237) (lf 1639378441600868428) (lf 9298077842039919706156) (lf 945833994992893966))) (node (node (node (lf 4764803079) (lf 882795691481907236) (lf 4764803079) (lf 4764803079)) (lf 1613893) (lf 3522841) (lf 1157515273717448718)) (node (node (lf 117659959279767) (lf 8188248172) (lf 117659959279767) (lf 117659959279767)) (lf 185823505596499) (lf 3309933) (lf 6124958618387998687240)) (node (lf 12215238823) (lf 14832804045) (lf 8855274910680699322396) (lf 16375513138)) (node (lf 104465954168982) (lf 139104664330421) (lf 9298077847537477845046) (lf 7231871356900223533078))) (node (node (node (lf 110512261243017) (lf 945846089889234980) (lf 110512261243017) (lf 110512261243017)) (lf 117661570236615) (lf 3424553) (lf 1157532867514368038)) (node (lf 837756402579759242) (lf 14295916741) (lf 3277179) (lf 747672309900558344)) (node (lf 1417261) (lf 761945) (lf 6862972508620426952734) (lf 999498)) (node (lf 3959840795) (lf 69827243499579) (lf 9298140900131284402234) (lf 6125057707475405668378))) (node (node (node (lf 113809185431691) (lf 91267652993062) (lf 113809185431691) (lf 113809185431691)) (lf 181424653697099) (lf 3440961) (lf 107762945048644)) (node (lf 8191075032088930599054) (lf 8120901705) (lf 8043483056850111528976) (lf 9530064910)) (node (lf 855780697969049742) (lf 974919) (lf 8043708244528061857822) (lf 6125057700878335901710)) (node (lf 12685058221) (lf 1056893) (lf 9372081028500401651824) (lf 747682208457998362)))) (node (node (node (node (lf 2483101701) (lf 84669643702298) (lf 2483101701) (lf 2483101701)) (lf 1564833) (lf 3547567) (lf 11141390374)) (node (node (lf 116560313385092) (lf 8188248114) (lf 116560313385092) (lf 116560313385092)) (lf 7583965201) (lf 3391829) (lf 90169080578056)) (node (lf 98967322140804) (lf 120960977617050) (lf 8043492070646436053020) (lf 108862791794726)) (node (lf 11363716799950966136868) (lf 16174932143) (lf 9371873825534146887724) (lf 78073513820174))) (node (node (node (lf 2617434119) (lf 90167201644580) (lf 2617434119) (lf 2617434119)) (lf 1459212463588810756) (lf 3326235) (lf 891801247240732698)) (node (lf 10268893321) (lf 14631469267) (lf 3482023) (lf 6051207670890045292552)) (node (lf 92919941079177) (lf 8523604059) (lf 8043681221830785957916) (lf 13153943620)) (node (lf 3825639449) (lf 8523817079) (lf 9372026953419035902006) (lf 747680009703178262))) (node (node (node (lf 900812294652502148) (lf 91264431570982) (lf 900812294652502148) (lf 900812294652502148)) (lf 1646665) (lf 3309867) (lf 1157559255793827878)) (node (lf 981886983952621706) (lf 16443416773) (lf 3416479) (lf 882780298319118344)) (node (lf 103365905588388) (lf 2105567) (lf 8043600158137004769310) (lf 14093860946)) (node (lf 94905178124558541550665754) (lf 68727329366109) (lf 8855419052257054507084) (lf 738675006250450970))) (node (node (node (lf 927837191354318991) (lf 91267653271590) (lf 927837191354318991) (lf 927837191354318991)) (lf 59928551710789) (lf 3547567) (lf 141300532609094)) (node (lf 1318945) (lf 14564384969) (lf 8043618164838932889616) (lf 10066935830)) (node (lf 7583703057) (lf 16712081577) (lf 9298140884738121613342) (lf 738668412401909774)) (node (lf 4228341807) (lf 2105597) (lf 17248092168) (lf 84667361804314)))) (node (node (node (node (lf 11074084997) (lf 945840591391571994) (lf 11074084997) (lf 11074084997)) (lf 2105533) (lf 3457297) (lf 17248583748)) (node (node (lf 10256777044238889312262) (lf 1098986069137719364) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 14027432137) (lf 3318163) (lf 108860778528776)) (node (lf 2751782919) (lf 8389369941) (lf 9371657643955939688476) (lf 134151559610406)) (node (lf 1499191) (lf 1974481) (lf 8043618181331607306286) (lf 693636810953408534))) (node (node (node (lf 22541666230281) (lf 882795694837497892) (lf 22541666230281) (lf 22541666230281)) (lf 116561924391109) (lf 3490077) (lf 1157532867380150308)) (node (lf 32437673631771) (lf 64327403610181) (lf 3408249) (lf 675614718815289352)) (node (lf 11342766217) (lf 8523603999) (lf 9150566931048665137180) (lf 13154336836)) (node (lf 8120639513) (lf 8523800631) (lf 7896125300132025040954) (lf 882787998524538902))) (node (node (node (lf 25839664226311) (lf 91267652796454) (lf 25839664226311) (lf 25839664226311)) (lf 110514274869385) (lf 3277107) (lf 141301337702450)) (node (lf 14832345243) (lf 119311441649815) (lf 3359103) (lf 882780301674709000)) (node (lf 1433647) (lf 2105565) (lf 7822257243650597011486) (lf 999542)) (node (lf 12617998490) (lf 114852675792886373586534460) (lf 9298276018015710412876) (lf 738675009471676442))) (node (node (node (lf 10035389090458612408334) (lf 107760058925106) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 14765654221) (lf 3293509) (lf 17247977546)) (node (lf 1319071) (lf 16711885001) (lf 8043483061248158040088) (lf 10335649818)) (node (lf 16174686381) (lf 16644964520) (lf 8043618178033072422952) (lf 747675610717143054)) (node (lf 4228243487) (lf 3195139) (lf 891801246032773128) (lf 882790194326568986)))) (node (node (node (node (lf 13221798021) (lf 84670583586842) (lf 13221798021) (lf 13221798021)) (lf 1450145) (lf 3277079) (lf 17248977012)) (node (node (lf 118209782161559) (lf 108859839397958) (lf 118209782161559) (lf 118209782161559)) (lf 1728595) (lf 3473761) (lf 9127772168)) (node (lf 10846928735012546469894) (lf 14832853205) (lf 6862972507520915324956) (lf 13288128562)) (node (lf 65424633159703) (lf 68727329169461) (lf 8043618184630142189620) (lf 738672807227195414))) (node (node (node (lf 110512261111941) (lf 945846087204814884) (lf 110512261111941) (lf 110512261111941)) (lf 116561924366468) (lf 3260709) (lf 1157559255659610148)) (node (lf 1270046982769180699) (lf 121510330785989) (lf 3539321) (lf 693629117324804104)) (node (lf 6789194545579406164104) (lf 14967038111) (lf 6862945487022662680606) (lf 13288521798)) (node (lf 12416622745) (lf 13872528070710125068344) (lf 8043708259921224646714) (lf 82471291813910))) (node (node (node (lf 43433863667727) (lf 882796794349125670) (lf 43433863667727) (lf 43433863667727)) (lf 13490512009) (lf 3359035) (lf 1157533969039278148)) (node (lf 86441664234464075638292494) (lf 8120901719) (lf 3506559) (lf 91268994875406)) (node (lf 11142112670088899641358) (lf 1777825) (lf 9297996769550045495326) (lf 675618017350172686)) (node (lf 4094074909) (lf 14093889002893308837950) (lf 9298276023513268551766) (lf 747682205505208346))) (node (node (node (lf 936845490254913678) (lf 108859570569266) (lf 936845490254913678) (lf 936845490254913678)) (lf 43435743043599) (lf 3260747) (lf 17247944812)) (node (lf 1351717) (lf 67626072694811) (lf 8043618169236979400728) (lf 107763145932836)) (node (lf 168228903354419) (lf 68727060930637) (lf 8043618180232095678508) (lf 78073244827662)) (node (lf 12819325087) (lf 3293443) (lf 88519813840904) (lf 882790197547794458))))) (node (node (node (node (node (lf 1138821) (lf 891797396534116378) (lf 1138821) (lf 1138821)) (lf 466993) (lf 3449251) (lf 17248239642)) (node (node (lf 98966516727940) (lf 115456908869682) (lf 98966516727940) (lf 98966516727940)) (lf 5436465225) (lf 3277139) (lf 17247977590)) (node (lf 99517413531813) (lf 122060556427474) (lf 6862900449926877265948) (lf 11006853156)) (node (lf 33538661834789) (lf 1974447) (lf 9371864818334892130348) (lf 78073245302798))) (node (node (node (lf 1543626759) (lf 891802890870865956) (lf 1543626759) (lf 1543626759)) (lf 1459212463857270853) (lf 3244315) (lf 891801246435426318)) (node (node (lf 1253401) (lf 134148606836852) (lf 1253401) (lf 1253401)) (lf 120410953392339) (lf 3285391) (lf 639585917232857096)) (node (lf 1384489) (lf 14832738461) (lf 9150422815860589019164) (lf 966706)) (node (lf 3825655833) (lf 138555110105300) (lf 9371864823832450269238) (lf 747680006481952790))) (node (node (node (lf 756688309946753156) (lf 90167873208356) (lf 756688309946753156) (lf 756688309946753156)) (lf 13826064583) (lf 3506473) (lf 141298384846886)) (node (lf 981871590655615114) (lf 16443416787) (lf 3309947) (lf 747672312182259720)) (node (lf 3288703013) (lf 1056857) (lf 8043564129339985739806) (lf 14093746258)) (node (lf 8254873651) (lf 1702428837122097210) (lf 9371927876426256826426) (lf 738675004639838234))) (node (node (node (lf 113811198713999) (lf 945847189132427302) (lf 113811198713999) (lf 113811198713999)) (lf 181425459003467) (lf 3473729) (lf 141300398506052)) (node (lf 8191210140627843104918) (lf 5973286937) (lf 6862900443329807499280) (lf 9530425358)) (node (lf 3288719401) (lf 974887) (lf 8043735266125826129950) (lf 7231862345302922264590)) (node (lf 16980091061) (lf 1056889) (lf 88520216551438) (lf 747682208726433818)))) (node (node (node (node (lf 4630585349) (lf 1098962979258974234) (lf 4630585349) (lf 4630585349)) (lf 2105535) (lf 3211529) (lf 17248337958)) (node (node (lf 116560313417860) (lf 891820486278299716) (lf 116560313417860) (lf 116560313417860)) (lf 14027448525) (lf 3424597) (lf 91268592222216)) (node (lf 98967590576260) (lf 122060489244826) (lf 8855148809891132719132) (lf 11140677670)) (node (lf 12416622757) (lf 139654084542638) (lf 9298140892434703007788) (lf 6051225692985136201750))) (node (node (node (lf 1122313) (lf 90167872733220) (lf 1122313) (lf 1122313)) (lf 1459212463857246212) (lf 3391773) (lf 1157533966220705818)) (node (lf 12416393353) (lf 14631485651) (lf 3506545) (lf 6124994647185017716744)) (node (lf 11342766245) (lf 6376087583) (lf 8043699236229295472668) (lf 115461874925636)) (node (lf 8120639541) (lf 8121147479) (lf 9372062982216054931510) (lf 82471291338774))) (node (node (node (lf 900812294652559497) (lf 945847186716246054) (lf 900812294652559497) (lf 900812294652559497)) (lf 40136939708425) (lf 3326251) (lf 141298385207334)) (node (lf 1286173) (lf 1761367) (lf 3473789) (lf 891787497708077064)) (node (lf 103365905588388) (lf 1826977) (lf 7379535385880762466334) (lf 966764)) (node (lf 104466222637210) (lf 68727329366077) (lf 9298140910026889052236) (lf 7748371185964799000602))) (node (node (node (lf 927837191354310794) (lf 891820483057057842) (lf 927837191354310794) (lf 927837191354310794)) (lf 120960239378628) (lf 3178821) (lf 141300532723782)) (node (lf 270365) (lf 16711885015) (lf 9372026932528314974224) (lf 91269800181786)) (node (lf 11879702701) (lf 16174882985) (lf 9371927861033094037534) (lf 747675606824828942)) (node (lf 4228341791) (lf 2105593) (lf 725157614459142152) (lf 84669643505690)))) (node (node (node (node (lf 13221568645) (lf 945840592062660634) (lf 13221568645) (lf 13221568645)) (lf 1515697) (lf 3490065) (lf 14094180434)) (node (node (lf 10256777044239291965446) (lf 107760327770180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 14027432081) (lf 3375457) (lf 9127411720)) (node (lf 3691372583) (lf 6241820701) (lf 6862945485923151052828) (lf 11141038118)) (node (lf 30239992635415) (lf 2007157) (lf 9297996778346138517550) (lf 693636813235109910))) (node (node (node (lf 40133852274697) (lf 891802891139465252) (lf 40133852274697) (lf 40133852274697)) (lf 954875284611965060) (lf 3408159) (lf 891802896977936420)) (node (lf 50029859676187) (lf 64327672045637) (lf 3424633) (lf 6051225685288554807304)) (node (lf 101716168319113) (lf 14967070927) (lf 9298140883638609985564) (lf 115462009143366)) (node (lf 12416639157) (lf 7986667575) (lf 8043699252721969889338) (lf 1098960780235718678))) (node (node (node (lf 43432789811215) (lf 882796791396335654) (lf 43432789811215) (lf 43432789811215)) (lf 14027399367) (lf 3309875) (lf 17247862834)) (node (lf 990895282853224602) (lf 122609976631495) (lf 3383707) (lf 882780301943144456)) (node (lf 3288719375) (lf 1810593) (lf 8043618172535514284062) (lf 6051207674188580175886)) (node (lf 12752216218) (lf 140754468700348) (lf 9372081008709192351820) (lf 747682203894595610))) (node (node (node (lf 82209907429036952849072136) (lf 107760327360562) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 14765629636) (lf 3342661) (lf 141301337915474)) (node (lf 1319069) (lf 1794139) (lf 6862900447727854010392) (lf 10335731738)) (node (lf 11879653521) (lf 16107765928) (lf 9372026945722454507560) (lf 747675611388231694)) (node (lf 8523341871) (lf 3227907) (lf 1157533965012746248) (lf 7748515301152875118618)))) (node (node (node (node (lf 1006706695) (lf 747687703063347236) (lf 1006706695) (lf 1006706695)) (lf 2105521) (lf 3408153) (lf 1319030)) (node (node (lf 100066162573463) (lf 115456640434250) (lf 100066162573463) (lf 100066162573463)) (lf 50033618231379) (lf 3490145) (lf 9127804936)) (node (lf 100617059377319) (lf 14832853197) (lf 8043564128240474112028) (lf 606258)) (node (lf 101717107859607) (lf 139104933028053) (lf 9372026952319524274228) (lf 738672810179985430))) (node (node (node (lf 92919001391241) (lf 90167872929828) (lf 92919001391241) (lf 92919001391241)) (lf 1630279) (lf 3309861) (lf 141298250989604)) (node (lf 1270064576834273307) (lf 134705007206611) (lf 3187075) (lf 738665110645800968)) (node (lf 19998818348) (lf 14966972575) (lf 8043537107742221467678) (lf 13288554566)) (node (lf 16711622837) (lf 1153058410180837560) (lf 8043735281518988918842) (lf 82471560249366))) (node (node (node (lf 9961593105864873598982) (lf 882796794617561126) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 14027399365) (lf 3350935) (lf 141300398112836)) (node (lf 86441664369572614550765582) (lf 5973401625) (lf 3539327) (lf 9529868302)) (node (lf 97318524477583) (lf 2105553) (lf 9371783745845017919518) (lf 6125012664882062114830)) (node (lf 4094009373) (lf 140754602934462) (lf 9298239996915272777818) (lf 7748380193164053757978))) (node (node (node (lf 7674638256168252850312) (lf 108859839004722) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 14027448519) (lf 3293515) (lf 10805526636)) (node (lf 29140078370853) (lf 67626072629275) (lf 9372026936926361485336) (lf 108862657576996)) (node (lf 168229171789875) (lf 68727060930605) (lf 8043699245025388494892) (lf 882783597256802318)) (node (lf 12819292335) (lf 3318163) (lf 10805690382) (lf 891797393581326362))))) (node (node (node (node (node (lf 1130628) (lf 891797396802551834) (lf 1130628) (lf 1130628)) (lf 96718788214909369626001440) (lf 3482023) (lf 11007172644)) (node (node (lf 116558702772356) (lf 7919730738) (lf 116558702772356) (lf 116558702772356)) (lf 5436465169) (lf 3293523) (lf 78074452492296)) (node (lf 98967590600869) (lf 999920078253867162) (lf 7379409283991684235292) (lf 11140481062)) (node (lf 64324987412517) (lf 17114734799) (lf 8855364991469339918380) (lf 78073513738254))) (node (node (node (lf 2617368583) (lf 90164919943204) (lf 2617368583) (lf 2617368583)) (lf 11953868503918762827780) (lf 3277083) (lf 1157559254720086038)) (node (lf 10330573028833030774806) (lf 119861130461395) (lf 3408241) (lf 7231763262812585050120)) (node (lf 22542605918217) (lf 9298154428528259072156) (lf 9297996768450533867548) (lf 999474)) (node (lf 8120639543) (lf 138555110105268) (lf 9371900852629469298742) (lf 747680008763654166))) (node (node (node (lf 900803498022609028) (lf 90168141725732) (lf 900803498022609028) (lf 900803498022609028)) (lf 14362935495) (lf 3244331) (lf 1157540564095877158)) (node (lf 981886983952629915) (lf 14564368581) (lf 3342715) (lf 747672312853348360)) (node (lf 4094009381) (lf 106390194915959185433296928) (lf 6862999530218191224862) (lf 134154512400466)) (node (lf 67623924949019) (lf 1702429936633724986) (lf 9372026955618059157562) (lf 7231862351899992031258))) (node (node (node (lf 783713206245908618) (lf 945847189400862758) (lf 783713206245908618) (lf 783713206245908618)) (lf 181425459019851) (lf 3506497) (lf 141300532330566)) (node (lf 8191210140627843104910) (lf 8120901657) (lf 8043492064049366286352) (lf 90170020102166)) (node (lf 3288719377) (lf 581671) (lf 8855419026968287068190) (lf 7748371179367729233934)) (node (lf 12684992669) (lf 1056881) (lf 10805583994) (lf 882790193923768346)))) (node (node (node (node (lf 4630814725) (lf 84670314790938) (lf 4630814725) (lf 4630814725)) (lf 1548473) (lf 3244303) (lf 1318962)) (node (node (lf 1237015) (lf 107760058974276) (lf 1237015) (lf 1237015)) (lf 14027448521) (lf 3539285) (lf 9127215112)) (node (lf 1368103) (lf 8389369947) (lf 9150296715071022415900) (lf 115459861659686)) (node (lf 16443154597) (lf 1974385) (lf 9372026947921477763116) (lf 6125012669280108625942))) (node (node (node (lf 13745036271623) (lf 90168141168676) (lf 13745036271623) (lf 13745036271623)) (lf 117111747322053) (lf 3440925) (lf 141297579933722)) (node (lf 7969822190145161576584) (lf 1744981) (lf 3539313) (lf 675614714251886600)) (node (lf 11879653543) (lf 6376054815) (lf 8043708243428550230044) (lf 134153572876356)) (node (lf 3825541145) (lf 66528440148023) (lf 9372080996614564446262) (lf 882787995303313430))) (node (node (node (lf 10403045515) (lf 91266713272358) (lf 10403045515) (lf 10403045515)) (lf 119310502125765) (lf 3457327) (lf 141298385240102)) (node (lf 10478164998020239958042) (lf 65426781003847) (lf 3506557) (lf 74774709944328)) (node (lf 12617908397) (lf 1810649) (lf 7527109338470707314718) (lf 999532)) (node (lf 12752224443) (lf 114852675792889672658288700) (lf 9298239989218691383372) (lf 738675008532152346))) (node (node (node (lf 26939175854089) (lf 107757106135090) (lf 26939175854089) (lf 26939175854089)) (lf 120960239378628) (lf 3195205) (lf 17247862858)) (node (lf 270361) (lf 14564384921) (lf 5829873772398985314328) (lf 107762474844186)) (node (lf 11879702673) (lf 16711753897) (lf 9372026940224896368670) (lf 7231871352502177021966)) (node (lf 8523341883) (lf 2105585) (lf 1157503178686709768) (lf 84670314594330)))) (node (node (node (node (lf 1351813) (lf 84670315069466) (lf 1351813) (lf 1351813)) (lf 1515681) (lf 3522833) (lf 17248698450)) (node (node (lf 100615985504407) (lf 108858899513414) (lf 100615985504407) (lf 100615985504407)) (lf 14027399313) (lf 3408225) (lf 115457848393736)) (node (lf 3154436103) (lf 6241755165) (lf 8043537106642709839900) (lf 11141070886)) (node (lf 65424633258023) (lf 68727597867093) (lf 9371783754641110941742) (lf 693636813906198550))) (node (node (node (lf 79791760605864921497911300) (lf 891802893421166628) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 112163609419908) (lf 3178789) (lf 1157533966891794468)) (node (lf 50031738724379) (lf 12544308438262711230532) (lf 3449251) (lf 6125012661583527231496)) (node (lf 11342749833) (lf 14967038159) (lf 9371927859933582409756) (lf 13288439878)) (node (lf 12416639145) (lf 113643749955258445950812216) (lf 9150503897146556252218) (lf 82471291535382))) (node (node (node (lf 43433863553039) (lf 7748515307749944885286) (lf 43433863553039) (lf 43433863553039)) (lf 114912455614601) (lf 3326259) (lf 17247977522)) (node (lf 1302559) (lf 118211661586583) (lf 3441023) (lf 74774978936840)) (node (lf 3154436111) (lf 1777873) (lf 8855274911780210950174) (lf 6124994650483552600078)) (node (lf 4094124061) (lf 1153060609204125884) (lf 9372026969911710318676) (lf 7231871359099246788634))) (node (node (node (lf 10035389090458612408328) (lf 108856617779250) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 120960239378628) (lf 3162443) (lf 141301337997394)) (node (lf 1319065) (lf 67626072694859) (lf 8043492068447412797464) (lf 91270471270436)) (node (lf 16174686353) (lf 16644636840) (lf 9371765739143089799212) (lf 747675611656667150)) (node (lf 8523341855) (lf 3252619) (lf 141296371580936) (lf 882790196608270362)))) (node (node (node (node (lf 1543577607) (lf 7748380198661611896868) (lf 1543577607) (lf 1543577607)) (lf 2105505) (lf 3424537) (lf 1319034)) (node (node (lf 117658348617879) (lf 8188248138) (lf 117658348617879) (lf 117658348617879)) (lf 185823237144659) (lf 3514795) (lf 5534662808028219293704)) (node (lf 11678318759) (lf 16980353243) (lf 7600896313666168111132) (lf 14093533234)) (node (lf 105015642742935) (lf 139104933028021) (lf 8043618185729653817398) (lf 738672810448420886))) (node (node (node (lf 110511187435657) (lf 90168141365284) (lf 110511187435657) (lf 110511187435657)) (lf 5839118407) (lf 3211559) (lf 90170759004196)) (node (lf 1270064576834289691) (lf 14832804051) (lf 3219847) (lf 747672308289945608)) (node (lf 19998916652) (lf 778329) (lf 6862963501421172195358) (lf 16375513162)) (node (lf 16711622825) (lf 69827377979483) (lf 8855419042361449857082) (lf 1098960780370280470))) (node (node (node (lf 87420906365067) (lf 945847186716442662) (lf 87420906365067) (lf 87420906365067)) (lf 13490495625) (lf 3375425) (lf 1157540566109143108)) (node (lf 87421577519247) (lf 8120901717) (lf 5829873768000938803216) (lf 107761669537806)) (node (lf 12819226791) (lf 1712289) (lf 8043681222930297585694) (lf 693632412906897422)) (node (lf 8389107741) (lf 2105473) (lf 9372026973210245202010) (lf 747682207786909722))) (node (node (node (lf 936845490254913672) (lf 115454224449586) (lf 936845490254913672) (lf 936845490254913672)) (lf 14966972615) (lf 3342667) (lf 17247977580)) (node (lf 1315075283132653572) (lf 104576584825608357357961242) (lf 6198817663272125448220) (lf 11006459940)) (node (lf 168229171806259) (lf 62129722466349) (lf 8855355984270085161004) (lf 882783600209592334)) (node (lf 12819292319) (lf 3326211) (lf 10805755926) (lf 7748524308352129875994))))) (node (node (node (node (node (lf 1089541) (lf 945840589646675994) (lf 1089541) (lf 1089541)) (lf 1564861) (lf 3514795) (lf 17248321572)) (node (node (lf 116560313417880) (lf 8188166194) (lf 116560313417880) (lf 116560313417880)) (lf 5436416017) (lf 3342675) (lf 82472499068936)) (node (lf 94569275629700) (lf 122060556427418) (lf 7600770212876601507868) (lf 107763280150566)) (node (lf 64325524299813) (lf 17114734767) (lf 9298086849239174463532) (lf 1098956382323769358))) (node (node (node (lf 4764852231) (lf 945846087204618276) (lf 4764852231) (lf 4764852231)) (lf 1459208065542299652) (lf 3293467) (lf 141297579343898)) (node (lf 10330573028833030774792) (lf 14363033811) (lf 3457393) (lf 639585921796259848)) (node (lf 10920724719606218129416) (lf 6376087631) (lf 9371783744745506291740) (lf 108864805060676)) (node (lf 3825639465) (lf 138554908508340) (lf 9298140897932261146678) (lf 747680009434742806))) (node (node (node (lf 900812294115631236) (lf 882796790993535014) (lf 900812294115631236) (lf 900812294115631236)) (lf 14362984647) (lf 3260715) (lf 141298385125414)) (node (lf 981886983818403978) (lf 14832804037) (lf 3391869) (lf 747672313121783816)) (node (lf 7315234853) (lf 1827037) (lf 8043591150937750011934) (lf 14093828178)) (node (lf 8254873627) (lf 68727732084845) (lf 9372026963314640552008) (lf 7305649328194964455450))) (node (node (node (lf 927837190414786698) (lf 91267384836134) (lf 927837190414786698) (lf 927837190414786698)) (lf 1679437) (lf 3522881) (lf 108862456561734)) (node (lf 8191210140627843072142) (lf 14564384981) (lf 7527046280379342618640) (lf 91269531746326)) (node (lf 3288670225) (lf 16712081609) (lf 9150566932148176764958) (lf 738668412133474318)) (node (lf 4228341815) (lf 2105599) (lf 10805641224) (lf 891797393312727066)))) (node (node (node (node (lf 1122437) (lf 84670583226394) (lf 1122437) (lf 1122437)) (lf 1548449) (lf 3440913) (lf 13154656324)) (node (node (lf 10256632915856673923078) (lf 945863681806843972) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 14027448465) (lf 3359067) (lf 107761266884616)) (node (lf 3691323431) (lf 6241869853) (lf 9297870667660967264284) (lf 11140956198)) (node (lf 1098981675520925860) (lf 1657395039200477232) (lf 9372080991117006307372) (lf 7231817313704694988822))) (node (node (node (lf 13745036271621) (lf 882795691884707876) (lf 13745036271621) (lf 13745036271621)) (lf 117111747289221) (lf 3473693) (lf 1157516374705487908)) (node (lf 1269787) (lf 64327135158341) (lf 3252619) (lf 7231799291609604079624)) (node (lf 12416524455) (lf 6375989279) (lf 8855419025868775440412) (lf 13154304068)) (node (lf 8120639529) (lf 8523800663) (lf 8043681238323460374586) (lf 882787998256103446))) (node (node (node (lf 1171471) (lf 91267384360998) (lf 1171471) (lf 1171471)) (lf 13490512069) (lf 3227955) (lf 141300398063666)) (node (lf 1279072875734892573) (lf 119311441748167) (lf 3539325) (lf 882780298721918984)) (node (lf 103365905588388) (lf 1810641) (lf 7600896314765679738910) (lf 16375562356)) (node (lf 104466222637210) (lf 114852675792889672121417788) (lf 9372026965513663807564) (lf 738675009203240986))) (node (node (node (lf 44531361898505) (lf 945863679390810162) (lf 44531361898505) (lf 44531361898505)) (lf 13960323268) (lf 3227973) (lf 17247944778)) (node (lf 270353) (lf 14564368585) (lf 6862891440528599253016) (lf 108861986488346)) (node (lf 11879686313) (lf 16644964552) (lf 9371765736944066543656) (lf 7748380186566983991310)) (node (lf 4228309023) (lf 3162371) (lf 1157532865501102088) (lf 7305793443383040573466)))) (node (node (node (node (lf 1613957) (lf 84670583504922) (lf 1613957) (lf 1613957)) (lf 2105529) (lf 3211543) (lf 2105452)) (node (node (lf 118208171548823) (lf 108859570602054) (lf 118208171548823) (lf 118208171548823)) (lf 16174948497) (lf 3440993) (lf 134149546344456)) (node (lf 3691307015) (lf 8389369885) (lf 8043555121041219354652) (lf 13153894450)) (node (lf 65424633258007) (lf 68727597867061) (lf 9371765743541136310324) (lf 6125057705276382412822))) (node (node (node (lf 79791760605869319544422404) (lf 891802894360690724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 116561655931012) (lf 3227941) (lf 141298250629156)) (node (lf 50031738740763) (lf 119311307530437) (lf 3473785) (lf 693629114372014088)) (node (lf 12416524425) (lf 17114587351) (lf 9372026939125384740892) (lf 134153707094086)) (node (lf 16711622839) (lf 13872528070710259286072) (lf 9298077849736501100602) (lf 82471559970838))) (node (node (node (lf 25840603750407) (lf 882796793678037030) (lf 25840603750407) (lf 25840603750407)) (lf 14564270279) (lf 3424565) (lf 891820489163980868)) (node (lf 17044242358287) (lf 999917878962176150) (lf 3473791) (lf 82472901722126)) (node (lf 4228243471) (lf 2105561) (lf 9150422816960100646942) (lf 675618012786769934)) (node (lf 8389107771) (lf 14093889002893577273406) (lf 9372026971011221946454) (lf 7305658335394219212826))) (node (node (node (lf 936836693155233928) (lf 108858899480626) (lf 936836693155233928) (lf 936836693155233928)) (lf 1695823) (lf 3244363) (lf 141303619682412)) (node (lf 1319057) (lf 50033349713947) (lf 7527046284777389129752) (lf 11006263332)) (node (lf 1378133375436881971) (lf 136355549610152) (lf 7527109346167288709164) (lf 945833992576712718)) (node (lf 12819325111) (lf 3260675) (lf 141296371941384) (lf 882790197279359002)))) (node (node (node (node (lf 2617319431) (lf 747687706284572708) (lf 2617319431) (lf 2617319431)) (lf 9445588753034933305504) (lf 3490073) (lf 2105466)) (node (node (lf 117659959230615) (lf 115456909164626) (lf 117659959230615) (lf 117659959230615)) (lf 185823505580115) (lf 3539297) (lf 6051171642093026263048)) (node (lf 12215189671) (lf 14832853149) (lf 8043618171436002656284) (lf 884786)) (node (lf 104465954168998) (lf 136905641074869) (lf 9297996782744185028662) (lf 747680004871340054))) (node (node (node (lf 110512261177481) (lf 945846089620799524) (lf 110512261177481) (lf 110512261177481)) (lf 118211393167559) (lf 3309863) (lf 141298251022372)) (node (lf 120407060603019) (lf 134704470319301) (lf 3244411) (lf 7231871349203642138632)) (node (lf 19998916654) (lf 778321) (lf 8043555122140730982430) (lf 966730)) (node (lf 1531963) (lf 69827377979451) (lf 9150566947541339553850) (lf 82471560331286))) (node (node (node (lf 96216999387275) (lf 91267384557606) (lf 96216999387275) (lf 96216999387275)) (lf 7969930299079227113608) (lf 3408193) (lf 141300398473284)) (node (lf 105014032031887) (lf 5973385241) (lf 6862891436130552741904) (lf 108861181181966)) (node (lf 11745419407) (lf 9445732885817342951584) (lf 8043699237328807100446) (lf 693632415859687438)) (node (lf 12685107357) (lf 1056895) (lf 9372063014101892137072) (lf 9002758790178584969242))) (node (node (node (lf 14295670937) (lf 7919452210) (lf 14295670937) (lf 14295670937)) (lf 13893165199) (lf 3162451) (lf 8188248097)) (node (lf 1315079681179164676) (lf 121510733439131) (lf 6346391615862070296604) (lf 115459727441956)) (node (lf 1482805) (lf 68726792233005) (lf 9150503889449974857772) (lf 882783600478027790)) (node (lf 17114325175) (lf 3350935) (lf 17248206870) (lf 891797395863027738))))))
set_option maxRecDepth 524288 in
private def p13442 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfb41f588c481b70a040b0838a819b127420940af82d20a24038408185aa027203fc01304a208d2037c49d086100ee01d85350a4e02dc288403b8076156c05985c2808301040e381c10ca901b60a8838a808318b40e18626807702d4058856a80570d44015835b04e100ae0c483e707da00ac29b83e90bc20fac2ef8395072e0202015c3e907ce0fb42f083eb0bbe0d6c10e821b042e0844105803b011a00ac03e88dd09d613ec02085830bd200c42b983a50c320e5c2cd816f00dd01061ad835104e100ae1f383ed0056038c2ea804109f60fa42f0831703ba02bc1f585df05ca036a020c0af07d20f9c1f685e103ba0c5c07583eb0bbe0f741ad83510436084447c807f0b36033421684310806101c22b84cd00820f4407c814f00d902be01d808d07da0f9c1a88349043a082c05740e3807602341f383ed06a20d2410e820b034a02be05780e30ada02cc18385dc834b0f9c1f583ed0bbe0b741f485e1072a077418b80eb06b60d44066842d0806122c15a822104da06261d2861881b703ac0d880a70992033206cc00f0009026600b8004812f084410581cc812b160c037c37d0c2d01b6138837d0b0501061cb81ab031100ee01d840107ce0fb421583e90bc2077418b803d81d6033a01dc3e707da03ac1f585df083600ec27d82e50362029201dc3e707da01b42cd84b107d6177c10d82170422082c01d88dd00fe175416e8099035e15cc020856e80770f9c1f583ed06b6087410d806f09d601f401d803d06ed01be1f383eb07da177c04b85d705b2125421983e90bc20c5c07583dd01b208040d28311012a02a42b6832d068a01bc06d40d989620f9c1f683eb0bbe025c2eb82d903de125422f843307d217840ee831701d60f74108820b040a23e405483b5075a0c4404a856d065a07ac1a285c5039602bc06c806f80de17a20f7c20301330f9c1f583ed0bbe0f7447c83b8812f0f9c1f6806d0b3612c41f585df07ba026418881a511f201fc47a85d480db10cc20d83e907ce0fb42f080eb07d6177c1ad821d04360e5c47d84fb11fa0cf416c82dd0bae17541648097013215b418881ef01b6013c03c806d09d50b2631283a50592107a036c3e707da0fac2ef88fd05c2171c16c85d7067a106c47d84fb0356117c21983e90bc2077407583dd0bfe025c04c856d062207bc10280db02ce01b42b980410bd123f61f383ed07d6177c0d583e90bc20e5c25883dd077123ee0d580eb05ca029220ec4b508391186230820483ef07dc102440f81da029c03a841d096a103a040c5d50102166a47cc3e907ce0fb42f083eb0bbe0e541cb85d500fe166a20fc35b06a209b2208c49d083d1016202841091830a74460817891e3085c105819e8b9f0d94334458d8152027a1bec3ed07d20f9c2c6837d0bc10e962c183eb07d20e940c68617043608440a7858d0b9d194e17a88f08ba70be4478458f8cbe09a4337437d86fa163a2e7c3e907ce0fb42f0821b0422053c2c7837d0c2d16361f683e706f20dfc2c645ad87da0fac1ad835704be0dba2d4c25d046910561f683eb02620dc2204c4090829160e10d85a907ce0fa42e983ed0b9e08440a785a30b0516ae1f683eb02560dc22d4c3eb07da085c10585ab0ca60dc433c812b0b52191a2d5c21104360f9c1f685cf07d2174c1bd814d0b0516a60cf81950621169611388f301f9132621584c90835129e20284a68b470dec30b457587da0fac1b8804106dd0c461f683eb06220dba2b7c3ed07d60dba1d1c01704710c461f383110aea168a188c3110ade19dc1ad835109120fac1f483a28b2f002c113456f87ce0fac2d583e90b5a0d6c1a883950b4a1226116827486230d6c1a8827507ce0fa42d6856f07d616ac1ee8221045a16941ca82dd06220ee4258840109120ad22bac3e707da16a41f485ad06f2185a2b7c3e707da16a41f485ad06f615d41f585ab043608440d781ab0ade05242cb48f784ba09d247ac2dd0771131e26484c691e710ec238c49108e11086204842091e3070c46148ef8542120e000848309460fda476c2d5048d23ae026800491d30bd414f41f78966118205fc0bf0009077e07981df03ee087a069c0f301a5239e153830491cb05ac0a646118c1e184410f48e388be0812268c4d1040923860e1817c91bf102424f44b3880612ca269c4c90911126e203849b0689134622e84d309a1105e25e8416895f210417b883c884712bc211416f82de07840a4c103029118f631e863f043d237607a80ad06ae087a46dc4a3088d2366133826091af0984458c8b1027902b607a80ac91ab098c469c4450901130e24884c288b3134c22c43d987be0f62468c4c9085512fe2408493895e12fa247c345091e134c24948cf831a042a20cc4a3083122de45b8264919b0fec09f43f387e60002465c155027d112e45a842287ff0ffc22543fb88920fe600083fb07f1232613288b1027d028616a80a088ef00540024445895e11da1fac44501fa0fd421b448589221212463c4a309052316127836e91870a840be88c1890a124422948bf802a022a25dc19502f910d625d8434917b06140bd48bb87d60fa416183a29173128c22848b7800211dc45ac4af07e522ce00680fc915b22b411348b1889222be248847a915b11d4235c4bb08d522ae07f88a9800210d425d83ee914f12bc22248a585aa0aaa21ec4bd0879) (q (ReplayFast.packedGroup 6 0x23ac18a83070422086c0a58041021a05841f683eb07d20f741ad8351042e0dc41b78099027215d412e826b0c22177c27384f70af6160c2bb857f0b0215f4077828502d20b940d88327061a07b40eb841a81330fb41f5821b042e0dc41b7803f0271025602684768083187c1ff835b069209e4140821b042201042d58401029602540268098812b0d6c1a8827102c20fa41a482110416073c183809505c20b22020c3ed07d60dbc1b8835b069209e4140816106ae086c108833d026a097c00c8005029a013402043ff8c1616ac2ef427984f2182a19ec64707da0fac1b7824906e2048c10d82170c5e04e40a3825d0c2a190213cc3ed07d60dc41f384150b560e2c0a8815f023609e42f4833d028e0d84334433d86c218d213cc2110436052c0b0833d0b2e17b413c85f2867b0fb41f483e707fe16142c4858706f20cf22cbc16108ba18d413c862088bb002422e416182c2189433284150bea00842d5863700120fb41f58371024619b40a3859682c3189433683ed07d60fa41f385d7023a0e2c091867106de16ac071823f0c6e196c0a3866f1166058421b88a7027a0ea41d783bf0bb1175e336862507da0fac1b885ab01c6046c31b865b028e175a312c64306c619ba30cc5c1016214ca2eec2fb038e23222e5c5dd0cf90b661f485830b960efc16c421d87da0fa410e46118436085c108820b0c2209a430b461584d2169219ec33d0cf9184e0a386768c0f00341134603917205e22ffc8b104c517a633c81470c75178610d82170422082c33e81470c79177e30b81470c0d177633882690cc50b7616582a080db0b741f683e7027601b413245db880219641b286408b4b00342d245d7801a11722eac00d11590ffe1ff8260888322cc21d8441086d172645782628b8f131c21845c585ea0a82220c8af114e099416ec2dd027910ce2c183bd04c5080e07784410866101420e80730406029a2c5c319060d125e0a88496845709a41158263055a162a247c12b023d087e0a88191081905ae0f0816b043d11ae30a8613043d088e111846f088a098413b846b048d0bf624782fc89a313441da422384460924122846b859611aa085c481090e229c226810a8b87002c00045b7826a09641b945ad825604721ffc3ff08f90fde1fb81208b530704206453584ba14d22d3c2690455168e00e859f87e60004222845e8b3b05f42cdc8b9079d165e45480fc86ef0e241bb41b7836e0eea2c5c2f30551094e13d8253048515be0cb817c88ff090c2b78244880f04f4203817a88bf117c130412f825e0472235c29d090211fc222846b04c2117c111457380161a22000c001044d066e097819b023d04b6096811c8adf09f416b456d87760dc22b5c0090d1d156e456826087ff0ffc09d42518026094411b4537849e090a119c017046514d600982368a4f093c122451186c21c2227dc37306de06f4275c2eb0775132613487068987006c35f44c18152003c024400188d6000225fc155027512f600d83f8896b065c258c3f908a605e2254c47d04c1037e090811d01be128e0da81a0893f129c0f7449d8962131c1e6449984d2165a24bc191024112561eb849184ca0b2c13b824689170bdc121824504ee0b2c13288d307ad115617b845488af115c07e447b8486120413b844504c911d600e83f888d3057c08e446784860924113446584fe090a22ec121023e0544091845c88c70bdc1eb81c10902230c4538191027e0544090445f849209dc121445d87ea04ea22dc1c1083d10d623a847d086a0ffc07e84598276115e09181510239042e0e0817b027a05fc0a0810a88ab23541eb4451889a11f21ebc2f70541080616f820083570f840d543b987c60ee21dbc3e3076d0ed61ef83d681db0f8c1da407581de01d2038c0ef00e1029e07680a6814b03b405243cd87c20f321fec45b07f9113622d84548853116c21444278922109a225c4a9089910962518424881712f42054345893e0d12220c499068910ce24b8344886312541a2420588ca08121f7c463040900061f7800087fb0ff400043f187e20002039c0ef00e506ee07b81ba885b005446740af81de02ba03ec0f700f901de07b807680f703dc03d407981ee01e2073c0f101cd0f561f483d487770fac1dd40e181e20382072c0f101c90f6e1f383da87a70fa41e9442b896a110220fc17d080e04f220dc205068a237c23341c9840a072422c845c882708142348466881b05f409f840791b61142201c27f048d100620a85ac87ef06440be43d1878a130c23d43cf87ee00021c0c3c707010eb61b2866a874b128c26043158422082c0e74311862a0b741f48311062a0efc2d3402b87da0fa401585db077e16f21c7c2fb04c901b613b806c86fb0f1425f82a0867b0efc1de88c8865b19140ca8650862b0fa4188859d077a167a16ec3c102c10b661f485830b6e0ef42d9404186a208440b083490416073c18382dd00820b64170c60305f6187a16cc3ed07d20b6216ec35106920c1c1f486030c3e0bec16442d98b7a168c2e042c98af20efc2c5426d80a601542a1421d8b9617241bd857a80b7016c00088b50819080607581ad014d07be1f2838e83770a5403c41af87d206ec1ce83ba835707741e741a5802616a20c4c0150211033e0778315019d02e6000844b017105be16182a882c30d6c1a8821b04220534138809481c7) (ReplayFast.packedGroup 6 0x13940ea80e907be07b4139402f81e2012c0588053006a00bc0d181b1035215242b3854706d2025c2b24099873a0f5204bc0f1016203dc27281d506b206bc0db80990ad20e4c1e68097099500be02580b101e200bc0f481e70a86152408d82150412067a04bc4a7043500be02580b101ee03c4272802f02ca05a42a183830ac900be02580b1044a03dc07884e503aa014c0748461083a0bbc2ae802f06da159a037c3cd0ad100be02580b101e200bc2a3805301ee1394074822503aa118420e820505de15741b5856500de104c24684cf041e0d4c18883d507260e842b18313005900be074804b016208940ea8461083a014c04b80a6805b029c06782b5005a00bc000431180960754058803501e203cc1078219013215a40d583cd072e0dec2a3814900d90bbe01980a6844b03c41f283e30aca0da42b3409781e2012c058820f06a6025c1f083d30ad1025e02580f10162014c07b84e5005a00bc1fe8473006615740bf81d5006a03a4079820500de033c04b82ef0ac60894116866085df03cc07a82ad010d09ce018816704e6029a025c0f3009614cc0f5c353041e0f4a025c0f101e614240f5805303ae012c29881b105ca03cc07880350696082433d83db007603c4079850906620f8407b84e101d20bbc29781690512104c20d84b907920ee2177c0f101e6142419883e101ee138407483b509aa136426d84b308260ee40b283c90a36126c1c482850a59012e02980350cf603cc07b84e101e20bbc297837906f6025c28b804b0bf200cc018852906da1452025c35d06a623dc07b820f043203d40258135029d0bbe07980f709c203d41b483670a2a0ba602580310bf10b861a5820907b500d61a5820907b600d216ec0f701e2138c0b4855485b303c407985570166148a01cc0f101e600e2101c0f101e603d427780b309e5026605883170ad1014e07880f301ea13d405884f0806b0d4c10783d301ee03c407980f500760f7c04c82d90aa613a42e0851f09f20cc418b82dd02d2059c0b285bd0ae200d41b4836b071216fc2d785b905ca00cc143805304050b76079851f06a6083c1e985c1062e07740788553066207d407a84f901ee13a41ef80e905ba104c26d83d905c216f41d485bf06ce16bc14382e308350b860748413095a03dc10d84e885bb03c42a9833101ea13e407b84e907be03a40d681b10ae216fc1b485bd05120db40f785af09560b8c24d407380e610141f7409981e203cc1e083bf01310b6607880f3077a00e601c85588593096424540d3863e034a146c245051a091a138c31b04e10a06127837284f30854078820901ea067c04d408181e203d40404273883a1182137c1dd0799018e147806284d70be4150425f84b2090a10ec04900860ba414a80ee843705a414481ee842f0be414f421185de0b9c122420b86120c1c19982d3048d052e123814b071506760ce81208057047c0fd81b30055018e0b6806300f1081e2e383cc82670044099810883ff057c09041e1864203ba0efc10703c204220e9c273069e09ba0e8c131023904a607b80f5002204a402141b9802e02120b5c33901c10586134826082970cdc0ff83da827305d403e40ad857a022c04281b9015900ae015816a81fb00ac0ef40ef80560d7a071c1d1040e074a06dc14708b9026630c8568807302cc29240358b2616541de8590805700ac01a8099007200d432683630d0500e606d80350072198c2d585e1006a0fb41f583710b56048c2d2863e81b70fb41f5824906dd026607185ca812f14ac2af80b10b6501b627f853f016a14f201cc0e3005500de0a883f6806b058430b806d04d200e401a835b06a200ac071826b07d2086c108814b006e17a42c0406d807200ac071865e80730fac1f6837104360dbc0158259042e00d409c86170246038c0b080390bde18c4004814701fa10dc21a88a700d900e61f5802b0c2e0d6c1a880e304d605841f482690b0600e401bc035043600ac0b0861704d20f1c01b835b06a2038c1358583077a0d24108814b043a22ec181403787da0fac1b7824906e2048c31c86130b4900d630b85ab012e00d401b8099078e0d8c324409986b60d4401580e304d60584134858307d60fa401c40378056038c1b18640806b00ac071865f02c200ac07183ed07d60dbc1b8812304920d6c1a8826b0c2e16ac01b80350c9500de01583ed07d60dbc12c85f6806b09a40058499003e11b4237840b088a00dc01a843307da0fac1f485cd0ba206c4172828902d20edc0f784a7096d025e30b88bb005616ac478835b06a2038c135816107d20d24181809705ea026433a8583065a0ef42d04097805616ac478835b06a2038c1358161012e0b6418882690b1e19040ca864e813319cc134865c812b099413b82dd048d010624988a7027a0dfc1e1403987521742015c099007201040b083510692025418a830701b605441b283e90cd219ac31581c705f6170409f802b08920de42e440db87da0f9c06d82770715036e02080ef01b6173a077c3ad0081036e0b08041013200e404a835106920c1c18a83e906ca18ac0e382fb0b8200ac1bd837911ad0266020810d07da0f9c1ad83490436082c06d40398082058401c810d07da0fac10d821706e20dbc1b28123027219a431a866b04ba051c22085da8073010408683ed07d60d441a4821b042e0dc41b781390072))) (q (ReplayFast.packedGroup 6 0x25e13480968237046c0be41a985ee121c23e8494834709f412340e987f203a201dc03b00a905a6225842e82cf109405e4165832216a20a7c3d7047a09920a4c1c3027d04e600686fc824f04c4234403582e600d2024c0430376012208dc0bd084e114a01bc037027d040e0a3843b0892116445940e9889212fa067c7f9038221ca066c02707f1032e0a381c102790316098811f043e047205bc0210496170a05ac44d098902ce199858a812f11c4457845f0c0d00ee12f8131023a047c01d809681630b5412240af84d2167a055c2690001029e06580ba814b0484251811c813304c408f408381ea03cc0414097847e0dda03ac2cf04ae0912039c0ff0c0610e2038c255048501be12b82d1048901b6055804880d30d8c3b3405584b20912029c02907f9012e0e0859b117900ee17581b680730a5c09c4035851e01e2019c30b068e0c22018c0f101ea0272016c0f101e603140168600805f04d4083402d81ee03c40798035005e00b405b80b509ba00c42858169051200cc170803b03da0262019c02f01e203cc0344031805e00b405a80b701e203cc0188329064e00ec1c28506806300bc01680b7016a012c01c80f101e607ac28781d7061a0f8407b84dd01ea13b401a8359042a03a424d8345099a10841e6839300621414019805307761432029c0f101ea03cc27681b1014d00c602580f101e603dc26e80f509da0d9c1b5850d09fa06c401880a6809703c407a80f309da0b8c172850506ce143201cc02d01e200bc05b80b501e607ac28781d707c203dc26e80f509da00d4074833f050a0a1c2838505070a0e241b3803b0a0214340f6816503621342016c02f006a03dc07880e901e6083c1a982030096140c2718053005a0b640d88055067e0a2414285550a9e0e141c483d30076150401c81f302ca07742684055805e080c01682d905ca06c402980f101e6012c281830f01ee138c074805500760ca41a2842100da0bbc03a854b00620dac29c405580a600bc101802d05b20b9407880f30096140c18780e900e60d1420480f709c601bc2a78097070e15040b2805500e1025e078804b00a600bc101802d05b20b940798503061e03a4039849b0956155416e81ee80eb10840534073809603c401783270a9e01be1c2806d809603c42aa802f040600b416c82e5036203cc281830f01ee138c01a81eb043600e425281dd098e01cc0d58395072e0de41bd85510a8a1534052806c805b014c078804b005e03cc04b806f005a01a6194806880df03c4025802f04060b8c2a5836705ba03c42aa809701ee138c1b68539006201d4066806e812f03c407b84e305120a1c2aa83670a9500b601780f101e6012c281830f01ee138c10180e9093610c41a284cd088623442698421005a15541b483670a72152c0d682ee805b00bc07880f30096140c18780f709c6080c01a820f06ba0d4c1c68169005a0e4c1ea803903560de41bd854d00da025c2a880a50a8a06a417784890a950296107835d06a608640a78275020608b41b9409781e203dc271820f04320e642a2814f01f2040c29c8031035a049a016c0f101ee138c0798503041e0d4c137855907aa0e6c1ce85510a8a06a40ec82ef0059012e07b80f3005e02cc26f80970a420a240b480f105c200ec025832b006a02661da849f09ad025e07880f305c200ec1ef804b01ee00bc05984df0656080c01a80f503d60ed401c84d509b2136c186867b0966025c16c836906ce0ba4289409781ee03cc26f80e903620b941dc849b07960a14209851d02ca0e2428c406f895607ba025c0f301e20262017c0f101e600bc2a9806f0b7a012c0fa81f100760e1c2c8404b81e600bc28f80f10aa601bc2de81eb0c32077418b80f509f2012c2df82e50362014c07b84e9006a03a404b803b06620ed426c84db0936104c14281650b720e242c8409781ee13a4078855301d20e1c1c285910b7205941978285083501ce24e83b880df03d401784f9009616fc17281b100a603cc28f80f709d203c42a980e9041e08640b48289016201bc0ec81db0b3215e42078031029215c2037c169040a033420880af01ae0292025c053005e03d427c80f301ee13a40788553006a0d6410a8097009606b40d485710b320da417085bd00760a2419883bb01ea13e4079851f01e2154c0748393073e0e742dd861906260b7c1034053806a1792025c02f0162025c02580f509f203cc28f80f709d203c42a9803501d2083c1a98219040a238c230841100de131c21585af00e615c401882010b76014c1ea861906ce0c5c0d581270b7a03e41bd814f0af101ce01780b1012e012c03940b181e2154c079809983ea01a204bc0f3005e147c0788553041e0d4c0ec81dd0b32026430c407381ea13e407b84e901d20814037836d0b5d01be20882e305dd014e1c9839b0c320c5c1e6404b81ee13a40b381690ae20da42de402f806a03dc07880e900a6012c05881d509ca00bc1a1834105be0b8c17285630aba159c039806f012e104c0b381690a760dac2b2409781e206b41b6853a80df0d6410a80f1099e0eec1c9839b00dd01ce07880f303da01a6170803a805f03c402580b101ee13940ea805301e600bc29d803102ce06b404b803b00d21594144840e80d303dc07884e501d20e141c3856100d2150c142826d03d2178c039409780a606b407b80f10162) (q (ReplayFast.packedGroup 6 0x8ae04885110e2508a60ca827282db06140b641e986c21d2a0edc3f307fa1114239822a80d7013403541c98dd6013436c41ab849209dc1204095849a0b3c122408585ea02542248453010a05220c3c0090d1905ae0b58177805205da0b5c16b0eaa007c34e416b804a008c0c340e182d6038419d8246834f069c44182fb10f9069e17b82f91101061e00d86aa82ef008c00e86a082db051c0b6417588ae06aa0b9c36310e1058e00e84b08147064c051413d802e0b0411b408d850202340ed413b801a08a2080c33302e901ee0e08176807f0a5401f807a818300340a3843b089222cc080813d0276069c0b18185030e07a40e440a3832e216203bc1c11199011603b804480f3064c051407781360bb403c807702e60302146c743028e1bfa145c3630f3d0a063c681950f2909ee10c82798602026a12ec2ff057a0a9212dc00f11d508d60c688be8233093c08c421d81520872117c00909790876001804484330aac154821585a6084615c809a841f09a42ea82628233091408c824284130afc1188219046d059e13e8166829f0bdc4578485029d0696006857281df0034077857282db070c203412986c21a62077c0070055011e098804681130aac1538247051a0ccc18c8211013501fe17883ba8027004c02a853500fe097c1738321066a04a404d405f883222e40444047823a097400981a5008e0a4c002805f02d9039e2938537049e0cd400b8235046e0a2c07740c78186039c06341f98f6a0b5444b416d82da01e20f9c2b9074506f64628281037a13ac29341cf85860a9a0e6c2d50549039e0fc80e68397051c39a417b9172231c1d2817b053e0e641e141bf84a601d404d82d3034506e6147828682f31eac3cd81850f79059e13d809a813f027c07240b3801a169a037c8ed114a0b54037833301660a3417f809a827f02a404e41298516096c11a4119866a08d4145802081670a9c05982aa81ff0fd409e40f784b2011a07ac7d901e70d8c40640f18faa0d8c3fb402180420462077c021052d00ae010802a8183008410e409b804203ba02cc3fd08fa01641324021858e06e4010408782a20074466402f802200ba041c2fb02cd016602c88cc810309dc45b4031800e0012010c60d0042083c10481cd042a03c407981cf01820b44001808302fe063c2fd860f0c3a02040e1817b0bce113c09488a711961822010c1cf05a200842fd860d0c1e18740118031001a0b143024031838600841fc8030810b125c470408183860084112800b0063112422981bb027e238424b8608804317f4010860c805b003407f40218042003c04240218042072c04080f101ea09e404d809d032203dc0788667005a188c234815f02560194319804d03ea18a2016c5f1006203cc07a801b0b3605f40bc81bf02fe00b415180868063002c0dc86568043021400781cb053a021413c80f101ea026c01882a300060ad40c8800701e600840f98086810b072c14e80f101e603d41178084853b0824016820f039908be151809c837303cc07a82c10371086611782a88043008401385ea8397086407880f5013602740c882cb03960ab416e829d02fe121c041844d02fa06fc16b41cb81e203cc107820901ea0214043800302fe05e4229848505420bcc0e542dd81e203d404d809d03220b2c46042d9849e08da10cc209042a083c10c846a85af000c1a580f101e60d4c01680c106090b4602682b505a1073e1a5820f06a608240e742d18c120d8c30d42c78696083c1a98209039a0c0c01641cf839e0c1c01641cb839600b2162c015031a020a0e5c0c303950ad607b80f102be019204ac485115e025214bc2c5058e03ba144c2f302dd0a1e0b9807c850b071c0e187c2813f07f404f80e082830a5c0a041b583fa06d20cec2bb055105760ae819c84eb0d8c44e41f783ee1f443e582f50f9107de25782fb05f220e20f0c1e110ca1f6c17d885c83c3078417c82f50fb107860fb87e282eb0c6c183414182ea01e208cc237046a0b9c0f0409186ca0242074c15501d204640a08123020903ee0c9802907e2075421e8155023203ec074409186c61ce2044c091011205e2051c155081902260bf80a30111059612f805504b204c419a837505d60b5a08fc11d023e05440b2427382aa16a20c4c1350311018e12f82590262003c031426f86c220aa136c2cd108905a61b08888807b05a401e40b587660ebc05a817c84d709ac0be4063823a018c023407b82e601ea05ac0b5078909ae1d883c484ab089422941b5836a067a100c1c30401092e00f800b040d075601481d4847b070c0dd4225801611d210fc02900461dc20ddc029037500de2298449006d086e17a820787fa23bc23e8490840b070c2ce4203822605f20ebc0250386075a0fbc2f710c103b60fb80ec840315bc011859a836311cc23e81b083b7065c0ed40938046035c04983ce83eb051c22d41678046035c0b383ce829709fc234814b06d6090a049c419012507ce0bf84b083df0e241b941ed85f6098a0f5c3631091079e13f825e821311442b7410783861f8a015c5ad02560424015810683bb007401486c0829709fc0af814b03fd06c60b082690361076e3ca81930fc103a601280e883b30b2c13541d787f6232a01bc1c1006d07560c984b08377064c2ce41b7855a08a20d8c27708cd06be04b8102835b05540d5c1470275) (ReplayFast.packedGroup 6 0x16616a822d0471008e037815b00da00ec02c806100461e743a980f3023e006c09886a88047008c3b480f3023e0074098869e80470704011808307f2114c2b7884480c3038403080e70dae01dc3d881af0f7501de044811f02621a1a030c0e300ee039c030877f035e1e1203bc1c100460fe406b83f100ee114c05c841702a2055c0a9856f01d604740908191012601ec04782cb05b6060412280ed06da155a030c16100c2047c098868480b3056c036803b038201643b0881f01061e5a02cc1c100b205ac12f8277015a1ea43aa87a705f6177406d80570762046a056c0230eea1dcc084838e80b307041f98423015a1ea43aa82fb00b202f2056c3f90892032c43481610ee1022e0b381be80db01b4122824704ae058a036c2d3059e094c04d806d04be02b2036c2d3059e094c04d82ff033a08fc0b680ad001e034415e806d0116063c0f181d3064905b617f811903e6000c14340ad85fe0b4c167816d00060344056416d81a2031a0b3c2ff0339056e0ad82d502ce149c12282471042092413b855b04d220a20b3c15b02da00ec16a80b10492060c476807504ee059c15e81cd05e6099413c84348307214429382fb108e083c426416d82b6059647682d500ea058e12e816682b7056c37b4161838e020a0adc15b02c2018c3b580230f3d05860b086a300461ab20b0c01b003a1d5a0adc15b049e0ff423e852700ea090c129821504ee2364119415b8e2e1c140d7871e82830d8c3d5413786c61ee2036c00f026e01b2087c40303f2226a039c1c107f201dc22982028097012c0c2807281b3043c455403581b2097c12c821d006a130209fc013027b06b422480970e2d0206040825e82770d8c353412d85aa04fa088c2291119040e1b0887e81ef0d8c44d40f186c61cfa053c2ad0536029a05bc2bf04a102260e18088811b10ec224817480c3070c00480f6807700ec37983610ddd00ee073803b027601841b087f680c302340308361102a003413480b70d7204c40818469019a1d7a043c15b025900ee09d86ef0076018404387f70ff202d43f24089803600240784087807602340308111010e022405a8060827700ec3e780610f8602d43e840f7803a03c2079c1c301e3081404cc4971199021e0d788168077021c0788087007603cc3fb403b810e00ec379806101320d843f387ff053e05b4134814710020a242ff409986c22012043c03b011a018404387f3035e2042043c08d007603dc3fb800d103201bc3ca87ed0386021c0c8840d040a054400e81d10d71021e04c8121010e1ae207bc03b01ee1fd4037878f0fca065c0678147083d03de046803b00c201bc08881af0f2609342b780f708a504460d787ea81eb04ec0c5826481e70d843f740f181ea204a044c7f7035e205201dc7c50f9e1f2c0448141011a1f1401d80ef0d6601843e682690fa21f3c0df80f10b461e2a078c26900ea066c16a80e3050a0eec15085b5075616c2044c7cb0f9e02240a040db87a20992044c7cf011a01bc3c5808905a601d4129809b0576067418e83a700c61f0c0bf86b301de0952060c48311d101ce088811700e502ce13480c108e222bc059860702c2098c15882b305060c9c17e408d81e61f84078808d0d6a004c06d408d81e61f843e080f100c202343ed87e303c2036c127800908ca05943ad408d81e61f8406d80f301e21f043e98009049e01f43ef818501621e34046816281e70d8c07880e701e5040611c82d5053a23b203ec24f057e01f429b8101046103c607886f3027a01841b187e3016a1f4a0b2c20700361ad402a8259059611ec2e2413d827a1f3c3f0881301e601843f08819102a003413481470fda070c0dd85ff0f2a0bcc452414186c21f1a09ec06106c61f043f187db0fba09a40a387d3038605b42ff82890fbd03de04b86f081eb0d843fe40f386ca200a06dc3610fad0186079880d0306039c3f887c910122034030818301ea04f414c880f0fd2036c35b813104b213040b240db81ee10e445c80db0322238206dc0db01e903de0a388b280c303d409180610d6e04741b087fb04b207bc12f4061824603d4234875d045e040a02ec18505490126008813504be16dc07b80610281010e007813f015203642c681fd0086067c02e8213009104f609e82910ff504f609e87e88547006408c413d827a1f24079c0f30fb2082e00a802a827b201c151820b0fe2093c09e420b859e20341698253101e026c404820b02da067440542a5801204940c9807285470224403429186c2203212ac01d0969082e1b187d90066082c18c8063054e203435b82d50f22065c12a88e083170ab417981cc83070d843fd4133831604ca038c09b02ce01c2076c3e3030a060c07641078382041a13cc1470e3d027e0b4887a813b027c04e424d849a070c0e08816849b221c0e387ea8473005c1608238845b0a84148822d049a09e4152429d853a0b0418d833311cd0a8618d832105490a7e14f81c1038e21ea14fc7e70386201214ec2c1054908461738210850f0c8c063420985820942053c0a7011501f61278208807301f41438039042615b2149c1c705250a5e1b187ae852b0d8c368429385f20df2147c3630ef90a061b18780819f033c0e381c30fc901e60e1807884e70d8c44742418ad61be2016c125005908de1278464816b0bd40e180b503860bd432983b106f9)))) (q (q (ReplayFast.packedGroup 6 0xa40c9803900b6081401fc3fd0362228201cc0cf0da2014c0dd402d86c6008600084650492079c11b800300421e9c42f88590d8a007400583fd08e61264433402180061b9c00081e7046e000c0cb802110a621840ee86c111c2002c2cd4021832e00040f3823704a609fc03a8021009a022c01c806702a210340e187148043041c2b78453089e22bc01682250d8e1ad401086c2805b1f5442d885700470bec02081ec804309a40f6400382960006000873f06c60004001807b0e15000e07380010e3600043708001004600843cc8165000220ec0168001107a00ec0e282d5034602744768003011e02840c8817d08a60fe400d80a90d75008601080010046059437440218046000411d803b0042010c0e2803f00de1e8c01283f908a612ec45e81f9039e1eca01fc03b0086071401180210002038c37482d511da091404780a103222384206845302a20fe408e805700a200fc27140438046000403787b68043000400680090f5a1b3c4768021011e04b2011c001004620f402182011075008e0118079000209d2011c00100b2008c00082010e7d016600087408007000c41740238046003400480630d9d012603f8370808704e4394402d86c6206a011c81b001a214a00cc0090529004603887168003004400c8023000a006403d800100ba00040248706803300b400c402185aa0082016c01105aa0152010c12d0b1a06d402140198022008c03080008023016400c800500320044000807b00420a3c005813a80431a84005876c803300641048011000200b40108069001a0a3a016c063003100863b0800d0ed900660088001000e0064010869f001a1a92010c00900161d8a008c011000a00b40008007004204641b1805f8f5e002c358402d8022001400080070232017c016800106c601f6438800b0d9901c6005868c80bf00b402f801080db1af4005884680bf01ec382402d802200140108001000e017c08c806d001600b2036c3630da9017e03c802080bb0d8c02dc0530d31008601080598002001c08c404980160122010c011000a0084008405380161cba010c0210002012403d86be809303bc34540218002002c03d870680230004008802100a6002402c836300910166006829680430084372404984121ac2010c0070032002400687a100c61aba008c001000e004400cc02101350046008801902e601e4016c363112500660088001001a1bdc006802c80230044383800100c60182008c001001a1bd4001c06301dd0006001800100de016c3ab4003802200a400083630ef201643c4400180ba0044000806f0281000602e8011000200840378049052d0006008805d0002004400183630032008c397401986c600643d74001804a0ff41fc84a106c6017c13480010106092416a87bf0f7a023427d405f86c6075c450405d80be000c008805d00da0044001805f00ba00840b9406d86c60064438405d804a0fe421f81d502fe064c02e40198032026a02fc0110096004401281db06c601e4450405d804a03a2029c3630f35012601281db026d000e029800301261de2010c07d012a0082001c05300220124008800300a60d8c44280ad035a02dc224809710e1014e037805300b700441b18789047a1d6202cc1930409014e029801100de00b61b1802d0f35014e008836300de075c07d87be80970d8c391402d80f22112011c0b100b20402001c023000600b4008404986c620aa016c14105aa02c44768527049209dc1b18885009221c2011c0030022008c0ca804b005a1d9a025c01100460654001804b0022008c0c8805311da028413b80d5004a044c02d4053802200940118195000605e406c40238006008c008806900220d8c016c7590f0e1e0c16a80b1030a015429382490d4e1df424c88f30059008e008800300460d8c025c79b10860b5405888ed0a4e092413b80491061008e008836300220094001802305aa05e42584023804a149c25883fd02f2061423e847300462242001c0030022097c009807504fa01c40258193033220ac3bc813d1109012e00180110052024c0258779040a1e22025c055059600a4025882b027e2212025c3cf001e0af402f4003802200a40258193033222244428003002200a405788708097094c00882990096093c293853700da09dc119826700a612a2025c36300ba02b405188a3114219fc42288930d02012c05940ad90561b344428147024a0fd40d640a38052081204dc1bd05b2149c1c8806c8007000c0de405d8ef21e1c353805d0ecd024e1b18010811f0cec0ae80e480470b5412288ed049209dc07a4011804601ec008408388fa11cc13081ab044d00463828023002201ee037848f025604740fd81a1041a06cc47281048023008c03d8011000a0a8c261876c8023008c008807b07fa11f4041408d871a0e02041c083016223b40b2824f04ee1f541c7885a81070a8c3d0407b8046001403d816b016223b4124827700920014361801b0ee101ee057801107fa11cc3d280b111da092413b88b705e606dc0e6404984d2156a008c023000a05dc00882a310b6028c1024011804600140bb80af10d2087c102819710cd00160088049000901de0a3808c80db0adc10a4061834a0902010c25300c1000e12780b10722149c16782d30422026c010823304e20c8c00180c70a6e00ec13b82fb116d018613d82ff0431) (q (ReplayFast.packedGroup 5 0xbec01c4013803a000402781ff0322057c00e80010e7e0d8401e8013003a000401e803f0075013e08188748093072c20f403d906607d444a403782be037406f403380ee221200ec01d008600ec01981ff03221c740fa87428067010c00e803b03fe064442081c7104e0a3420f402d86c21cba00ec14b005a010c00e803300760be40ff819102be038c0e38591006e00d438c4037838e0be4027810d006e046c20f8427090a07c40a281430176085c0ac8313007900d61b08722805b010c01d809f0e8200d439d401d8296010c024828503ee07fc01d8191005a00e438082cd07ae115400e8050807300e4411405188c620a2016c02d1065012641688370fa220f41368462808b070c0624043824e01060af803f8082037401f4041824202940fe803f809a01ac03281b9023900e60e188e108a6113c4578263008220d201ac14f006d00b6412883d10760b342e9402580920dca010c0c901fa030a00ec0410901001e00388388033007c103401384b600ea007c0e7001e001c1b18013001a006400f821b06c6007c006803e8033001434c4013801e0d8c003800500321b44449801f0435003e00780070e2602d438a400f800e003c0a58013035e1d3404480b50dc5004e00380050d3202d434d400f800e0014007814b0dba0224398400f8da202d4369400780021bfc003800f06c600043a3400f80021c32003c0e70002001c0d7872a800f00043a14005800a003c475800f0002015412c825f006a0cd423f83550025001600380050075004e176834d0089001e0098007003a21fc03181ea803b001c00e802106c6001441d4021803a001c0318020803b0074012800d038201cc014c117022a1032012c007003a04440f3877a803b001c00e806310be015416588610ba60ec41494021800a206a00ec001000e018c42e800101ed001e00981e7000a0004003801d034e018c1648001104e212c3bb800d0041007600380630592000400e881d0eca08a441f4021804a020200ec001003a0084140876e8043071417d800d0002097c13b8265116e11e401288b9074a09ac431401d800221941b1889e800f018c164800104e62152000c06f0001000e264870e800300040018007003a1eac427887f005208dc0f3887100fa02bc442401d800e000c14583630006001c000884908ca08dc0f38249108e01b435e801d01562132003c001053208ec232823703ce0924010802d000e043c3d7805f0d62007c05587b8800f00b4010800103ce08dc003889d0386016c0dd4007800208dc0f38465049200b40108029032600e44758007040a0ff444986d5114211cc24c4039800208dc0f3802d0042) (ReplayFast.packedGroup 4 0x4400c400986ca002400a80230e4e1cac39888eb0dda042c010400980461cb401187290e561cc400486dc805b0b0c11a402780161a52004c1c305ea05ec22380088047039c048402183b2100a009c11311c1000e1108002801f03e400740078026001a00ec01d000d00260aa8148800f001c00483610e0100260108007001200340164021804200c2004c0470012001c01a8031000e0334229802700460d843a84021800e033421d8449004207a2018c00706c21b8a010c14702e9002600380090251001e01086fb00421bdc00080210062001c04286fc80630084381402383860264470402180421c6401086df00460114011802101121a42011c73b0043008436d802100021c74011801b0e4a00140c3821b0e35008601080310112003c00286928063003c3a04023800a1a32010c00f0dc1004e011801d0002004c411815f08d2074409188770d96051c00480ff00820a7a009c02302be11a40e881230072004c01d8169030e071c13c80fe802707fc0af8039025e021c0098023009a00dc018802100d60bcc13b826506c222bc019403984de008e01c81ff0322008c00e800100860a7c024403983fe06440118043007607d40f440238026007400081ff0322010c01d81c102fa114c22788af00460d8401c4023908a008c4214039906e))) (q (ReplayFast.packedGroup 3 0x5409a81df0266004c0178135029a05c4012401180120004011836306ca222c1b283630012000443c800906ca0004008836506c6000401088988027004c216816f005a07940694013802a05bc05f802c8023002c348400980120634011818906c60064391805b00410026009872106ca004c004871d00460abc38d87250e320014008868d003e0302009c00906ca004c3a2873d0e9e1cdc17a800504961a5a009c00906ca004c3998749000a009c010c1c30052070c10281131199004e07882af002600661b187508027070c17a88e902f6121c223844d00260522004c02306ca0024435887310da21bc00282f50d92) (q (ReplayFast.packedGroup 2 0x5c37a80190016000c00a801308ee167c111801b055e07243888455035207040c68429014d002e00580128007000c00b401980021c3200bc0070e0e08ac0028009000e01840088730800f000400b801901ce08aa000c0010416001a000c00104550066015801c8027001434540118042012a004c0110012) (ReplayFast.packedGroup 1 0x800304160072001c22b0006001400480070016018400887028017005c001800d06c600443a84003800608ac382800f0e15000e38587050456)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13442 : (runProg 6 (evenMask 217) (s13442,get4 s13442 0) p13442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h117 h119 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s13442 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z7458,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,(R u32 Z1628 32),Z3331,(R (R Z6042 u6 6) u70 70)⟩,⟨⟨(R u74 Z504 74),(R (R (R Z7711 u89 89) u101 101) u125 125),(R u74 Z504 74),(R u74 Z504 74)⟩,(R Z2025 u101 101),Z3701,(R (R Z6711 u123 123) u125 125)⟩,⟨(R (R Z908 u17 17) u50 50),Z2334,Z5059,(R (R (R Z6957 u6 6) u70 70) u123 123)⟩,⟨Z1309,(R (R Z2755 u50 50) u53 53),Z5479,(R Z7156 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7512 u89 89),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1712,Z3439,Z6116⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z7848 u118 118) u123 123) u125 125),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3816,Z6735⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2385 112),Z5144,(R (R (R Z6989 u6 6) u70 70) u89 89)⟩,⟨(R (R Z1409 u89 89) u123 123),Z2991,Z5678,Z7322⟩⟩,⟨⟨⟨Z187,(R Z7551 u125 125),Z187,Z187⟩,(R (R Z1812 u97 97) u115 115),Z3510,Z6412⟩,⟨(R Z665 u73 73),(R u74 Z2171 74),Z3870,(R Z6810 u101 101)⟩,⟨Z1095,(R u48 Z2461 48),Z5224,(R (R (R (R Z7015 u6 6) u70 70) u101 101) u125 125)⟩,⟨(R u21 Z1483 21),Z3121,Z5745,Z7398⟩⟩,⟨⟨⟨Z330,(R (R Z7611 u101 101) u125 125),Z330,Z330⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3616,(R Z6566 u125 125)⟩,⟨Z772,(R u48 Z2259 48),Z4763,(R (R (R Z6893 u6 6) u70 70) u101 101)⟩,⟨(R Z1195 u85 85),(R u51 (R u49 Z2589 49) 51),Z5287,Z7082⟩,⟨(R u96 Z1556 96),(R u48 (R u32 Z3280 32) 48),Z5871,(R Z7421 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7463 u101 101) u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1646 96),Z3339,(R (R Z6050 u6 6) u70 70)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R (R (R Z7732 u89 89) u123 123) u125 125),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,(R u48 Z2050 48),Z3708,(R (R Z6717 u6 6) u70 70)⟩,⟨(R (R Z933 u81 81) u114 114),(R (R Z2346 u101 101) u125 125),Z5068,(R (R Z6962 u6 6) u70 70)⟩,⟨(R Z1333 u10 10),(R u119 Z2823 119),Z5487,(R (R Z7172 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7517 u89 89) u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1736 u33 33) u50 50),Z3449,Z6314⟩,⟨(R u74 Z593 74),(R (R (R Z2134 u73 73) u97 97) u121 121),Z3830,Z6765⟩,⟨Z1018,(R u48 Z2404 48),Z5152,(R (R (R Z6993 u6 6) u70 70) u101 101)⟩,⟨(R u32 Z1425 32),(R u51 Z3004 51),Z5704,(R Z7331 u125 125)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7580 u89 89) u101 101),(R Z191 u67 67),(R Z191 u67 67)⟩,Z1818,Z3524,Z6440⟩,⟨(R Z670 u73 73),(R u74 Z2182 74),Z3875,(R Z6829 u89 89)⟩,⟨(R (R Z1142 u70 70) u85 85),(R u112 Z2475 112),Z5253,(R (R (R Z7021 u6 6) u70 70) u125 125)⟩,⟨Z1489,Z3175,Z5807,(R Z7403 u101 101)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7626 u118 118) u125 125),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1930,Z3620,(R Z6584 u118 118)⟩,⟨Z777,(R u112 Z2273 112),Z4854,(R (R (R Z6924 u6 6) u70 70) u101 101)⟩,⟨(R u32 Z1221 32),(R u116 Z2672 116),Z5305,(R Z7094 u125 125)⟩,⟨(R u32 Z1574 32),(R u112 (R u96 Z3306 96) 112),(R (R Z5956 u6 6) u70 70),(R (R Z7436 u89 89) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7469 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1651 96),Z3395,(R (R Z6064 u6 6) u70 70)⟩,⟨⟨(R Z536 u9 9),(R Z7766 u123 123),(R Z536 u9 9),(R Z536 u9 9)⟩,(R u112 Z2067 112),Z3756,(R (R Z6722 u6 6) u70 70)⟩,⟨(R u51 Z946 51),(R u48 Z2360 48),Z5072,(R (R Z6968 u6 6) u70 70)⟩,⟨Z1360,(R u119 (R u116 Z2872 116) 119),Z5537,(R Z7299 u101 101)⟩⟩,⟨⟨⟨Z158,(R Z7529 u123 123),Z158,Z158⟩,(R (R Z1759 u97 97) u114 114),Z3456,Z6364⟩,⟨Z621,Z2150,Z3859,(R Z6777 u123 123)⟩,⟨(R u116 Z1025 116),(R u48 Z2411 48),Z5184,(R (R (R Z7000 u6 6) u70 70) u125 125)⟩,⟨(R u32 Z1432 32),(R u51 Z3017 51),Z5719,(R Z7361 u125 125)⟩⟩,⟨⟨⟨Z306,(R (R Z7587 u89 89) u125 125),Z306,Z306⟩,Z1848,Z3559,(R Z6508 u89 89)⟩,⟨(R u74 Z704 74),Z2224,Z3880,(R Z6846 u123 123)⟩,⟨Z1148,(R u112 Z2479 112),Z5261,(R (R (R (R Z7036 u6 6) u70 70) u123 123) u125 125)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z3184,Z5814,(R Z7410 u125 125)⟩⟩,⟨⟨⟨(R Z377 u6 6),(R (R Z7695 u89 89) u123 123),(R Z377 u6 6),(R Z377 u6 6)⟩,(R (R (R Z1974 u70 70) u101 101) u118 118),Z3639,(R (R Z6628 u101 101) u125 125)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2285 112),Z4916,(R (R (R Z6941 u6 6) u70 70) u118 118)⟩,⟨(R u96 Z1242 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5368,(R Z7102 u118 118)⟩,⟨(R u32 Z1580 32),Z3319,Z5994,(R Z7445 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z7488 u123 123) u125 125),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1655 96),Z3427,(R (R Z6092 u6 6) u70 70)⟩,⟨⟨Z548,(R (R Z7796 u123 123) u125 125),Z548,Z548⟩,Z2083,Z3761,(R (R (R Z6729 u6 6) u70 70) u123 123)⟩,⟨(R Z957 u17 17),(R u112 Z2375 112),Z5104,(R (R (R Z6983 u6 6) u70 70) u89 89)⟩,⟨Z1380,Z2965,Z5603,(R Z7312 u101 101)⟩⟩,⟨⟨⟨Z183,(R Z7539 u101 101),Z183,Z183⟩,(R (R Z1763 u97 97) u114 114),Z3493,Z6392⟩,⟨(R (R Z639 u5 5) u9 9),Z2167,Z3864,(R Z6791 u123 123)⟩,⟨Z1036,(R u112 Z2434 112),Z5197,(R (R (R Z7007 u6 6) u70 70) u123 123)⟩,⟨(R u96 Z1451 96),(R Z3078 u52 52),Z5727,(R (R Z7390 u118 118) u123 123)⟩⟩,⟨⟨⟨Z320,(R Z7595 u123 123),Z320,Z320⟩,(R u116 Z1854 116),Z3589,Z6536⟩,⟨Z746,(R u48 Z2248 48),Z3885,(R (R Z6888 u6 6) u70 70)⟩,⟨(R Z1173 u55 55),(R u112 Z2483 112),Z5266,(R Z7066 u123 123)⟩,⟨(R u32 Z1531 32),(R Z3236 u55 55),Z5860,(R Z7415 u101 101)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R (R Z7703 u89 89) u123 123),(R Z403 u70 70),(R Z403 u70 70)⟩,Z1990,Z3666,(R (R Z6684 u118 118) u123 123)⟩,⟨Z883,Z2314,Z5007,(R (R Z6949 u6 6) u70 70)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2748,Z5459,(R (R Z7126 u89 89) u123 123)⟩,⟨(R u96 Z1601 96),Z3325,(R Z6026 u125 125),(R Z7452 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7459 u123 123),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u32 Z1636 32),Z3333,(R (R Z6044 u6 6) u70 70)⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R Z7717 u89 89) u125 125),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u48 Z2035 48),Z3703,(R (R Z6712 u123 123) u125 125)⟩,⟨Z920,(R (R Z2342 u101 101) u125 125),Z5062,(R (R (R Z6958 u6 6) u70 70) u125 125)⟩,⟨Z1312,(R u119 (R u117 Z2817 117) 119),Z5480,(R (R Z7165 u118 118) u123 123)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7513 u89 89),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1733 u33 33) u50 50),Z3445,Z6134⟩,⟨⟨Z565,(R (R Z7852 u123 123) u125 125),Z565,Z565⟩,Z2110,Z3823,(R Z6737 u89 89)⟩,⟨Z989,(R u112 Z2389 112),Z5145,(R (R (R (R Z6990 u6 6) u70 70) u89 89) u123 123)⟩,⟨(R u32 Z1419 32),(R (R Z2993 u114 114) u121 121),Z5679,(R Z7324 u101 101)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z7559 u118 118) u123 123),(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3514,(R Z6420 u101 101)⟩,⟨(R Z666 u73 73),(R u74 Z2172 74),Z3871,(R Z6813 u118 118)⟩,⟨(R u21 Z1096 21),(R u48 Z2466 48),Z5230,(R (R (R Z7017 u6 6) u70 70) u118 118)⟩,⟨(R u21 Z1484 21),(R (R Z3130 u53 53) u57 57),Z5746,(R Z7400 u89 89)⟩⟩,⟨⟨⟨Z336,(R Z7616 u123 123),Z336,Z336⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3617,(R Z6568 u125 125)⟩,⟨Z773,(R u48 Z2260 48),Z4773,(R (R (R Z6899 u6 6) u70 70) u123 123)⟩,⟨(R u32 Z1206 32),(R u51 (R u49 Z2590 49) 51),Z5293,Z7085⟩,⟨(R u96 Z1558 96),(R u48 (R u32 Z3283 32) 48),Z5883,(R Z7422 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7465 u101 101),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1647 96),Z3352,(R (R Z6052 u6 6) u70 70)⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R Z7739 u123 123),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R u112 Z2058 112),Z3710,(R (R Z6718 u6 6) u70 70)⟩,⟨(R (R Z934 u81 81) u114 114),(R (R Z2347 u101 101) u125 125),Z5069,(R (R (R Z6963 u6 6) u70 70) u101 101)⟩,⟨(R u74 Z1347 74),(R u119 (R Z2838 u115 115) 119),Z5501,Z7293⟩⟩,⟨⟨⟨Z141,(R (R Z7520 u89 89) u123 123),Z141,Z141⟩,(R (R Z1737 u33 33) u50 50),Z3452,Z6316⟩,⟨(R u74 Z605 74),(R (R (R Z2135 u73 73) u97 97) u121 121),Z3831,Z6766⟩,⟨(R u116 Z1019 116),(R u48 Z2405 48),Z5160,(R (R Z6994 u6 6) u70 70)⟩,⟨(R u32 Z1426 32),(R u51 Z3007 51),Z5706,(R (R Z7351 u89 89) u123 123)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7581 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1822,Z3525,(R Z6444 u123 123)⟩,⟨Z671,Z2189,Z3877,(R Z6830 u89 89)⟩,⟨(R (R Z1143 u85 85) u118 118),(R u112 Z2476 112),Z5258,(R (R (R (R Z7029 u6 6) u70 70) u118 118) u123 123)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3176,Z5809,Z7404⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z7688 u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R Z1971 u101 101) u118 118),Z3632,(R Z6600 u125 125)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2274 112),Z4900,(R (R Z6933 u6 6) u70 70)⟩,⟨(R u96 Z1229 96),(R u116 Z2673 116),Z5306,(R Z7096 u89 89)⟩,⟨(R u32 Z1575 32),(R u112 (R u96 Z3309 96) 112),Z5958,(R (R Z7439 u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7472 u123 123),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1652 96),Z3397,(R (R Z6074 u6 6) u70 70)⟩,⟨⟨(R Z538 u9 9),(R (R Z7768 u123 123) u125 125),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u112 Z2071 112),Z3758,(R (R (R Z6723 u6 6) u70 70) u101 101)⟩,⟨(R u51 Z954 51),(R u48 Z2361 48),Z5077,(R (R (R Z6969 u6 6) u70 70) u123 123)⟩,⟨Z1374,Z2946,Z5540,(R Z7302 u118 118)⟩⟩,⟨⟨⟨Z159,(R Z7531 u101 101),Z159,Z159⟩,(R Z1760 u97 97),Z3462,Z6366⟩,⟨Z622,Z2153,Z3860,Z6779⟩,⟨Z1029,(R u112 Z2429 112),Z5185,(R (R Z7002 u6 6) u70 70)⟩,⟨(R u96 Z1440 96),(R u51 Z3019 51),Z5720,(R Z7374 u101 101)⟩⟩,⟨⟨⟨Z309,(R Z7589 u101 101),Z309,Z309⟩,(R u116 Z1850 116),Z3560,(R (R Z6516 u89 89) u118 118)⟩,⟨(R Z721 u70 70),Z2226,Z3881,(R Z6847 u125 125)⟩,⟨(R u21 Z1151 21),(R u112 Z2480 112),Z5263,Z7054⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R Z3208 u118 118) u125 125),Z5816,(R Z7412 u89 89)⟩⟩,⟨⟨⟨Z378,(R (R Z7696 u89 89) u125 125),Z378,Z378⟩,(R (R (R Z1975 u70 70) u101 101) u118 118),Z3641,(R Z6636 u118 118)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2295,Z4926,(R (R (R Z6944 u6 6) u70 70) u123 123)⟩,⟨(R u96 Z1244 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5414,(R Z7105 u123 123)⟩,⟨(R u32 Z1581 32),Z3321,Z5996,Z7446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7493 u101 101),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1656 96),Z3433,(R (R (R Z6094 u6 6) u70 70) u123 123)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7801 u101 101) u123 123),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z2084,Z3762,(R (R (R Z6730 u6 6) u70 70) u125 125)⟩,⟨Z967,(R u112 Z2376 112),Z5110,(R (R (R (R Z6984 u6 6) u70 70) u89 89) u101 101)⟩,⟨Z1394,Z2984,Z5649,(R Z7318 u123 123)⟩⟩,⟨⟨⟨Z184,(R (R Z7544 u101 101) u123 123),Z184,Z184⟩,Z1765,Z3495,(R Z6396 u123 123)⟩,⟨(R (R Z643 u5 5) u9 9),Z2168,Z3866,(R Z6798 u101 101)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u112 Z2436 112),Z5203,(R (R (R Z7008 u6 6) u70 70) u125 125)⟩,⟨(R u96 Z1452 96),(R Z3101 u123 123),Z5733,(R (R Z7391 u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z7596 u125 125),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u116 Z1856 116),Z3613,(R Z6540 u101 101)⟩,⟨Z749,(R u48 Z2249 48),Z3886,(R (R (R Z6890 u6 6) u70 70) u89 89)⟩,⟨Z1180,(R u112 Z2484 112),Z5267,Z7069⟩,⟨(R u32 Z1533 32),(R (R Z3260 u123 123) u125 125),Z5864,Z7416⟩⟩,⟨⟨⟨Z404,(R (R Z7704 u89 89) u125 125),Z404,Z404⟩,(R u119 Z2009 119),Z3668,(R (R Z6686 u118 118) u125 125)⟩,⟨Z894,Z2315,Z5053,(R (R Z6950 u6 6) u70 70)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2749,Z5476,(R Z7129 u101 101)⟩,⟨(R u96 Z1603 96),Z3326,(R (R Z6030 u6 6) u70 70),(R Z7453 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R Z7460 u125 125),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,(R u32 Z1642 32),Z3335,(R (R Z6046 u6 6) u70 70)⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R (R (R Z7725 u89 89) u118 118) u123 123),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u48 Z2039 48),Z3704,(R (R Z6713 u6 6) u70 70)⟩,⟨(R (R Z931 u81 81) u114 114),(R Z2343 u101 101),Z5063,(R (R (R Z6960 u6 6) u70 70) u89 89)⟩,⟨Z1316,(R u119 Z2821 119),Z5484,(R (R Z7166 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7514 u89 89) u101 101),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1734 u33 33),Z3446,Z6284⟩,⟨(R Z588 u10 10),(R (R Z2131 u73 73) u97 97),Z3827,Z6738⟩,⟨Z992,Z2399,Z5146,(R (R (R (R Z6991 u6 6) u70 70) u89 89) u125 125)⟩,⟨(R u32 Z1420 32),(R (R Z2994 u114 114) u121 121),Z5692,(R Z7327 u118 118)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7566 u123 123) u125 125),(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3521,Z6424⟩,⟨(R Z667 u73 73),(R u74 Z2177 74),Z3872,(R Z6816 u123 123)⟩,⟨(R u21 Z1100 21),(R u48 Z2471 48),Z5236,(R (R Z7019 u6 6) u70 70)⟩,⟨Z1485,(R (R Z3131 u53 53) u57 57),Z5749,Z7401⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z7617 u125 125),(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3618,(R Z6572 u101 101)⟩,⟨Z774,(R u48 Z2261 48),Z4779,(R (R Z6918 u6 6) u70 70)⟩,⟨(R u32 Z1209 32),(R u51 (R u49 Z2591 49) 51),Z5303,Z7088⟩,⟨(R u96 Z1559 96),(R u48 (R u32 Z3284 32) 48),(R Z5951 u125 125),(R Z7434 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7466 u101 101) u123 123),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1648 96),Z3385,(R (R (R Z6058 u6 6) u70 70) u89 89)⟩,⟨⟨Z512,(R (R Z7746 u101 101) u123 123),Z512,Z512⟩,(R u112 Z2061 112),Z3715,(R (R (R Z6720 u6 6) u70 70) u89 89)⟩,⟨Z936,(R u48 Z2351 48),Z5070,(R (R Z6964 u6 6) u70 70)⟩,⟨(R u74 Z1353 74),Z2840,Z5505,Z7294⟩⟩,⟨⟨⟨Z146,(R (R Z7521 u89 89) u125 125),Z146,Z146⟩,Z1749,Z3454,(R Z6348 u125 125)⟩,⟨Z616,Z2136,Z3832,(R Z6768 u89 89)⟩,⟨(R u116 Z1022 116),(R u48 Z2408 48),Z5167,(R (R Z6998 u6 6) u70 70)⟩,⟨(R u32 Z1430 32),Z3009,Z5707,(R Z7354 u101 101)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7583 u89 89) u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1846,Z3540,(R Z6448 u125 125)⟩,⟨(R Z694 u10 10),Z2203,Z3878,(R (R Z6837 u89 89) u123 123)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R u112 Z2477 112),Z5259,(R (R (R (R Z7030 u6 6) u70 70) u118 118) u125 125)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z3181,Z5812,(R Z7406 u118 118)⟩⟩,⟨⟨⟨Z359,(R (R Z7689 u89 89) u101 101),Z359,Z359⟩,(R (R Z1972 u70 70) u101 101),Z3633,(R (R Z6612 u101 101) u118 118)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2275 112),Z4904,(R (R Z6936 u6 6) u70 70)⟩,⟨(R u96 Z1235 96),(R u116 Z2674 116),Z5309,Z7097⟩,⟨(R u32 Z1576 32),(R u112 (R u96 Z3310 96) 112),Z5960,(R (R Z7442 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z7481 u118 118) u123 123),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u96 Z1653 96),Z3399,(R (R Z6076 u6 6) u70 70)⟩,⟨⟨Z544,(R (R Z7771 u101 101) u118 118),Z544,Z544⟩,(R u112 Z2074 112),Z3759,(R (R Z6724 u6 6) u70 70)⟩,⟨(R u51 Z955 51),(R u48 Z2363 48),Z5083,(R (R (R Z6970 u6 6) u70 70) u125 125)⟩,⟨Z1375,Z2958,Z5541,(R Z7305 u123 123)⟩⟩,⟨⟨⟨Z164,(R Z7534 u118 118),Z164,Z164⟩,(R (R Z1761 u97 97) u114 114),Z3488,Z6368⟩,⟨Z628,(R Z2162 u10 10),Z3861,Z6780⟩,⟨(R u116 Z1031 116),(R u112 Z2432 112),Z5186,(R (R (R Z7004 u6 6) u70 70) u118 118)⟩,⟨(R u96 Z1444 96),Z3075,Z5722,(R (R Z7375 u101 101) u123 123)⟩⟩,⟨⟨⟨Z310,Z7590,Z310,Z310⟩,Z1851,Z3561,(R (R Z6532 u89 89) u125 125)⟩,⟨Z724,Z2230,Z3883,(R (R Z6883 u123 123) u125 125)⟩,⟨(R u21 Z1160 21),(R u112 Z2481 112),Z5264,Z7055⟩,⟨(R u32 Z1522 32),(R Z3210 u118 118),Z5849,Z7413⟩⟩,⟨⟨⟨(R Z379 u6 6),(R (R Z7697 u89 89) u101 101),(R Z379 u6 6),(R Z379 u6 6)⟩,(R (R Z1976 u70 70) u118 118),Z3661,(R Z6648 u123 123)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2312,Z4932,(R (R Z6946 u6 6) u70 70)⟩,⟨(R u96 Z1247 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5453,(R Z7106 u125 125)⟩,⟨(R u32 Z1582 32),Z3322,(R Z6000 u101 101),(R Z7448 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z7494,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1657 96),Z3434,(R (R (R Z6098 u6 6) u70 70) u125 125)⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z7817 u101 101) u123 123) u125 125),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3763,Z6732⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2377 112),Z5140,(R (R (R Z6985 u6 6) u70 70) u89 89)⟩,⟨Z1403,Z2985,Z5658,(R Z7319 u125 125)⟩⟩,⟨⟨⟨Z185,(R (R Z7545 u101 101) u125 125),Z185,Z185⟩,(R u51 Z1782 51),Z3500,(R Z6398 u125 125)⟩,⟨(R (R Z644 u5 5) u9 9),(R u74 Z2169 74),Z3868,(R Z6807 u89 89)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R u48 Z2457 48),Z5211,(R (R (R Z7013 u6 6) u70 70) u101 101)⟩,⟨(R u96 Z1457 96),Z3108,Z5743,(R Z7395 u123 123)⟩⟩,⟨⟨⟨Z328,(R Z7605 u101 101),Z328,Z328⟩,(R u116 Z1860 116),Z3614,Z6544⟩,⟨Z761,(R u48 Z2254 48),Z4751,(R (R Z6891 u6 6) u70 70)⟩,⟨(R u119 Z1192 119),(R u112 Z2485 112),Z5272,(R Z7074 u101 101)⟩,⟨(R u32 Z1535 32),Z3264,Z5865,(R Z7418 u118 118)⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R Z7705 u89 89) u101 101),(R Z405 u70 70),(R Z405 u70 70)⟩,(R u119 Z2020 119),Z3670,(R (R Z6688 u118 118) u125 125)⟩,⟨(R (R Z906 u17 17) u50 50),Z2318,Z5057,(R (R (R Z6951 u6 6) u70 70) u101 101)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2750,Z5477,(R Z7135 u123 123)⟩,⟨(R u96 Z1604 96),Z3327,(R (R Z6038 u6 6) u70 70),Z7454⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,(R Z7461 u101 101),Z35,Z35⟩,(R u96 Z1643 96),Z3337,(R (R Z6048 u6 6) u70 70)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z7726 u89 89) u118 118) u125 125),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u48 Z2048 48),Z3706,(R (R Z6715 u6 6) u70 70)⟩,⟨(R (R Z932 u81 81) u114 114),(R (R Z2345 u101 101) u125 125),Z5065,(R (R Z6961 u6 6) u70 70)⟩,⟨Z1325,(R u119 Z2822 119),Z5486,(R Z7170 u123 123)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7515 u89 89),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1735 u33 33) u50 50),Z3447,(R Z6308 u89 89)⟩,⟨(R Z591 u10 10),(R (R (R Z2133 u73 73) u97 97) u121 121),Z3829,(R Z6746 u123 123)⟩,⟨(R Z1015 u52 52),(R u48 Z2403 48),Z5147,(R (R Z6992 u6 6) u70 70)⟩,⟨(R u32 Z1424 32),(R (R Z2997 u114 114) u121 121),Z5700,(R Z7330 u123 123)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z7578 u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3522,(R Z6432 u118 118)⟩,⟨(R Z669 u73 73),(R u74 Z2180 74),Z3874,(R Z6817 u125 125)⟩,⟨(R u21 Z1102 21),(R u112 Z2472 112),Z5242,(R (R (R Z7020 u6 6) u70 70) u123 123)⟩,⟨(R u21 Z1486 21),Z3163,Z5785,Z7402⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z7625 u118 118) u123 123),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1924,Z3619,(R Z6582 u118 118)⟩,⟨Z775,(R u112 Z2269 112),Z4804,(R (R Z6919 u6 6) u70 70)⟩,⟨(R u32 Z1218 32),(R u116 Z2671 116),Z5304,(R Z7093 u123 123)⟩,⟨(R u32 Z1573 32),(R u112 (R u96 Z3300 96) 112),(R (R Z5954 u6 6) u70 70),(R Z7435 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z7467 u101 101) u125 125),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u96 Z1650 96),Z3394,(R (R Z6062 u6 6) u70 70)⟩,⟨⟨(R Z533 u9 9),(R Z7752 u123 123),(R Z533 u9 9),(R Z533 u9 9)⟩,(R u112 Z2065 112),Z3733,(R (R Z6721 u6 6) u70 70)⟩,⟨(R u51 Z945 51),(R u48 Z2352 48),Z5071,(R (R (R Z6966 u6 6) u70 70) u118 118)⟩,⟨(R Z1355 u89 89),(R (R Z2865 u52 52) u55 55),Z5508,Z7297⟩⟩,⟨⟨⟨Z152,(R Z7523 u101 101),Z152,Z152⟩,Z1756,Z3455,Z6352⟩,⟨Z618,Z2144,Z3854,Z6769⟩,⟨(R u116 Z1024 116),(R u48 Z2410 48),Z5183,(R (R (R Z6999 u6 6) u70 70) u123 123)⟩,⟨(R u32 Z1431 32),(R u51 Z3016 51),Z5712,(R Z7360 u123 123)⟩⟩,⟨⟨⟨Z300,(R (R Z7586 u89 89) u123 123),Z300,Z300⟩,(R u116 Z1847 116),Z3557,(R Z6496 u89 89)⟩,⟨(R (R Z697 u6 6) u10 10),Z2217,Z3879,(R Z6840 u101 101)⟩,⟨(R (R Z1147 u70 70) u118 118),(R u112 Z2478 112),Z5260,(R (R (R Z7035 u6 6) u70 70) u125 125)⟩,⟨(R (R Z1516 u85 85) u125 125),Z3182,Z5813,(R Z7409 u123 123)⟩⟩,⟨⟨⟨Z360,(R Z7690 u89 89),Z360,Z360⟩,(R (R (R Z1973 u70 70) u101 101) u118 118),Z3635,(R (R Z6624 u101 101) u123 123)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2279 112),Z4910,(R (R Z6937 u6 6) u70 70)⟩,⟨(R u96 Z1238 96),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5362,Z7100⟩,⟨(R u32 Z1578 32),Z3317,Z5992,Z7444⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z7482 u118 118) u125 125),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u96 Z1654 96),Z3424,(R (R (R Z6084 u6 6) u70 70) u118 118)⟩,⟨⟨Z545,(R (R Z7774 u101 101) u123 123),Z545,Z545⟩,(R u112 Z2076 112),Z3760,(R (R Z6728 u6 6) u70 70)⟩,⟨(R u51 Z956 51),(R u48 Z2364 48),Z5097,(R (R (R Z6982 u6 6) u70 70) u89 89)⟩,⟨Z1376,Z2959,Z5597,Z7307⟩⟩,⟨⟨⟨Z165,(R Z7538 u125 125),Z165,Z165⟩,(R (R Z1762 u97 97) u114 114),Z3491,(R Z6372 u101 101)⟩,⟨Z634,Z2164,Z3862,(R Z6785 u101 101)⟩,⟨(R u116 Z1035 116),(R u112 Z2433 112),Z5189,(R (R Z7006 u6 6) u70 70)⟩,⟨(R u96 Z1446 96),(R Z3077 u52 52),Z5723,(R (R Z7376 u101 101) u125 125)⟩⟩,⟨⟨⟨Z317,(R Z7592 u118 118),Z317,Z317⟩,(R u116 Z1852 116),Z3566,Z6534⟩,⟨Z735,(R Z2238 u123 123),Z3884,(R (R Z6885 u6 6) u70 70)⟩,⟨(R u21 Z1162 21),(R u112 Z2482 112),Z5265,(R Z7057 u89 89)⟩,⟨(R u32 Z1523 32),(R Z3235 u55 55),Z5859,Z7414⟩⟩,⟨⟨⟨(R Z401 u70 70),(R (R Z7700 u89 89) u118 118),(R Z401 u70 70),(R Z401 u70 70)⟩,Z1977,Z3665,(R Z6680 u118 118)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2313,Z4957,(R (R (R Z6948 u6 6) u70 70) u89 89)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u116 (R Z2679 u115 115) 116),Z5455,(R Z7121 u89 89)⟩,⟨(R u96 Z1599 96),Z3323,(R Z6024 u123 123),(R Z7451 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7500 u125 125),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1658 96),Z3437,(R (R (R Z6100 u6 6) u70 70) u125 125)⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7832 u123 123) u125 125),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3764,Z6734⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2378 112),Z5143,(R (R (R (R Z6987 u6 6) u70 70) u89 89) u118 118)⟩,⟨(R (R Z1408 u89 89) u123 123),Z2988,Z5661,(R Z7321 u89 89)⟩⟩,⟨⟨⟨Z186,(R Z7550 u123 123),Z186,Z186⟩,Z1796,Z3505,(R Z6400 u125 125)⟩,⟨Z653,Z2170,Z3869,Z6808⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R u48 Z2458 48),Z5217,(R (R (R (R Z7014 u6 6) u70 70) u101 101) u123 123)⟩,⟨Z1466,Z3109,Z5744,(R (R Z7397 u123 123) u125 125)⟩⟩,⟨⟨⟨Z329,(R (R Z7610 u101 101) u123 123),Z329,Z329⟩,Z1866,Z3615,(R Z6564 u123 123)⟩,⟨Z764,(R u48 Z2255 48),Z4757,(R (R Z6892 u6 6) u70 70)⟩,⟨(R u119 Z1193 119),(R u112 Z2487 112),Z5280,(R Z7080 u123 123)⟩,⟨(R u96 Z1548 96),(R u48 (R u32 Z3274 32) 48),Z5870,Z7420⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R (R Z7710 u89 89) u101 101) u123 123),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u119 Z2022 119),Z3697,(R (R Z6709 u123 123) u125 125)⟩,⟨(R (R Z907 u17 17) u50 50),Z2328,Z5058,(R (R Z6952 u6 6) u70 70)⟩,⟨Z1307,Z2754,Z5478,(R Z7136 u125 125)⟩,⟨(R u96 Z1605 96),Z3328,(R (R Z6040 u6 6) u70 70),(R Z7456 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13442 ok13442)
