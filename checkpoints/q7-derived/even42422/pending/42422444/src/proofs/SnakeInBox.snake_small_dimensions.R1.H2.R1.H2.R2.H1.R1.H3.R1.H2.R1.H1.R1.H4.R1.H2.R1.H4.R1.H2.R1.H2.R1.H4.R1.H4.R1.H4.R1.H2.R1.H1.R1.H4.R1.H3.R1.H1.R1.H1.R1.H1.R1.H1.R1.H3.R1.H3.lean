import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32422 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3539325) (lf 2113540) (lf 2113540)) (node (lf 1384489) (lf 9298140883638609985564) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 76974471397388) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991998988336) (lf 7453367389375915655182) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1171471) (lf 8855148803294062952464) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 8043744273325080887326) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 88521021210650) (lf 14027432137) (lf 14027432137)) (node (lf 2089151) (lf 7305793441184017317910) (lf 2089151) (lf 2089151))) (node (node (lf 1252047979033116695) (lf 7379454317788934766616) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107757) (lf 9298276000423524368428) (lf 8389107757) (lf 8389107757)) (node (lf 12765570287955625001034) (lf 111061479817290) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3522845) (lf 130849266352178) (lf 3522845) (lf 3522845))) (node (node (lf 85837127537679366701088780) (lf 9150512885654113337368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459212463857246212) (lf 9150566957436944203852) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105561) (lf 909801897023062024) (lf 2105561) (lf 2105561)) (lf 3391821))) (node (node (node (lf 40134925950981) (lf 981891931620196380) (lf 40134925950981) (lf 40134925950981)) (node (lf 3959808045) (lf 7527046288075924013086) (lf 3959808045) (lf 3959808045)) (node (lf 990906280989769924) (lf 725164211931660302) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16913465524) (lf 675621315213967380) (lf 16913465524) (lf 16913465524))) (node (node (lf 927837191354310794) (lf 9371729694952907980816) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34638307680279) (lf 7822230227550390878248) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544200348022960848916) (lf 141298384650278) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3227907) (lf 84669643505690) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301641) (lf 6641611576436974796824) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341883) (lf 9150666020136072118318) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1157555961688080488) (lf 8389369933) (lf 8389369933)) (node (lf 3260715) (lf 1044946171204354122) (lf 3260715) (lf 3260715))) (node (node (lf 34636696870935) (lf 6641539521041959993372) (lf 34636696870935) (lf 34636696870935)) (node (lf 117661167575234) (lf 9150666044325327929434) (lf 117661167575234) (lf 117661167575234)) (node (lf 136905372803273) (lf 8559955859918876213260) (lf 136905372803273) (lf 136905372803273)) (lf 3539291))) (node (node (node (lf 109962438312073) (lf 1144026468625399884) (lf 109962438312073) (lf 109962438312073)) (node (lf 4228243471) (lf 6862999530218191224862) (lf 4228243471) (lf 4228243471)) (node (lf 100949364644900102929432590) (lf 693635715132768276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1693423836756508728) (lf 909808493555761172) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 7674638256168252833928) (lf 9372080975723843518480) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 9150485872852442087464) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 111061479538738) (lf 14564384967) (lf 14564384967)) (node (lf 3326217) (lf 91266713272358) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 7896017195049270280216) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 7896107283534492270646) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 6124985639985762959368) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 122606218043535) (lf 6862963500321660567580) (lf 122606218043535) (lf 122606218043535)) (node (lf 128106595147913) (lf 725162012505718792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441600868428) (lf 76971317280780) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3244397))) (node (node (node (lf 42334217805837) (lf 6715317483540607893520) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719377) (lf 7527172388865490616350) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 1157555956050935828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654889947322) (lf 909808495837659156) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 99516339658901) (lf 6715326495137909162008) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124059) (lf 8043618180232095678508) (lf 4094124059) (lf 4094124059)) (node (lf 14564384969) (lf 1157555959272161348) (lf 14564384969) (lf 14564384969)) (node (lf 3277079) (lf 909834881834975282) (lf 3277079) (lf 3277079))) (node (node (lf 102815008776339) (lf 7600959361861928157208) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105529) (lf 8855355999663247949896) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 747672310437429256) (lf 778321) (lf 778321)) (lf 3162439)) (node (node (lf 12081004712) (lf 7822257242551085383708) (lf 12081004712) (lf 12081004712)) (node (lf 181425459019851) (lf 141296371859464) (lf 181425459019851) (lf 181425459019851)) (node (lf 140203907735727) (lf 675618012786769934) (lf 140203907735727) (lf 140203907735727)) (lf 3252619)))) (node (node (node (node (lf 13020315786) (lf 3506559) (lf 13020315786) (lf 13020315786)) (node (lf 10920940896786848227336) (lf 6346436652957855711262) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 59928820162629) (lf 891801246301208588) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507191877809) (lf 891790797048430606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 43433863667727) (lf 6641602564839673528336) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 9371927861033094037534) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 1157532866709061658) (lf 14027399313) (lf 14027399313)) (node (lf 1056895) (lf 909809593604456470) (lf 1056895) (lf 1056895))) (node (node (lf 100615985504407) (lf 7895963151853741735960) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107357) (lf 7527172397661583638574) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 127550328815649) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490079) (lf 7453376426261984362564) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 8043744270026546003992) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561655931074) (lf 9298276018015710412876) (lf 116561655931074) (lf 116561655931074)) (node (lf 9445732885817342951584) (lf 1071931485487513608) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 927848736225869854) (lf 40134926082057) (lf 40134926082057)) (node (lf 19998916654) (lf 9297933719155262193694) (lf 19998916654) (lf 19998916654)) (node (lf 990904631520952460) (lf 882794047180668942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114800343) (lf 7305604288900155785236) (lf 17114800343) (lf 17114800343))) (node (node (lf 44531361898509) (lf 8043618164838932889616) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639143) (lf 7896026211044618059816) (lf 12416639143) (lf 12416639143)) (node (lf 14564368533) (lf 1157533967026012198) (lf 14564368533) (lf 14564368533)) (node (lf 3293443) (lf 8560172040397571784730) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107210772) (lf 7527055291976643887128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228243487) (lf 9372080992216517935150) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 127550597431378) (lf 3391789) (lf 3391789))) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 40136939708425) (lf 9372063014101892137072) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880520) (lf 675616915422625804) (lf 136355549880520) (lf 136355549880520)) (lf 3440993))) (node (node (node (lf 13624254603) (lf 5756068777307456864272) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 6863008537417445982238) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 88520618557460) (lf 122609439695047) (lf 122609439695047)) (node (lf 2040041) (lf 1071938082557018132) (lf 2040041) (lf 2040041))) (node (node (lf 84672462880915) (lf 6420169582758764707864) (lf 84672462880915) (lf 84672462880915)) (node (lf 12416639145) (lf 8855419032465845207080) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962077846) (lf 141302814277682) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326221) (lf 8781532975879558823974) (lf 3326221) (lf 3326221))) (node (node (lf 1270046982769180699) (lf 7600878297068635340824) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 96718788214909369626001440) (lf 7896107285733515526202) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 666607517144612872) (lf 6375989279) (lf 6375989279)) (lf 3375425)) (node (node (lf 8191210140627843104910) (lf 9371720694350722990108) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595131529) (lf 88519813251080) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 882782498282045452) (lf 1957999) (lf 1957999)) (lf 3211631))) (node (node (node (lf 95118293049483) (lf 7895909104260166680592) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288670225) (lf 8043681222930297585694) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 909815645481811990) (lf 5436465229) (lf 5436465229)) (node (lf 1711438235534327868) (lf 6125012669280108625942) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 810733705035423890) (lf 7600770210677578252312) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685107355) (lf 9298059827641410191404) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 1044943976006484038) (lf 16711885013) (lf 16711885013)) (node (lf 3473689) (lf 1071964470836232242) (lf 3473689) (lf 3473689))) (node (node (lf 8043492070650799079562) (lf 8855337958876459368472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445588753034933305504) (lf 9371873840927309676616) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 909801896485994504) (lf 729121) (lf 729121)) (lf 3293511)) (node (node (lf 1474732) (lf 9297996768450533867548) (lf 1474732) (lf 1474732)) (node (lf 120410282221707) (lf 1157503178955145228) (lf 120410282221707) (lf 120410282221707)) (node (lf 1144046262788374734) (lf 693632413443768334) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3449251)))) (node (node (node (node (lf 1409392645) (lf 981891930814890000) (lf 1409392645) (lf 1409392645)) (node (lf 15637749927) (lf 6862945487022662680606) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114897932) (lf 141296640081932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011328954544) (lf 1044913185855520782) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 96217938927759) (lf 7822194185559232315408) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622741) (lf 9298275992726942973982) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 84671053053978) (lf 6107603027) (lf 6107603027)) (node (lf 2105599) (lf 747682203894595610) (lf 2105599) (lf 2105599))) (node (node (lf 819742003801809042) (lf 9297915701458217795608) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 8043681231726390607918) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 10805411922) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 107759387951172) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 9150666008041444212760) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468220762757857351) (lf 9372026966613175435342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642313) (lf 8559928838321111941132) (lf 66528037642313) (lf 66528037642313)) (lf 3342675))) (node (node (node (lf 9740205152083657170948) (lf 927848737299611694) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879686285) (lf 6862972508620426952734) (lf 11879686285) (lf 11879686285)) (node (lf 44535523106831) (lf 88520216166414) (lf 44535523106831) (lf 44535523106831)) (node (lf 17047683286) (lf 693635713723482132) (lf 17047683286) (lf 17047683286))) (node (node (lf 82209907429036952849072136) (lf 7600977371862391160848) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282290327) (lf 7822257249148155150376) (lf 12282290327) (lf 12282290327)) (node (lf 14295802005) (lf 91268122820646) (lf 14295802005) (lf 14295802005)) (node (lf 3416479) (lf 1044919782925287450) (lf 3416479) (lf 3416479))) (node (node (lf 101715094462613) (lf 8043564126041450856472) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819325103) (lf 7896107282434980642868) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 630578720125583368) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 86441664369572614550798358) (lf 8855148809891132719132) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114912455614661) (lf 88520619204628) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621220008) (lf 7231817308207136849932) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539297))) (node (node (node (lf 909811796654784651) (lf 7526956208386795044880) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 131404458745999) (lf 7527109338470707314718) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 891801246838079508) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980467931) (lf 8560172037099036901396) (lf 16980467931) (lf 16980467931))) (node (node (lf 46731190542357) (lf 7600761203478323494936) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 9372080988917983051816) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 141303216980018) (lf 5973401625) (lf 5973401625)) (node (lf 3408145) (lf 909818389697478694) (lf 3408145) (lf 3408145))) (node (node (lf 87421711769739) (lf 9150404799263056248856) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564833) (lf 9371864826031473524794) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 8559964864919107715080) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 270365) (lf 9371729701549977747484) (lf 270365) (lf 270365)) (node (lf 8560262138234951729288) (lf 891801246032773128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438094895) (lf 1044912086343893004) (lf 69826438094895) (lf 69826438094895)) (lf 3342703))) (node (node (node (lf 112710479126669) (lf 6346391609265000529936) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 8043699237328807100446) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 141297311170582) (lf 5436448785) (lf 5436448785)) (node (lf 2089087) (lf 747680007018823702) (lf 2089087) (lf 2089087))) (node (node (lf 954862087519273109) (lf 8855148807692109463576) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124085) (lf 9150503889449974857772) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1071965573770756166) (lf 16711884953) (lf 16711884953)) (node (lf 3244315) (lf 108858899480626) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 7600977376260437671960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 1071931485487251464) (lf 1827025) (lf 1827025)) (lf 3539273)) (node (node (lf 161631833489447) (lf 9371846795140289593372) (lf 161631833489447) (lf 161631833489447)) (node (lf 8043708269824413548682) (lf 725162012774154252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712696787118) (lf 747675608972312590) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3187075)))) (node (node (node (node (lf 13745036271621) (lf 878300893584719896) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416524425) (lf 8043537107742221467678) (lf 12416524425) (lf 12416524425)) (node (lf 112713566560397) (lf 1157555955514064908) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582581) (lf 6124994653782087483412) (lf 16980582581) (lf 16980582581))) (node (node (lf 783713206245908618) (lf 6715398548333900709904) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482901) (lf 7379481348182792060968) (lf 1482901) (lf 1482901)) (node (lf 46734814781461) (lf 88521021685786) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 891797393312727066) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419851410) (lf 7527046284777389129752) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 9150503890549486485550) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 130850541650002) (lf 6241869853) (lf 6241869853)) (node (lf 3457321) (lf 1044943972181098566) (lf 3457321) (lf 3457321))) (node (node (lf 8117414157133615939724) (lf 9372080980121890029592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 179226167328839) (lf 9372081013107238862932) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361844068098120) (lf 7231790286609372577804) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 927851487487967304) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719375) (lf 8855220868584682405918) (lf 3288719375) (lf 3288719375)) (node (lf 61028197556239) (lf 141296774512654) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654621479094) (lf 7453232284685629177876) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 114908697059469) (lf 8043708236831480463376) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655833) (lf 7600959370658021179432) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 1071947981584711718) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 891803990382493734) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161576596) (lf 9371729699350954491928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292319) (lf 9372080995515052818484) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 639585917232857096) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 105014032031895) (lf 6420223628153316507676) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107132035271) (lf 725156514947497992) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 747674509460684812) (lf 68727060930637) (lf 68727060930637)) (lf 3309929))) (node (node (node (lf 24740957921293) (lf 9371630615761105649680) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176731410574) (lf 8855274911780210950174) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 141297176952852) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114554555) (lf 8560181044298291658772) (lf 17114554555) (lf 17114554555))) (node (node (lf 117108257235091) (lf 6198817661073102192664) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 9297942734051098345516) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 107762944720964) (lf 8120901705) (lf 8120901705)) (node (lf 3522833) (lf 91266713534502) (lf 3522833) (lf 3522833))) (node (node (lf 120407060603027) (lf 7600896311467144855576) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 7305604282303086018568) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 1319069) (lf 7896026204447548293148) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 141296371646472) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584177088541343790) (lf 666610813532012558) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3506545))) (node (node (node (lf 918820095555379338) (lf 7526983229984559317008) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 88520753250326) (lf 14027448525) (lf 14027448525)) (node (lf 14093889002892771967038) (lf 82468875419670) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 47832447049751) (lf 6420223625954293252120) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 9371900847131911159852) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 111059332120650) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391773) (lf 111057922768946) (lf 3391773) (lf 3391773))) (node (node (lf 51129237069845) (lf 7822347312344609701912) (lf 51129237069845) (lf 51129237069845)) (node (lf 46734412128261) (lf 9372062992111659581512) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810641) (lf 8560172030501967134728) (lf 1810641) (lf 1810641)) (lf 3260747)) (node (node (lf 100067236446375) (lf 8043735265026314502172) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679437) (lf 1157509776025010188) (lf 1679437) (lf 1679437)) (node (lf 62129856946225) (lf 78070828908558) (lf 62129856946225) (lf 62129856946225)) (lf 3416479))))) (node (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 9371927859933582409756) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 141296639819788) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991730552880) (lf 882783597793673230) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 25840603766799) (lf 9297870661063897497616) (lf 25840603766799) (lf 25840603766799)) (node (lf 3959857203) (lf 8855419026968287068190) (lf 3959857203) (lf 3959857203)) (node (lf 16174948557) (lf 84671052791834) (lf 16174948557) (lf 16174948557)) (node (lf 17114718399) (lf 882787995840184342) (lf 17114718399) (lf 17114718399))) (node (node (lf 87421443301523) (lf 7527028270378879615000) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955625000986) (lf 141300801044554) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3359007) (lf 127550597431346) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 9298086838244058185752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 9371927886321861476428) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 8560199052099731406856) (lf 1777825) (lf 1777825)) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 878297595452440606) (lf 22541666230281) (lf 22541666230281)) (node (lf 163831125229612) (lf 7600833264370896437278) (lf 163831125229612) (lf 163831125229612)) (node (lf 8117504253868195217548) (lf 747686058359308302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138555109834932) (lf 6125012668180596998164) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1187857) (lf 7896026197850478526480) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 7896017203845363302440) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429617172) (lf 882796797234806822) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3252619) (lf 1071941381091901466) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346057) (lf 6715398552731947221016) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309039) (lf 9298239972726016966702) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 130852689133676) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 111057922834506) (lf 3309867) (lf 3309867))) (node (node (lf 52228882915351) (lf 6862900449926877265948) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570228418) (lf 9372026973210245202010) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905372803241) (lf 666609717912698892) (lf 136905372803241) (lf 136905372803241)) (lf 3318163))) (node (node (node (lf 900812294652559497) (lf 1080983770423492698) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7449468943) (lf 7379508364282998194206) (lf 7449468943) (lf 7449468943)) (node (lf 114912858300559) (lf 1157509776561881108) (lf 114912858300559) (lf 114912858300559)) (node (lf 1693423836756377656) (lf 81369363791892) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10134659219) (lf 5829873772398985314328) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 9298059825442386935848) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 141300800766002) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 1071947978161668134) (lf 3178765) (lf 3178765))) (node (node (lf 50029859676187) (lf 6863008534118911098904) (lf 50029859676187) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 8043681236124437119030) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 666607514997129224) (lf 8523604055) (lf 8523604055)) (lf 3473723)) (node (node (lf 7010483411371519295630) (lf 7527046286976412385308) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128107132035269) (lf 725164211529007112) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639378441600868396) (lf 1044912086343630860) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3309933))) (node (node (node (lf 9887797121270329483268) (lf 6862891436130552741904) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288703017) (lf 7600959365160463040542) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 725164212468531222) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554170359994) (lf 1044916484390404116) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 117108525703317) (lf 6862900447727854010392) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341811) (lf 7527172396562072010796) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 909835987185123398) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 107757643006002) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 7822320290746845429784) (lf 120407194820755) (lf 120407194820755)) (node (lf 1450145) (lf 9150503904843137646664) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 747672312182259720) (lf 761945) (lf 761945)) (lf 3211591)) (node (node (lf 12081004712) (lf 8043618171436002656284) (lf 12081004712) (lf 12081004712)) (node (lf 120410416455883) (lf 1071945231127920648) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191861423) (lf 675618014934253582) (lf 132507191861423) (lf 132507191861423)) (lf 3375481)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 11879653543) (lf 6420223629252828135454) (lf 11879653543) (lf 11879653543)) (node (lf 59929625468997) (lf 1157533965281181708) (lf 59929625468997) (lf 59929625468997)) (node (lf 1153054011731804336) (lf 8560181040999756775438) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1216014783430656015) (lf 6862963493724590800912) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11363464596172608782356) (lf 9150666011339979096094) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948497) (lf 891801247240732698) (lf 16174948497) (lf 16174948497)) (node (lf 1056893) (lf 1044917583902031894) (lf 1056893) (lf 1056893))) (node (node (lf 118209782161559) (lf 8043537104443686584344) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091067) (lf 7600959373956556062766) (lf 16980091067) (lf 16980091067)) (node (lf 14967070875) (lf 127554154201170) (lf 14967070875) (lf 14967070875)) (node (lf 3522847) (lf 891820483862380612) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 9150548914451132366872) (lf 103914386186389) (lf 103914386186389)) (node (lf 116561924366530) (lf 9372062994310682837068) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925315) (lf 6124958620587021942796) (lf 1925315) (lf 1925315)) (lf 3195219))) (node (node (node (lf 9740061028098951421956) (lf 981891931754414110) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1417261) (lf 9371720695450234617886) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 891801246435426318) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114800311) (lf 7453178241490100633620) (lf 17114800311) (lf 17114800311))) (node (node (lf 26939175854089) (lf 7527172381168909221904) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 8043600163634562908200) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804037) (lf 909818394999078950) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 891797394118197274) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210760) (lf 7600842268271616311320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 7379517383576880857140) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 630578717978099720) (lf 16980353243) (lf 16980353243)) (node (lf 3440941) (lf 1071984262045827154) (lf 3440941) (lf 3440941))) (node (node (lf 34636696838159) (lf 7822131141761518780444) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259986953) (lf 9372081028500401651824) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355549880488) (lf 675616917167456268) (lf 136355549880488) (lf 136355549880488)) (lf 3473761))) (node (node (node (lf 10403045515) (lf 5829855753602429288464) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 7896026205547059920926) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 141297176690708) (lf 131405532717255) (lf 131405532717255)) (node (lf 2040025) (lf 7305793440084505690132) (lf 2040025) (lf 2040025))) (node (node (lf 1220629) (lf 6862891440528599253016) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 9150566937645734903848) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 10805411890) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7453376409769309945894) (lf 3211535) (lf 3211535))) (node (node (lf 1270064574955225115) (lf 7822239225953552613400) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564861) (lf 8043681238323460374586) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 666607518889443336) (lf 8523603999) (lf 8523603999)) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 7527055294175667142684) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 141296371384328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574799) (lf 891789697536802828) (lf 69826572574799) (lf 69826572574799)) (lf 3244399))) (node (node (node (lf 112710479093899) (lf 8043483056850111528976) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703057) (lf 9150485867354883948574) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 82468875280406) (lf 7583965263) (lf 7583965263)) (node (lf 14020102025498287898684) (lf 693636809342795798) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 954848893111279762) (lf 7822131139562495524888) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819325083) (lf 9371846803936382615596) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 1157552660871446598) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 909835981346619442) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539944263826) (lf 9150485864056349065240) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1614019) (lf 9150539933640156676168) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 74772294025224) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342663)) (node (node (lf 1368103) (lf 9371783744745506291740) (lf 1368103) (lf 1368103)) (node (lf 129206375243915) (lf 725160913262510092) (lf 129206375243915) (lf 129206375243915)) (node (lf 1144046262788374702) (lf 747675606824828942) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3473785)))) (node (node (node (node (lf 4630618117) (lf 878288798956634136) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 7379454321087469649950) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 88520082161676) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 78072574001166) (lf 679987) (lf 679987))) (node (node (lf 113810124972175) (lf 7895981161854204739600) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515701) (lf 9372080983420424912926) (lf 1515701) (lf 1515701)) (node (lf 6107619411) (lf 141297579606042) (lf 6107619411) (lf 6107619411)) (node (lf 2105597) (lf 7231871359099246788634) (lf 2105597) (lf 2105597))) (node (node (lf 963857191877664914) (lf 9371702677753190219800) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 8855337970971087274030) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 17247862866) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 1071964470836346948) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 9372026936926361485336) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468220762757857351) (lf 9372062995410194464846) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642281) (lf 5682263784414951669772) (lf 66528037642281) (lf 66528037642281)) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 900827140340645946) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992653) (lf 7379481342685233922078) (lf 12684992653) (lf 12684992653)) (node (lf 52232104534087) (lf 1044923633766301710) (lf 52232104534087) (lf 52232104534087)) (node (lf 17047683254) (lf 8781343814799604269076) (lf 17047683254) (lf 17047683254))) (node (node (lf 82209907429036952849055752) (lf 7896125277042280857616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855785096552431766) (lf 7896044225443127574568) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990910679573102740) (lf 141298384912422) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3449251) (lf 84669643767834) (lf 3449251) (lf 3449251))) (node (node (lf 119307280507029) (lf 8855220865286147522584) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819325087) (lf 8043681235024925491252) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 8559919828922833928200) (lf 16980353229) (lf 16980353229)) (lf 3195187)) (node (node (lf 86441664369572614550798350) (lf 9150296715071022415900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119310502125765) (lf 88521021857818) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958123) (lf 693631313932140556) (lf 1958123) (lf 1958123)) (lf 3178857))) (node (node (node (lf 1155085) (lf 7600743184681767469072) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 7822257243650597011486) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131406606491847) (lf 909815645347594260) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980467899) (lf 8781532965983954173972) (lf 16980467899) (lf 16980467899))) (node (node (lf 46732801155093) (lf 7895909108658213191704) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 7527055302971760164908) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 891820489163980868) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 8560199068592405823526) (lf 3440913) (lf 3440913))) (node (node (lf 102815008792731) (lf 9371765728147973521432) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105535) (lf 8043735281518988918842) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 675614718144200712) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 8560262142083443769480) (lf 1157533965012746248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648386740367253582) (lf 76973062373388) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3408241))) (node (node (node (lf 112711552868493) (lf 6420178585559972954128) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 8855355976573503766558) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 1044923634303172630) (lf 7583965257) (lf 7583965257)) (node (lf 1720445434923434078) (lf 882787994900512790) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 1237015) (lf 9150296712871999160344) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 9371864818334892130348) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1157555959406379078) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 1071965570347876402) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 8043699234030272217112) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9298239987019668127816) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567)) (lf 3162443)) (node (node (lf 161631833538599) (lf 7600977378459460927516) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634004080183119200394) (lf 1157507577001721868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 882783596854001678) (lf 1974385) (lf 1974385)) (lf 3219847)))) (node (node (node (node (lf 22541129293829) (lf 900827138058944536) (lf 22541129293829) (lf 22541129293829)) (node (lf 15637881001) (lf 9150341752166807830558) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 725160913396727822) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711852213) (lf 675621311321653268) (lf 16711852213) (lf 16711852213))) (node (node (lf 927828394321764490) (lf 7379481334988652527632) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1499191) (lf 9150368779262130241576) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1071945232335880218) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 909811792090644506) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 7600833261072361553944) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 8855364992568851546158) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 141303216980050) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 108858899578950) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615890572) (lf 6198817663272125448220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 9150666042126304673878) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098088) (lf 7305577262904345001996) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359067))) (node (node (node (lf 92369178460297) (lf 1080973874818842696) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228243495) (lf 9150368773764572102686) (lf 4228243495) (lf 4228243495)) (node (lf 52232104501263) (lf 1071945231530573838) (lf 52232104501263) (lf 52232104501263)) (node (lf 17047404726) (lf 747678907507195924) (lf 17047404726) (lf 17047404726))) (node (node (lf 114908697043081) (lf 8855419019271705673744) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 7822320299542938452008) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470487) (lf 1157555957258895398) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 909818389160411174) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576584) (lf 6715425574329711493144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 7379535399074901999670) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 7231763262812585050120) (lf 6376087639) (lf 6376087639)) (lf 3424565)) (node (node (lf 105014032031887) (lf 7379454319987958022172) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912455614601) (lf 1157502079175065608) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 882782497342373900) (lf 68727060930605) (lf 68727060930605)) (lf 3342697))) (node (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 9150422816960100646942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 1157552657516003348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772377275) (lf 891794097328144404) (lf 15772377275) (lf 15772377275))) (node (node (lf 99516339626131) (lf 6346391613663047041048) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 9371729710346070769708) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1044942876494856260) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 1071947978161930278) (lf 3277077) (lf 3277077))) (node (node (lf 102814874558603) (lf 7896044216647034552344) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105533) (lf 9371927876426256826426) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 693629114908885000) (lf 14966972575) (lf 14966972575)) (lf 3227973)) (node (node (lf 1319065) (lf 8043600157037493141532) (lf 1319065) (lf 1319065)) (node (lf 1486237360290627659) (lf 1044923633363648520) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1648386740299874350) (lf 666610815679496206) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539313))) (node (node (node (lf 918828891648401546) (lf 7600770206279531741200) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879653521) (lf 8855364983772758523934) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 141297311383574) (lf 14027448521) (lf 14027448521)) (node (lf 14093889002892771967038) (lf 1044917583901769750) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1252030385236410391) (lf 6641584554839210524696) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074909) (lf 9371927868729675431980) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 141300800831562) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 1071967769371164722) (lf 3440925) (lf 3440925))) (node (node (lf 33537051025421) (lf 7896134288639582126104) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463857270853) (lf 9372081006510169096264) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 8781532959386884407304) (lf 2105565) (lf 2105565)) (lf 3293515)) (node (node (lf 11678318759) (lf 9371900838335818137628) (lf 11678318759) (lf 11678318759)) (node (lf 44535388921925) (lf 747686058225090572) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 1044913185855258638) (lf 62129722695761) (lf 62129722695761)) (lf 3441021))))) (node (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 9372026939125384740892) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625469003) (lf 882794047046451212) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279994892218925104) (lf 8560172033800502018062) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 43432789811215) (lf 9371657637358869921808) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959873587) (lf 9150566932148176764958) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 882794047985975322) (lf 14027432081) (lf 14027432081)) (node (lf 17114718399) (lf 891795195094941718) (lf 17114718399) (lf 17114718399))) (node (node (lf 100615582834835) (lf 7600815246673852039192) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107381) (lf 7379508373079091216430) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287955624935450) (lf 1071967772794011722) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3408159) (lf 1071984262045827122) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280076) (lf 9371873814539030609944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954875284611965122) (lf 9150666036628746534988) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105553) (lf 1044909887320637448) (lf 2105553) (lf 2105553)) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 878304192522305566) (lf 40133852274697) (lf 40133852274697)) (node (lf 19998818348) (lf 8043555122140730982430) (lf 19998818348) (lf 19998818348)) (node (lf 936861435992506508) (lf 1157516373229092878) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16644735156) (lf 693635709831168020) (lf 16644735156) (lf 16644735156))) (node (node (lf 9346855575561) (lf 7527109330774125920272) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307581975) (lf 8043591156435308150824) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368581) (lf 1157532867514368038) (lf 14564368581) (lf 14564368581)) (node (lf 3260675) (lf 7305793443383040573466) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 6862972505321892069400) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309023) (lf 9372026949020989390894) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 141303216980076) (lf 8389369885) (lf 8389369885)) (node (lf 3326251) (lf 1071967769371230282) (lf 3326251) (lf 3326251))) (node (node (lf 34636696870927) (lf 7379409283991684235292) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 9372081016405773746266) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 8781316788803793485836) (lf 132506789159081) (lf 132506789159081)) (lf 3375457))) (node (node (node (lf 9597722763) (lf 1144046259834699888) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 7600869293167915466782) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 747686058761961492) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070709319761976) (lf 1044916484390141972) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10403094675) (lf 6198808653873847435288) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 9371846801737359360040) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 10805198898) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 7453367402570055188518) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 7379517368183718068248) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 9150485880549023481910) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 7231790284410349322248) (lf 6376054815) (lf 6376054815)) (lf 3506491)) (node (node (lf 8191075032088930599054) (lf 7600833263271384809500) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455598217) (lf 747686057956655112) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639371844329504812) (lf 76973062111244) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3342701))) (node (node (node (lf 9887797121271134789636) (lf 7526974222785304559632) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288702993) (lf 7822320294045380313118) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 88520752775190) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139653681987770) (lf 81371108884500) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 117110136316053) (lf 7379409281792660979736) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840795) (lf 8855337969871575646252) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 1157536168196784198) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 1044942872669356082) (lf 3408153) (lf 3408153))) (node (node (lf 120407194820747) (lf 7896107267041817853976) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105521) (lf 9371864833728054919240) (lf 2105521) (lf 2105521)) (node (lf 1056861) (lf 882780298319118344) (lf 1056861) (lf 1056861)) (lf 3227975)) (node (node (lf 1409192) (lf 8855274910680699322396) (lf 1409192) (lf 1409192)) (node (lf 129206509478091) (lf 1157555955245629448) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411798191) (lf 8559964868217642598414) (lf 131407411798191) (lf 131407411798191)) (lf 3408249)))) (node (node (node (node (lf 1409359877) (lf 878288798419763216) (lf 1409359877) (lf 1409359877)) (node (lf 12416524455) (lf 6641584558137745408030) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 909815644810723340) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153054011731607728) (lf 909805195557945358) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1216014783430770703) (lf 7527046280379342618640) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1387141674136125460) (lf 9298239963929923944478) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 50033618231379) (lf 909815645750247450) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056889) (lf 82470620512278) (lf 1056889) (lf 1056889))) (node (node (lf 118208171532435) (lf 8855193843688383250456) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 7822320302841473335342) (lf 12685058221) (lf 12685058221)) (node (lf 14698504347) (lf 127552006717522) (lf 14698504347) (lf 14698504347)) (node (lf 3162407) (lf 909834882371895364) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 9371909843336049639448) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 1917122) (lf 639588116256112652) (lf 1917122) (lf 1917122)) (lf 3227987))) (node (node (node (lf 9740205143287027277828) (lf 1080971123556745246) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315234829) (lf 6641611579735509680158) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 1157533965415399438) (lf 1695823) (lf 1695823)) (node (lf 16711868599) (lf 693635711978651668) (lf 16711868599) (lf 16711868599))) (node (node (lf 44531361898505) (lf 7600959357463881646096) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292327) (lf 9371765736944066543656) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 91264968343585) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 8560181047596826542106) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107194376) (lf 7822203197156533583896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 8043618184630142189620) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 7231754255613330292744) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 130849266565202) (lf 3457325) (lf 3457325))) (node (node (lf 52228882882575) (lf 7895918118056491204636) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729259970569) (lf 9372081032898448162936) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033337000) (lf 6125012663782550487052) (lf 131957033337000) (lf 131957033337000)) (lf 3490145))) (node (node (node (lf 13624270987) (lf 6346364587667236257808) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 8043600158137004769310) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 882794047583322132) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039993) (lf 7453367392674450538516) (lf 2039993) (lf 2039993))) (node (node (lf 15944596496389) (lf 7379400274593406222360) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622839) (lf 9372026945722454507560) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 17247862834) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 891803991187963942) (lf 3244303) (lf 3244303))) (node (node (lf 1270064576834289691) (lf 7896026202248525037592) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564857) (lf 9150485882748046737466) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 675614714251886600) (lf 14967070935) (lf 14967070935)) (lf 3440961)) (node (node (lf 1318945) (lf 7600842270470639566876) (lf 1318945) (lf 1318945)) (node (lf 7969930299079227113608) (lf 882794046778015752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574767) (lf 8560181039900245147660) (lf 69826572574767) (lf 69826572574767)) (lf 3285391))) (node (node (node (lf 112711552835723) (lf 9297861653864642740240) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 9298059819944828796958) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 88520753037334) (lf 5436465169) (lf 5436465169)) (node (lf 2072797) (lf 693636811490279446) (lf 2072797) (lf 2072797))) (node (node (lf 954862087250813074) (lf 7895918115857467949080) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104466222637210) (lf 7600977387255553949740) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885001) (lf 108862456561734) (lf 16711885001) (lf 16711885001)) (node (lf 3522841) (lf 108857154650162) (lf 3522841) (lf 3522841))) (node (node (lf 8043618172539944263818) (lf 9298059816646293913624) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630403) (lf 9150548940839411433544) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 1044909887320375304) (lf 1827037) (lf 1827037)) (lf 3457353)) (node (node (lf 1324087980348211239) (lf 8043681221830785957916) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129207314800843) (lf 666609719321985036) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913600174) (lf 7231871352502177021966) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3506553)))) (node (node (node (node (lf 4630683653) (lf 878294296514854936) (lf 4630683653) (lf 4630683653)) (node (lf 11879653513) (lf 7527028273677414498334) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 141296640294924) (lf 114912724082829) (lf 114912724082829)) (node (lf 24830951474) (lf 1071934784022396942) (lf 24830951474) (lf 24830951474))) (node (node (lf 113811198697611) (lf 8043555114444149587984) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058197) (lf 6641611585233067819048) (lf 12685058197) (lf 12685058197)) (node (lf 1522266157846528083) (lf 1044923634571608090) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2105593) (lf 747682206042079258) (lf 2105593) (lf 2105593))) (node (node (lf 963870386017198226) (lf 6420241640352802766872) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 9150485876150976970798) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 130849266352161) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 909835981883523142) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 9298275989428408090648) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 179225630408775) (lf 9372081009808703979598) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129453998121) (lf 6124985642184786214924) (lf 62129453998121) (lf 62129453998121)) (lf 3424597))) (node (node (node (lf 110511187435657) (lf 981891933633462330) (lf 110511187435657) (lf 110511187435657)) (node (lf 103365905588364) (lf 7600842271570151194654) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 1157552657113350158) (lf 61028197556295) (lf 61028197556295)) (node (lf 139654621479094) (lf 747678905359712276) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 79724190736521) (lf 8043699229632225706000) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 8043618178033072422952) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1157552658723962918) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 1071941381092163610) (lf 3482023) (lf 3482023))) (node (node (lf 6789122479188201341064) (lf 9150368770466037219352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325179) (lf 9371864822732938641460) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 630578721870413832) (lf 14832738461) (lf 14832738461)) (lf 3227955)) (node (node (lf 86441664369572614550765582) (lf 9297870667660967264284) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128106595147973) (lf 91270270689318) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 747674507313201164) (lf 16040943819) (lf 16040943819)) (lf 3211625))) (node (node (node (lf 15944059559941) (lf 7895891089861657165840) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176731410598) (lf 7896044219945569435678) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439662223) (lf 1157536164841340948) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980336827) (lf 7453376399873705295892) (lf 16980336827) (lf 16980336827))) (node (node (lf 10182981059645284720644) (lf 8043483061248158040088) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416524441) (lf 7600842279266732589100) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 1157533969039278148) (lf 8120901717) (lf 8120901717)) (node (lf 3457297) (lf 8781559997477323096102) (lf 3457297) (lf 3457297))) (node (node (lf 120407194837147) (lf 7379535382582227583000) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 8855419042361449857082) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 8781325793804024987656) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 270353) (lf 8043591149838238384156) (lf 270353) (lf 270353)) (node (lf 8560262142083443753096) (lf 909815644542287880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1648386740367253550) (lf 1071933684510769164) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 6862900443329807499280) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 9150503881753393463326) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 1044917585579933718) (lf 5436416017) (lf 5436416017)) (node (lf 1720445434923434046) (lf 891795194289471510) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 30238650343447) (lf 9297870665461944008728) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 8855364991469339918380) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 111056177938465) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293467) (lf 111056177938482) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 9150503878454858579992) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336097181701) (lf 9372026963314640552008) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826977) (lf 7453367386077380771848) (lf 1826977) (lf 1826977)) (lf 3195211)) (node (node (lf 100617059377319) (lf 8043699236229295472668) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 725164211797442572) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946281) (lf 891790796242960398) (lf 62129856946281) (lf 62129856946281)) (lf 3375485)))) (node (node (node (node (lf 40133315338245) (lf 878288799225069596) (lf 40133315338245) (lf 40133315338245)) (node (lf 15637749897) (lf 6862963501421172195358) (lf 15637749897) (lf 15637749897)) (node (lf 114912724033677) (lf 725162012908371982) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980287669) (lf 675621313469136916) (lf 16980287669) (lf 16980287669))) (node (node (lf 927837190414786698) (lf 7527055287578597376016) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 31339772796951) (lf 7379508369780556333096) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762089264516544363790356) (lf 1157555956453589018) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195139) (lf 84667898675226) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 8043555118842196099096) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 9150512897748741242926) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 141302814310504) (lf 8389369941) (lf 8389369941)) (node (lf 3195179) (lf 1071965570347974726) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 1302559) (lf 1302559)) (node (lf 963883583378350274) (lf 9372026971011221946454) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1621357445551554600) (lf 7453151215494289850380) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391835))) (node (node (node (lf 109961364504713) (lf 1144024269602144328) (lf 109961364504713) (lf 109961364504713)) (node (lf 3154436111) (lf 9297942726354516951070) (lf 3154436111) (lf 3154436111)) (node (lf 61028197523471) (lf 1157555955648282638) (lf 61028197523471) (lf 61028197523471)) (node (lf 2039929) (lf 882786895388885012) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850316) (lf 9371927853336512643088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 7896107275837910876200) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 107762944606258) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 91264968441894) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161560200) (lf 7379508360984463310872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819226783) (lf 8043618185729653817398) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 639585919380340744) (lf 8523604059) (lf 8523604059)) (lf 3359031)) (node (node (lf 122606218076303) (lf 7600815248872875294748) (lf 122606218076303) (lf 122606218076303)) (node (lf 128107668906183) (lf 725157614459142152) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 891789696731332620) (lf 62129722466349) (lf 62129722466349)) (lf 3178861))) (node (node (node (lf 42334217707533) (lf 6346382602065745772560) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 9297996769550045495326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191291231262545068174) (lf 141297177165844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654890078426) (lf 909808494092828692) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 117108525670547) (lf 6420178589958019465240) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124083) (lf 9371756731943835041836) (lf 4094124083) (lf 4094124083)) (node (lf 8120901657) (lf 1157552660737228868) (lf 8120901657) (lf 8120901657)) (node (lf 3211543) (lf 1071947978162143270) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603019) (lf 8043618169236979400728) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515697) (lf 9372026955618059157562) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 8559982879317617229832) (lf 17114587295) (lf 17114587295)) (lf 3293509)) (node (node (lf 1319057) (lf 7379535384781250838556) (lf 1319057) (lf 1319057)) (node (lf 181424653697099) (lf 1157552656710696968) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507192090799) (lf 8559955861018387841038) (lf 132507192090799) (lf 132507192090799)) (lf 3359091))) (node (node (node (lf 918828892453707914) (lf 7895918111459421437968) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686377) (lf 9298086841542593069086) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1071945232067444758) (lf 16174948559) (lf 16174948559)) (node (lf 2089199) (lf 82470620250134) (lf 2089199) (lf 2089199))) (node (node (lf 1252047977422454807) (lf 6715371531134182948888) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107765) (lf 9150666019036560490540) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 1044946175029739594) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473693) (lf 127550328815666) (lf 3473693) (lf 3473693))) (node (node (lf 51129237069837) (lf 8043708241229526974488) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459208065542299652) (lf 9150512914241415659596) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810593) (lf 891787498513547272) (lf 1810593) (lf 1810593)) (lf 3342667)) (node (node (lf 12215189671) (lf 8855419025868775440412) (lf 12215189671) (lf 12215189671)) (node (lf 59928820162635) (lf 1157516373094875148) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722695729) (lf 78072573739022) (lf 62129722695729) (lf 62129722695729)) (lf 3473789))))) (node (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 9372080982320913285148) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1157532865769537548) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192074417) (lf 8781532962685419290638) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 43433863553039) (lf 6420241635954756255760) (lf 43433863553039) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 9298140884738121613342) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948553) (lf 882790198017556506) (lf 16174948553) (lf 16174948553)) (node (lf 2105473) (lf 8560181045397803286550) (lf 2105473) (lf 2105473))) (node (node (lf 118207768879251) (lf 7822176175558769311768) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 7600878309163263246382) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 1157555959674814538) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473695) (lf 130849266565170) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736230924) (lf 7896161310237346398232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112163609419970) (lf 9372026965513663807564) (lf 112163609419970) (lf 112163609419970)) (node (lf 1712289) (lf 74774039117832) (lf 1712289) (lf 1712289)) (lf 3457359))) (node (node (node (lf 40134926016521) (lf 900827138461597726) (lf 40134926016521) (lf 40134926016521)) (node (lf 19998916652) (lf 8855211861385427648542) (lf 19998916652) (lf 19998916652)) (node (lf 990906280989769868) (lf 88520215904270) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16913170612) (lf 7231817312605183361044) (lf 16913170612) (lf 16913170612))) (node (node (lf 26939175854093) (lf 7600896307069098344464) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437260579666835947542) (lf 7822239234749645635624) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 119311307415701) (lf 891803996489564198) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 882790194863439898) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846101) (lf 7379481339386699038744) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341879) (lf 9372062977818008420398) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 8781695125257353756746) (lf 3375405) (lf 3375405))) (node (node (lf 52228882915343) (lf 7526983236581629083676) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259987013) (lf 9298276037806919712880) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 675616913275142156) (lf 136904835670185) (lf 136904835670185)) (lf 3408225))) (node (node (node (lf 10403029131) (lf 1144052856904466556) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 8043591150937750011934) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1157516373631746068) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872528070709319761976) (lf 81371108622356) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10403111059) (lf 6346382606463792283672) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 9371864816135868874792) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 127554154201138) (lf 14430036119) (lf 14430036119)) (node (lf 3293453) (lf 882796791933206566) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 7527091320773662916632) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056829) (lf 7822320309438543102010) (lf 1056829) (lf 1056829)) (node (lf 8523604047) (lf 7305577260705321746440) (lf 8523604047) (lf 8523604047)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 8043555121041219354652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502109321) (lf 1157516372826439688) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441399271468) (lf 1071933684510507020) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3162479))) (node (node (node (lf 95117487743115) (lf 7600761199080276983824) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703085) (lf 7896107270340352737310) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 141297310908438) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 1071938082557280276) (lf 2072701) (lf 2072701))) (node (node (lf 117110136348821) (lf 7526983234382605828120) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455804051482) (lf 9150485875051465343020) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368585) (lf 108862456348742) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 107759387836466) (lf 3424537) (lf 3424537))) (node (node (lf 6862900449933387776138) (lf 8043681219631762702360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105505) (lf 8855365006862502707272) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 891787497708077064) (lf 1056857) (lf 1056857)) (lf 3260743)) (node (node (lf 1474728) (lf 9150422815860589019164) (lf 1474728) (lf 1474728)) (node (lf 113813212455051) (lf 725157614727577612) (lf 113813212455051) (lf 113813212455051)) (node (lf 140203773255855) (lf 693632411296284686) (lf 140203773255855) (lf 140203773255855)) (lf 3424633)))) (node (node (node (node (lf 4630585349) (lf 900827137522073616) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 6715371534432717832222) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 88520081948684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9445818464106941382832) (lf 8560199055398266290190) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113809185431691) (lf 7600833256674315042832) (lf 113809185431691) (lf 113809185431691)) (node (lf 1387141674337476628) (lf 9372026940224896368670) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5839167571) (lf 88521021472794) (lf 5839167571) (lf 5839167571)) (node (lf 1056881) (lf 1071939182068908054) (lf 1056881) (lf 1056881))) (node (node (lf 118209782145171) (lf 9150341748868272947224) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 7896107279136445759534) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 141302814277714) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 1044942872669470788) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 9371927857734559154200) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 9150666037728258162766) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 639588118403596300) (lf 1908841) (lf 1908841)) (lf 3277139))) (node (node (node (lf 9740205152083120300036) (lf 900827139535339566) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11068532865974057410572) (lf 6715398556030482104350) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535523139655) (lf 909815644944941070) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114521783) (lf 8559982885914686996500) (lf 17114521783) (lf 17114521783))) (node (node (lf 82209907429036952849072140) (lf 9150485859658302554128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292311) (lf 7379535391378320605224) (lf 12819292311) (lf 12819292311)) (node (lf 14832803989) (lf 91270270304294) (lf 14832803989) (lf 14832803989)) (node (lf 3350935) (lf 909811792627712026) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 7895990173451506008088) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325111) (lf 7822320306140008218676) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 7305541231908302716936) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 1071984262045859944) (lf 3506477) (lf 3506477))) (node (node (lf 86441664234464075638292494) (lf 8043492070646436053020) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 99135754527527676485861384) (lf 88520216551438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355079848104) (lf 693631311784656908) (lf 136355079848104) (lf 136355079848104)) (lf 3514795))) (node (node (node (lf 13624369291) (lf 6420151563962208682000) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 7379535385880762466334) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 1157532866306408468) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114833131) (lf 882786896328556564) (lf 17114833131) (lf 17114833131))) (node (node (lf 29139004497941) (lf 7526974227183351070744) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 9372062974519473537064) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 130852689133618) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 8781541983078813581350) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 8043600154838469885976) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564849) (lf 8043699252721969889338) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 675614716399370248) (lf 14967070927) (lf 14967070927)) (lf 3473729)) (node (node (lf 270367) (lf 8043564128240474112028) (lf 270367) (lf 270367)) (node (lf 8560226109437932765320) (lf 1157532865501102088) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856700463) (lf 909804096046317580) (lf 62129856700463) (lf 62129856700463)) (lf 3309935))) (node (node (node (lf 95118293082253) (lf 9371648630159615164432) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 7600977379558972555294) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 82472029798422) (lf 7583965261) (lf 7583965261)) (node (lf 2072765) (lf 747680004871340054) (lf 2072765) (lf 2072765))) (node (node (lf 954862087519248530) (lf 8043492068447412797464) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548349) (lf 8043699245025388494892) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 141300532609094) (lf 14564270233) (lf 14564270233)) (node (lf 3195163) (lf 1044943972181000242) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 9371846792941266337816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 8855419050058031251528) (lf 1663171) (lf 1663171)) (node (lf 1827033) (lf 74774038855688) (lf 1827033) (lf 1827033)) (lf 3490121)) (node (node (lf 161631296618535) (lf 9150485866255372320796) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410416439435) (lf 1157506477490077708) (lf 120410416439435) (lf 120410416439435)) (node (lf 1144046262788145326) (lf 7453232281387094294542) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3539321)))) (node (node (node (node (lf 1122313) (lf 878297595049787416) (lf 1122313) (lf 1122313)) (node (lf 15637815465) (lf 7822176178857304195102) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849541) (lf 1071945231396356108) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980582613) (lf 8781695092272004923406) (lf 16980582613) (lf 16980582613))) (node (node (lf 113811198828687) (lf 9371720687753653223440) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548469) (lf 6715398561528040243240) (lf 1548469) (lf 1548469)) (node (lf 1744981) (lf 1157552657918656538) (lf 1744981) (lf 1744981)) (node (lf 2105585) (lf 882790193923768346) (lf 2105585) (lf 2105585))) (node (node (lf 963870386419859607) (lf 7379472332187444281368) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 8855355985369596788782) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 130852689133650) (lf 8389369947) (lf 8389369947)) (node (lf 3326247) (lf 8560199086184591867974) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939732) (lf 9372062965723380514840) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 179226167279687) (lf 9372026969911710318676) (lf 179226167279687) (lf 179226167279687)) (node (lf 66527500509225) (lf 666609714020384780) (lf 66527500509225) (lf 66527500509225)) (lf 3539285))) (node (node (node (lf 110512261177481) (lf 918844288233209928) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 8043564129339985739806) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 88520216379406) (lf 43435743043599) (lf 43435743043599)) (node (lf 16644751542) (lf 7231871355800711905300) (lf 16644751542) (lf 16644751542))) (node (node (lf 97316511015053) (lf 9371864802941729341456) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655861) (lf 7527172394363048755240) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 141298385125414) (lf 48934106587159) (lf 48934106587159)) (node (lf 3514795) (lf 882796790993535014) (lf 3514795) (lf 3514795))) (node (node (lf 7969714099905612644488) (lf 9297942723055982067736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292335) (lf 9372026952319524274228) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 5534662808028219293704) (lf 16980353181) (lf 16980353181)) (lf 3277107)) (node (node (lf 87421577519247) (lf 9371657643955939688476) (lf 87421577519247) (lf 87421577519247)) (node (lf 110514274869385) (lf 17247862817) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925323) (lf 7231871351402665394188) (lf 1925323) (lf 1925323)) (lf 3228009))) (node (node (node (lf 42332338626565) (lf 8043465042451602014224) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071953480082833550) (lf 8043618172535514284062) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532684431) (lf 88520618819604) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114685659) (lf 891794095583313940) (lf 17114685659) (lf 17114685659))) (node (node (lf 99516071190675) (lf 9371648634557661675544) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622825) (lf 8855220876281263800364) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 909834885526011972) (lf 5973385241) (lf 5973385241)) (node (lf 3490065) (lf 1044926379995054118) (lf 3490065) (lf 3490065))) (node (node (lf 102814874558611) (lf 7527109335172172431384) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548465) (lf 9150566947541339553850) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 693629112761401352) (lf 14967038111) (lf 14967038111)) (lf 3178821)) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 88519813513224) (lf 1663051) (lf 1663051)) (node (lf 1648379043718479918) (lf 1044912086612508684) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3482023))) (node (node (node (lf 774704907479523466) (lf 7379409277394614468624) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686289) (lf 9371864810638310735902) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 1157552657650221078) (lf 7583965201) (lf 7583965201)) (node (lf 1720445434923302974) (lf 909809593067388950) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 47830836387863) (lf 9371657641756916432920) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 9371873825534146887724) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 111061479604298) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 1044946171204288562) (lf 3375389) (lf 3375389))) (node (node (lf 33537051025429) (lf 9371864807339775852568) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734143692805) (lf 9298276015816687157320) (lf 46734143692805) (lf 46734143692805)) (node (lf 1810649) (lf 882780299258789896) (lf 1810649) (lf 1810649)) (lf 3244363)) (node (node (lf 100067236446375) (lf 9371864809538799108124) (lf 100067236446375) (lf 100067236446375)) (node (lf 8634058124478159274122) (lf 693631317086257164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946257) (lf 909805195020877838) (lf 62129856946257) (lf 62129856946257)) (lf 3391869)))) (node (node (node (node (lf 40133852209157) (lf 878304192388087836) (lf 40133852209157) (lf 40133852209157)) (node (lf 8560118009301034123400) (lf 7379472335485979164702) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793800333) (lf 1157507577135939598) (lf 121509793800333) (lf 121509793800333)) (node (lf 16913465556) (lf 8559964871516177481748) (lf 16913465556) (lf 16913465556))) (node (node (lf 927837191354318991) (lf 7600842263873569800208) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772698647) (lf 7600869298665473605672) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200349672429731860) (lf 91270270042150) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3219847) (lf 1044919782925025306) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 9371720692151699734552) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341791) (lf 9298086850338686091310) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1071984265468428392) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 8781695123058330501190) (lf 3244331) (lf 3244331))) (node (node (lf 17044242358287) (lf 6420178592157042720796) (lf 17044242358287) (lf 17044242358287)) (node (lf 113263121064130) (lf 9372081014206750490710) (lf 113263121064130) (lf 113263121064130)) (node (lf 1621361843598065704) (lf 666609716167868428) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490139))) (node (node (node (lf 109962438246537) (lf 927853686511222860) (lf 109962438246537) (lf 109962438246537)) (node (lf 7449468967) (lf 9371729702649489375262) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644900102929465414) (lf 725164212334313492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1693423836756508760) (lf 891794094777843732) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 7674638256168252850312) (lf 9372026932528314974224) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 8043681228427855724584) (lf 8120639541) (lf 8120639541)) (node (lf 12617996333166656897046) (lf 108862456250418) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3211529) (lf 1044926379994791974) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 7600869289869380583448) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 7822320307239519846454) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 8559928836122088685576) (lf 6376087583) (lf 6376087583)) (lf 3359035)) (node (node (lf 105014031999119) (lf 8043537106642709839900) (lf 105014031999119) (lf 105014031999119)) (node (lf 119310502125705) (lf 725160912994074632) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 909804095509250060) (lf 68726792233005) (lf 68726792233005)) (lf 3195245))) (node (node (node (lf 42333143932933) (lf 6420169578360718196752) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719405) (lf 9371783745845017919518) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 1071945231933227028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139654890078394) (lf 8560199058696801173524) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 117110136283283) (lf 6641539518842936737816) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064487963) (lf 7527109346167288709164) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 141300398391364) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 891820483057057842) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 7527172385566955733016) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 9372080998813587701818) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 747672308289945608) (lf 778333) (lf 778333)) (lf 3342661)) (node (node (lf 12148121769) (lf 7527109337371195686940) (lf 12148121769) (lf 12148121769)) (node (lf 181425459003467) (lf 88519813726216) (lf 181425459003467) (lf 181425459003467)) (node (lf 140203907735759) (lf 666610817424326670) (lf 140203907735759) (lf 140203907735759)) (lf 3424627))) (node (node (node (lf 918828892453732493) (lf 8043492064049366286352) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686353) (lf 8043735266125826129950) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 747686059164614682) (lf 14027448465) (lf 14027448465)) (node (lf 2089183) (lf 1071939182068645910) (lf 2089183) (lf 2089183))) (node (node (lf 1252047979033067543) (lf 6862945483724127797272) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094009373) (lf 9372026947921477763116) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 1157552661139882058) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 7248429106) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 8855364980474223640600) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463588810756) (lf 9150548943038434689100) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1777873) (lf 8560181037701221892104) (lf 1777873) (lf 1777873)) (lf 3375437)) (node (node (lf 12215238823) (lf 9150566931048665137180) (lf 12215238823) (lf 12215238823)) (node (lf 51132458688581) (lf 88520081686540) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722499121) (lf 1071934784022134798) (lf 62129722499121) (lf 62129722499121)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p32422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc0cf813f01e6006400d8081002e07dc0ef8721155e04d446c81c50666154447f8145121507de00681f71fb608c4119829f033e04fc079801d00320754040800b002e255c17a81451fde0d4409a8ff31fea105429181870df61acc39d82e512e60a3446f497386720cf40ff441591ce10544b94ff584560fe403683df1fca1dec35587230eea1a7c3b182e5044a38fc04383949fe70b9471a4fef85ca3124625836892af08cc09f801901560754040800d0016005c7f6831906a204d47f7895711c6239c46f832f066a148c17d88e111ee061c15b86891fe31bfc1a486b70ea1255e1a881c5066615442ad895712ba0f644ac4fef802e020400c813f04663fb4115800d001e0fe40368fef1fc63dcc21684391ca616cc12686830be13fbe006800f1fc638da7f6c2ed1fd2070c09a88e29fd3075c0ed88e2988f311462383689fb705cc7ed8fe7852203a47eec2d503cd2446488813b15852abe39081c306d223642c08fd08e43075c0ed88d88dc31a0c2f544158aa207120fbc22b02e6067c051800d001e10540fb8721009201e420c86e11c791c8672086e185ca0534390822683ef08c4119829f02e6067c09f80f3003a006400d8081002e2abc37080491fce3f847ee8fd51fd2077c0fb833d08351b8600b80810036006400e80f3027e067c0b98233155e08c47f686e11fbb3f747ea8fe903be0ce420d4fed814605cc03c80170102006c00c801d01e604fc0cf8233155e0a7c00784191fd63f847edc01701e605cc7ed4feb85ca3ada370c0170102006c00c801d01e604fc0cf817304662abc14f8fe71fc20a7c00b80810036006400e80f3027e067c0b98233155e3f9c7ea81df03f91a9e37086a70ece0e5a7f4c2e5198633041b44fe785ca3aea20ac231046608ac14f8173033e04fc079801d0032006c040800d002e051420a8049155e38e4113871d0d3e1b7407e80fb096a0a6c7e6c63b03fe0cfc33e8258955f3f34557834d06be0a440e180e905aa28427e6c2ed1f9a0d347ea81df0837284c09d88d8882b105420d4fdd85220b2c0744f09865e0bb220dc41b19af0dbc280c5b70b19106e007800d1fc6393220ac0a302e601e40a284f3046604fc079801d0032006c00b850106de106c20a85b707ee3f74557866506be0d84148855901de12a42c445018a320514115819f003202b40ea800f1fc6335c113871d0d3e1b7407e853b0a023c247f2c36d00113f8e1b58008955f3f540ef88ff02762aba7f0c2911fbf08340f34fdd85da0d347edc2991fab03a47ea80ee9fb328cc09d88dc9faf0b547ea47218de61f343904fd589d63f427b9c3dd1ee6089a7e9c20b06d104ee0ed84ef02753f460ed813a9f9f10dc7854fcd83ae0ccc0e146cb8d961fcc3ba4fcb9e761dd225dc7e10d9912de25d84b70ad53f261ca8fc78ec61a7c3ba83dc9f8b19f431d4fc38cfa17c27e0c8050e7d3efe2d9858c9f7b0f642074fbb8b6617a233dc6890a8e19ea7dcc6890cf53ede34585250692061c3a58fb58ff21be27d9c68f0c060d243ea87d70e9d1f4e3fc87d28a0312f425c85010ad61e6c40287a498031c6c3dec7f10f791f767b983de853f0a7c00d8789847a1a6e7bb843f8e3a0892152c2250e361a6c3de85c6853f006c00c819f047a3ebc152829f054605cc05581d501460034005822b05fe10fc0c386f90dfa1ac435a874b0e5a0d24117868b0d1e300403f83f90b821ef434d870d03dd1c4e34d87bd0b81159614c81e8887f067c00c801b047a3ebc14d82a3053e0a9438980fd05fe002c0ea80ab045602b4051855f0aca0d243a4874b0d761ac43ee88030e5208bc0f7870f0e221a7c35187750d9a1f2c0468677087e12f430a443f8a32148c1ef84b502e60034007800b087e17542fa87891b86192431b478980ee000c0248e411dc20a6425880ee8e2708f400d86e10d4e1c4c0f7443f8abe1594291834907be1d4c21f86b90f113ec639c873b0d621acc3a586fb069215940c34faf83da03ec3898fad8f9a1b827d5cf8f07291da63d187689f533dfc1f04fa79f4208a2350c6a100013e9611e82289f4708a4357c6af0e493e863918f9f80021aa635586a89f3b0f847cdcf7304513e6635787169f2f1c5c1cc8f958d5e1daa7c9c7f30d953e4634b86950b5216ac1d28201072a07bc7c7c7690f461c523bbc7e10eed3db67b686930d220d6c1a982ed0cbd3e361b7841907153e2e3e6878e9f130ed42d44f87847e08927c2c6950d220d841a982b30c653e0e1d383948e670a8c14387330d3e1c3c0f846c38fe21b0a39bc7cd0e6d3e061ef8f7f80021ddc7bec7e10d413dee05a8f79808a02727bbcf3b03dd2c8e7b883e095b31a5c3498b2315b13dd67b0837c9ee71c8c7b8c7a30ef53dbe20083de9edb1a4c34885b71e923d643304f6b886a3da61f08f6787323d967a387749ec70f7c1c08f618ee61d5e3f887569ebf00541c04f5d845608927adc38308412c8e34b86930b7a16fc5914f598af615cc2874ad995b216e456b4f57886a175a7aac58b1ea701140044f5188020e027a7c1f31e7a08a27a6c6950d2618827a5c72304513d261ad835305d93d1e3f987628e3f1f8438f4f45993a341c27f8d1a9e8707cc35187109e8308fc79b8f3f83e63cf638e8f3b8fe61c3a79cc43507313cde11f82289e6b08fc6904f33886a0f82798c4b50929) (ReplayFast.packedGroup 6 0x4fc0fb89a50386230c8019009862607a2803c4cb09da139c47988eb057e147460250058a4216fc397c22f08221cbc3c2c7af0f09400e0ea80ab0032067c0fb80170016003c006801b003a04fc4d281c311be3fdc46181d911ca236407980a306d209d413e826f11b623c47ec82f90d1e021c47490031ff6066428885350a6e239c47a85bf045e19ac39687d70ff93fee0ec81931ff5400e34782f90a72156447b832b0b9a400c07d86dd0d3e1bbc1108148a0070adc800c3491f723ffe3a48ffd900a200a7fdc47b11be162426584ed09ce23cc07688eb057e000c602807b0a2623bc1f1850e9fef003434386910d261a5447b88f511e60bf415f828f0e721ac43a5834906420c9c0a480fb0dde3fce3f986dc9fdb1a1c34886930d2a23dc47a88f306562abe17e82bf1fa5070e00b800f001a0754055801b0032007409f819f03ee2694079808103ae070c0e28339067a0d045578319069615b42ad8a1f032e29b47ed868905020a645304fdd924e021c4b04fb38b4e18e2140c2f1056e0a041a48fb305153f6e49c8087130929b64918087129129864908087127d287e464808711a12696079808103b604d47e884cb0ade15dc2c084eb09de13c40e28a1314ca29ac4d2868d01c2290c15f8241180a146c28e8a6114da0c5c1b48199063201d450f82f91fa70a3c1a48fb38e721fe43a54c058d1a128c3c986f18d621f94321424184ea09bc50f8fd905f20a3c39c86b10e9609041a444158fc21bc214fcffb00f107de14f819f027e03cc00c801b01020034007800b03ee10541a68fe90ca22364167820d02e636547e98db68ca30b447ee441583ee0a7c09f80f3003a006400d80ad03aa0034007800b002e3f6c20a8651180a07a414c80c88ca3005c005800f001a0754056801b0032007414f81f701e63f6c20a819f0ca223644728fb311b607a417f856517da3fcc475851f1fd93fce46d8ff70c3a239c47a85bf1b453f3625880ea9f67005c00c80f31fb6002c007800d03aa02b400d801d03ee0a7c20a8c05869e0d2c11a465186a205cc07981351fa2132c27584ef09e213940778a1314ce2994535851f0d1a077c50f82ff0ca110560cf80f3010210547d988d91f9a3ecc0b981df11be0bec602831511ea1a2c2928187180f1bfc35b87ff0cd130160ef8c0704ea0da46028fd317d5301e6038bef1fa712c40784fb383b63fca20ac17301e63ecc46c84151f9b07a47e68bef1b2e2fac6ca820b06d20c1417288e29f9b0a5409f87211f9a3ff47e982e517fd3ff61728db49f9b0b946014415827e077c0748d9705ca10527d9c17301e63f447d984cb09d613bc27884e5143e299c5328a6b05fe147c3468651830e1be437d86b10d661e9c3ca84b7093907de0cf813f01e6007400c801b01560754040800d0016005c0fb8651056a0d341aa8fe91f9a236416782c911be23847d882ed05193ec617d8fb09f9b0d541a682d51f9a0bb45084651814605cc001807900ee07540408fdb0ca20d447f988d911ca04fc7fe80c89fef120427383831fee38da7fec00702e6077c7fdc48101e214bc7fcc3830b1a16dc2104ff3826a3f447f980d709de0bec5214fe783b63f442c083688ca305cc09f841505ea05147f988d911ca23bc7f3800703be120407884e707060f542d386210ca216327f9c1db026a3f4406b80d909de13c45218a6514d60afc28f8fef830e0a3c37d87e90e753ece0ed8fb302693f6e09f808103ae070c09f8aaf028a3f6a7f3c13f082a09d41198fee9f9b0bd415a82d105aa0b2c5068a0f1f630a0418d8fb105153ece0ed8fd10b0213ac27780ef1426106e186827506d110567f48721060e10520fbc29f02e6067c09f80f3003a006400d80ab015a0204006800f0016005c0fb841b069a0d547f482ed051a3f9c7f9820d03c20b4446c441b82e6028c03b8049000a01fc0cf813f01e60754040841b1fd63f341a783531f660bd40a28ff31fb62364472821103d23fe41728e3c9ff312041c1861111d623c428f868f1fdb061c37d86ff0d661adc3ca87ff094619a426a88f50c3223ca7d9c34f063203cc7f5819f027e075455788db11b2239447182ff065e0cc44708fd903fe03cc7f58e35043e0a74121858f0b4a3ecc4784fcd9fd604fc7f48fcd05ea3fcc46d88d911ca084410584811fde0d6c0f4831111ea14940c386fd0d6a1cb411785bb0c2223c27f5c1db02693f367f48fed06b204d4471830503d1106e0b9819f027e03cc0408fcd028a106c7ed8ff901d62394273848107063fac1ea821111b13fe67e8856f0aee13bc2878a689fb70d4404081c5067a15bc2a8855b1fa224c4043897c883704fc7f4841b1faa04fc7ed80eb11ca139c24083831fd63fde10883d49fb70a540ed8fd11fb616047e94fe983ae070a7e6c0f31faa0a540cf813f01021c84557841b01e63f5414a87211fd208447e680eb11ca3fd6273848107060f527e6c34f01e63f4427284ef149e0cbc7e64fe99fb603ac472852f09023d6a7edc0e51fa213942b7857709de143c1c48a6714ca29a42468ec6955f0d4404081c506660cf42b7855b1fa2255e4ac808712491c861768fe903861056471813b149d07de14f819f027e03cc00e801900360204006801704663f6c0fb834d06be0bb40e1828d1fe6083446c8a1309de04da146ca1105aa238a0fbcfdb0462)) (q (ReplayFast.packedGroup 6 0x287c536817f064e0a747f84aa9802e006400e80f3026e02040eb81cb0aba156c2ab85710ade18ec24e8a171fb92a9e0238076954b0da41378fdd15471274318491b922a021c48d449d8b4e0f4c1b6849c8517006409b80170016003c00680ad0156006c00e80dd05162a824cbc6890d1a265a550c0f30102075c0e5855d0aae18c254fc6b90f610a2e079808103ae072c2ae85570aa214e40ea828b11f62314489890b12120bec0bf86890a3226f637b86f90d761ac43cd87a7096e140a145c08103ae072c2ae855b0aae15442b985710ade15b47f481d5051626f4003849d1fba25bc50b8a978d12285250bc1f5056528564a2893d068e25524dec0e902de0014023804f1b32109c1c3849d8b4e0e8c1e9428b83ae07a413a830706d104de0eb80f3003602ac05681d5010200340078017093a0ad41a6835d05a20b5416582d91fd2072c2b785510aae156c2ae8137137a0a2c0a980e3142a285c1a38aab155207dc5534a1795662ad40fb8ab0942b2a9455081f715450a2e00d89bd01ba02ac040800d00160a2c504c1fd04a526f6344868d159d1fee26781c28e431acc3f342a1830215ac37c87f90f4d0a2e0ea87210ff60bec0bf86f90df61ac4359874b0e760d2414582a1155a0cac54b47fb937a021c4dc4721952a021c54f449d83ae03cc7e8856f09e213940e58339068218e2140c7210a261274598828116811c86599828116851bbe5b58b2f167e1a3414046dd969a1a345a38b49169607de289849c83273fc40bf40dd81e6007400c801b015602b40ea8081001a003c09f819f03ee064c1a6835506be3fa439088c311b20b3c16482d711be2384479868d068e0524377869f0dba03f406e81970f5b1444296853111de23ac24ec53b093903760ea80ab0036006400e819f03ee064c04080f3027e0d347f4872111b20b5c479800d059e237c16488e10d1a0d1c0a486ef0d3e1b7407e84cf056a03740e14537870601ea1a3c31b0501037600d8019003a067c0fb8193010203cc09f834d1fd21c8446c82d711e60b3c46f88c306be0d5415a800d001e0be417e82f111b623d40a484a10a6e1bbc47381990d3e01a436e80fd099e03741a388ea81bb204c06e80088e430d7c1aa82b5027e03cc006800f002e0b4416a82d91336284c5068a1b09de04dc0718a1709aa070c17c8a09094228541a3c51b1809070e346828f0de21ce20c9c1f7033e04fc00e8019003602ac05681d5001a003c0058017134a070c46188d911ca0764390834b069e0d4c0c98347032e14c429a853711d6239c47a81df11b60c043fd434783261c841a9834f033e006400b800b001e00340ea80ad0156006c00e813f03ee26940e188c311ca236407388eb03be236c3d688e7068e1fee39788f1090e169430843478f5a005c0078019003a00340ea80ad0156006c09f819f03ee26940e188c311b21c840c981df01ce23ac473851b11b60d1c179830111c6052447a83350dde23dc34f86dd01fa150c24e865511dd1eb60cf8019002e003c00681d50156006c00e813f03ee26940e188c30e420d2c0c980db03b2204c801479589021174231841907ca0f3c2d285ea8f0716d42c644a183b214d403a819883271c841a5819f0032005c005800f001a075405680ab0036007409f81f7134a070c46181d911be064c0cb85110a5a14c429a853711de12844754193802e003c00681d50156006c00c801d027e067c0fb89a50386237c0f487210696067c00c80170016003c00681d5015a02ac00d801d027e07dc4d281c31186076480688eb03260664288852d0a6a14dc47784a191ce23d4809868b0cd21fec3fe86b30d6a1e543c184a109fe103a0c9c19f0032070c00b800f001a075405680ab0036007409f81f7134a403447588e501e61c848058fd9010e23a423d8353118607640c9807511ce146c80987ad05b6405447b83430d120a6c07d86dd0d3e1bbc0a5853d093a23b427085530b111276266848d0ad6127480bc7a70f271fe43c9501588f60d4c18c833b0ab223842c4828109da1a3447947ad8632238c0a4832f066a1bbc47088f70d3e0adc34486dd069203f43a884cd0a861ade35b87ad0ad5402e198900b11c5404e28d87210632070c00b800f001a075405680ab0036006400e813f033e07dc4d2834705e2238c0a483350dde23dc34f86dd01fa13342a190118ad61e94807c6bb100619da806c7210696067c00c8017001e00340ea80ab0036007409f81f7134a070c46181d9102614c406e819900d20022805c319066e0cfc47088f71fef1a241404721833e006400b800b001e00340ea80ad0156006c00e813f03ee26940e188c303b223647fb830f0e42065c29a853703be239c47a88db06024012390c19f0032005c005800f001a075405680ab0036007409f81f7134a070c4618ff7061e076446c88130102036c07388eb03be236c395836904fa23c4390872f11ce400e29a900303311cbe28d85bd0e5d400e03580088e43005c00c801d01e6006c46c88c3061e077c46d813f05e61c82395c6930d2a1a5c47a88f311e2147418084d50b76128c11787950fd21caa7fbc0170016003c00681d5015a02ac00d8019003a04fc0cf81f7134a070c46c88c311be3fdc801900903b2065c1b485350a6e09d447388f511b60bf48025003833e006400b800f001a0754055801b003a) (ReplayFast.packedGroup 6 0x54c06e801d0032028c040800d001e002c5198ab31c4e364c0ef807700fe01241fc841f1c5638c420d842d0dba0f743ba869f1c5a1d8c3e483931c52298c11b8452872712f41c9441b81ba0034559800b1b26028c51981df00fe38c403b80491c56120400b8281069e0d4c0a98137003a006400d80ab083608dc19b8e251236388c12682111c66183c7178a1f887217d44bf491b85463ebc04289488837077c62080f3143e246c20d82ff065e0cd45558e2495670a645194453885a0ed42298e2f1c6629b62fa85d694c711ec7188353069e0ed42298e2f0c2238cc12185f512652986216800d001e389c00b834f06862a9416d83b5044e38a4392c7251f2a0e52519c00d02a603740748e25001a03743098e2c92af03e44a446ef869e0c640ea8a1f14c20bec0bf86f90d621d2c1a482b7057e29b459985a7055a087a140c153026e037400e801903aa0204006800b050223944668083035606b4042892712c209bc3778923870a1cce13782ff02fe1bdc35d880304b217242f38fb912dd1bbe0748c3f1886364c1b4829d846607a2140c153026e037400c800d001e002c00b8281053a38b43098e248dbb11ec5598588853b03cc05180eb053a2fd45fc8659852a0da46d7826f041636b415982a3066723840418922853b0ccc0ef829d00fd106e48d895704423f64042892a866732240ef838300fd0a76273848107060f546428295042e0da2140c0e9187e310c6c981e904ea0716119836882a704dc06e80f3003a02ac0568081001a003c005801703b604d47e8856f0aee15fc27584ef09e213940e2828102a6031414e8b4102ce0cbc31a415381020ccc0028153009228cc14e433381e6028c5a38fd5000e0e246d8807908420a741f183e50c6a0cbc332429d873a0a2e19b86348503005c0798fd109ca13bc27585810afe15bc0ed8135026e037400e801b01460204007800b05020314077841b154e0a2c137839d1682059c16d829d06da0dbc22e429d8512003c005820b071236ec3998db68517076c09a8fd109d6031414580ee85033f4427784eb03b604d4051808106662cfc077829d073907160798fd109ca13bc2bf856f03b604d40ea80a30102071432c831906760cd414080c51682059a140cfd109ca13bc275857f0ade0a040028a6302a50a067e884e509e213bc275857f0aee076c09a8b471faa001c1c48db1190e01e421083e30dba0a043774b4782a62d0e0ef80768cb33f4427284ef0afe15bc59f8659168300140278a328cb3076c09a80c502d219640b34b3f9fa2139427784eb0b0215fc2b781db026a0ccc077841b02a601dc0028a63809228ce1d0845c838b03cc7e884ef09d6076c09a80a3073a09bc19f8fe7038a031414a80ee873b0e74043808514650e765318083161507160798fd109d6076c09a833301de071414ec26f05390cce7e884ef09d6076c09a800701ae07a413a8fe704660e246d841c581e63f4427284ef09d616040ed813501de106c0a98077000a0e740e2829d83b604d4145c2951fcd071610583891d4e3a9474984bd047a2c3a0a9cdb102a30dac1c4413781ba03cc00e8019003602ac05681d501020034005801703ae04dc0e282b5069a3fa40e585390aae15741458153029e054414e891311fe1a241908333058e23ec4dec2f10cee1dfe7ff83488667244c34488fd068e23ec1698634853b075416782c9152e00242b8856f06d60db41e6428b81e602040eb834d039615742ab85510a72075414588c51226242c48486890a3226f40c0428b81e602040eb834d039615742ab82c905ae18d20e2c13703ae03cc00c801b01020a2c19e829d0666205447c8087120a156c0e2814f02a20022199c29d05160d0419e833906660d4c18c813703ae03cc00e8019015602b40ea8081001a003c0058b3f0ab607140a7815102aa2d0440d896f124e251454b89670d1214f40c6877f0b12132c5a1896b057619dc40186bb0fc6190a5a1c4e909c6258c0fb89648eff14f4344847d08f225a44af85cd0a2a19e440186bb0efe10442de838583be245a0c6c5310a6a063c0c683851b312d0623d8fe508ba0dbc0044b3f803204dc145833d06720d0400e8fdd002e0d3c59f429d85160d0419c8333063204dc06e8019003602ac0ea800d00162d04462891311fe0a7447e4b4185160d0419e833906660d3c18c813701ba007400c80ab03aa00340058b410e7f23344b78955128a0a7634482f502fe1bdc37c86bb0d621cfc3a58349053a0b9a5a0c017167f2a942d38632966726040438934965f0e6c2644a97952e25ba3cac79500f12ace1d9845c95630dbc1f1807907163662556cfb315492aa62da85ea954b07fc10f4aa383aa29b44ab8a1f14c2127615b8fb0851704dc0eb80f3003a006400d80ab015a07540518081001a003c00b8fe9039615b42b785710ae615442ab855b0aba0a2c0a7815102a61274187836915462404489890b1212241434481f7010e241c47c80e704da09cc0cd890d00f6172c1c18fbb1ca52a8e1878aa495430db41e9449d893a2054004449d893a07545518fdd142e2852145c0f30102075c0e5855d0aae154429c813701ba006400d80ad03aa0034007800b05162a84462891312162424344851903ee060448386f90d621e9c2b584cf0c36243a24ec689132e12744b74aa195522a82555c1d51fb6))) (q (q (ReplayFast.packedGroup 6 0xad409b80dd003202ac040800d00160b3c16482d505ae0cd4150439381020d741a68335841a094a150c1d506660a8404183231186237c0c088f2854323744648921126a07160d5818185f61a340c9417f810e021446e4153826e0374079801d0032006c05681d5001a002c00b815302fe240450989bb1fa206b426584eb09e22aec560851f0d1a0a820bfc153026e03740798019003607540518081001a003c0058017027623644628083035606b404288f9120a05fc0c081c517de36645f581e703ca298c186826d02d607b61988368838b002c007800d002e03cc09d88d9118a24140c0847b102a011c03c81c506a20d4c198833702d623f42a7852901f216242708908838b2a9c13688d104b1060661f8c431c4e31040f381e514c609b4186818082ff03cc09d88c511b205fc0e281ed052a0794140c26d046907165fa8bf91b622fdc0f381e514c60a54136818192160da428c833f0302244c80786f682ff03cc09d81c502fe0314023828101d5071623d835106a60cdc47e80f9121213842a9839b0b120f3422e84ad1f1905fe23d80f3027623140e2833511fe0bd40bf86f70d76200c20d800300ee01e41368393061a106424e84610b92178c2f3890d12261a3c33c441b81e604ec23d80eb0502012420d826d0cb1106e03f83830a5e108219ac30505d90a06273847b1fca01e41c183cc838b03a4078800303d201e413683830725054e09b80dd003a006405581d501460204006800b02a6071414088e5119a020c0d581ad010a249c4b08a97066a2fbc5f68beb083609bc399892306d2245c183825303ea285219ac00d154e1e5419a870e8f2b206c3ca4a97919a07b420d892294c3011c00442818502298405181c5066a00340058d970c26367a283c54f0b1105b6283829e82d705b4001816a94c70dac23d854f14661b742c483e309ce0e2a530c2990501246e2a6858891a317942c646118d2e121c308449d8ae615d41b4433583be2a9a140c1c502a604dc00c80ab03aa028c040800d001e002c00b81ed0502000c00381e904ea0cd4468835106a60cc419b816d1236021424e847b0a9e287c03c8d99071628cc5314a1f8a9e11ec1a983510a520f8c2c4846108ba0ef4126821e91a30cd414081e9000e02043ca449d91a224fc4ac849d1291246e46188e111c6127446f479584ea1dee7df82588d571a5c3084335802e002c007800d0146054c0e281ed050207a40038003026e03cc00e80190102141c14f847b0d560d441a983351b32287c3bd43358102028c0798137038a054c0f682810006001c00b81e900320074283829f0d560d4c1a8847b00f20cd40b6854f0a520f8c36e8420866b028c140800300f202040798137038a054c0f68007002e003c00681e900320074283829f0d5609d411582db065e0cd41998795083238f415181ff1c6d1e5603c83f9001a003c00b891b0f2a07fc10f83b51ee6393248dc0170aa62ab2355c47b04ea0034007800b0d562fbc6cc8beb06d20c1c3bdc16d0a9e28cc54b86dc8d5711ec13a80790d5605b42a783e30ddf3efc23046ab87f208ac006800f05b60c1c7b986ab06d2315420c8c4e8d57313420c8c528a0f021c0428fd88503054c0e281ed026e037400c80ab03aa0034007800b002e0a042838237066205ac0b384f3008e013c0f48d9d0456089439186ab0ef6246c1f0450786a60d440f680810a0e0014023804f17da36643778a1f14c205aa50fc32f1b2e0ccc15181ff1b29141e1a9835103da028c040816902ce0cd450f847b1fca153c22e8507152f2ac4531c4e70b11287e37786891fb50a060a981c503da04dc00c80ab03aa0204006800f00160a0411b826f143e011c0278bef17da07a45f582531b3a08ac1b481f5060e08940b5872309e61aac3bd83e1010a2384471834711bd287e13781ed02ce07a41838fe3189e31341b4428183da03cc0408281000a011c0278bef1b3207a45f58d9d04ea0da4183816b143e29862a786dd1467149c294838a943f368c5f78aa3056608442c68da10b6636943058a1e850307b40b4816703d20c1c13a828117de2fac1b4428181460a0403c469f89023f942a7845387c61172140c529090214347f1842083db031407441c582a604dc06e801d003202ac0ea80a3001a003c0058281000607b44728083124e07145a380df08a5071613781e90e1e0714387869f01e11c3e19f8331066e2a5a34fc26f0cb312c41c944539686364a0f6c28103da000c06e800b08a6028c5a1429f91d2020c49541ed8cb20d4c1a882810006054c09b80dd003a006400d80ab01460204006800f0016005c0f4822b053e389c6c98c4100f20fe42408419083e38ac51986ef085a1b7453183dd0ade15641e9877514c2084434f829b1c461c3c11e81ec9467006405581d5001a08dc11287230d561dec1ee891b810a402c46f473f8e960d2214fc0dd0016114c0a982810146000c003829e8cb30a040018153026e037400c80a3001a002c39f891b03be01dc6c98bf501e6196248dcb4317f11cfe06e800d001607a413a873f038b30fc62181c51b251cfe06e800b01460a04001815301e2003c0f4827507260e0c03c84539b66184c6d74393991236c464281c48503054c09b80dd003a006405581d5001a002c140831907262394041892708370cfc19883370e7d0e4e140835306a2) (ReplayFast.packedGroup 6 0x260c4c2895912f21a2c15042b7835a020c07981d5014602040b688170cb224bc283892d099a0adc3438693126e0c6628e856b202e128a15bc47b03da24c40fb868b0d1a24dc30c8934838b0c3c0ec81d50146020415b826f0cf207142c084e109da14420e2c8130cf20c6447487ad038a1e54137830f03b214461b4833f0c690c6633c88e106321a1c34886930d2a1a5c47b88f511e623c42a383270576172c7dc88030d761d241a483010a210c66137830f03b20da418c833f066223dc47185470e661dfc479850711d6135439587fb11de14b448d47fb8d12144c808477f8d12186c30c88eb11ea0a8617b851d05411cce18781d904de0da419f86790c751cae2a386890902121c47388f10a36172c2b58fb91ffa1e9215bc81303aa028c040816d056e15bc2bb84e109da139c47688f311d61a340fb88ef0dbf1a8c004815d07de143a351c30f03b2036c0ac8196856f11ec409865911da0adc479868d0a0e23ac0fb88ef03da1cac288c1df11b5141e18781d90a62039c0cb819b008e12cc0ef8536856f11ec34a861b03da186447588ef11ea1a2c0fb41ed83b2141a0e2c47b03b21a542d3863b0c360f542ac838b0a6a16220c5c0170016003c00680ad0156006c00c801d026e054c0c080f303aa02040c581ab035a021428881c50996160427084ed09ce1ccc2f1824104de0764351894d13160adc34683470386256c17781ec8d4709bc0ec80f912a2252c34682bf0dbe07dc1b48c05129e146c50f89468bc725ec33c8956838b09bc07986a3038a178c3d686790efd1eb62a98b2e8eff07643bf894d13161a341a3895b06120cc43ca83688eff03e44a886df0efe1e5634886348eff07641b4833f0662254c33d89428a0f14b428346df857e1a341778fd28bc711ec2d38aa10bc5071613781d90cf2252415b877f038a2604346834712b20c241b486930dbe260a3bfc33f066226147fb89588d47206449f86a30e67250407c893b0cf30cdc33c46a388f6154c1cd88d108c5178e1378695038a123419f83370c75144604181d901e60754040816d124211ec28884cb0ade15dc2c084e109da139c4978935125a1a3415f81f7180a24c428d892907c61b74211807503d1144623d8083102e06b40d581d50102144449a868d057e196449780f906661a8c2f18693126e1b7e17e8fd28bc707642f185888d4714b4298893103ee24b22f1c4cf057e1a342ac89390cf624942f1827504fa245449982f906921d243a5874d0d761ac435988030e521f9c7dc822f0d3f17d4322467b857e1a344de465988f6154c1cd848d08ba118c34886971551144623d8083102e06b40d581d903aa020434a85a7091a0f5449780f914c60ccc498862b12721a240fb892d0c2e196449b418b802e003c00680ad0156006c00c801d026e054c0c080dd03aa020446f818b046e09bc805867911c214440e288f28a23054c0ec8137003202ac0ea800d0d1a0afc1a3851111c6023418486cd06d21a8c34986df11ea03f417e87fa8cf309bc0fa82528a230afc34681d9068e238c18483690d221a4c34b88f711ea23c419382fd0b961dfc33d41c583b21a5480483688317237c0ec80f303aa028c040816d1fb2062c0e284cb0aee138427684e7200e23b447988eb11ea1a3415f81f7062e301447781970a3605640ae869f11cd071646f8fed08f6204c0ec848d11da071433c88f30d1a144233cc47b0b4e0f543158a6311ee23bc344853d065607dc475861711ea196617e8517054319dc3348803100a1fd20e2c813091a23b415088f30d1a1eb423d81d903890a862d38aa504ea07a20c5c8df1fda07640c588f3057e0a84265856f0aee139c80380ed11d623d40628317033230147fd851b0a73128447342a183b2237c7f6818b11e61a3423d8813091a23b415085118a221eb42c44511857e1a3429c855911ee0cac28885e3137a238a2f1c1d906120cbc1b4451186560afc346827504fa236c47882f90b9a4002246c47b03b2154c1cd8589079a14c4191c53507150a8646f81d91fda062c479868d057e11ec47684cf054223ac60281f70a22141c47742a188f6076429881c58b12064e2ac8634831711ec27685a707aa0f4c258839b14c603b447588ed11de03142468c9103ed06060ec80f303aa04d47e8813b01c2038c265856f0aee15fc27884e50316020c0d5819304de0a8412081c503020adc15f8b4484830cdc50b4181838a09040c0868d16da03e45a242a186120cc47f34241967603e45a441c5965603e4598419383aa0e745868b0f105e2c1458a82bf0d1a30140fb851b16222c241f1850f03120e24211418b81e63f4427284f103b204d407180e1027605cc5338a65134a290c535818b057e1a3412081f71fce29a418c815f149e06061788fd282a704dc06e801d0032006c05581d5001a002c0a982b5032607144808a1313760b4416c81ab153a060456041c5856a0b3c16a82d7127a239446681c512d5064e0a9835d069a0ad409b80dd0032006c05581d50102003400582a10646236446280830356021447c89050836064c17d88fb058e282220dc47b06c20d74344868d0d1e244c487890d0bce0cd62d0860e86470ad404082d105960b64191835d069a2822191c1d50646020c0d58a951372060454d43239336283450d8a0f14160bec346832303250a860a9835d069a)) (q (ReplayFast.packedGroup 6 0xa640cb41ed8d2207541c280530d2a2e2c3498b8d0b020d9c1b08b3505fa0afc0aa8977027a032c147873b0d661bec26a81ed13ed135634a869301c6188a0aac6950d222e2c15f8693171a0bf434b8b8704d607541c286870af60d9c1ad84dd09aa032c06789f7032e011c28386b10fee0554296c3490e9a144635987e70c8505563488693171a1a1c2888a7702aa2e0c28b86688a231a44420831f02ae2d42283c6950d222e2c15f8693171a0bf434b8b8704d6075442086870e960d240ab800916a2053c18f8a7689ab1a543488b8b09ba0afc3498b8d05fa1a5c5c3847704d607541c280530d0e15cc1b38353051e1ce435886d10dca1d2c05781290692020407981ab039629da1c2c36506b608d4348869517161a5c5c383850b222d942c98ac709aa22dc3498b8d0af60d9c1ad8af30b76305402c89f70aca066a26ac58506ce0d9401b80c0870b106c34882b5166a1a5434b857b06ce0d6c14c819b13ee0e142d544cb827a25da1c2c691056a2cd420d8693171a1a5c5c3858506ce0d940ef821d15e603041c288b6891b1a5c34a82110b550ad634a86930569106e66486131a1d0fbe37c87f90dc90e8e35a87d487270d941ad800903be00fc0338234870b05cc11585bb00b201fc60a434797a62f3c1d38bdc866b191c1d787eb0fae1db2199c0c700110c8e0278008863301b400443178d2a1a4c30f42f9872e0b361bf82bb8eae1d8215bc7f90fed0ad6144862085431e8c3ae428d8d721bb2145c6950d2218ca0fbc6950d260a6431041ed8a4a061a0f0cfb50fc907161c1861e8387349411f8cb68327012c0b8418b80021e3c3e686a483031a54348863082db04740afc00100621a640aec7f10d79056e38b8f95072d054e0258008826f1a34267853b0ad504d6390874c81bb0db41d140ab86a615cc0e4401b803a006400d80ab015a0754040800d001e005c09b815303b2037415a83610ca204d446c8901010606ac0d6808511f2241420d847b02b6241c0c584cb0ade15dc27084ed1212243c07c81f711fa242c1638c050a36240c1f186dd084601d40f0415b88f620541b081d90a62139c2c485590aa6244c48480f911fa0b34163890f11f619ec47f815706aa3c2209ac3930269055e0ad8157001104d61648651010205fc199829f026a020c07c8927102e24bc2708658826b19440bf829f05920ccc16b82cf06c20d5415a81d511ca237c479868d068e0a3409a88eb09aa070c17c88db02ba138447681f7180a23bc28d815f0a71057623d8813091a07b447681f711dd04d60bf829f08f6204c16482d706c2076429884e70b1212340c940dd82a604dc079801d0032006c05580ad03aa028c040800d001e005c06e813511b2240404181ab035a021447c890502da057434386930d2a244448781810632241a0c0c697121a039c6278383120616e462e415d861e20540ec8181038a241c0c5856f0aee138448480f903ee23f448583370d460da4136815d03b2143c0cc83ef07c601ea0e2c30f08f6076429884e70b12154c48480f911fa0cdc1b4826d03c905b607988fb02da1a1c349869512222abc487416d91f6240423d8815030205b4483818b099615bc27084ed1212243c0fb82bf1216301428d890307c6063646884608317241c23d881503da062c48581f7121105b648084e702d906063468181121d062e23d81d90aa60e6c2c483230799060623d86890d1e244c48685e704e60cd20b6c90108f6076429885890aa6242407c88fd066e05b41b4826d03c105b618981e0826b076407981d5010204d47e8813b01c2038c265856f0afe13c42728a13153a2aec5608abd0106021434682bf03ee2a6455c8c05157e146c55b83e308c2179c31840dd82a6076409b80dd01e6007400c801b015602b40ea80a301020034007800b002e06040b6881b11ca020c0d581ad010a249c4b0826f03160c3c0e28369031a0cfc19b84cb0aee25bc4a280f912ca137c4b187fb12ce1a8c145815d82ba0022145c4df0afe15bc1c48e9705461304749824d08c5071634386930d2a25b44b581c501ce0c644b141c58d2e25a4349896d03be245c2dd8c5c831b0c3c13781d906d20cfc198833712de25544a280f912ca154c0c6896b038a258c26a87fb12ce0a2c0f641c5861e076429880e70b12065c0cd8479008e077c03d418d92aa076440d861b12c607140c68589051711f423c896912be0e14179872e838b0e2414c8e26831709bc0ec893d0e1e062c1b486870d261a544b68aaf12d5062e184831712da1a2c1208a1482db005c005800f001a02b4055801b0032007409b81530302076406e80f303160c3c0e282a10ade15dc2c084e109da139c0b6826f06d20cfc145416d810603cc0ea816d102e24bc49a892d0d1a07dc36f8930854302140d681ab01e607540518081056e0a8434386930d2a0aec28387ad1302260c4bc831989aa0c62283c6790d2a1e5215dc0e717de310c62781df008e14da150c26f061e07640798369067e0cc419b82a1132e14443d689851292260415d850712f213543fd897d0a5a15342c48481090e25c44bf851b0ad61e943d387a90d761ac435988030f021f9c7dc869f0821144618781d904de0da419f80f306620cdc15089970bc611ec0f685070a22262c4c68987131213543fd451181f2252c0fb894e8543186c31d86190f5a) (ReplayFast.packedGroup 6 0x1a4434b869317561a545d4868709ba0b1409bc3030a4a19a437887f6821316142bd836506b6013c11a842709aa0552081c04b066500ce01986b10fee1a4c348869717560c0c29286870cd100ce34986910d2e2eac18181d101c21a545d486870b0a16041b383650dca1f9415f8b370066264c26e82c5025604a400b80d101822e5c45f8023004a2b345ba81df15fe0164081862307a9040e132837107060554238900480671a4434b82bf166e1a54349858106ce0d84019813901ca187a019c7e501c21a4434a869717521a1c2c2836706ca1cac5ce84cf020622fc060825f00662b34161864482071a4434a869717521cac5ce84cf057e2cdc3d387050d262eac29281d101c21a1c2348137068a0b0c566828b020604240978a8f0a8a15ac0da80ad01522eea09bc6910d2e1cac5ce87e50d221a5434b8ba9099e0c02081c36706c2160409e80170d221a5434b8ba9099e1e9c3688693175614940e888450d0e00e45ba84750ad604dc05885451746020454781030156059400444698d2e1a441348265159a077c57f42bf8dca1a4434b8695175207844c982bf099e2e74395858106ce0d841f7c1f7027103662c0836706c2041c06c8138857f1a4434b869517520afc3f283018d0e190a12fc033006a157a0f0c2bf03a21374067812881c31a4c34a86210d2e1a5412f85ab0d2e1a4412f85850602160428383d307de07845478695175203844c982c509ba074c3498bab0d0e18c4321861f07361f9c1c18b910d6605542a484690f521482373c7d70e31141e12f80e1007602d412f86910d2e1be4422836506a61dec0fd43ef84be0c0434886970d2a2ea40708993058a13740298693175616142c0857b07aa005c01d850703ca01bc502852506060fbc06884b3172d0fbe0e983ee8a0f1a4434a8697175203844c984dd03a61a1c065872886030384020850684bf1a4434b81df15fe0a2c34986910d2e2eac18081e1151e1be434a8ba901c2264c16284dd03a61a1c12f4329818e298212fc1f5164a0ca412f852c8cf71fa437341e18cf61a4434b884500121a4434b88450cf60d4c2b9836705161be415881c70e7604fc34a8ba901c2264c16284dd03a6014c3498bab0d0e1ccc5028525060606140f086428e77031400447398e9a0d2233dc367008a19ea399c57b06ce0d6c0a781968df31a4434b80e113261a545d482c509ba1a1c37886930d221a5c5d5835b1f0a211437c8009018e15ec1b380c3032e281418185250d0e1fdc33446f9808e3db209ac13506911486290856a835f06bc05946238b1e1912131c1d3025a02cc37387e90da5038607082630d221a5408381050c69098e02986970d2221141b3835b06a60024022804704c602ac5028a8f0c461be2397c24319751be634986910d2e2eac181852503a21a1c60381848c4705041768b5c8a23201439e40e186ca0d841ad835301c23f9a131c57b06ce0d6c02381f7032d038634b8691108a0384004836706c2160409c86930d2a036406b862281c30d9c1b085810272032c34886970ae60d4c02281cb151e098c0708a0484c7073c02380530d261a4434b8bab0d2a2ea4343835b0a4a0c0c28886f90d621d2c3998aff0e5e2b34161826306920c7c1458f0916b91cbe34886950d2e2ea401c803316ea22fc132872e8e671a4c3488697175614940e780530a221be435886d1008a005c1b2835300ce01b445f815508e202cc1308269164a2b3410782528e5f1a5c34886931756149423a868709b207443d3856b0a8a2e74368858106c202cc00b802513263f44395c10b05151ca61628643025a1c9e3f687178f5e1baa36fc6df0dda0e9c387cf3519691bb6654823f19e51b7e670823f19491b7602680088dab33ac67f84351a41178e15886328a230c0c0c343478a220d1c66a83ab19b9157e34b86910abe16442f1455f8d2e1a442af8b74851f164c14746b58d6a1b5235ec6b90f411aee40287028d470dac1c543ef825a0fbc0c3469f841e079a335c6950d2219aa33dc047015519ae26386308cb3344c3098ccc8a6f019c0044511868e0eb428844d58d2e1a4c34884d50a6e2eaa2f1c5971599157e2c98ac481c31a5434980e301c2188a29cc56b0c8e1c843d445378b7a2c0a26ac6970d221352288c3a919d5141e34b86950b621a445d48993159a2dd42cb802917b913562dc85bf15fd0c5e258831689970f241c343858d721b62147c02317b906be28886d282ab055434a86970b561a543488b8b0d2e2e1c0aa8ac70b26106a0aac38500a61a4434a8b8b0d262e3434b8b870d0e05545b284730b2206bc579826783be3d320d7c2670b760c0411786050fa61ca20aac38500a61a443498b8d0d2e2e1c0d78017006e22dc0ea826b08ee02cc36886b10e52055459a81df15e616ec180822e82ab1a440d7803912ee00dc0aa88b683db16141b3836500fe01f402280be835f0e1402986950d222e2c3498b8d0b0a16041b3836506c207b445b80bf008a06bc4fb807d0a4a0c0c0ef8b35057e0a3c06580cf09950a3e0e88fee835f16141b28367017e02041c280530d221a4c5c68697170e1a1c2c0857b06c20d6c0378af304ce16ec1808bb717c208bc393872d03d21aec35a82990e061ff409e8c5d032e19ac4bb811d027e157c63d81af036e29da0f6c3850af60d9c1ad80a303da077c03f807b008e)))) (q (q (q (ReplayFast.packedGroup 6 0x47be86cc88df074406882c10259114e13b80bc881f175c1ee83d19ee21f3a1e7c3cf0afe0f421f7c47908a50f9624085290b110ebe3478602833707640cd438b84ee08d215ac10b05960ad21b3c56d0ae2109a19ac4e10aa611ec2c443338362140c35e870a8587075402d8523030d0ad6272813882b7056c0f8428f8d2e1a547c44209858608220f0c419036b012403c41af89ba11dc13581d50b22009405983af0db21d543b8412b8fb202ae3d786d680cf09ac23b80ae806b00d40558067079207dc34986950b0215ec0d740ab806a163c0fb86930d221a545d6868706ce16142c08361027a2664033828f01e6148409583cd01561a443498999108e0d9c2c0857b06b60ca40cb8a0701a212cc5cc412b8d261a4434a8bad06ce0d840fb8581027a266426e82c5006a163c34386470fda1ebc37581d3051e03cc09580670fce1fa43d487e50ff21e042c2857b06ca0d6c1b882b507062e34199819b0182281c46081e10046016c59c8ad103be06d2199c03308de1a4c34888470d0e0d9c2bd857306b6014c1948197140e148c2b5840f07ae143c5d284f909fa324a15ac6930d22211c34380350b1e0d9c1b081f70b0204f44cc8695175a0a3c07985210af60d6c5cc838b01a2281c0cb819b00d60cca147c0670d261a540fb8581006a15ec15f83b5035f12cc30f40678d2a00d434b85a8806b07dc34986910d2a2eb4423803306ce16042bd836106b600d40cb819b008e019c09e8999035e2dec2c88c5b17ba04741998c76835f1a4c3488695175a0d9c1b081f70b02019c09e899909ba0b141ad857b006a066c0298197008e211c01986870b0a0f541e98371001205645d286430c3e18c43f2838307361fe45c68b950f0211bc28a8fbc80cf0d6c0fb857b06ce00d40cd8197008e04fc34986910d2a2eb442380330d0e16042b98361002e00240ab873302b2031c5af8a93174a04e418f81cf0a7e266416284dd0c86187c3f184b3100a0dc4381833503622dec07b83b707dd00d6348869303ee1a545d680330b0a160401a806707aa0a3a033c0350d221a4c50381d10d2a2eb401986870b0a160400b82b5058a137403385910b262dec56883cb006e02ac460805304d611dc0d74067806a07dc03342b5806a1a4c34881f70d2a2eb40198999056a00e4568859300cd0ad60fb86910d2600d434a8bad00660a3e5bd859100cf1a4c34885810af612cc1f28b98806b1a4434982b5167207dc34a8bad00661a1c1b8803516f611cc2c884d900ce005c1d7876f0f5e1fb431f406780661a4c3488695175a16446878c5b108e0d9c2c285810af615cc1b28361027a2f744cc8029004a047456888c118ee077c06080bf03da3d4c20c80c719fe143c64b84ff174900d61b886910d260ad459c8a0703a207dc34a8bad108e00cc34383670b0a16042bd857306c200d409e83d3133202ac16284dd00a612dc5c681ed08de148c0ef8ad10b260a3c62d8bdd1a1e191c460811d0fca1f9c0338c770ff21fa400487810f52031c207856b192e0f5c27d850f174912de34a8693038900d634986910d2a2eb401a82c3058a2b4401c8998806b005c34986910d2a2eb40198687006a266426e84b70b262b4401b88c10c8600cc23b826b0d261a4434a8bad09ba07443f387ed0fd21ebc36986eb016604b402d80d1171a0e0c5cc44b78d261a4434a8bad006a266426e83b7002e07440fb80330d0e16042b98c5b1a1e191c06887e70fda2e643f487af07061ea43758b8d025611bc29180f3096e0fbe2648b9e806b005c0e886930d221a545d680330d0e00d401c88c115a209ac23b85930c821f9c30f87e907061b4c5c6805b01650cd6239859109b20cd21f2cc5b19ba126468742bf8d221a542c08573099218c20b2c0470e7502ae0fb8f6d01560db41998164836b06d40aa41658af616141f782bf06da1acc2c686950d2218c4349861f070605941f28426857f0d9c1b0858102720d6c2bd819b0d2216141b2815509aa317463d8c15057e1b9437880c117c2047442c46f186da0edc1c346e589aa344c62e86910b0215ec2598cdf093227ec0308af88d730a6c14546b38b0a15ec21546b198ce184c63846239896184c62c452183a60b1426e81290e4e191a283c7af0dfd11a606f800887d70fac50189eb028e26da1f5c46914be050c5ad4301870610aa055c36506b608d405541098d721c2a055c0ab0af60d6c1b38109033201341b685850af60d9c1b2842702aa0c0426a80c1011e340c60a839f08060edc66f40ab8af60d6c1b38109033216141b28353017a0fbc028830107d20f9c1f5825f04b2141c2bd835b06ce066401986930d2202ac50385bb139102ae1b380ab0b0a0d9405e80330d261a4429085bb11822ca45ca8059010e2fa2290c0330d222bdc56d8a2b15f6173c0a18c9c8a0f0d941a982590b0a0d9c05e8691182a30e469282431142274402c8ada8603055426a8300899f0edc01f4469828a050454443ef86ca0d6c11a425f8d2e1a442f441098b0a15ec1b3836506b6042402580bd03ee066c12f815506031a441b2835b182a08d415f886f00c2225a15fc05b00ba272212fc57b009e161421340e1876e00f2019c6910d2e0d9c070857b06b600cc50281f7033506d626a8c1482cb16042b9839f099100ce3488697006603cc1b3858106c205941f7899282cb) (ReplayFast.packedGroup 6 0x6ec12580a08d931b243be497f9b7201146f8497d8cd20adc39f497b9c3e00346a849418ec61ddc38f84390486250411249799f42089a4bbc17500ca25c636286a0925308741e0894303ca0e7c13c892891ef08ac47b496f8d4a1bcc0a5496d861a09b41b4496b9822303c1b449699926323c1b446e18b66093437049679be632f4128836892a7254c11249638c3a198a4b0cfa104491846308827d070e257e24186aa92b7101c2008dba92b300043ab8f5092af09e430649559be60ea469c4953845607924a8c3a91ab9253e10881fa929b0eb445f494b8eee0f7a308c61104fa09e40f24949802a251e480889c928b086c149c29303cd114e242845280c708b40314943843a0f042d6491192221df24a0c3dd0b7a175a49fc6af0fa124f600786a09277006c7cf4939846e08a249bc6a1125e1ddc3f443b987720e7a49ac3a9117d1f7e21b87df072924ce0a3808c902724041c047e9874a1fa23e0c047018a06243e0816901d603bc17482eb03ae204a497c90106f924b600686a4925311f430649278b66200a492c5f50b39248e0b481d9031e1622490c6cf0e45246e1e48150922f1b243af491581ba0e8421683a512273dd41ee49118d5e0892487c3b1073d243633386710cc1117e025845f08ca06dc285809908fe116a485c24304490e4621a8390921308f40f949079e7e0892482c3b50741240e0a8838709be14bc2c449018eae000247fc0111f3d23f611e822491f70eac1cb48f985321a7a479c22b11e623de10081e491eb08040fe48f387f216f41c383a50b3923c61d68d5891d710dc7b383dc91d31a7c107829703f607f419b836891cf047400680ff1f5a1a92267c20f099e01cc0f248e1801a1ab246fc1b70131236617488d88d0716cc33286630d0619bc1b448db85263f7a46cc2eb06d1233615b86689193082c0fd48c5883e1a8a460c00d1f3d22fe200800f06f922de0528062915b0b743a948a188fa22823f4c7e9073d228613e86aa913b100424c8f5e90b312d4423c42d01b921163638722903708dc1124819846e07fa40bc42d073d17b611b85f30bd92056052800b0d421b14031481385a20da2402c0471fc5200e1b5858c8ff716cc3fcc36d0b191fde09780ea8fe7199c2f985c08fe308b420385c68fd310b41ee47e1886e3f1c1cb47df87ba1f5e1d283f9070d1f3634e8f47072d1f0602380c5031205ba3dac36d06511ece20383dc8dff17c427986fe8f5f10dc1cc47a38c020e8c3d3479f89621a8a199c1cf06651d5619087fa826f1a2c09b42418592090214fc1d11f6d05fe0bf829e88df135c23746458d1a19120c2c1d10309060e0e88182830f07440c346778d1219da339c6890ce519d634486748c871a3432140b383aa02ca057c1d5015d18163478604825b074c096412983a604a2334c68b0cd1180634786008e631d5439847018eaa1c023a3c7af0f3d1c263d787088d5b1d1c35646c98e8e1b22360c7470d811bd63d186f48dc71e8c37146c78f461b1a3c3c7d70f0d1cb63eb872c8c2b1fa430a47998fd21e623cec7f90f391d063fc87408f3720143cd46f38f9a1bca36dc7cd0db51ec63f087c08d8b1f8436247ab8fe61ed235fc7f30d7d1ea63f887b28c2b1f7c30a456b8f6215aa3d3c7ab0ad51e963d4856a8ea31e9c2b5474f8f4a15aa1a4c75106911a663a7834880031a6400046ad8d5a000234ec69d00011fae1b58f528363073c0d841b3839e06ca058c1d501611e062db878087df153c1f7445383ba114a033c1d500cd1f9e1b58a328183077406040bf83ba02fa0cbc1d9032d0e1e1b58386817b077405e419583b206520ccc1d903310fce1b783f28397075c0e541c783ae071a307c6970c1d183634b860c8c171a5c30543a186da0e821cfc36d073d0fde1b783f6827b076c09e413983b604e21f8c36f07e10fd61b783f48393075c0e444cb86d6132a15ac1db0569128618984a08fcb199c3314753869215ac54f87528e930d241738fc10e911f763a483488fab0d243aa87528fa706dc04d47cb88ae037238cc045016a01ea232c0c7036e064a22fc04b0e310976232857108bd095e12b834f04b9178e2f182be8d4b1a9400042cd859a0e523e4c6930d22197a3c0c6930d221e0231cc6950d2216042b9836106a60acc26486388dd70a6c25a86ea8d9f1e8c36747ad840e07c23c0c50d0cb91d7634a875c8eff1e043bf8cf28ebb1d745658591157d1e5634b8693163616ec58f472f847a1cba3c7cf470e391e0621c843d19c91dfe21b8d068ef732843098cb28ee30e642eb87630ec91dbe7d581f28edb00f41a347638fc21f2a3aec6970d2a2dbc5d0859715911d360f986a980021aa438a474b97262c742e68b8e8e4f12f439546f98df2346a2afc6950d2200cc2af87270b2a2de239ecf430f951cae1cc872980021d8c3f9869c8e4f1a54348855f159d1c660db80a08e171dd42ed87038fe61f2237fc42d07c11be63098cd08dd73e5c0f946e5896a0e6236ccd25086a33ba36bcad70b962b52366cbfd045a32da35ec69115ee16141eb857b084e1a5c5768af515aa1734320463f880e08b431f46b3874e0df2323cc19045a3492320cc19080e349231fc7dd044d180e00880628a4717442e780328a432274458808910f113e60428087146d13665858b690b9a2d9a26ac39d115912de0cf808d08e7)) (q (ReplayFast.packedGroup 6 0x17bc36a85ab0b5208041d286b919521bb434d46b9886a1ae20e1c6970d22347467781c3085a17bc36c41c38d2e32dc3488f91099e070a4f7c9110b722c6a133ca0b04cd1ae665d81810d72056a4e8c4b102a11f4e02587d292432d640a08a0091d71ef43b948cd827200f236bc5850ae60d941a9846104b21b5a457c21304a9210e34a8693171216ec57847fd8e421e923fac6b70fda190a3f0c047031201f23e4cf4707291dee0c480c501dd1db63d885c48ebb00cc2dc80348e6f08a4490808c8e5f16141b2835304b215cc230872f04861e52397c3f90dbf090c48846bd86ca0d6c11a86bd0f2a08b41218c188c8f0d941ad82350872191c446808715a517ee21b8fc88bc708dc53245978bea10d45b3428b851619622afc015056b24041bf428b8d2a1a4c15a861f045a1a442c0857b0ae60a2c31884c9021e165c309855f1805165e2c0857b06ca0d841ad835312d6157e0fb8f6d100a12ca15ac6951536163c34885850b0215cc15a83cb07a60dac2c685b308b61be42fa855f044a1c7438d87030f7a29b42e28435080e18c42cb8c0a8abf0d941ad823713a208d45028f7b14150ad606f86970d2a1a4c15a855f16ee17ec5b9455f8d221a5406f86311536157c2fd85b90bc62d8a2afc6970b0a15ec1b2835b15ca08d42cb842119aa10045b042b581be1a543498621056a2a6c34b85850ae6157c2fd86df0b9210d422d8b668dbf1a5c41d858d0bc62d841c384010b6633822fdc0df0d2a1a4c31085930bf62ba40ef8ac28bf71a5434986210b72178c57181df156d178e34a86910b0a15ec21384210c62165e1b585810ae6132414583291529157e34b86950d260d941ad8b7115ce2ddc2fd85f50bfa08d42dc805316c601d403989ef115e149418186690fea1ff47fe86b50ce602bc2a187e0856b1a442af81df15d5042e34a86910bc5037e34b869101be16cc2f585e9046e10b45328a9a81bf037c08586950d2216142c0857306ca0d4c22d82b50e9609543188633056213221a3c5bf04490ad62c280df0ae6116c1d2858f0af633cc3e48d0719c20eac5f2838707f2109c34a869106ca0d4c3188633096a23ac61e8f7b016a09540fa803e81bf1fec37c865902160e941d084b5056a0d1c34a86930d2216041b0861f0cd618cc06f8c71053604e462c845f152d0d1e1d2810b0cb20ad41d084b50d2a1a4c2c083610c26187c06f828b0cd6312c09c829b18ce239c22f8bca856b17d434b869506ca0d4c12a8b21047e1dea133c72f1879042e0858347074a3e140f6c4c707410636196867682af23343a8410b868e0e941cf836d0b0a15cc0ab818d068e0e941cf845702ae08dc216810b09e6164434986910cc20b6c0f68d070bae3e8c3e841ed8d26042c27986910cc20b6c0ab8347074a0e7c22b8237085a1644114871d0e461c0c7b885d707ba34941fc8401070e33820abc347074a0e7c2c2857303da055c23041ed8d2e1a442674157868e07fc14d82b5074a0e7c21683a1096a0db408584f30d261a442c283650cc20b6c2cb8a9500961cec0ab800902c20264060826703d207b414483f915360f743bc8737050e312c633865b91ce2f2a133c26703f5165e1b681031529133e2d985ea856b0e941a3836d056a0e821c9c2ed0cc10ad622f820f03ca079c0fe839301ae0ad21a3c10b09e6163c2c886950d261a442c0857306b60d4c330865d0c6618c42c585b314ee188417684c90b0a15ec158810f068e0ca4213434786ca0d4c12a83a50d2e0e1c1a386df07262b6458b445f841e0102085c6910d2a18c431984cf0b1e16442cb83a50d2616042bd857309920ac4087810b0c3e2a543ae845f06d607dc259445f8b0215ec1b283530b1a16cc32d825508be1db4402816509651db62c2857b06ca109c05e83a5070e1db23aec58f0d2e16141b2836110861d7410f803d0652040c05e4a958d261a442bd857306b62a52267c4cf153733ec3098cc2899f1a54349861f074a133c06fc6910d2a18cc1b686930b0a15ec2b9835b0c42037c2c68009073e16cc230804b152b143c7848660899f1a4434a8631096a131c31983a50b0215ec25984970536161454a839f070e10b421383e1099e1de47c5849518e22a6662c8a9791ce2f6254ac36106a60aca53bc4b51a060e942c285810af615cc67783ab14ee2f841fc842711d630e405a803d02161322549c1b1021215aa53bc3a5074e0e1c66f4a658d261a445324a6b9f360f72533c6b50e0d299632e865f09e6298e16d8f9c9487083c0f24a338d2a1a4c2c0857b0c42187c23484b2943f0df43ab871a94373e643dd491192220f723e4cd21074e33ca3c0c35b06a61f243c082ec942f09140f74a1586da16141b28a61017927de59187228e9727dc34b86950d221d2a509c6a903e1060625a8180941f002c3564a0d887210d46164a0b848608fc6124a098d821daa3c7c78f04491b5e34b86910dad281e15881fe87470e8c4034a05841e07ea4fbc5230d2e1a543488b210b962c9a4f5c5cb162d1b5e4e886d715b5274629186970d222bd42e68af6937b0e9c1be89bb85760e520cac19503320c3c07649b9812e26624d2c3130469266e139860c93330cf40e4499780720b5409e4993876605424c6c7290729262e050809b131309c40604987886a0f724c2c4350e5515662ac845a930731dc63983689303) (ReplayFast.packedGroup 6 0xfe401a810b06da1a5c34a836506b616e42df8b9b15fa08d43fd858d00e2250c3788cdd19c2037c0aa8b71008a02d47aa839b00f20e4c0a7809a80e3042c1b680f30d2a00d434b80330cb216e41b2835b0b7e2bf411a8a9b080216041b08fd101b601c45e7839302ca148a038c1d30d2a00d434b80330cb216e454d840507fa1d74343811d024601c40e18a8a80e3042c1b680f30d2a00d434b80330cb216e41b2835b0b7e2bf411a8a9b080215cc1a981c700e2059462741c38a960cb480840db8d2e1a5434989910b722652019c03305161be2019c10b0b0a15ec06d8421051e196401985f5083500ce019839282ab172401a85850ae60d941a9846104b21d2a019c0330d2a03cc2c2857b01b6109c21080710d2e00d4545832d0a96172432c8a9b027e19dc40487090366020421c872e80e315cc1a981cb038e01c43f540db806a196434b869502aa2e1406d8b7d0b96036c12f810b0d2a00d4079858106c2070c3788fd112ea196434b8b8510860d941ad823506da2f9408e8c6102ca3d647a28b8081b71a5401a80f30b020d8408581c30de23f444ba83870cb21a5c5c2884306ca0d6c11a857306a607dc1cd8b7f01ee036c53a41c38cb200d434b8695170a210c1b2835b046a1a4c5c485bb02aa2a6c08586910b0a15cc3fd85ef06562df41ee8f7308c21ddc16d80450cc2070c03c80b517ca24f4670432b8cb205542ff832b153600d434b8695170a1a4c5c485bb021617bc079838d0ae60d4c2a3846b1f72201c3c38441010202240e58a748bff196401a86970d2a2e14085884306ca0d6c11a87fb06da0d4c58c8259008a28ca2f7c5cb0b9a24422f1cfad01f507de2c285730fd60a2c2304035806a042c1b68a3303ee148e34a86910c6212d41b080f306a618cc159829b0216160409c85230bc6184c54c45e38cb6312a291c3b708bd099e4d680f511a507164fa8a7102822d3a01ac10b000600d41338393009628540e287fb06ca0d6c11a86590b0a15cc1a9846104b2148c5f48c3d045a1b5a291c5850af6109c32c8a9b0c8e1af20e2c36506b608d42c2857b084e19640858a9b0ae60d4c2038be90ff6118412c86bd038a19021c9c57b0d261a442b98f490a1e1982194c99d144a051450e428b8ff6042a133c353008e1a4c348835b1eb20e4a0e2c52315b21a5c29189ea8387042c1b6857b0ae600240ac850e835f08b4510888d035b0214041891082c302d401e40e381e615cc1a981c70396012c06c80f30ae60d4c06dc071038d03667f2810a80e31a4c3488160806b03cc2b98353006a036403881cb038e036c18181ac81b716142bd865902aa109c0718421006600d42dd810b06da1a4c34881af00ea036c0b0c16302c219820d7c69113921ccc3f541ad8b0a15ec32c8155084e04fc02981c50069038e2c2857b0cb20554213810b06da059206cc5850af619640aa8421084e014c01980350b76042c1b686910b020d941b0835b06a63f9c09c83b701960e840a880d901c6036c18185250386061a06dc319139101c62c2857b0cb205542138053006a1a4406d8071035a099c46b41ad80e2036c2c2857b0cb205542138053006600d42dd86910d0e074c16284dd05160ca40d581ad035e12341818525030a141c7da83490bfe1d42246c9c900e621ba0d7c1ad153613740e985850af619640aa842106e2109c029875d006a00cc348868704d611dc0d7808507ba1df424687a70d6a02cc28ec01b0d591236292851d13e20e0c4fd432980a6099c4db428b80e2036c14542bf830a019c35a86fc8517137416285850af619640aa842700a600cc14580730652019c15f86d28653137416285850af619640aa842700a600d4348886f060614940c286fb057f1c84321428b8b0a15ec32c8155084e014c01980350b761a444e482678606071629281850387141c3ff866880e316142bd865902aa10841b8842700a600cc01a85bb0d2a1a4c348807500e2247c44b81af038a2baa06dc5850af619640aa842700a600cc01a85bb02160db4348868706b604fc0e1819700d612840388a2b123e225c00481cf033e0684162826b00ce036c0558add05fa0d220e1c13f0af600d454d86910ae6143c0e184ff1406263c16284dd026d070e08585850af619640aa8421051e00cc68787fb0bea346a0aac75d02a9042e0e1810b153616142b9845d04be0a2c15f81eb06ca0d4c12986970d26099c7c88b1b163e33bc2dd89ee857f2a6c506877f18790a2e08581eb06ca0d4c12985850ae611741458a9b1a3a1b543878795057d070e7b681c30516106a0e1c10b03d61a5c34a85850b0216ac2d4821d079a0dac081863882172a6c34b86910b0a15cc085842d08b616cc2f185ea82170a2c0e1810b19690afe6908d1d06ca0d4c61a825904861b6212fc5b304bd070e34b86950d261a442c285810af615cc1ad83530b5616a4246821d079a0dac0e186cd057e0ca418bc50f0725070e24686950d2e16ac1a9836106b60d9410e8bc70b0a16a42c083cd038608943918f9f001a0c5c62341c3891a1a5c34882370bde070a532c4351f91282e25a829b02b51bb610081ee8d730e941ca41c38d722a6c14581c30d2e1a5434986910b0a15cc22d86d90e1e1bb42d483a5072a1d9438f8777044e0f8416d84f30cc11b6634b869313de2c7a35cc28b15361a5c34a8691085a))) (q (q (ReplayFast.packedGroup 6 0xa9c0a081d7105607640c3831b064229341f5852d150e075c3158137150909862c383630bc218320c3c2a7028207740eb887f0b0e0d8c0c3826104d628dc54183610c1a17843324187854e05040eb8187148e2a7c0ee887f039a071417a87390cf60d24055874b0a0e1f543cb88010f4a187453f851f0585061e0e682a70282071417a87390cf62a7c067818702590b0e068812d0586128c00c892e8f4b0a9c17a814103ae2a843ccc669150d16962c383630b4a1aaa3a5c02508ea04b416fc175016507160eb868f0d1a2a0c2d18a84830f075c15381411056161c1b181870d1e0d6c5414187854e075c0a08a9f03ba21fc0128a69019e20ac17a81cd03b2161c2be87d506921e5c28382c3038a061c7fc8a7e830f161c2be851f030e014c215837109450a9e54f81dd03ae07340ec81db135e21ac18f82a714020b7c30c861713aa03c44fc82f1057a034c26b8bb10cea26fc2d189fd04d63f4a33ac02304d2236409642df83b2075c4d7831f153e161c1b189ff058a137433a86ab13fa1d2c17982f105be271c4ea81df137e164c663474b83b20774435826b09ba0b1434681cd0faa1fbc3a5467583b227fc34681d7135e0c7c0ee886b104207342c383630b1e3efc322860d0fde27f413587d505e60bc44e389d503be16aa296c64f0b190a9e0eb81d9135e0c7c54f82f7054e27fc16284dd0d1607640ee886b03ae07342c3852d0b1e19143f187ef1ffa1f54132826104d6271c4e789fd12ae17842e4867507d514b634581d903ba21ac0e6858706c61aac29689fc854f199c15386608a2316cc33142a785ee1a2c0eb81d9135e0c7c0ee886b153e07342c383630c56276c07a82b90cfa18344fe826b05ca1f7428882a6897f1e943cc84be94b707343fa49e783ba075c43a826b14b1238e0eb81d914b6050c4f340e383ae076407148cb83ae07640ed88cb0286238a0d2c303058a13741358aa3070a0a343ea81a503422a960338175025114b6135852c95471fbc3214aa1828214945434a9f83ae07640ed88ef0282235229cc68d058a137429c45a38b0e0d8c2d186aa8d3302c435a869881c7038c52e4a9d991a2fd42038c98953718643194a998ed60e521c8c43502a21a8c1d283f91f8e0e42276ca3309d92a5e2a684c8952b0b440728a9189d604f2545c2430bad09de13b80c094ef1294255814e94eb03740c0839e94e33e4c0454589887209142c44a33874211ec06e4a258a52109a50ec3b70741196e007865a942b10e47d442d38c3e0b4c31343f188320fc22eec32f03d217740f34a0d876a16b2501c2110b5927ee3098cc093eb161c2be842113dd27c63098bfe93df07740ec807893d7184c65f49c983ae076c26381128bd319f42f44995874a08042d749918ed20e524c7c1dd03ae026a4bec1dd03ae25d6226809a92db08044b3c1ef18fd248e1d2803c923f322c1d48bc29207192431048e983ae076c023811318c5236633d873891af0c0c33447218c8a1c8436948d385620442450c1dd03b6080401180431771225e32485ae90df1afc34e4859875a0e9c5e842cb859607f242ac2cf058e07f2421c3c1073d1f0643e80f510a91e9e21b872a8f2b0b1c0f34787887a3e0a188c61f0c4a0c44167811e8f030dac1b685870b060f2a3bfc36b06de1d7629984208e970b14321473389ce137c1d0472f8ada15e4230470f846208cc08f47098496026419c81fe85430a843dc46fd873e037427083d488a316d422883f28df70aac0ff46f9841e253c0f38a430db307f419b82c7006513b61ea83a089d313a42768439087a3baa276cefb086e3bca0e4c3410aba0722274cdff1bea10d46fb438989da13a41c446d78bd217c413986aa8dab1a8c1fa838709ce153c293847b029d06062a681808d9b17d42e246cb88060df235ec5571331066e29a819a8d6314c40cd469783d20b3c0f24695841e1a42349ceef07523b92348c1e5061a079a343c4c7022910a610881e4884b10a42bc84248d070c3c0f4466b8d821d7a32dc3a906f9196608e80308c8f151c2cf4641862a047a0c0c4e1030118e621c83e08c4714a421145ff882e0ecc0a745dd859216022c4c3e10d9602322c2c0a30139160613a8307023d15ee0ee81db041e00ea2b9c565096515a60ee81db0075151e3b487b88a4719f4318446b8bd617c445081fa888310041ee441b8546284a1f2c045016a1c6403c8313032d0ebe02683a38b6e0fd21c9c5630ace15a4190897c86d31384277811486cb13c409c43618bba18321adcfbf0c190d4e03e807904ee02fa19ac0ef01d60b447e8432b9f263fcc0468859020100ce019896c862f00cc4b3428f80661f02145c03311d1097e019868283ef00cc48141c38066248a0d7c03311b1060601983e482ab00cc19a414f8066162208fc369006700cc2db8780821701cc01f40e3828627a206fc3a3075d036e2ce88f70b89036610781fc80e30ac40fe4033806619ac0854035898e0372019c03501b20e4c019865902162a6c2c2857b0ae60d941ad8353008e012c2138bf3046a072c50a8c1f080e06ba01ac0330d621a4c348857b0ae60d6c1a980c7062d00ce32c810b06da2a6c34b86950d261a1c2c0836506c20d6c079803500661d741fe840500e22e9c2de8b01046a038c54881cf0726059409c80db0386047c311407183022a6c32c80330802) (ReplayFast.packedGroup 6 0x9640a28a7282fb10b40ee81d70b0e0d8c0be860d04c2027c61081dd03ae061c043880d1f7d061e4118fbe82fb075c546864f02f904b604f812c82fb075c0bdc82d0b19034e216802303ae07640b585870afa0d8c33380d30c1a326c54186630b6e32341ec843914e630840a2c427008a263a071c1d703b2161c1b1881d01c60d6c4d840e383ae07640b580231932161c2be80e3193605144da85b90b76269c4ce86630b6e3234213806d02f610b421c898f184105ee2ba81dd03ae07642c389a9122211840bbc237013105160eb81d902d6008c0ee885b08ee09ac40e81db118626bc4d18bb3039a14b44db83210a7a04dc4d086190c3a26cc4d584dd0ea904de17882bd05061d22096c0871841038e2d981d903ae20742c640d38cce1442011c02302f219f4011c12d03b2008c069814703ba075c0a2885b01c626c423b826b0d1e076c46181cd026e26d428b82f70cd21ffc35b84d709a213744d589ad1366186c31489a107d60af41c94137825a076401180d3028e07740eb814510b6038c4d8847704d61a3c40e81db1186073409b86190c3a26cc4d5858d058a1374289864f0d6e0fac19082e1069104de2be8359025a076401180d3028e07740eb814510b6038c4d8826b0d1e076c46181cd0b0e0d8c1a889a105e20af409b83eb0cca0c842db83490faa02ac4058fb90b9a267c12c808100ce014c2138235134e0174194413783b2075c40e852c825b008c069814703b2075c0a2881d09fa13ec0bb40e381a6075c0118147028a076440e812c81a707740eb858706c6034c412887501c611dc1ad8a5881c7008c46580e311c61374162813703ae076406989a30a3207343fa802301a613f427d81d7104a05de2808cf68253161c1b185df0c19038e09b81d701a6008c0ec817701c604a429d853d14aa18a41f5413783ae034c41281d90d121a2c1f5852d14b9038e0eb80d303b2268c01188cb09ae134426d8a5314aa293c31483eb026e279c0bd861b0c5a185c5208a4901c60bf406782bd064e0a7a0bdc1d703ba21d40ec89a30b0e15f4029805b0602294209bc58706c604da0bbc1d703ba21d42c3836308ee11d452c8a4f026f168435541298046075c0ec80d3134614640ee8875119607342c383630d6e1d442b587ff1f6a1e4c1c2828d0252296435585a30b422844527826905821d2a094c02303ae076406989a30a32077443a88cb04d6075c0ee887503b2268c46b8a5d0c2e18645298a41057a0bec3a582c281a7008c46581dd03ae07340ec81db028614fc431812907d61a240bb89e508ee05ec33285b7026e238c30b861913c2274c078851309ae034c3a88c530f2613fc24f41378afa04a433285b703ba0764011814310c605dc4f2847703ae0fac344853f1196161c16284dd030e068c2c889dd02fa0764011814302ee04dc4f241a3839a33f432284f70ff9061e31e81dd03b2218c4f28477039a161c2be858f0b5219143f686b702fb145428989df1eb627820bdc1290cc105e62d9866482ef07640118143103e04b62c3836306b504a60ec80230286207c2c3836302520d6c4f241298cfa008c0a181d9025a238c09b851713d2193c09441378046232c26e82c503ba07640a1886308ee1a3c29f8a5a825b0d440ec814311960d7c0eb835906c6076c315862913ae045c07a8c7918fa17d432489828253076440f858c804704b441a858706c6008c1ad8b548047076c096895d026e2d5c26e82c5030e07644f181dd1152075c52b81cd04d611dc0d2892102f204a417d82ff02ee05ec5968ae104c6008c0ef8ab482f320d40eb8a5703b20cb429683ea8253068c23b826b0ea60d240bc817d01561c5c033819f0251068e13581a9034e068c1a480ab0e2e2a9209bc187025a076c4ae81d903ba22a40eb8a57041204dc16082b9057a2ad459e8b2d0b4618ac5aa83eb08ee152c0ed895d03b2278c0eb8a57039a186c30c8b531242147c26b8156830f04b441a81d714ae0764344868b07d614b44904137825a0a9c104813703b625740ec89e303ba22a40eb8a57039a0d2439f8717056e071455a802308de061c5a941c5825a0a9c104813703ba22a42d181c508ee2d52153c1d714ae0764196832507d618ac59e420983b204b44f181d714ae0bec1818b2d0c3224820e2c1db12ba07644f181d714ae07341a4873f0e2e0adc0c38b530a3e135c0688753034604a20c3c61712421494334413783ba22a4134826b156a168c5aa412d83ba075c0e68a9f054e050417a887f025a159c2b184d709b6137453f8a69150a04dc0c381c50faa09a41358a190b4a2a0a0e2c1d7057a186c523418783ae200430b8798826f075c0ec831b0642293431583ea825b075c153814103ba21fc17a8a9f039a076409b8a19004609a4160818707d60714541868f08ee0b7c18d8a4d0c562a142c9812d0e4202ca096c2c104d2008c0ba812d0dd21b9c10442df858209a401183490cea02ac16f41c583ba075c43f81cd0b0e0d8c30685df04c229e404f8a3708da13e418e8baf0d31061e54f82c103ba075c0a0887f04d2008c17a81cd0b0e0d8c34483210cea1f541a48175101602ac059856108ee3ee454185c90c1904de0eb82a70282077443f8a9f039a07640e28137068a0ae416282bd149a2a1452385a3150611dc31583eb0c5a2a042a1867710121adc30c8aa0826f)) (q (ReplayFast.packedGroup 6 0x33c053802303b2077409383330a0603dc07a87a10e8e21a44308109101206cc317817b0ce61232093c095063e008c09387050e82184c17341278046075c0ec816b024e02520a2c095063e14fc06780530046075c0ec816b0a320bd40c286f70d76049e09381b2825b033c02980a70046075c0ec816b012a077403f888b112a21741fc831f0a7e04a628c82f5030a1bdc35d879b03661414093c17b1936034633e8178819f029c01181d703b205ac64c81dd06b2161c2be836317ea08d411680cf084e2a7444640cf83ae07640b58023014e0d8c1ac823519322fd411681dd1116225442e82f50a32025429f81db109a0f5c2db85050f421c040c180cf01a222244b18890814f008c0eb81d902d6025464c81dd03b6029c0938c8d025a0124026812917ea30845e1822d081a020c042803d190a08941d280e10e3a1f24645412d87f20e8a094c049009a2fd40528c20824f0fe464c81dd03b20f5c2008a9d190a01fc1158079008a0e1c6108083044a1c743918f471e76049c7b88045184204a41da87df1915049e0ee81db007608040934129808a30842c1858717860f4c49d800318c6131c47440a783ae07640b58023193202540ee81db014e08ac1168bf500ee000c022804918423234041808503ca0f7410087750efa3cec0938bc312da14744698c62824f15ec4b340a78046075c0ec816b012a07742c3857d014e049c6468427035a061c6104127814e075c0ec816b0046326404a81dd06b20d8c094823500a601b40f08c85024e2f0c00781450a7e068c1eb808112fa322c32d875b0f62171c2e2812d00ce0e143d041458046075c0ec816b024e2f0c64c81dd06c60d64094823503c23214053806d00a602542c18587028a30844be8c8b123e0f3432d89ed0eb61ec42e385c50a4a0afc17a8b4a828b003c0be412783ae07640b5802319320d8c1ac8129046a15ec63f80a700da0514610812711f905160ec81dd03c2160c2c381db12fa058401d821d079504a60eb81d902d6008c04a81a517ea0514094822713821c8c02a8f9e828b06945fa81d9138e01540d3814512c1069e0ec89c700aa068a0d2c1dd03b2012403b41a3984205f604189608253025429f831f07ae075c0ec816b004632640948c2103661c143ce812d054a051602681dd03ae05da096c5170a0904a601181d703b205ac04a8c9901060894093c71b0f7a171c2db87e4815308740f240a78046075c0ec816b012a32645d981cd06b20d8c0ed812d17ea08d44e1891915de2b7c02a85190a7e0c7c17a8129191a0ebc2828c210f421e7405380a90e021f543a88127030504a65d981cd035a06cc38287070d763ed435a8183026e11b4094874f044a049438d80b10f7a09ac2e241379efe0f72096c9ef008a012461081ad1919038e32485a881a719242d54095812a038c069836f0a59034e071809501a6075c0ec816b004619f432785f3193207740ec8587193617d464a86490b5204dc096822b045a2fd42c6877f00fd04de6468c990802200c642412d993632342c3817b02fa3084022898f13ea0ed42ac40e381c604b417a80d303ae07640b58023193207742888c9b0cc616dc6468137028a16e40bd8c2102fa061e022898f085a05dc488417d83ae0d642c3857d06c6109c11a8a2082f710e436f41458aea07740eb83590b0e0d8c54388831452146411a8053057e020421c846114f904de17a81dd03ae0d8c1a885bb044208b45438883147a146415f808104b104b604a867d01c6075c52b851903ba21d4412809501a607640b580231932161c2be8c9b0b1a16dc3278c8d14ba0c0c2dc85bb14a23dcc213843900a60afa04ac0d301c6008c0eb81d902d605e43328c9b0b6e04b452f85cd012a28c2096c1d703b205ac0118c9901a605e464d85f5192a0d6433285b70cc2038c0ee836306a20bd40968519026e22140a2825901020afc0298059046a28aa0a2c1d7147e08fc4a78c7e826f146464c8c9b0bea17e42fb8bb303ae07340ed83210a7a173404a88dd026e28b430c85391475025664d85cb191a07740eb836306a2096404a887b131e01145fa8a9d028902561b1835104aa096464c8c9b0bea32542f985750b0e116c04a817b042228320bdcc8d193207740eb85870afa321421089f5080221e45fa814580b217ba096cc99193617d464a8c8d0bf2199c2f98bb30aea075c0e6858706c60d440ed88ef15120c842e685cb146e29e41f0813704b2116c3b98a47012a1ef430c87f10b522fd41da89f4825308dc0ee81d7085a04b2069c0e303ae07640b580231932034c0a28671025208dc1308a7b0bce326c0c386670bb2198c3e787d10b6e3dc43578c8d068e0f72094c14501a6075c0bd8a35025228e20bdc14501a6075c0be85b302f6075c2ef88291f7d05f60a280d301c6008c0eb81d902d615d40ee83590b0e0d8c3068a5914f6061c33386630b6e05f423041879932326c0eb81dd0b0e0d8c30688810ce207642e987c70f7a17042e183f900b608ac03f8bf4828b034c01181d703b205ac2ba81dd06b2161c1b181790cca198430685b70cce296453d8461028a28e40bec0990442011411a8a26828b323464c81dd03b202540a283f900f22a720a2c3dd0e261dca069c02303ae07640b585870afa0d8c1a8842d01a605f40bc86650c1a326c2db8a83151e17446468a3907b2) (q (ReplayFast.packedGroup 6 0x1e6625a884707c11e5e115881a8f2b14341fa47938c263bc23b6c0cb0ed9127e3e584570986127a3bfc439081d1d563aa8e988ee3090c4b0476f81e61db609f80c88eab031471f47538de605321dfc4c1077e0e823a8c33704a51d3e1218228877b0ef43a5c4c107411d261d5811d040e00c239fc20703dd1ca627f8f6e8b4b1ca42d245938802164a364c6c907bd1ce673b80c31c811cbe73b80c71d351ca606280c31cd51c8673d80c71d3d1c5e21b8f688e273a6c0628e408e0f0fe438c4705818e3a0a380ce71018638ea2f4c701018617a2380ce19018a39a237cce3b018a3a5237bc6131e191bc62f982208ddf3a2c0618e628dd33ac40628e628dcf3ac40638e8a8dcb3abc0638e888a83150425f46df9cba030c74446d59cba031475746bb9cca030c74646b79cca031475946998c263c822ecc0130bb11a2611680648cf71d6c38f81a88ceb08b4113466b9cf2030c7214669922e0192331ce8d018e3aca32dc65b018a030c736465b9c3a031c716464d8ab6071a322c42d0dc918be11b81a88c033a840638e7c8bff1034409455f8932157a1fec49907f917e6127846a8bef103449745ef84f21aaa2f4c0c71c45179e20686b287ef14341fb45e185ca25e22acc3a90ab1177e11b876e8bb30e9c49745d39f3e1c8c47e45cd848610f43b845cb8c7a167a2ddc6710bb516e605a80768b4b386c0638e248b470b941134165800e39140b28e9e8b270e9c2c945a1802a12644094593802a24ba2c8cea3018e39fa2b6ce7b018639122b5ce6f018638d22b3ce7f018639222b1ce47018639f22b0c6131ad915664dd865a8a93080401d4547872a151c49245438c2637d229ec49905691236246894c85770ea424c82ba82c302d40b0453b87520e5229cc3ab131914b627f8fa88a3f0eac3e6416182c205160a2803e8a3b15b42bc845a8a330ebc01d45178d5a0ea454c45138eda1d6a288c3a91b09141e08e83ad02fa19ac01845038d5a0eac3b583ea893f000c24f44fd8b8a3e7c3e144fb8fa229b227cc4bd073113de326863289bb08fc4b044db8d5a13463dd8924894724040be449f816a3dec04d833d038d127627f889d091b1004237c94b0eb5062e27f818b092911b639483ea880b07f4100892487fb005415dc37f05760faa1f8c5bd0b390fae25e839685f3126425e83a7002a0be21d7cfeb027213bc01f43a38ada15dc264439380ee01ec1c7c535032d0e2608f849d070b160c2644365874a205a1b0c18901d50d6e200893680830f04020434783b2077403b42f1874e0bc2190c30f061a0c841ab830f061a02fc03b4345874e2632199c3a9125d0cb620082b886530ab412681fe864f0cfc3194325884201f2190c07d090a01da18dc32f023d0bfe19782fe860315e439786fc85ff0cc40ff42fd8cfa197217dc75f06fd0bde0ed81d901d10bc61d48d3e85c313fc1ef42df88960fdc53a83f285bb0eec1cf42c9874e0e5a162c11b00610b0e11b81ee858318f429142bf87820e8215cc4ff1f010ade25a8fc4854f37dc2008dfc854b0e3c1f041d587f20e94497409583aa02520e1c04703850a7e1d885fe851b1b541f9425f8046097a095c4790255029e13580a684d30b243ca426381860022130c00b116d08862d985e8841301344ba41c580920fc20d4c22d0449069e026897c834715ec37c418786d60e220c2c2d906c9060e277899682fb003c1d6837e82f3002401e80c5018e051616a8138825711ec1c340a788ee02bc09580a6825b09b412941279c16385c21a8e0e819f004c40940a784d6180204ac26b08ee1e8a011c58703b2033c0ee8095045601fc03b8049008a04a42ba81270dde076404a822b019e07740eb816b004601dc0248c8d00fe0fe41ee87751f26011461080a7114e0884045412783ae07640b58023019e025411581dd00ee0114610807f0092323409484391f7e326a04ac0cf00a6029c04a81d703b205ac0118c99176607740e681db024e0fe44f78049008a323461083fd080a1004642812d10d6215c45482f5063e05140c288b90dee3ed42a484370d761d4464581b10de2048c5e1412d8046075c0ec816b019e049c1fc89ef009232341ec8c99080a014c053809503ba0514433812d114d051609380cf07f227bc0248045000a15d42c386ee825b0c7c29f82f5030a1bdc7e0879b05ce184c2814127819e029c01181d703b205ac0ee8127114a22d44f788650092051464641298b0e15f41b7836b0841049e09381290b6e029c0ee88110b1904a60938129025a033c03681d703b205ac0118c8d07be1df4357822502f219f464d4179846e07740eb817b01323082094c0a70046075c0ec816b03ba161c1b181790cca22f43068c9b0b6e05f445d4127819e014c05381d703b205ac0118095024e04a20bec5ef191904a60ee81d910c63264113871b0f7a04a418185c6825307740ec88630a3214fc0c286f70f36140c3098c80824f025429f80cf00a6029c01181d703b205ac0ee81db063e049c0948848824f025429f80cf00a6029c01181d703b205ac0938c8d0b6e19940be851905ea0614282879b0ded05f6646836f063e14fc0ee81d902fa14143d08109036203dc07a88690c5e21820bec1dd03b2145c296886c824f0d641b1802303ae07640b5835f06a205f409384f512d105f616e8c80824f051404a831f0a7e) (ReplayFast.packedGroup 6 0x43c0c780070c26163439c840110c616cc195c56708020cac0618d431252131c72285f510550cae70d8d4d0f7e24a42b642d3800e3efc77d418f8c26005424c880106b6005424c88010c26001c2c685b3047e1db401a81ed085a0e941bf87590ebe1c0c4708a6d1ad224a477b4165821e03cc19584090816100400386130b1a16cc49b80130802218c0018165018a39246248d431b2e08fc49483bf1c8a17d4207882b085a10e4261839f1bb20eec05a818f029e026c29985350a5e06ec169870f00ed05967128ea31b5e355c3df892902c9102e4a484098c261c4c00a84dd06b5063e3d08003077e063a195c32b021d0d6e3fd8efa8657001c2c68613065616cc3b78efb199e1004442835b0e520a642b28d7100261dcc3be822b077e371c3de86af044a23f42e382371bfe199c7bd8455095e189a202c0130bfd0cae109876e85bf08fc0f742138532159411f820583ce08ac100869a839308fc11288f703dd06ae0628c56821f14040d581c910da06ac08781c9040a084c38086d918ae030c636421381e6221406b887e840b221443a41d58782084c0fd85ad007e122c4cd41ab8a0206ac08781c90cb61ba436a80f30802075406bc21d0782035c435804083ab218c41a41ab821e07240d585c903aa222437741d58b9222240ea40d7843a079c06b804083ab03cc09f8efd11020a8c009800f1ba23614172832b093e38420d5c10f039206ac37786df125210044318d4f018635220d5c1ab12520754441800f1b1107560ea835b001e20846b541d590423bd20d5cefd10423caa087c1c9000606ac20281d5040a102444a840b08960b7c10880dd18da043c0fe4205840a3caa0eac4050356005420481d50ffa032c09f80c9002a3c041728f9f0e463e9401a844d1c29102620281ab0392222420444058a0216ec2e481ab039221b420484050ec6031c4328e708b7706ac00a835b0dca3bd42a2c2e51035102679084050dcd06ae0e485bb112222540d5840888171fbc2da8eda881300540ea820590ca3b6a0d5c1c90b76224444a801503560756001844b0b6a07520d5cf011252362408e82a31a2a346400a88e11f3e000434e88e70ebe1c8c0ae8ff3096a03ec1d080dd0a8a0e94226892f06fe196470a84090816126c10182051f4a06ac456489580063cac68582de9123005444088899112222e0038fbe91133c944948d89110b1004431488386b63c92440c35b1e4116ee0e48501002a16ec4404763991e1b6474a45bb802a0d6c2dd46e38c4219b425945bb8b923c8477a89290546360408e8649047e07cc38a87110dc61d8c07f84b501ba18c421685ba91030d6c436487f97ae1b646b048759a163b5c1458d8490db3c8467b86d91da121ae0c285ae90cb084436c81e50b0e255c0694863801e24da430c6490c611bb620086ec8db3253c10881e70db20792019c8550065217675f8cc7051635b2423c2110ffd20d66ad80c51a9120b614b81e88fff079c0f2869103fa07ec42a826d046a0cdc4fa870e8fdb1fb450387ff006a156c4cc42df8b6a0b7a3f4c0070b191cf608e83ad02bd1bb63f4837c880b100420241c9839214060038500839307243768ef5000e163439e85b31e01208e11585648e7b10043df8e428ddb07243768401000e1cf43ee8823018a3efc75a48238fba0a642b282e503ce08ac11382011ee61c7438d842d0f561ef41cf85c7074a199c2cf863d0c411f767df8e668e7b17d441584c7106a196c200882d018a315c3ee800f1a92211c2fa82a30e7a08fc21681f3073e1c341d287a910451f7662b87dd09ba3524423c28b0df120d62fa882b098e100409f882d81921efe2fa82990aca079c11582010b8a1efc3e187ab1ee21fa4492482b88020e8406e83a5085a0f743ba87730f56208e3de80da90430b941518f408ddb1b5436f813f01e603243fd82990aca3c940f3822b0bea08042d1871d0e361eac3de859b0b8618f433386208393208c0e48ef489bb08fc26e869d04563cec37681e4896f10e425b41c990460722145c8db0515101600a80cb027e20820e4c0070b1a0724372858f06e233dc2d98f250bea10141d080dd085a1cf476888db051613b4273864b0c62193c30f473d847e0a8c39e85d6880b0724003858d002a16cc7928cf70dca12d44148ed111b60a2c6c083ad1182239c3dc829b08090a2e5218a0504da0a2a414c23f0e9b0a8c3a641c9800e1634065813f103e037421680c90b660b9479285f5104a3b443f682b10ffe0722412c23f1e6e24fc2eb48238802005449b4821922a207e26380c8903b131c48a481b9f423cda40bce850186395a408c6131d31203674280c71d5520263098f14900313fc2008f628fff00d43f68097140d0a86150892482fb12640be88e10ebd1ff674780c71d6907260e4863a8feb0b947d08fa48fdb0ac426387ed03d91fbe0018caf05be3b6a3f6c1fd0306045a3f2cf9301190cae11e819f1f4a0cac38e47e3801e1f761d6892e8fab3e7c1218f4a8f9730042e24737833e0b9439b47a3823a1e8c49641d5873e07541f9470784561c1a3e4c4411ec23d420c7c0b502c201e41dd818e896f090c25b47a5875a19623d1c6db01a9115622a8445029d1e86261845501b91e7621c8f1c8773053c22283b8831f063c0a7417982f200fa3ccc4ff0d5a062c3be87988f3713fc49e818b0eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc05e46598422079a306c11d001a035217ec5b305f9137e29384df0a9a053a300c40307bd17a620c83868bcf08f41218eda8adb0a640f3456b801a1d222b1c0130bcd0aee00a82ba812b1a3c04a44db801a196224fc7051d4d0cb6027832c85c3013c170449d816a00fa1fec18902cd0fde04684f305b606740b843bd86da3d4a1ddc275062a08d21bcc6af0b450dde24c849e86e7112c06e42f9890e255a152c21d03cd07561b786dc83170a940c586130b4a12640ea87630a021cbc2d28015000e3efc2c884350f921802167ce87018e3ab2152c613054a14041678015093220041b985e905163bdc2518d68859f1fa42d983770a020a94309818b00060dc439c856708021ca421a87750efa3cec35782f900263f2416781c9074e27d42b586d90ad90be6280861303160be41bbc501054a184c0c581d504fa127477542a58c26062c3df856306ee00541524377800e1ba42c642a59202126427f82a486e73aec26e82d2854b0dfc35687910efa0a9424a42f9800e1ce427f86ad1f7e1df47998566859f365c0618da684fb39d40618e3e8317184c13e80150316140438981d50eaa12f40038fbf06563ce43b28777130e100435d427d8316184c2808373097a1fa42d982cf05f2062c309850106e612f43f485b3059e126413e42cf8e262614195427d8a02184c0c5837704fa3bdc4ac8f0284fb0dcc1fe83a50576032c3f485b3097a140430980f306e209f43958949086a3c1a13ecd690c92038c26d85af04fa183416783bc86ef1c4c4ac86ba86e71404309818b03aa1d54775849912b23bc2196c5b70f290b862db83f683171fa42db85b30316003c19684bd0c260dcc3c6837706f20fac7b282e086e704fc0798efb0f461e92196c18b001e1fa42d9813f01e607543098ef3065a1dbc75c432d827e0eea0c5c32d0fd216cc2db8613031611b41d283a71dee3bec1b985e91d750dce34e8f3b047e1bb40f7418b897a0ae40c5837308d90cb63f485b703aa184c3df832d1dd51efe30981d51de11e961dd8eba8f47032447c8d688f1b13fc24a878b0f1a3d1c3bb839706ea0b823cdc2131df51dbe06488f91acd0eee11f83ba8edb08440fe47639d32031c73a475383ce07a4106870e8e670ab412581fe81f7073c0e980fa8e4336b40628d9489b7192422684db09ce15fc371c0e30dab16bc25bc27d0c1912be00986ac88ab192430f43bd8afe122c46643b9886a14b216ecf770d3907562a2810f0daa03cc0ea86bb027e0324087888b1e0e0b741098ec085bb043c16e800f0dc50b7608780070b1a222c7838ccb0dd21aec25b8dfd0f420ee424b84af0e661e6c22a814f05ba35ba1dcc7a1021e332c3908f03077a192430f866d07711c861eb810f06e2000c14c828b0ffe18946b782010c7a0eb433187b90b3d075636a849903a91bb6100889683ab0054087854511163c1c0ea84dd1d81075600a80cb021e151444583710dda3c0c1de84db03aa0a243d18d6e8ddb1514087801509461b8e1458d6e8dab151436a813f0dc6032c06486e30932005436a810f000e1634374803503da10b41d286e51ec20dfa374c5b71df11b9627f83e08dc7043c2b146d5821e180205fc27b017d1aee75080c51c8d1ade72280c51d3d1aa60f28201142d1a6e00a87a4857f08f470a41078d52242206bc11d01fd010606b82bf043a041c02045ff8a1e008a2a2c5010c2615142ff8015021e1a6c0038fbf1e5a20a476c469b8c2615142ff810f051600541b880030bd21ffc6c38f2904021cf20d5c1ab191d198e0078f9e829b067c0a645ff8cc6003c2ff86130a8a043c0038d8705163b647df88211e59198e2ff854501e604fc0648fa11046168a2ffc613021e1ada2f4c3710006211a2a2c545002a043c30986ba8a8b043c30985e90b5a17fc0038fbf1e5a151476c45ff8c26043c33145e98c26043c74645ad8186031c3f6452f880636aa283c75f0efa1bb226dc6490dc61132205cdd9018a379a1adc29b022d0d4e0cf87530d490cae72480c51d450596297853106a5043e2808165021e136c1ad85070656102c145800306e2005444e87590f561ffc10082110802001c309881d0b1a1c846a685b3075a24942c8432b821e05941ad850709b6000c1b887ff04221ca43b98757113a001c309858d0ada16cc4a6832a8a0f043c0b2835b0802136c28385e9002a184c40e8e6e8a0f1ca43b98757113a184c2b544db80060dc4283835b09b61ffc10884db051610042d685ff018a184c6a187e31c8917fe14584010c26355c3f18e9e8b5b0a2c20080f3027e221406485ad0c261fec6b845ad8c261efc42e44db89b6184c71a80c51d21136e00388850c2616b46af8fbf125203cc09f80c90802184c3df8ebe86b7136c309835a89b716ec1b880030ffe0844100828b0c2635a477b800f075a136a145c57b051516ee3098eba8b5b3efc299c6131d85141e4a4850681b717d406d45078932000c1b886131d761ffc1008211041e3bdc6b4849f802a141a084c109101505962808164889b192431243bb8192081614c82050ac9063e35687ba82cb043c0b2818f0776102e30985a4881310b401a43bb802a0eec200881d113a1d6c24c871f0eb21eac00a80070c2616342d985910b92100411f87c910c60894216822b073e07941d282011a9a249449487208777184c397418f82ca) (ReplayFast.packedGroup 6 0x8440fc41778b0615d42c3838d075611741e9839c804f116c12a809e804b00940138143800a3efa012c02700060bdc01240f5808a08d2066c7ed19b60eac5e6402986be07741b181db0402087c491815a804b009c22b822b0052000c0eb81db004a044c07a84b5195632e465387af04861e3a012c1dd03ae15d42c3845b06c60d4412a809f005205040668025047a090c65c402583ba075c0ed82251256227c51a871d1e8e0e541cc83a5004a03dc01e8bc0819b0d8c1a8825503b2076c678824318a2273449580cd0ee105060a08ce3101633c20a0c437087a341207ac1d703b6044414d88fd1e7a2422014c1dd03ae15d42c3845b06c60d4412a809f0052308a036c35906c601b411a40298a9230ea013c027005207740eb81d906b20d4404c809b046e10b407a81410f96008a0a0c5750afa143c27981d703b2298c0b340f5804e07740eb809901ea026c2f287e88053009c0ee81d702ee009c22b8ce3195600a46348f5d0e3a3cec0f982a3198100a611581dd03ae02644c78237085a00a421f40ab818e05a2014c1d703b63d1c79d839903e612d41ad402788ae08ac1a8812d0156338c6558c2f047a00a40a0843f047a07740eb81db1e8e3cec48481ef0536080408b8569096a009c5ea4141991a32ac11e81dd03ae076c634819f11ba21cc112871d0e463cec7cf81ef003208042b48bd4805302ac6178cab047a08ac11280ab185e32ac11e835906c61c743918f3b03de08042b4823513ea0dac0a04027872e00a4013884e82832f5439d88c118a502ae22b8351025a15d42c3845d10ba08ac0ee81d703b2076c0558437194e23f411e87231ee20504439885f109e07341ef84f30286322c2e98169019a031462841cd84560fe44f78c0900be174a0a0c8fd0e463dc411e843703ae07640ed817f010a267c0a083df07f2016c4f78c0882830d641a884f30046174c066805518a2302426c81c2815708ac0a087950d723dcc48883dd035a0bd418e823d04721dd43bb8ca71e8e02ac02a86a08157075c0ed817f072a2ed40ee81d7039a076c1d2802508ea2f1405980430156077c1a482bd14891ae63ca81db03ae05fc11583f913de016c5fd8c0911fa08f438e8f471e761ae23cac1d703b2273404189a8828308ac0ee81d703b2076c44f887b10a6219c11e8ca702820fe44f78bfb0806017c3ca8ca282830d7c0eb81d906b20d8c1a88f7307ba0b6c0a0877718fe059c06286a1019a311a3cac387074a263235cc1ef0d72228207ac35906c608d40ee81d900f20fe44fa836b0aea161c22b845b131e0d4412a822b01ea33c46828795187503d62ba858708b603d40bd87a3185503d60eb81d903b6338c6558c2f087a09142e989cd125628d448380cd01ea314c1318c6888af115c1f4483586b20d8c11a804713e9115e41a857506be07740eb858706a2115c040812d0ff632e46678461047a00d41598c7d05462c1c44c8085145d115e22b804b10b9115e41a885908ae21766188613184d115e0ee81d708ae026a42cc1dd03ae0d8c1a882551876012c04c4835906a0d641b18234906b0fa441a836d0456011c004836306a2172412a81dd03ae031442c43e986a215d41ac857d07d1216604c8c230a93306c11f82250e3a3cec39181dd03b6230416f8549177920d61ac8363106a08d4400c0030aea15f40238800906b08ac0ee81d906b20d8c11a807907f205ec415c9fb19ed208e2ba83590afa0d4406383e8903707740ec800300f1202e21a84391855200628781c28fff27dc11245ff85b625e21f4c2ed0bfd0f9e0eb81db000e234a1f1cbd70c262f221e5c9eb19cd088e1b8822b07f2075c0ec83590b0e15f41a8812908460f2c1f483e307ce008c11187cb82d20bb2111c02305b60d7c0ee81d706b20d8c1a8818b0ffe03143e58bd712d620547cf8c310e46026411b82228fff008c1ac835105d90fa61e5835906c604a411583f906be07740eb835107d2000c0c5809b17ae30c440a896a8ba32ffc5f88bf505ca0d4a1f4c1290afa161c1b883e908450e760ee81d707390f2e094857d0b0e0dc4211858303ba076c01e803b043a0f2c1f4818b0ba10fa61b7835906a2002419183e90fdf0bb401147bf802a004c5f545d18a8a331226cc0c505d90bde14c82f6825301b41b889f50b6e04a226ac4d50fda0d8c2c386ab06e2160c1e687bf0ba21364619843d19d11fb642c8bdb075233a23e5c00f002a2efa094c1290b1917462c383710b060f3442c85f509b22c4c2e88b7489ab161c2ba846306e2160c1e681dd03ae33c45f18c3b07520e761ce84d51136022443b44d583ba075c26a47bf8b0e15d423183710b060f3461b8bdf19da348c1d4843d09b1093e2ba81dd03ae161c04c809b049e116a3d2cc7d02f630720e1c5830aea075c1ac858706a2008c0e182ec8f471e5461d8c23047e10d44884795886e05ec488823d19711e3609984a901d51dbe25688c51326053a256c4a7095a053a16bc2d704ea087a320c1e703d2082c32047558e5e07fc19e811e8e93100c7b1473983ce16040f4472f83fa09bc0ff40e589d6039213dc27b01811c4e0ef862686470dbc191448b8092002205ec48b01791c1610a81e48ddb09d44d2431b80221a72163c2c706351b7612388c88d77093437d41398f960892072c0e50271193604c864d013914c62988196817b)) (q (ReplayFast.packedGroup 6 0x25ac4a48c128bff115c0ee81d903b60314012807f181a03ac24b81dd03b201fc4ac8c1288af115c201840d1a01115e08981dd03ae17fc35686a10efa1c7c22b8c8d07ba10b464c862f013d115e0eb81d90096194c0c5861308ae05a2329c98f085a0f7467b435386a6194a33cc1d903b619e4467471398ae184c62445ff8bfe0094350871f00021b0c3898d01045a089403180830ca51c4e01286ad0efa0f741ef842d09e6033401182370d730b6c7d344d589aa32022ffc5ff185d19e60ee81db1232016442845ff8d5a1df41ef84f3186e008c11685fe8caf08b461b435383ba075c0ec8353134e016443c435383ba075c0ec806100ba216a089c113004a159401281d906a6314c6808175081a08b44e14353895e1df409f835906a2180427987ee822707740ec8113004a01fc60686a10e3e08a411b86ad0efa07740ec807f03ae0d4c5f3809f085a1104609435387aa0d4c27f8c0e82270b6c089802288a301342284655809a263a329c1dd03ae0764510899d00b621c231fc0891f4d183e0ee81d911622bb402c89f28bcb067c4b745cf831625aa2d7c1a7184d06d60ee81d9036905de0bb8cbc8b2f08b42f04573885a04da013c57506be07740eb858706c60d440ed821f01c2009a239c473011515260eb81d9009e14340b44521874a05421f4c1dd03b207841f4450f83ba075c0ed8877003e212a1eac02907aa319226ac61312d111d63098cd887ab184c6364385805215d41c242398c26339a0e1c86f005d05de0c58cc4822715d42be813f0a1d02ae21c86e4805302ac01288230226008c0bb858303ba075c0ec83590b0e15f41a88475005215ec1768cc103862f2465e8bff02d2012c2118403184e10a405283d5198e0eb445540298156208c0ee81db047200ec10e80288473075c0ec80ab1046044c26a81690471135600284d488eb02ac012836b03ca11d410880a909a9136600684dc89ab02ac4118113004605dc2ba81dd06b2161c1b1835105da33040e18c9f13922f240818bff08ba32fc6138253086e08f4052889e88eb02ac01281e506d6208c089802303ae0d641a881db02220bb40818679140e00a60bb835f06c6327c4e4821f005232fa055c1130046075c0ec835906a20bb41ce80aa87df21a44498061116503360ee81d703b2033429083ef15a601644e543ef8106021c537426189e60f7c1f0842d019906b600a86ac822705dc11c850d022632f41b58cc1004a07740ec858702062a9c5ff831d144a0774665822d111a13cc1ef877d0d5e08943b986c303ba075c0ed8c2704c206b45e48087144203841f78a22863b101c665411382ee08e4063831d17fe13cc0eb81db1982100c1ef87791f16044c25a8cc505ee312424c849488af0c746608bff09e6075c0ec816705b618fc665431d808e04a211cc17703ba07641f482390092078465e812983ba07641a3812900f108e60bb8cc503ae076c5ff831d197a062c0098457197e08e45e483a90f9a12d4089423982ee32fc662818b047200a464f445782ee0c7465e8cc50316272221fc4971e610f9e012807e873b0d641a8804f05d900a60ee81d703b60444089803b053612d410e80288713335c1f4423983ae076c158823902210d6e1ad818b05ca32121adc2e5191d0d261da8150863b200c2db83e882ef184c0bb8bd70472075c0ed811102260a6c15884b5098e32bc673824f83ba076c01d803d04020e940ad4241896a1f320bbc1770473335c41141778c26075c0ec81db0222044c14d82b1096a131c3168caf19ce08e40bb8fcd18ad05de309800d19ae05da11ccce7002e160c2c383cd19b20ea40ad8201040e16bc685417787d21cac083842d1862012c4c741438aea07740eb858708ba179404c41419206087a07ac0f5028600942c1835f03ba075c0ec857d06c6076c7df836b000e07942b983e902d2059c32a8455043e1e0401e40f5828600942ba835f06b2161c1b183511f7e16cc33e836d07ce0794127838908ba3f1412085f0819b07740eb80cd01ea050403088710112221a0a0c1dd03ae076442f808910b503d60eb81d900ba021402d899c819b01b402d879480db07740ec888f00c2219a012c025063a01b40668143049d0336066831d0aea161c22e806d0b0e16cc33e86d6819b01b401281431f7e0dac423406d86c60d442ba8587063a116c07a8259004a15ec4a7806d0b0e0d8c307858307a60dac0668839105e20ec1ce85cf187501b6012857b063a15d42c3845b01ea0d8c1a88259129e01b4503822b06b2002411a881b07f208e41a4814106b633c45f181771a3d0d6e0ee817b04861dc45ea801b113d0d262c383630c1e160c1e9857508b630bc5de8c33187630dc61583ab0b2d01b62c1858707a60d8c1a8825906b2000c002858d00da08d41c381c3019a195c1ce84d5185103d60ee81d706b20d8c07a809a863b08ac0ee81d706b20d8c1a8882b063a0b6c1768235106a2014400881b07f20d2404d842d1ee50d2618e835906a20db401282ed06c608d42c68653106a3efc402881b0aea161c2308259073e07ec1c18712863b008c279882b004a0db411581dd03b20d641b183e9046a011c03c8fbf07f221941ef87730f7a0c743098ccb199e1b34663431d9a1634443668d1685eb30bc5ea881518190af65ea811d18a508e63d28c68819b03343f68cd2839b) (ReplayFast.packedGroup 6 0x348a012c05910ba00ac00c83d5004a302460784bd00aa1e9c6064025805601641c4832d0052160c2ba8587004a11741a9805b010a13241ea835301c203dc0ee81d907dd00ae1c4801903ae07641c6804f09e605ac16d806d0056015c7d38055004a0d4c00c83d50d5a1df47cf8723046e020c04480cd01c203dc30981d703b20e241c6804f09e605ac16d82271982044c0ee81d907ba0184434839b070d015e00c81d703b20e241c6804f09e605ac16d8fa70486015c60b402b981e00ac03640e183ba076c33c81b502ed00ae1c6804f09e6075c0ec838902d60b6c0ed811303ba038400c83d517ae02944378fa7046e08f465781fb040200ac017811d074a274462b406d90ba01660eb81d90712012c02c81dd013208dc0b582db00323e9a02cc05509e60164027405b83b2183c036805d00b6271202cc38d0712012c089857503ba075c2c3809b08b6050c4014055865a0e22027c14d009e32fc0a68239009f12d41c4801902260f540ee81d903b6038402a8003008e013c01283a101ba10b402c80f701ea0d4c1fc838301d60d6c15e40f580323dfc0d54059896a03d406e842d07420e941c48055009e009402381db02260774070801903b20164424884d0d5a1a743be86bf035600b403083db17a901661c4804b009e037421683a1074a0094089804703b60774070801901f2080402c8bb9035600c4360877c80b3076c08981dd01c2161c2be8059084e05da07cc5750b0e0e24025804f08c2044c1b588d103f5016600c805b00b20d6c17a40f5871201540278025022612d448281db03c1015625a83d500aa03dc66b80dd085a076c08981dd01c20e2400c836b07aa15d42c380f508c2009407c86ad0efa06ac1a983f907b6069415e40558aea161c0d38055044603d423041e183ba03841af8363043e079202ac1a7096a0d8c1a8837304b2078411183ed00a9088e25a80dc83c3044c0ec81dd03c2075c1ac836303b6215c47788d5126208d404182231239069e0ee81d7013610b40d380190d5a1df412741ab87c230320a6c3cb0712053408981dd07aa076c07081ab04c20f8c12d811d0a9203143894261822607640ee81e117fd096e0d381ab184e02940ee81db04b60e220d5c11303b207740f081a703b603841c4813f07aa184c2a483e31862303c0d580a5023a096e2868856829b0e2400c81dd03ae053402586ad0efa026c216824f849e184c1f08cf6849f0f84660414d849e0534389424f879621740ed811303ba0384012825b05b6093c400834684b700641ea869d1fe60f8c08e80fd10561ab43be863f07c1093e00c83d503b6044c0ee80e10d3a1afc356877d004a0d8c1a8802307c60474473829b049e33dc6078261014a094c47a802a849f184c6608bff063a0f7a111c05917cd05fe33a8cec81f30114012834680ab200c0894019822607640ee8019004f07840128aa707d1006600c835106be0d641b1822300160f8c08981dd03b60f2410e8042803300640948011001605345df857b004e12d462281db022607740708c5107aa093c1518c48804f00440058bbf0af631140ed811303ba038462883d503ae03e402a80f700ae05fc01e8027074a000c04d8099085a177a013c1130ad20754013417f98be31442ba81dd03ae161c1b1835103b6306c12d8463087a05fc42940558022002c5df857b00520d7c1a882b300a905361c480c505ed01560ee81d913b2015445140f987aa07740eb81d903b603e413380550f81017e7b8898680af044c1b5858d0b6a03d200cc11303ba076c02b8019029a004402f414d80320c8c1f181db0226077407083d50052160c2ba84c9029a0f9c4e881128647044c0ee81db00bf2ee4070805e8033075c0ed850f00320074472405f86a20d7c1ac836312d60f5401485830aea132460484bd0739015e1af835906c60d44191822302260044005805707060e141ea805f07cf314425e8c5680bf07640ed805e870b044c0ee81d903b603845df805f853203c202bc1dd03ae076402f885b00ae269a02fc1dd03ae017c02a8878864704a40a6800b0022044c0ee81d903b60e140708bbf0712031419180eb070600941a9439d87aa00a41af81dd03ae0d440ed887d11da00645dc857b17fe0acc5fd82a31495088e4f8896a834b03140a9414d83ba075c0ec887d00aa26b2094cbff0c26303a089c1290226053411185870afa06942154129822605342be858708462004094435b9efe0f6a176c2010f1106d6030884c82ef07740ec81db0cf2231c02e88488227044c0a6c4751979044e089814d02ee1efc012856482ef07740ec83e6829b044c00a87130226004c1af835906c60d440da85cf05ed044e1ea835906a2044c196839d07e60fd4350841505da008c279814d0bca05d438982f706b605da1fac113065a0d441ac835f06c613521f9c11307e6013442e43f3822616dc0ee81d706c60d440ed83f3085a0fd461881a708a2339c356876b072a0e941d483a717ae342c02188af01310fd608986130b5e0f5430983f5097a32fa1fac1130b6e0fcc216872b13d50e76089845707aa0d7c1ac836306a20e745f381a70caa3024216872712d50e7619680290ba216dc011839d07e9174627985d088af044c0248128822707740ec811308ae17fc1f38bf48bff17fc22b835f03ba07641ac836306a2009403f8c0d17d6))) (q (q (ReplayFast.packedGroup 6 0x14cc1f5801f01fa06741cc843d11f603cc79d813f0043184c01042c3858617a46c580f51b210b0e70780f51bdd0086010800b074a10b400b818b000603242348ee512aa03d405082c31d6d11a6216838d000e000c0a8838708d2173c050809b090a262403981e88b9f13a42f48d8c8817102c06280f51d51102e07a8e508113003479d8ff31e8e000c1cb83990042007c21681f103de03f41518237033a0224050840a8a6700342998613065514ce3c584bd0ba2173c29945d18f163d1c25e88fb01ea184c78245cf9e763fcc7a38003072e0e64010801f085a07c40f780fd054608dc0ce819f014237fa2dec33d066e04422dac5530aaa17c22d7c2e51f4d169e23e85f08b0f0abc1fa44c18aa600a4260845a8b0708fc7034581866e0c9a290c09b08b214822bec4c1005115ee3098d608af30cf412a42e98cde0ba22bac6131e4915a621b898c81bf037c339455d8c2636122a8c485070d15263098e148a6f1ea42cd452f8a1600a2290c447005102562de80948a1314246f8450f8ac23612286ce0103163832284c6131bd513c63098e72830b13c40c281190aa200a222ac4550fe6038a27cc3c702a213ac01e444b83da0ac403885a70895137e15682a9004d135621c89330c71010e265891b079202a4152821d00e6010c072c2d101c9133e12189410bea108c256c7b711e6103a243c3a9086a263223ace710c2639ba235c045016a193213dc02504f6118e244838688af14240e2445183122a9a225c4c70c6d112616f8f3d1f0d10ae0068538834f0ed40d344238486242c49f8a6c85d30ba432f409386da0dbc049845c8833184c6bb44178c263c3a20ac6190bde07a2209cd79031636121fac5710afe13220f0c5b703c10b5e14c85650ada0b5c31242098e5e07fc42a820887e706240744059882e104c22480590e9600a21f7c3b100510fb623d848901350fa60a880e3090603820b2c57902c9069e1d0839f034e0d7a1f3cfad01f90f8e0978110805b21bc01643db8b9618da1eac2110ad90e7634e8ff301f909ce2d982210be209cc3a8414985460b947a7405b80b600141b9800f0026052469880450092159469e8d811b0e3efc115840102f636220a4c613000a34ac02280490aca34e46b48fbf045635bc0a48d7087371ccc397802686eb092c37d42339fc20e720a4c40102f501be104833d02cd016e1cd8373001e01bc2b282990ada236c1ea81491a9e016c6b5414987aa0dcc14c86590aca08ac1cd80f700de003c06180091fca0dbc6be86bb06ea362202dc373001e03cc02d8d5b018a06247ea405b81e6003c6c383730cb23614119822b06e2067c17285a30e461bd40a4817306a63f5408781ff01f20f3c15e805b149d0f561b982990cb20e6c2b2822b01ee01bc0c58fe50316003c004836f0b160f2c1ea83750c2635c21bac00f06b20e9c1ba817b1b050f563098d6687970934235833b03fd0e7607b8295004d01be1cd8373001e0a6407b83cb00de1bec125839c8797003c0c587331a7901be14c80f711b615947ea806f0e120e7669e86131a710e6e009800f1a62184c69543898c3607a21b9c373002a003c3098d42870b0e1400a8013001e349a1c2c3851a8a002c6cc438580220034696438386e635dc0068e4e86e700540078d4886d31c2c31c41b38ed23dc43ef40af815e299c0d9405b8662016a08fc305023d0d8e2a7847900510d7e2a9805484a70d2c1ab825286b7103411685c68613043c1de422383d2079414482010c1a088c26d417182e205a4184819a86b3242c21e872486a70aa415680cc86a319f42d982210dae18244af43478d9e022a1a0c5b70ff10c8e1b484ec83bb02640ee80a0863b1bec155833d02210c4618883a712a10c464788eac85ef100429742f5880217ea171c3f906590af61d382bc85b3158c69842c78d660df415ec3ad1af9065605c807881d70654075429f9f9e380a127c341049d0a3633e84ce84ef0a04136834b04b1099e270802884c30c2c01341b3863e06ca12dc2d909e23f42127c55d038d009624280248473011438c831300f102c623b80b08447125c290421f8bce37c2104c3050662009a0fbc1fb03fa079c0f28019866e00620f0c41900ad077623f827a83b735941d38d6683b3075c6b28d67074e35b20ebc69303630eac1d68ede82130b8c2a582e50362042433b40a7847a08fc053407b88f201ea0dac8091dd502c613580b0835f0b447f541ab81ba28cc2a78028834f11e40c0c3c3070d05fe1b680a9043a010429b8177878200fa04ec003013905567cb81ee806711ec243822080330064019414f803212b20a6c0190c81050e00c876e8253006426f411f80320b1a089c0190e7103e600c875481ef00643a940f580321b62070c01914ed033600c870e81070064188406d80320602030c0190bb9016e00c858080b3006414f405780320a3202ac01903ed013e00c81ae805700640aa40298032053a013c019023d009603982768047186c2d84019822607640ee8027004a00642be8587084d00661c4801905b61434011401980323e7c3918129005600a400c83d50d5a1dac1c482e1085a13e2015c6751a2100a601285870afa109c00c8f9f0e46075c0ec8389009e13cc0b582db025205fc1c482e1025207740eb8209089600647cf8723044e195c00c8f9f0e463e9c1138243045a) (ReplayFast.packedGroup 6 0x16cc7e14709877a375221fc12b0e110ae627f86a505723ea47c583f9085a1a8c21f80dc90933d4c6e147698ed23dc41e1464f800e3efc3fe43c3886a261c3eb8394848319241d283c30482193a17cccd71dc1034e44b82f901a520ae4158f00908f3efc6aa484380963f8a41cc6131b0120d62068f228c03100c35688130efa12462488600905f3bb41de8dc0880b12642028ef88a8336fc1de8eea8937146c24d85408d7b080435e47bf8cfa19243df482b89323922411c5290841206e1e480e28ebb1d741f54815880624da405c3a5112d041e11e8fa7050a041a404c6131ba120167df8d708dff16cc33e86ff01a1200e216803509d1200611f81f28ff33efc6c447f78c2638423f9cfbf1e391fbe7df8ef28fdb184c70647e9886a1b923e5c43907b9169e11b842d0ffd154e2d9867d0b4e0a32264c55309911bae32488610dd618ca3e0c2af1f89105614d81f3046e0a342f8847d082a11742a782fc8f7f148c323c633096a191a3d2cfbf1e0d1e8e7df8dd48f2b100c15c478f9f7e371a3c6ceed1c7e033e2018499019d1e0e0058538865b08b47c34059865a01641704585885a08dc2c242c18582167a3c0cfbf1dd1029e322869c805f1674053802e8c1f3efc78045779b1e103470944899f7e3caa240c6131de5066621a8198832306446f441999f52124c39541919ea636ca097ca07056216b401a860f0ab626e2075c9d10962030c7f1812f0d4612041e9857702661224075819103311b3e20086ce8cff184c74a46459e763d1c33e85b303e207bc14d82371f8a19142f8464f86d61634318867f0c9e1dfe070861e8ef3054425281608eab1d5431b45cb8b96187a3b7c3ab0a8f10d42a3475d9412136a3aac3a50b951d4e24787cc8ea313cc17e474b874e0dea39dc23705191ce620180131379191e14d86468b5317cc2d4473788061762392cde71ea636ba35ec3a50939138620180ce8223044435e811486bf0a642b289d1027602f2162c11504020b1202ac3f509c20152193c4df004e0c9c0ff4263837e02620bfc2990aca274401c80bc82ef0a64258844d05ad04be1b5812f04c6030c25886a30fee03b4187819881e30d7c1d040bd896203c4351408f843a210c0bf894302ee023c05e46d59d5e184c74d45ed8c9217b443046479e8e3cec1cb899503e117b631b833b128a0aca17ac3a705e914d621685ec878f0f1c36a446f802a0d12164c4b50c7a191c164416d801a05b21bdc535072e123c249846f06f514d63b087650eae1ddc1bd814589220f7a01ec1450079066629a806b03310e76005839c8a9b0e9c2b44127824e153479384371e3d153621e84391e2d058e2a6816284cf15341334721867e18ea0dec1bd01351c4e2a980288e1f3e5c0f8410f8316043c2a28efe8c1f131c08c44438886183a385c3870d460a2c07a84e707a51bee2e486fa8e1302642ad845a8df708fc10f457d8bea15f2334c5f5047e18fa2d8ce130bea3842186c30d046909fe4af827f0cd109e613c85b08deb10741c346d98a6601522bec73f1436195a261c4c30af91b5e1da86e280db1a8c03681508dab0f1401446cf8efa1d7c1ef84911ea11b064c38f651e711a4e00980151b3d19e6009840d0cf1144e206851306f917b639f85ed0cad1a2611685a28cd3257c2f78357072505d60ba80130cd20df233cca1f035119de00985f68af715ec6af46739be608f475b4657840e1672190c003004e0c8407b46558416083401345c78416083407b8525852e009a11cc0b50471074620085c682af074429281568ca719bc31045378a6e1f1a1edcef90c263c8a0e7c4b507b5040625e81008297073c0e8814a8c9b184c7944305860a3c22130c33104c1134e26984cd12c913261b684c888a701cc22944e189c213221fec04707f9122e1b7848a8c8708f416e46418872090c7ce463f845a04e2317c40702ea0044344460f889e00a2306c5b710051826116881487cf081c16f419f833e04741f3892c8c0f0ecc3a542cb85aa0b2a2fec2430e6d04d62cf859d0d1a190c2fe81348bff184c78945fb887202ac1e8c3d114d9177e0628ea68bbb10e421144a1925a1b6c30640f181da03c406284a0835f2a540d78291027605422c1c5dd0b0637b22eec23d04863b222e8c4011ea20df42e7c497074a11522d5c2450efd09c630385aa84db09b413883928aab091c26f839a8aa30ac408c43b7943a0edc1afc53306be0e7a299c12b121d01be1a7806e86d301240f04333801e0cca0edc43906d106c60d881da89c716b47f244a386de1e0a244c0c30f190fce06283f28127156c049418d8a960632234c4830eb9102e14c806086c714a41b143e9801e128a1ccc6370aaa18ca143c2e5050d00de2448037017d0b0e11e843703de3f2c1ee402d802a047401640e3870e0fa407186490ae21b52060c0030142026c06085511311071631d863307460fd42ab816389c600a200fc791003e1ab207ec1630389030600183ed131502263098e3c8043184c75b401f8f163d1c25e88fb1fe6005c0c5800d0016222c2998f3907320fac216843d074a007c07e819d08d2022401080c11c6e38e42f487208183000c20583870586028404d8247090a03042f488651cbd00863c584bd1fe63d1c445853307d6007c07e819d073210f447d80f31e76031401044698f163fcc25e8f471116)) (q (ReplayFast.packedGroup 6 0x1dfa31cc4ff1ed50f361e686e2858b0ac4162807086c712141b187d281571c7c3bb80aa8c1f1ab43b5877d078511ce00580a508e517ee02280b5047221422d8c4bb1f261d943ba87de8b5710d40d987cf151516562038011026d16264c687d7026d161633a800b1f411506005851e8a6b0eac2be4457889e115a220c23f06450fde21e8a8a87830eac29a8394877f10f44c6432391fe1c8c0d442dd8756081c4c681c30b0a0b720f9c3a501e106962d682b10d0d05262d681ed098e0ac419140ab8c7210e412183f70e9d01060a481db1dea07cc1db81db029202ac36a836d0012012c6fb8a611b7e0a2c75d80411dee3b842c686e9081a06920f9c18b076e3b820edc3b70322052405581db021e3a5c06280c71c7a0104772836d03e60efc6f987811dce217c7cf8161002236ea0b0c161016a0e941e082de83b706440a480ab06da00240ed84410a82298402580410b12100c2d58dfb047a08142ca89491c8916ae20185ab0ff637fc3348dfc8b57100c0d285958ff602cc78345899b8636343fd8dc51106371a2a0c36d008206440a480ab1d3e150439284030ff63a8c3348ea08a8308f41028e2512923a82220c36d00123a5c0258df303e70104772836d0f02150477341db86da00240208e9d1dc63bf4530804b1b8237e42018eff034b08f41168679027216543c44191876e05240c881a50316183a0d2c14901560db4004860f034a2984025828b1b6a37ac20187fb1d8605ec1168ec0834b0a2c748419182920a2c75e4149876e06440d286130156064436a836d0012012c53081491e1a38346e7823d00263e7c39181a91e4506962a286f682930644309814881ab125c06a4191876e184c0d281db015606441b68545001201040f9801308823ac402581071c211106201801306da151400484410096041c3fd8e130cd23852283c2851f4d11063fd8eb30cd23ad20f9c36d0a8a00240208db31ba2012c6c78dd3080216ac3fd8dd4832301042a2836d00a629840c88eb11d6610042d587fb1d690696283844103b60db430983bf1f7e3c4c788823f0a82380c42781a51d06393c151874d03e600443868dc90f520f422a0c5dd128208ac38886a88a0f010420b44418156184c75341db8516076c220861306da15145308db908063efc76d8ed9045a05ec0a98df088830a2c055867e87a3058405a83a5124a0f06100887883b70a2c3098ec680c71ab47cf80010efa1c8c3618062807307b403882b100721a1a055c3b7078202ac1458ebb071a076c770818b07a237dc2a080411dee3be420687fb0cd23bea1e8c3c101560a2c75d8ee107a23904204c0150f650f461e080ab0516216c75d43c18c26076e3fd80ab1dea3c940ed83c11e420a2c7688f2305ca20842fa8e89081220920edc0ab1dea3c940f68e89104205261458ed0816702cc3e540ab876e1fec0a480ab03b60f4427f818b077a11046e38749092e20ac23bc29910b91106220828b0082062c1de836d109236d411f8dc508021ca42fa877302721d5c115889d0aca365a1e8c1db021e052478080411dfa076c055828b1d7a08fc1c6882f08063bfc1bcc5f50c7d076e0a480ab1dd23b8c0208ee505163adc11f813f06da3b9c2fa8245085a03740ed83bd109a256c31f424587a21b920edc205103d05263098148831b004c36541498ff602ac1458041029215141de818d048a076c17287091ba217d44108825081236a2122cdb903b7004c11683790a0d063676c8f2d1ba6100c172823f104229ac2048e8c82930a2c0208ec71e223c4c78785f505ca208443f8824815716c40a486fb0ff6010400b828b015637ac6fe8dff0e5202ce7b8885e815717ec22080ab1e0e252442d8e48815713fc0558439048a16240ed8775031a3e4c38188070116175c35a847704d602ca2fdcebf1d823b0c12185fa8df705242d8836d1be63b9c3c080411dca17ec122860f85163ada2d8c1491dc637e40208efd06da3bfc200828b1d7a16ac30741498c260522220c0130f2905261458881008205246f887fb1c2a16c441082e5104a10246f141498df61fec17285e70fea3e940a480150e463dc4442840108821f2c21680351d1d22161028e64910710042d5c5f50b551bee0208ed71db21fec2008edb087217d437d840e91030a2c0208f0f1d8e380c3fd8f111e2617d421c82e5104921fe21680351d0521f600980111c7921ee11582228e93004c3a448798526146243bcd6d124a35ba43ac9710c5d21ce1658fd090e3003c26e486f85ca1f5237ac3b10de921b61b98e53001a35ea435c86b001a0044695486b9a86002c6cb48699b2a002c6a045fd887217f2433c3731aca003471e48659ada002c6e1485f8e2a1c8c0e4485d8dda03ba42dc23d04091ece2e988f70c851bb60f386ed03d1144e14881e689a72504350435788021f8a031c7b3080e06a40438062811f1004489404180820db4047800882af0c0c0ab42738cfa09ca1a6c0130a2509b61ab826c80df0d3403740bd817a15920bbc17f02ed0d86062836082ff05fc2b6447f89ae134a1fec0c507f90f8e06183e2812711fc049418582c60612243c00f090d21663af848f06fd215e1d3885388060dea017c207075a2534017873e814f081c0534445888a243a16fc2df14362492428c6a30a6201e2427c36d0205212e2168237109521367a98dba9097) (q (ReplayFast.packedGroup 6 0x38f418d87ab1e763d1c42f8ee90b6619141e082011dca079c0f286490529037e06f840300be184c202828488830e9406d428586d63efc3098f9f0e2a217c6ea81a7050a3caa201c0df0c26017c4938403080b00340058d9e8807183410142859e5a0a143d642038c261ecc02f80011f3e057438a885f1e3a3c9470a8e670b1210b41208f2b040e0eac28f856b0e7e1eb40e18031096a028c74740df8c26086c02f80df1b92393c3fd8f1308823c4206fc05f070a086c06f84a30405037e02f83850436037c101c61304ea3c4a06fc3851f3e1c5435687c50f761dac34e86130b66037c1014285850a1612101cf0b07823c3a06fc4250b92184c2c78fbf1b923c347278f0b1e2219f420385950c8a08b442085c5086610bc10180de876b1ecc6ff438180be38f46dd8ee9047e0c8c77340e3876a038a196c43908e50a560ef82710619090612080e2809b070402640a3846e0a6c051811b013a045210dc05f04360a541968d2b1a86359c1b68d6b100a335c11f85231ade19ec44e432d80be0dcc3098d7d1a621fec66b8d891b0220a4201881d1a9d0a5610d805f06e60e0414a8cd700be0cb46cb8dc11b7e12644ac8dc4865b283c7cf877d0e460db402f8fbf065a12442028e4089231244270432d9dfe0cb4780429580be36f471f82951b7a3bac02f878c88ab1d7c3e285d08703335c1c0861308aa1fec4388dd488ab017c1b9861306da017c7df88151cba3c8c2208f248703086c02f837319ae184c6e586131e2a283c78d84030ebe1f143f185d11e310a761b98936852b128c779823f06463bc213acf9f0e2a08fc28388008437017c1b9821b19ae09d46988d810806138425785d9125e125c3e28d85074a11546c3427584ea373c19984011ba509d619984031069086e1b9861319ae086c1d48d2b1a86033c6b4421b8a7a184c72088531b2d00ee0f28691071600ea109c42d1f91081614a829c83e30e9c53241418ac63bb202fccd7042609d414c856d0aca1a2c0f5805f06da01043fd87810282043c1de82ed1bfd017e1098275040a1594115805f0d163bcc76f821b03e23bc213ac2130c260e04102856504560a642b6805f0d1607ac13a85ef0ff63c6c10d81f08bdf184c78e8545077a0bb470a4275877605043138041092e3c746e587510e91050613a823507760d540a0438180be1a2c78587fb04263c4a102c05f040a3bac3fd879a840b017c3098f150ff6084c792405f8aca15b4100805f070217bc3868213040a08dc2058f011e0e3c14393c4010e951c3677b8ef9074e056c16f8efa8bdf15943458205046e08fc2058ee88703017c2b682010702159414c86130bde1c3410982ed040a08dc20586131e5a3cac70a8401074e3f242168f7b0fc63622386cf231e4211241d382de8bdf15943458205046e08fc2058f12889b217c21a899088933c840ad8f248703017c2b2856d045608042f7844d08921c340ad86451dfa3bdc6e187590eea004c201849107011c3677d8f011e0a215c6e3444d8bde15b410085650456017c3458449040a113477445ef8ada080402f86130bde084c372861302b619146e880130d391b967928f2b0e6e37522f7c56d04021594115805f0d161124102844d1e25017e345838d043500be02f885e801f003c0174523808235a2254c027009e0ff60dd83fc85db079c17681e88593122c02042c1819a07920f8c401089a1b94488415b874e19f40ad829b1f8a0b24319415b83e2056c38684b50f520b02226c23708170a342a985ee879b13cc486426384a2098a10dc56d042e087414c821b089a19241e684a90a46194c33e80270c660abc2058a9704bd1bae2d981eb0cfa192437588610c6608dc2da82730aa611721e6c44d0c9212a432980270d022184319858707991c5e00984dc8e233e6435781c8868f08f442f8439068d129e2538992857f08fc15f468b83d605da0cac045083a06520dcc231019a013c0dc83fc85af12c40bf82d68c7f217c751434383e207bc14d8237068506be1b081af0ef5181e73f84bd1de511163d08607088a00a2289c76910bd0bb611582ec82af1a2c0ab40a5801602921b1c57f06c505262b7863e807300e40a443d7809626020c8c3d7032100e62d68038817b0a6405e41db87ae076a10dc21b0a2509fe241827e8db31b641d043e193a21de21adc71107c106a60d48c0106b5105633e85b3086e0f5c1c683e10e2e1dd425a8f3b0a463f1443084148e4b005424946eb8cfa19243758633085a09ca388ca710ee902ae25d80aa892710dc7d484930f4d1c263098d868a7710f429d46fb8d3a3e4c35687d1087a090c3ea87270bb6042404646f18c263caa374c6131b11044650382b10221018e00580628dcb10b4378813886f3090c1bc44eb8ef613ac1f940a5814a070a365cdf9031637ca35acd6b03163592354c6131cb9112e3ce8e088293112c0a445e9888a0fba22bcc010d99110e36688eb130d0fb6200833281fb115c2f48f8d09ce000c25580e1088603f41f645e3823a178c49646a780963f92343c0b50a31035e25e80d68cff1a9c06b45639dfa3b8c77f85631b8119d61d383a91b05113e14b8626809b01342b8844f131519a60068a148aa3335c02043ef8f4203841f742cb85620b2a1f7c151132623143d083ee830310740c042cb8aa2045416580f882eb10340ba463f8c96) (ReplayFast.packedGroup 6 0x1ab43af869d014e24d470286450402079414982038582094420541bd840e19120bcc6ad0e121d7c0bc8d790d9e36120bcc6131aee1004163415580be184c1c1410380020dac7df8103001a080a081c5130dd10006058800102060a5449381811de6008c26c8d66820702c4000810302aa0c6c0588001020605544a2805f02c30704375415580be219c3568f9f0d3a217c3df8ee91e021b3c7834103924e060401189270a26040c6b8402381520874152891b0792255c0114103924e02ce00682408003000414a80011dde02c4778836b02aa359c0818fbf01661fba081c1eb00be3bc41b580451fc606f405a8ef3047e3bb4109815d1cea1d8c081824504da10b412a81bf0135057605a84f900be03cc0b0415586d6003426e87ee800300040bc80b103d6055411c815d09d211bc3398ee91dce1c4427d42399dfa37ec3928ee482bb057400a83a70f661ab43e688591bf1057610c8ee31be60bb420a829709e613fc13a80d105d63a5a0aac0b1000205e410a815502ba3c120aac1551e063bf44a48ee4842b10d411f81ee82bb0b447744155816a011410c805f0b920b44771815d085a05540f7823708160a3446f827f0e3107be0f7871d0eea089438383dc82ab086402f815d088e10b47398687097a080410a81550d561cea0aec0811ef60d441248239062d0006000805f02f2219c3d9815d1be50006058804500be05e443380011dca0b746b2417982f2249c2898dff1e0e3c1411e83c682f302c40bc840c842702d4022843f1ef505e602f80b509f20864022836b068607a438c829707f209d41c981bb02f2026c1d282128687144c02f81bd1e0201147f180b5043208ac11880cd0d02107c1f080c90d0e181c1d281bb009e08041cb8f8f0685107e07981bf0b22026c04c84ff0b4d103605880450a2610344938d7105ba3c12206c51306d6003440243c78366033a1e2c00d0f650f0611e80ce85a30054356875f0432017c1d3846f06fa0dfc21683f910563dec11dc23904a209d20aecdf91bf605f469c4001802a014c000815d1f3e1c5435687bb0ebe08ec1d4800f117e3c0a11dcd6f078235b20e0c0a9019a011416880b504c5042e26580a9043a0f2408540cf886e033a0dec045016a3f8c27c81c1016a13e4022836b037a05e41e283c701c223120e0c0c90bf6011420e841f0052070429041b3836608ea0dec047016a11640de4295852a3b7a161cd7d11c2115214acef112923bb2058c09d016105063568813125e1f142e740b18ad602c47708dbf1df210342d08ef4819f0b0c47b8910816302740a0856b01623b9c0678dc4816300c400b805f0ad6086c4ad80b1128e36ea0a0c56b00be086c356875f00620a540a0456b8b9615ac04e8ef88b9715ac2e5809d1de1172e04e856b06d6144c3d2421984320a4a2b5c09d0062005c2b585cb0ad60dac7df85d109ba3bea2e8c4070161172e1b58dbd1b7e183c3c7456b86d6017c008856b1b7e144c3c745b9802225da2b5c86b002201046de44538792087405484cb08a600fa2b1c10f0779042608487e4872b3b840c58ef483df3cec7a383950d7a07ba2a8c60b163515062a283bc8a7b353c3da8d5a884701142dc4303874e1132059cdf509d202cc21189410f6e23ca11dc7230f7223cc47e40b1845a174c356887500020c8c4bc87c50d8608ec3f885c500ca180c18180b105ce1d043684519801a004469745118d5a1d7c163892f0a223c62283c3730a0e35d2168c21d0d0e0b42283c373001a393220cc4d91e39101620284191a9112be02f871110d912460058d9a883310140088d30875f011405a8251075d100e0dd8098875f02640dd839287171b6c35f887a83371bb418786b103361a8a1c0c23f0bad0c36198827485d300346b94275804e0334382421b90fa365c00a8dba813b00c42a8809d0c1a0ba204ec2e90c2602741b5805f04ea086c0088dcf0a261e8a10dc36b00be3974289821a84eb372c0088e56813b0ba41b58613013a09d43d1409d85d2017c1b581071f7e0c341b58fbf0c26041c02f82750d423c947338e150d8a1624216809d1d6a18bc796409d827e210c327841b0e9a080411b81e50d220e2c04e430d86d6184c7048f1d10523a14081830c85d3335c309805f05d21a4c72780111b910ba6018861300be0ba418682750d3a184c14a83af07023c4a1d7c6e50703191410081e50d220e02186cf151e36372c72b8eab045a18bc42285a285d3184c18682750d3a0a541d782e88783100435942e98c260ba478943af8dca0ba62d986450cfa080417481e507030a04205430d8c263c5478d8f0b1b96017c72b87170b2a0c8c4258f1c84f3087405482a50792246c186861b04f10b4610e80a9054a1a4401d838b05a20eba18dc21d01a602a214ac21d0152037c06942718716146210dc7a300221f7206fc21d015219243488271046900c610d803101be359402f886b06d60a167cf885f1009037e018821b0832184c02f8d491a6200441b58f9f10be1fe2018c21b01be0a1402f886b0062028e3d986ad1f3e1eec42f87fb1bfe1e840d384450db23c14255866d074a081c2e5403180be037c435821b050a1ecc0008f9f02ba1c5442f89271e023bcc6ff8dc704823c1410383ab0a821e0c3d6873f038600c425a8607085a028a142c2851dbe0db47df8380850b017c4358dbb1f3e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc3098001003a017c732401d8062019c37a801d069206cc25580b2803b019c0208031005e000437a805f0c26398c6a483ef0ff60afc6ed8e670afa1ecc00e834680cf00bc000836b00be184c72b85130fb900d63098e6480630274017c00100be391c01a8e3d080200c401780411c86219c40986a10eee0512017c05f000238f471f8e4300be1c9c722894508020dec01783c1075239246ec81c11a8500c602f8001006a38f410d803100be365c723840100ce050472240678802176201ac03500be0004723806700821bd46a183ef1bb202c40d38e448163017c10387fb1c92190c1a3801d05bd019e000805f06d638fc2898fbf1c9100d602f8001006a00c60188e3e806b017c28989271c9100060338001027202c402f8041006a141c3d986131e1a1504706413980be000402080350a0e02c477c8ee10f660c246fb40678002019c05886f507de00d409c87b30fd904e601a80010082003441c40b381c6192434284c30c61019e00080b10dea00d403383ef1bed019e01a8001078a148a01ac0350162019c00080410ff602cc0068f9f0e461c5430980e3027215043d9885f1c2904e60e48f1281671fec0d9805f0c263624071800f047e0e0c6bb84c70e9a1ecc2a08d3681471bd41a4861b0dad019e05880010082017c033886701460db47cf87fb0166158c43883b48167217c3c040a380be219c6b287b30ac634e2033c001034e00d60338001008200d42ae800d1f3e0db4309885f091100d605180670002010401a800d11c2081c3dd8a13053602cc067c1ed098e1d52059c20708363e7c30987fb10be3a3a01ac0b301e6184c6c3853d0ff600d41728d89085a17d441240b380be184c6a78d870ff60a8c6c4882910be08fc2fa871107063dc47a789070f761f143e882db11e617541ef83cd0b81028e04e80678002010405880a30f6a014c01a81ed016610b41d2836d019e23847cf87bb00ce14b43fd863e80cf3bf430a82070cae1ecc36980670385033e6b68d6b1ade355c402823f0489028e000836d008202c40598285019e04e4781894901463b9209cc17d00023e7c38a836d02720f9c3c0413981460002067c69d0d7e1ab43af8efd1dfe39e4103894d09b607cc77140b386da017c433800d1ada35bc40285f50e221f441c084390bd234e2058c001006301040184001800206d405880cf036602cc011c02304021924340800f027218cc1d285870dc504e63248681001e282c31940cf816604e40aa80010aea184c00080cf1e1905560008efb019e3b8209cc001036a02c400080b302aa07ac09c825702b6029c1a7860b0d3209740008575047e184c7918e0d0bea10f458d415b8002056c7938e0f1e42360c00686fa82b705742ba413981620004059815502c2056c09c80a682c3000434c415b8002056c0aec23f0c263c8c29a8d8082b70004059857482ab07ac77c8ef71df617d411f85351ad2029c1a781390c16097412b84e9163504e63408045016a084c19b833d013604ac28e84c10c7502ce00081b5016202cc4a281b30c920d3c34286330c620a6c19782af066e12d42d9825f0aa617c41d18267085a225c100870e816702c40008927016604e410c85c90c261bdc00a84490f660804706820303c904e62e486130dee3c846c08207089102ce000892701623b8477b8ef5002a056c1d384990f66080410382cd1bee0a4c0aa8d68814f0864066882d04e9008e06981e4801f1a044304001801e04e418d8001016605740074001816604e400780010162060401180a6816702c400781b302720004059831b0c920584340869d0c8e18c20d9c945019a0b040f482170a490586324805f10da12bc21a844d047e1f442eb83a50b5102ce0c080230a26184c0598d888273003c49380b1128a000402f813902c207043098f0b081238220b0c139001e249c0aec00100be184c7858f1b07060b0a09cc00f01622514000805f02c2249c02f861307061efc34e400f837a057400780010162017c0d986131e163c6478e8f1b002a100411f85f510521ecc09c840f1d0a3824115842d016a108c0f487190fa60a5c1c741bd82ba003c00081bd016105562168154837b06cc10c86131e163c6c00a84010f6638242b981548367184c7858f191e360d5c6be415d924e02c4000800f014e184c78c8f1d1e3608fc2fa815d081e29b43e387d10f521abc479822482bb07ac02f8f1b1e3a10b42258f7b008a057405a8e850fa6026c1368578814f184c20c8d7c801f0004058800f014e06cc0de8215002a1ecc7cf885f03de385a10ac41703d6160c309829f1e261c4427d8f10837b06cc10a81bd002a1ab40f78f2f0d9e3caa0f7c5930c263cb20dec2150bfd06ce0de8179036600543d987f6836705e40d941bd83d605e40d9801508de0e9c21687cd04e60ada0d9c5b30432184c701867d082a0bb427982970cca197413a82eb060a2a6a0bcc21902aa10b422381ef046e0a3420587050d5505567bd83510475033e00a84dc814f003c00080b106d6144c493815502f208f430980cf1e5a06cc05341798a2615220aac21903d6011405a8213046e07bc216809b067a040e066870504a9029e3098488801f00040588103014e05547cf885f0dd21bc434e86bf1f3e1c5435687bb0ebe014c0f5873f001e160c02282dc814f05543d9869d02f2029c0de864c814f) (ReplayFast.packedGroup 6 0x18f40c4859b1bc206564a087b6831307dc39984450caa19b4255844e830b0c9c0b8c2970ca505a614580bd13a213bc43940dd8ab6155c06e406d81e20ec41d987e700d9058e0838e7682bb000473741558d2a290c1078270829f39cc09fc6131d0504e623a828b00b504ce73c818b09e104c61fc822d0b71040e11b824480bf017c28440f989fe18bc20386c881c70034496869d07161dc2067cebd03163ada062c3850d5902be4348155015d02fe28c849081770d2c19c80f8816f012c1258402816b00043098e348163101c0ae40af802234a2051c9271d8502763998140802f012c0658053002e04741ce819d018205c203cc1771c760dac7df80791b7223fc39186891db101e676d813f06d2026c103813700f210d4766409b924e3b6c1fc879f1db21a8c255838709ce026c0f28691045614c41b480d3040e3b5c2ee850907ca06541f783d281370fe474a8ebd124e3b6c3cf8ed91c760e1c1d286a30402026c11581e9052e14c403e807f008a00da04dc5a30e3a1eac4928ed70996358400685e080f301e476c82e51db6026c11582270e361ef436680e31dad026e76d87b70e6a1bd40f281e904020a2405182871dae0a6c067836907de39c410385fd0a1101e637a82e50e3e08a449383ef043d00be38f85a30456079410082e504521ec40658cad19620e3404c8d610152001476b8fbf1db6087c76c80790b7e00ba04cc015075206b434e81c30ed61d7c35f837d06fe26341cb84db08e2126a03cce3b002a0dc405481ab1dae07a41be82970eb21d6c05383af0f561ec406d8eda80df000475c40258312011c0628099007a00940b481bb036e159411880cd051e0a4405840258a160094293809c804b00943f0809900f202dc037802909d60a4402783fd0199009604c8079016e031401e8025040a1a5c254407980de026c0628099007a062402380790a5202bc210406f818a026401e8189008e15fc05c807906c611e419a806f01630fcc7eb856c81370314245406f83122a9c04c8047018a0a4406681bb00de027a04cc099016202d40dc8451013602fc0f240b582620a441f940b18312031414c856d07e60b547ea40af808e0624057814f00520d8409981ae815f10742318078813b0a643bd409b88a212143f04099818a011c019404180823ae204bc7e70a5d01ee21c824306b5019e121832c807f1f0c3dc86a302a20fe4220403d800a3d4a019c005001100ae0f98ed0800b0864053802b000a00cc05a803d013206ec0e2403d806602d4053802b000a0272019c0a70056162c1b6803302720cfc2c083370c760fd41d181630cc900ce0538681051600041b7850906da02ec145802b0b160db41b785f10bd611f422e85b5012e18ea015c005006602d40158263019a09d40f781e8805700cc05a800500ce00ac04c803d037e00fa015c36f06da00cc033851d085a02d404080010516001c1b58053046e01ec04d81c9067e0cc408c83e3098200ac233847908fa12741f28719043a04fc232822b09e602bc0588103074e1ffc76241038ffe3b2a058c7ff1da502be41d880f107a20cc413826b0a9602ba04dc28b0205019e05a80051ef6026c033833d007f081413a40338b1602c433e803f027200cc332403f816219f41b6858b06de00fc2a985f101a20bf422e830b0b6a1f0413a40b1851602c209cc28b04a60c32019c28b006602c401f8253067a09d2058c36f000214241b6825d04ae02c2019c36f05160004284836d006600fc05dc25d016302c41018613038102c61b6836f1d763ae421b8ec3048620c201fc36d0b160dbc33e85530be2153c22e403386de0a2c2c58001000e0dac1b6825704a619f413a865f0b020abc2de852b07c6061405d8033007e087405886131d6e38d400a8138825b38d44a48ec0812f0db42c5836f05660cec19785eb08fa11742a780d080f70db4002836f067a024c04b855b025a01ec22e403d86da0dbc12e80b50a3a001404c855b08b615fc23c847b07ca237c01e40678516001405a8f7b01360cf412a826d0fa6019a103c5bb1da1080e1018ecb08723b3a101c43d086e3b52010c0211d8d07161b68005016a11ac04c81c9049e07120f9c4011db107be18784228393001419b8339013107061b6836f04ba087c41841ab9d8e3b341d38ed682530c0437e84610ade1c4c276406d835604a403641bd8d2209a4013417985e205e469d41b587a605420bec5f3140505e61d483ab1c0905861d5875c82bb08b4221415b9d56382478e886f1dd904f6328813c82ab005c0068868828b09344a783ca8283236c2e382c082733afc75d8eb90a9a37aa083c6131d1102ce42a852481633b447668ed91d8e3b5c17a8df0813b0cdc19e833f0b02026c31d864b0991019e1ae826f0d0d017e11b82128083184c766403580261802018cee703163bfa017c5f50b861c1c2e040239dfa3bbc6b682bb1cf5000666b8000803b3a740c58e968003017c000801d0d52390200ec001005e027400e8031005e0004011804100be184c72783830612041c6ed4023806a00c401780010c26017c72b81b30c921a0401185810c661efc19787750dfd00d600e802f0002017c0338041006a017c3098e4f1cc60d5c6a44067805e0004033809d80be00d2033c02f0c26017c000801d0062393c72b8e6308020bd418187e31bb6399c0bc8d48803b)) (q (ReplayFast.packedGroup 6 0x66c013829b11ce12e40ab407980061a9436d8f9f0c1e3c8c7908d810b0a00fc08e828301a9017e6e7860f1ba9009e099838d0e5e07fc11b804f004e0a5c0f4805784562582027c72f009e07fc00180f301761a042c0816b0c76061c54b4043924e3b643068edb040e10d4001838d01e616242ca8769001a36e43e78d6100863b5c53682370426087a02ac0011d7900be0d3800301e6192400ec39900aa18da001c001020e015c00e8003019e3b1c2a28701018e3a5402f81ab005e36e476c822d02e900be00e810700ae000c0678ec70a8a3b343808015018e3a5401786a080bf007402b8107196232b43808003019e3b1c0638e950a8a3b3402f8d61002a178447b809880bf001c10e80a91f7e034a001c05f0006078400e8057020e000475e80c71d2a3b643808db90022165a02fc001003a081c00e810700ae1c040638e951d7a01e40068d6100be00446dc8ed91d9a001c7df881b0136029c76d8ed70d82110c15786810ed212d4115803f071218d2040c60f124e3b6a02fc001003a017c0838057003a031c74a8ebd0e0206446b0800d00f1015e000801d00ae017e66b820680af184c000801d020e015c02f80c31c6a031c74881911abe003415c405f8002007430980ce80af017c3098001003a041c0678ec1018e3a440618e35000607842db8db50262015a02fc0810002007408380c3018e081c3098e911c6a017c6af800d0772222c761405f803a041c06380810002184c74880cf040e030c71a89271d8610d43f4877510361c0c75f8ec101f217d41228db507ee017a040c01d0077184c037401d829600740478138803b041c063812f003a023c0838007101a205c77687f305ca281c66b828b046e3c546be8229001a1c8c3ea86c71c1218bc04e8dca803b00740a5803b0946052c0478107018e204400e814b0102023c309827d1b7a03e47754081820e00ec026c6bb028100ee0478480803b023c08380c70006020405f803b003a0d2c1a7823503ca01340978542809b092c0df81dc803b041c5038107017e1724063804d025e0072026c25904ee082c0f2401d820e02fc099803b003a091c0138691040207d414b814d089e1884255863d01821c2c213804d01c1030611b8107017e00ec00e812b0182043431d86710c1a040c2fa85370ba9040e047810701ea030c1678e591b9a03e478b40bf811e007408380bf06ea050205fc0c7025e040a040c28b017e020400e81070186000c0ae80f103ee1bd41d9820d0416060c19082ab0176045c262802902ca23120aec0bf0102023c00e8107020703d40638103029f000c0f041038b92184c5038e9910063bbc0818eea817f023c00e810701ea030c01d80710402053c1d280f1070e0fe40ae80bf0d421ddc3e581898c26058e66b8eea82bb35fc1bc8d2e829f041c01d808f0296184c6b380a51b79052e2d68106827f38446e880a51b0904e63c98f1a82670d741aa82350d2d0416309886a8077083c521869500760a0408281f8811f041c07a800700e2335c7df828b0402023c0998efd1dea3bfc780876f1ad504ce04781070516001c7df8cd7018e04cc75185a51aae1b5400681988267023c0838a07046e0a2c0038fbf19ae03d40998d691ada35c409c8d6e8267335c0478007020e01c41008fbf01ea030c099814f027e391c0a58f06829f3914782814b801a0ee209fc10700e208045038237071a00741d585470ace003419185891b8e02742744133820e030c7208ef71df20b4c00686ad07561342047c10700e2080450382370516001c7df8cd70c26041c07a80c7011e1b9c36a8eb30ffa1dbc6ad408f81ea007417282290e3a1c0c0478d851b12361c6c085f51ead023e17282290e463dc438e8f47020e030c2d7800d1cce0f0c36f401d820e030c00e8613011e127c503828b046e0e0c2d7408f827e007430981070186001c0388cd71f7e0a2c1008383029604cc0478e5d19f233d404c8d80826704cc00e414b820e030c6c48e671a32345404c408f874e10d4243808f1b0d04fe00e85450c26041c07a80071e3201c466b8fbf0516080478a8f1b1e3a35f415e82a11299007608380c7003a062c09f812f1dd904fe083801d0316001c2c6813f0b6e3bd209fc18b0cd603d477e85931dfd0076063801d01ea001c0018ee31dca1e0450384e319ae08dc76f8395006204e621a8244826715140c580f50dde3434684841301323c62083c15d020e04fc0994107829e00040c581071ce2196c07a80150dce0e9c09c85691bc6193c04e843505ee244a09cc18b19ae3a22083c00102c6062c0008139029e03d4083814b051606220a5c3a906663e7c35286ad131a1f341fd83ff0f721bcc3af843307b20dfc0a584cd097e1a3c346859918e9062608380f5000204e40a780071aa20e9c4238d53086a023a083c13319ae041a0a7c14f02ba3a040c58e84829f04cc0ae8545029d058e0c58e70826704cc0aec00102b901b60fb820b041a03c41d8806d000e3efc0b48189030a0324027816309be18ac337866082c707fc12c833f0cc218ec33684c282bb001c7df8cd702c605743098e8d1ce23a3c07a81691d160a2c70e8d4f001a06543078e84832b17d407881f703120e941008de3032a16720aeccd702c6001c7df8e7d02ba39fc07a8e7b051617d46a688db02d2386c006860f1cea07dc100820b030a) (ReplayFast.packedGroup 6 0x3fe32a82c081fb17141d2817c81f707343cb842881df0ea41d38d3281db065c189868281d3090c356843d0d3a1f543e881090bb503961b982e91c95018608f806081c70dac00440e1841a21540f140138026004476380db82ee38ea001c00302a500ce001803281ab000c53040d3800611da067c0030669032600182c88157000c05540c780060442061c0030589030600182ca817f000c3f540bb8006122a05bc0031fc902a6001831c8133000c18c408f80063f5203cc0031ea501ce00183bc80df000c0ea403d800600f2036c00303250196001811480bf000c07640598006059a02ac003023100fe00180e88063000c077400980060022017c00302dd007e02f8fd0803b15fc0a440178002081a00ac75306fd001e35380038006184c00a4003800200740178ebf0062000c0368eee8007005400e802f1d7e00c400180070f16007c7a38d6d07d60e9404c8150800f000c00a84bd003a00bc0188007002e053c77b803f1ada3efc782860f0c72003435b403f803a00bc1458ebe802f00740178ebf051600740178dc30006005425e838d1d7e00c40798d6d10ca07dc106803f074a05441c38497092a13cc39580a9124e183421680c91c8a005c093403f802a11b4001402f8006005407a8031034e01bc25e80f3111625140548073005e192418d8e3507ea0a6c3718d5f074a19fa018c01d002a062c772800101ea033a00ec015003a062c00080cf007e3b7c14586b503ee082c1068201000e0d043c081851dc218f401885f50136166c6dd87b7013a2504365403f802a062c00e8001019e001c1c687810b1a16dc14581f700623b840d882010a8d007601f801d0006005425e80010b1e03cc00382d7019238d47608fbf1d8617d42e6850900aa36d407e85bb086a0e443b4842b094a1ee41e88d5e80ab00040038fbf1d86163c16b8e350022183c3068206803b00fc00e828b03ee08041068015000601540b08d6e803b00fc00a8003097a03cc003828b03ee083400e8cd7100a02a46b4860f0bea21ac2e6809d1a71007600a858f03ee18441058201000612f41c683ab11f605843b087670f523eb4492859f0c7a007414d81f509be03fc08080fb05de048c090813503420a34195403f8002163c01f80651d72081c16b800301e60164064406580da019202ac00301e60152032c163007f000c003803f00da0a2c0fb8d67040201940b688c1001a24b41d287c30d3a1b6c1c386bf07f2088c11587ef0d9a3bc2032c003007e01b407981691c7d01560548e46807f000475c80010ff63b0c00181911abe05dc7608e350a6617d4071809b0a120fbc6da40279e8e1eac0e78396802b0054065806500021be401380071f7e3b6c0bb82990ada15947638201045615142d1871d0e461eac331857b054a3b6476b81ab1249009e0328054802b019402a802700ca0054047854500023b1c1db8d6101e20e94001816d0402079c1448065004e005404785450002000c76383b71ac2003476c80791dae3e7c2508497111600fc76d408f80023b3203cc06500023b340d38ec6804f01940008e3a802b01940008e3b1d7a009c76380071db2005425a8fbf1db61404103802b0d81005600080651c76000c07980c900ca000475e80271d8e00541c680731dae06ac2c9820709463e7c76d87b90f860b8c06d4073800603cc2f6406580f2019407a81eb000603cc0398efd1e32009c0b48e6280e701e400180f3011e05a40328eed00f2000c07980c91cae3c6c0fb8201041e01cc6be8dcb02da16141d28151092e0a0c250407380ca01e40a78f1501ea000c100820d041e18446be800d02da24b4356869d074a1b6c3be86bf070e088c1fc8073019a0f7405b86e10895023e047820103ed023e03c800301e605a4047401d800603cc00e40a982fe0d7a047c28b000603cc064808f015202ec0608405131a10b405f82e11cb903060478079029e397405fc0071cca151c3ee40bb82da000a054c07903d635ac0138d48811f01e40f583a50756054404c8d6b004e023c6a44099800603cc34f80e508bd023e4e8807985160264047807901ea02a46c28cd7090e3c82054c07901320e9c145805b068a023c04c843d086a01e4145805b19ae3c8c28685f7013a373a04cc07900ca03d478c828b1afa335c78d83571e29023e03c8065000e1fcc14580071f7e335c7968d8907da3c9203cc07919ae3c3203cc0651e1603d4787888b1e2610d403c8dc90f060a2c6bb4079851601947858435000603d47878ee31aee14e41c185df0bfa023a032c0f5000e0a2c036806519ae01e42a28f0f1e1a3efc7888f130bea026c6e48099069e0d7410582c08137002c203822d09f9026603c854500da001c7df8f1319ae3c34145800301320e0c2ef82330bfa1ccc701409980da335c03c85451e1a001c7df8f131e221a844a0808f813a380a03cc06d021e3b8a036c00301e601b2032cd6b0a8a35da02fc13b09ca0e82021c3a502d9009e49380430c1a009a027c20b052e137a00cc1df03fa00640fd402780be083c0138141071a032c00180f301920ab4027405f804e05040fe833703f5013e0ff833f05d6236c07a800301e6013c2c0863b02b2061c1fa866107a6185c0a8402781ea032c00180f3019204cc0aa840500be01e47928d891e5610ac21784331e5a101c35086c5045a01947cf87c30fe2))) (q (q (ReplayFast.packedGroup 6 0xd202bc28b003e011410882010c2607fc11b804b1b0e08b401ac057018a00d202cc0a5045a361c24c8d4a806b1eec02c8809006a0eb41f887e280b30dcc69a8dab1b461cf46eb4057803e0a2c1b981ff046e16bc1b680bb01aa1b5449b84010c263aca02acefd07d235aa025c37312c1011600f828b06e63e7c39181f9046e254a01fc6ad0ed61e1c356876b071a0efc29d81d90df63612017c34b0152040406040258036001446d8025005e0e6c0ff82370eda007c145837302e219bc66b864b089e125c2598527056a0114019803f01dd011627686290d72198201fc4e10cea19e41ed402f805e0a5c36e84de806b184c698402f83d2007c0178307062a1884313862b0c9612cc2938660805f009436e8234804b009439980f6804b01cc03c858b008a02ec46d801f00320794012802f03ea0a5c32a80d312e6051405c80a10a3a03b4192402f83fe092c0a0402b855a0502012c019004a011410481ff0aaa0c3c03b809100b1009600c81e50dba011405d81f500c200947bc83d701721954187807d104600ba012c079003207940228025061e01dc0498058804b01e42c58073017619540698973028a02e4083806c8047008c72240219b0e0b646c2401f803e281c15880d900b608dc02b8564803f0a2c0108033004a00ac05b801f007d00ae1ae80ce804b008401980b70192159414c88db021100861ea838d0aca0a6446d869f0456015401280e1092e189412d805e8037001401583d500c600d4010856d0aca0a6446d8ee50402083c1158d65009639cc02a808f004a081407f809d02e63a5c1948df309fe1794774801b00f5012e5038039056208dc01981d70095018e3098034807f159414c803f00d2015201ac56d0aca03d4100820f04563c3c6bb80350072281c1588033046e0eac025c225004e1c7201acee30ada083c46d82990aca0084741808f00aa0c4c012809d01fe3a9c70183290bfa3c4a015c005004200ac78880350066076c1c181db1aee0db43fd80f51e263c3c2fa809b0d4237244a080791c0500d6010838d01ea0a2c7878d77070614e414f843501ce3c4a015c089000a00ac309803501ca359201ac00d0d3a03d4772803900e20ac401981d70402009a015c005004200ac00686131dce39cc35086c5006a00cc1b6800900c637cc02580791d2e18bc6dd406386da00340318dbb01aa3a5c3cc848f033d00d600684bd0a06239c0878ee48057001414586131ac9008617c8cd70ded00160028001004100160028cd7002d0016002802b0002184c096402b800a00ac00080250c2600d46da402b800a00042b282990456184c7488ec10e5210043b9877d0f7a1abc0e885c5044a199c2f9823712060a3475f86cd0205001666b80010056000410380dd0002081c071875b0066020c21685591ac203442d9858d000a36e406f87391dad03460198001040e3b6c12e81f1007a3b5c6dc821d10160632041c001040e020c2ac8d6101a23b6c0f8831b1dad03462d9858d044220fc00284690906188c17e4083800210d421b8edb0a1216cc33e85f1046e094412480d109e60f7c3be86af0452089416d822b0cbe07a40f2861d0c32020a068c67d01a20bf403084f704c1038e000871f0eee0f7c1ee84f3085a037401989871db616cc33e80d10be20b6c49c40dd8002076c4318d60818712d406140bd817a01aa01bc10d006e01aa065c1f7041a082c17f80610412044a055c0dd12e6072a032c17b0fae0d6201dc4b500c900ce0198cd7000200ec3098eeb1d7236f407a8eef01563bc420380cb06d61fbc00183791be9032e019803b0c2636f466b8eeb1de2101c11680011d7203d4777828b1dbe076421283cf069a20dc2fa87ee815700ec3098e991de2335c01d86131dd613fc0008eb90516359c07a8eef006636f407c848d1c7e01ac76f403b80023b340198dcb1dda0a2c6be803b1d560b942c28f1a808308b420384570d1100ee0008ecd01ea3c641458d7d0066372c66b8f151e36101c3048e090dba039c02580e31e3a182c78583cf084a17d415e8b608067335c02080cb1e2a050401d8025008e395c019809d065235f47048f1d001a02ac350403b81963bb40658eab19ae3c54020803b0516050404e8d7d1c120ca478e815b0bfa016c0068e851e1603ac72b40e5841e01c2065c18901961e4a05ec0bd0f3e27440bf84ef083a0f4a065c0410076032c14586131dbe3bbc1ab8d66819700ec66b80bf124e184c7778df51de613a426740418002010201dc001008200ec0d1842901fa032c0728f9f0e460d4c07d40fd99ae084407e856d1ca903f60d1821101fa15b46a340fd885208ac108811101fa15b472d4111807615b472540fd8346016c49e84010f6203f4497403b800200ec76681a3042210a405f8d7d045638242b68e57001a1dc44938f1c807703d401d410f85361db2086c1ed00e2060c0d2404383ee03c4100804281cf16cc33e85f881c3016c0708311056903862f086ad03b20bea069c0790aaa07240ff40a583fa08040ff823708e60d9405240cf86aa08d4070407f8ae20d9c385406b8962034a02ac6ed011d00de10281f70dea19540a18973006e13141558054806f02fc0fb80f1006e129c05b8fe10516043400c806b019e3fd403f406b81ce01ac351410d83d20426034808e820f153c22d410380023b0a080c4e50279) (ReplayFast.packedGroup 6 0x140018cd7002e00041b58d5f1c6a00342c484351f7e040a007c0110066002c002800319ae005c0008509002600540d9800f096a1ebc3b289410c26028a00ac005124e001400180130002114c6b1818100a6335c00b8011006614242d884370b1e002c1b8825704ba3b7403282430456022c0f28265015a12dc58d86050fb21f6c3c28731045e0bcc535864109ea1042009c001000a000c28480110066335c00b8453086e00140018cd7002e00040bb80af0b1100460d380048017001400881a700020014001800b00263582005c001000a000c0058db902160042009c001000a000c0198cd7002e004c006808080270014001800101b5002e00080050006004c76d801100a609e46b0800b19ae005c0d3860f0065004e4938004802300140018177000a000c0008e3b1dae3b64008803319ae005c1b58fbf1db610d42fa80b11b7216240068d61007a16ac2844011800a0dac7df8001000a000c76c8ed719ae005c76d85f5002225042ee85e7087212b2008c001000a000c76c8ed719ae005c28480b7000e25fc74a80411d790026002800302ee000400980110169000e00481e503d20a5c32a8a43003a00bc00a800903ca07a414b8655000610a452186810c7618cc1fa81870c3606d200ac00903d20a5c00181ff03ca195419f80f10762032c31d8581098618643f3866080130054145800310320074004822b020a258200ac01d051600241158003080a20644b0400980320dac0048025070e0e9434f80030cb2236c066822b0092011c00a81ff006e093400f801b0c2600746b88e7f0086392200dc00303fe08dc112871d0f561c8c32c8037003a079c100869f017e006c4928023118200846ef40238c2621da010ce211cc238c42fe8e468037196401b801d0d3e02fc01185610c26006a00fc00303fe08dc112871d0f56196401b81e704021a7c05f802700522494010801e805300747478e6700863622013c01d1cca361c0218e8c8043196401b869f003a398c6c2804312f5005601283870042129434f88db0cb203341e9869f03ce007446d8015008e02fc00180c707ea1c840ff402586d60262010c36b01321a8a00ec79f0962159414c806b00ea00c200ac18315220542001c0150e660dac03c86dd037a07d414582b104d2000c03780b303d2053413d801d0c4e12ac222807f038e00a4095809e802b00ac00a8025015605a40cd8020804b005407a8036804703d4145850f1bba010c6f2402181e20ec41d980b701960d04028809702d5006e0fb820101e20e9407a801b1c823bdc77c88e109a1006e12180f50872006c7218e451c8e0914712401b8872090c0fb820101e20e94021800d0cd21ab434e815f038604dc3ea877d1f26074c09280ad0a2a13540468c83063e14fc5494015851603d4158802100360a6c019836b002a008c35686a50ed61df47d687df004e00947228efd01ae39ea012c03307560efc0128ef509463c02013ccd71ad1009601983ab0a3e0efc7df8606804737e469c8dfb0a063782010c01b002a00ac435401b8056006c0fb401f9c221dc4795401b802a0804107820b0422006c1c383a50c26101409f818f0b3e18f40b884de8037013c0f483bb04560fe4105806103ea084410780150c1a184c3108405081618ac33086ad12c213cc3be83df1c1a090c792401587aa02f2002c0050036009400a8021003e0a2c0198027074e0ea415880f50aba008a013c01f0516009c00f828b06e600cc01a829b05520ac415680f51fd605041e780c50a2215a44c687cd0ebe10c421d84b506fe146c23f8039007600b466b8e5c807731bc63584be8073335c6c0402d805a02142f140358abe184c23682b11c35009e0198373004e0ab466b8141125e0a9c3098576804f03d41784021802a0094002801b003e0a2c01083410ff60dcc15480f502520c042bf8a33096618b430f81850cce082c0fd8237035220541ed402180560d0401386131b8a00846df40279ba6373c010c401003e0a2c14e4015804a006c0028015007201141088021003e0a2c019802702f2184c2af8dd8804f05e47088ddb1c26164c33b8e0d0176363a010c0330422080400f828b06e6008401383a902be1f3408d803a804f03cc1b98d6b1b0e361407483a71b1219dc0268d30804300cc00f828b06e6008434e861303b2009c6b64021803e0a2c1b983a90c26157c34e8e451e8e1afc06188fa802b001400d8025008a0844100801f05160dcc01a803300961ab401f875f004201541d4801480ab00cc24986131ad2128c6b840218066007c14583730d5a1d7c01f851100aa00846c4832902810156356875f1f3e1ee41d4851702be070c1bf843b09ae021c28d8961012a1674745811d1cc5012e01981790096184c6ed8d3d02da378a01ac005003600940228211003e080414580350096184c1b98e111bb634f439e8de2809734e46ec8df91bf60ddc6f04035800a07fc11b801b008a084400f820105160dcc01a804b0d5a1a743af86bf00aa016402b84991dfa39e434d8d6a80af391c6cb8d431c8a02ec4a68e4080ab006c002801f05160dcc0ff82371f4e0bcc35084bb0d5a1d7c3c8804504220154409837f074a0e841cf84b5085a1254046808b0a2a14fc0a3831f00ba099417387450e861d1c39685050f9208ba01ac1ff046e0114108801f04020a2c0258057014a)) (q (ReplayFast.packedGroup 2 0x2c002800319ae005c000800f00660edc03985090c26249c0bb8d5f1d8238d4081800d09a5003e002836b1f7e0e340028003001e002c66b80170002184c0bb8ebf1d82040c00985f5086a00f4053850904ae09741a782430aa1003e00780110066002c002800302ee184c009400f801e001401e82788027) (q (ReplayFast.packedGroup 1 0x430989271b6a040c0048007033200ca003c0050006002c3098001124e040c0bb8e35001a36d466b8017076e357c760806701f214240038e90801b) (ReplayFast.packedGroup 0 0xd001600140018cd7002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32422 : (runProg 6 (evenMask 217) (s32422,get4 s32422 0) p32422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h82 h85 h89 h105 h114 h115 h118 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s32422 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3879,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z989,Z5185,Z989,Z989⟩,⟨Z1930,(R Z6059 u89 89),Z1930,Z1930⟩,⟨Z2864,Z7129,Z2864,Z2864⟩⟩,⟨⟨Z300,Z4780,Z300,Z300⟩,⟨Z1255,Z5298,Z1255,Z1255⟩,⟨(R u112 Z2067 112),(R Z6306 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u125 (R u123 Z3250 123) 125),Z7353,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4942,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5506,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2316 u61 61),(R Z6610 u118 118),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3458,(R (R Z7714 u89 89) u105 105),Z3458,Z3458⟩⟩,⟨⟨Z693,Z5033,Z693,Z693⟩,⟨(R (R Z1737 u33 33) u50 50),Z5808,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6856 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3672⟩⟩,⟨⟨⟨Z157,Z4172,Z157,Z157⟩,⟨(R u21 Z1044 21),Z5213,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1971 u118 118),Z6110,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7183 u118 118),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z352 u67 67),Z4825,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1372,Z5345,Z1372,Z1372⟩,⟨(R Z2161 u58 58),(R Z6408 u89 89),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3321,(R (R Z7439 u89 89) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z573,Z4966,Z573,Z573⟩,⟨(R u32 Z1576 32),Z5581,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6660,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3522,(R Z7797 u105 105),Z3522,Z3522⟩⟩,⟨⟨Z736,Z5060,Z736,Z736⟩,⟨(R (R Z1815 u67 67) u115 115),Z5863,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2671,Z6911,Z2671,Z2671⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4620,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u21 Z1162 21),Z5236,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2002,Z6175,Z2002,Z2002⟩,⟨(R (R Z3074 u58 58) u59 59),(R Z7240 u89 89),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z405,Z4903,Z405,Z405⟩,⟨(R u32 Z1430 32),Z5379,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2223 123),(R Z6502 u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3359,(R (R Z7583 u89 89) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z621,Z4985,Z621,Z621⟩,⟨(R u96 Z1608 96),Z5666,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),Z6751,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3591⟩,⟨⟨Z768,Z5091,Z768,Z768⟩,⟨Z1854,Z5966,Z1854,Z1854⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6985 u89 89) u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3813⟩⟩,⟨⟨⟨Z267,Z4756,Z267,Z267⟩,⟨(R u32 Z1209 32),Z5268,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z6220,Z2027,Z2027⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7267 u118 118),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z497,Z4925,Z497,Z497⟩,⟨(R u21 Z1474 21),Z5459,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2273 112),Z6556,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3427,(R Z7689 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z656,Z5013,Z656,Z656⟩,⟨(R u96 Z1654 96),Z5757,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R Z6811 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3642⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5141,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6012 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2822,(R Z7057 u89 89),Z2822,Z2822⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3885,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R Z1015 u18 18),Z5193,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1936,Z6066,Z1936,Z1936⟩,⟨Z2876,(R Z7138 u105 105),Z2876,Z2876⟩⟩,⟨⟨Z320,Z4800,Z320,Z320⟩,⟨Z1307,Z5306,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6312,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7370 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z544,Z4946,Z544,Z544⟩,⟨(R u96 Z1548 96),Z5542,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R Z6629 u105 105),Z2336,Z2336⟩,⟨Z3465,Z7733,Z3465,Z3465⟩⟩,⟨⟨Z702,Z5042,Z702,Z702⟩,⟨(R (R Z1762 u66 66) u114 114),Z5814,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2487 112),(R Z6865 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3688⟩⟩,⟨⟨⟨Z161,Z4224,Z161,Z161⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5220,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1975 u118 118),Z6130,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u123 Z3031 123),Z7193,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z357,Z4854,Z357,Z357⟩,⟨(R u123 Z1395 123),Z5357,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u122 Z2178 122),Z6416,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3325,Z7447,Z3325,Z3325⟩⟩,⟨⟨Z588,Z4970,Z588,Z588⟩,⟨(R u32 Z1580 32),Z5586,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z6718,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3528,(R (R Z7818 u105 105) u118 118),Z3528,Z3528⟩⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨Z1822,Z5870,Z1822,Z1822⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6925 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,Z5247,Z1184,Z1184⟩,⟨Z2014,(R Z6190 u89 89),Z2014,Z2014⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7244 u89 89),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4907,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u96 Z1444 96),Z5408,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u105 105),(R Z6512 u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3380,Z7593,Z3380,Z3380⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4994,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),Z5711,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R Z6757 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3614⟩,⟨⟨Z774,Z5101,Z774,Z774⟩,⟨Z1860,(R Z5986 u89 89),Z1860,Z1860⟩,⟨Z2787,(R Z6994 u105 105),Z2787,Z2787⟩,Z3820⟩⟩,⟨⟨⟨Z281,Z4762,Z281,Z281⟩,⟨(R u32 Z1218 32),Z5272,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z6262,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7294,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R Z506 u66 66),Z4929,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u125 Z1502 125),Z5471,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2280 112),Z6578,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3436,(R Z7693 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z666,Z5017,Z666,Z666⟩,⟨(R u96 Z1658 96),Z5767,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),(R Z6831 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3649⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5146,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1906,Z6032,Z1906,Z1906⟩,⟨(R Z2834 u115 115),(R Z7075 u105 105),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4032,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1019 82),Z5197,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1950,(R Z6076 u105 105),Z1950,Z1950⟩,⟨(R Z2892 u118 118),(R Z7152 u105 105),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z334,Z4806,Z334,Z334⟩,⟨(R u82 Z1347 82),Z5310,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u57 Z2089 57),(R Z6323 u105 105),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7412 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z559 u67 67),Z4950,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),Z5546,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,(R (R Z6634 u105 105) u118 118),Z2348,Z2348⟩,⟨Z3501,(R (R Z7749 u105 105) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z714,Z5051,Z714,Z714⟩,⟨(R (R Z1786 u33 33) u51 51),Z5834,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2645,Z6895,Z2645,Z2645⟩,Z3706⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4392,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u82 Z1133 82),Z5224,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1984,(R Z6142 u105 105),Z1984,Z1984⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7197 u118 118),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z378,Z4868,Z378,Z378⟩,⟨(R u123 Z1406 123),Z5366,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u122 Z2182 122),(R Z6423 u105 105),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3331,(R Z7468 u105 105),Z3331,Z3331⟩⟩,⟨⟨Z594,Z4974,Z594,Z594⟩,⟨(R u96 Z1600 96),Z5611,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),(R Z6724 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3534⟩,⟨⟨Z747,Z5069,Z747,Z747⟩,⟨Z1845,Z5887,Z1845,Z1845⟩,⟨(R Z2680 u114 114),Z6936,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3764⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4742,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1194,Z5259,Z1194,Z1194⟩,⟨Z2019,Z6198,Z2019,Z2019⟩,⟨(R u125 Z3139 125),Z7251,(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z472,Z4913,Z472,Z472⟩,⟨(R u96 Z1451 96),Z5417,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),(R Z6520 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3393,(R Z7605 u105 105),Z3393,Z3393⟩⟩,⟨⟨Z646,Z4999,Z646,Z646⟩,⟨(R u96 Z1646 96),Z5724,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z6773,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5114,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1868,Z5994,Z1868,Z1868⟩,⟨Z2807,(R Z7016 u105 105),Z2807,Z2807⟩,Z3825⟩⟩,⟨⟨⟨Z288,Z4769,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5280,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R Z6268 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3211,(R Z7325 u105 105),Z3211,Z3211⟩⟩,⟨⟨(R Z511 u66 66),Z4933,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1520 32),Z5478,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6586,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3445,(R (R Z7700 u89 89) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z670,Z5021,Z670,Z670⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z6835 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3660⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5156,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1919,Z6038,Z1919,Z1919⟩,⟨(R Z2839 u115 115),(R Z7100 u105 105),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z152,Z4072,Z152,Z152⟩,⟨(R u82 Z1029 82),Z5203,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1957,Z6088,Z1957,Z1957⟩,⟨(R u122 Z2985 122),Z7175,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z347 u67 67),Z4814,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u122 (R u82 Z1353 82) 122),Z5330,(R u122 (R u82 Z1353 82) 122),(R u122 (R u82 Z1353 82) 122)⟩,⟨Z2145,(R Z6330 u118 118),Z2145,Z2145⟩,⟨Z3317,(R Z7435 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z564 u67 67),Z4957,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1572,Z5556,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R Z6639 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3512,(R Z7776 u105 105),Z3512,Z3512⟩⟩,⟨⟨Z721,Z5056,Z721,Z721⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5852,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6907,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3719⟩⟩,⟨⟨⟨Z187,Z4560,Z187,Z187⟩,⟨(R u21 Z1151 21),Z5231,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1993,(R Z6152 u118 118),Z1993,Z1993⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7219,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z383,Z4878,Z383,Z383⟩,⟨(R u32 Z1419 32),Z5374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2198,Z6434,Z2198,Z2198⟩,⟨Z3339,(R Z7579 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z614,Z4978,Z614,Z614⟩,⟨(R u96 Z1604 96),Z5652,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,(R Z6737 u89 89),Z2401,Z2401⟩,Z3564⟩,⟨⟨Z762,Z5074,Z762,Z762⟩,⟨Z1850,Z5954,Z1850,Z1850⟩,⟨Z2748,(R Z6964 u105 105),Z2748,Z2748⟩,Z3799⟩⟩,⟨⟨⟨Z261,Z4750,Z261,Z261⟩,⟨(R Z1198 u85 85),Z5264,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2023,(R Z6208 u105 105),Z2023,Z2023⟩,⟨(R u125 Z3147 125),Z7259,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z489,Z4921,Z489,Z489⟩,⟨(R u96 Z1458 96),Z5429,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z6542 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3399,(R (R Z7613 u105 105) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z651,Z5004,Z651,Z651⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6784,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3633⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5132,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,(R Z6004 u105 105),Z1873,Z1873⟩,⟨(R Z2811 u53 53),(R Z7042 u89 89),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3831⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4775,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1242 96),Z5287,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R Z6274 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3235 u61 61),(R (R Z7346 u89 89) u105 105),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z531,Z4938,Z531,Z531⟩,⟨(R u32 Z1530 32),Z5493,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,(R Z6603 u105 105),Z2306,Z2306⟩,⟨Z3452,(R (R Z7707 u89 89) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z678,Z5029,Z678,Z678⟩,⟨Z1730,Z5787,Z1730,Z1730⟩,⟨(R u112 Z2478 112),Z6842,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3666⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5173,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨Z2844,(R (R Z7121 u89 89) u105 105),Z2844,Z2844⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,Z5186,Z995,Z995⟩,⟨Z1931,(R Z6060 u89 89),Z1931,Z1931⟩,⟨Z2865,(R Z7130 u105 105),Z2865,Z2865⟩⟩,⟨⟨Z308,Z4782,Z308,Z308⟩,⟨(R u57 Z1261 57),Z5303,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2070 112),(R Z6307 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u125 Z3252 125),(R Z7355 u105 105),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z539,Z4943,Z539,Z539⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2318 u61 61),(R Z6612 u118 118),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3460,(R (R Z7718 u89 89) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z694,Z5034,Z694,Z694⟩,⟨Z1749,Z5810,Z1749,Z1749⟩,⟨(R u112 Z2483 112),Z6857,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3675⟩⟩,⟨⟨⟨Z158,Z4200,Z158,Z158⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5214,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7189,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z353,Z4843,Z353,Z353⟩,⟨Z1374,Z5346,Z1374,Z1374⟩,⟨(R Z2162 u58 58),Z6410,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3322,(R Z7440 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z574,Z4967,Z574,Z574⟩,⟨(R u32 Z1577 32),Z5582,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z6674 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3524,(R (R Z7798 u105 105) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z737,Z5062,Z737,Z737⟩,⟨(R (R Z1817 u67 67) u115 115),Z5865,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2672,(R Z6912 u118 118),Z2672,Z2672⟩,Z3756⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4696,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u21 Z1164 21),Z5237,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2007,Z6176,Z2007,Z2007⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7241 u89 89) u105 105),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z4904,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1431 32),Z5380,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2232 123),(R Z6504 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3372,(R Z7584 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z622,Z4991,Z622,Z622⟩,⟨Z1624,Z5667,Z1624,Z1624⟩,⟨(R u48 Z2407 48),(R Z6753 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3594⟩,⟨⟨Z771,Z5093,Z771,Z771⟩,⟨Z1856,Z5970,Z1856,Z1856⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6986 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3816⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4757,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1212 32),Z5269,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z6234,Z2028,Z2028⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7272 u105 105),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z498,Z4926,Z498,Z498⟩,⟨(R u21 Z1477 21),Z5464,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2274 112),Z6570,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3428,(R (R Z7690 u89 89) u105 105),Z3428,Z3428⟩⟩,⟨⟨Z657,Z5014,Z657,Z657⟩,⟨(R u96 Z1655 96),Z5758,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z6813 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3644⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5143,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1899,Z6014,Z1899,Z1899⟩,⟨Z2823,(R Z7061 u105 105),Z2823,Z2823⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1016 82),Z5194,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1941,Z6068,Z1941,Z1941⟩,⟨(R Z2888 u118 118),Z7139,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4802,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1328 u18 18),Z5307,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2076 112),Z6314,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7377 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z548,Z4947,Z548,Z548⟩,⟨(R u96 Z1549 96),Z5543,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u125 Z2337 125),(R Z6630 u105 105),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3467,(R Z7734 u105 105),Z3467,Z3467⟩⟩,⟨⟨Z703,Z5044,Z703,Z703⟩,⟨(R (R Z1763 u66 66) u114 114),Z5815,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2516 113),Z6888,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3699⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4236,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1095,Z5221,Z1095,Z1095⟩,⟨(R Z1976 u118 118),Z6134,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u123 Z3032 123),Z7194,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z359,Z4859,Z359,Z359⟩,⟨Z1403,Z5358,Z1403,Z1403⟩,⟨(R u122 Z2179 122),Z6418,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3326,(R Z7454 u105 105),Z3326,Z3326⟩⟩,⟨⟨Z590,Z4971,Z590,Z590⟩,⟨(R u32 Z1581 32),Z5588,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z6720 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3530,(R Z7819 u105 105),Z3530,Z3530⟩⟩,⟨⟨Z741,Z5066,Z741,Z741⟩,⟨Z1828,Z5871,Z1828,Z1828⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6927 u118 118),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4734,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1191,Z5252,Z1191,Z1191⟩,⟨Z2015,(R Z6192 u89 89),Z2015,Z2015⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7248,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z459,Z4910,Z459,Z459⟩,⟨(R u96 Z1445 96),Z5409,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R (R Z6514 u89 89) u118 118),Z2242,Z2242⟩,⟨Z3384,Z7597,Z3384,Z3384⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4995,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z5712,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R Z6759 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3615⟩,⟨⟨Z775,Z5106,Z775,Z775⟩,⟨Z1865,(R Z5988 u89 89),Z1865,Z1865⟩,⟨Z2795,(R Z7002 u105 105),Z2795,Z2795⟩,Z3821⟩⟩,⟨⟨⟨Z282,Z4763,Z282,Z282⟩,⟨(R u32 Z1221 32),Z5274,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R Z6265 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3184 u58 58),(R Z7296 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z507 u66 66),Z4930,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u125 Z1508 125),Z5472,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2281 112),Z6580,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3437,(R Z7697 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z667,Z5018,Z667,Z667⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5771,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),(R (R Z6832 u89 89) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3651⟩,⟨⟨Z936,Z5147,Z936,Z936⟩,⟨Z1907,Z6034,Z1907,Z1907⟩,⟨(R Z2835 u115 115),(R Z7096 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z5198,Z1025,Z1025⟩,⟨Z1951,(R Z6082 u118 118),Z1951,Z1951⟩,⟨(R u57 (R u49 Z2913 49) 57),(R (R Z7153 u105 105) u118 118),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z335,Z4807,Z335,Z335⟩,⟨(R u122 (R u82 Z1348 82) 122),Z5312,(R u122 (R u82 Z1348 82) 122),(R u122 (R u82 Z1348 82) 122)⟩,⟨(R u57 Z2095 57),(R Z6324 u105 105),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7413,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z560 u67 67),Z4951,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z5547,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R (R Z6636 u105 105) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3503,(R Z7750 u105 105),Z3503,Z3503⟩⟩,⟨⟨Z715,Z5053,Z715,Z715⟩,⟨(R (R Z1787 u3 3) u33 33),Z5836,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2646,Z6902,Z2646,Z2646⟩,Z3708⟩⟩,⟨⟨⟨Z184,Z4516,Z184,Z184⟩,⟨(R u82 Z1138 82),Z5225,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1988,Z6146,Z1988,Z1988⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7198,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z379,Z4870,Z379,Z379⟩,⟨(R Z1407 u89 89),Z5367,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2184 u105 105),(R Z6424 u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3333,(R (R Z7469 u105 105) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z595,Z4975,Z595,Z595⟩,⟨(R u96 Z1601 96),Z5612,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6725,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3555⟩,⟨⟨Z748,Z5070,Z748,Z748⟩,⟨Z1846,Z5895,Z1846,Z1846⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6939 u105 105),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3793⟩⟩,⟨⟨⟨Z247,Z4743,Z247,Z247⟩,⟨(R Z1195 u85 85),Z5261,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2020,Z6202,Z2020,Z2020⟩,⟨(R u125 Z3140 125),Z7253,(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z475,Z4915,Z475,Z475⟩,⟨(R u96 Z1452 96),Z5422,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6534,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3394,Z7606,Z3394,Z3394⟩⟩,⟨⟨Z647,Z5001,Z647,Z647⟩,⟨(R u96 Z1647 96),Z5733,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R Z6774 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1869,Z5996,Z1869,Z1869⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7017 u105 105) u118 118),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3827⟩⟩,⟨⟨⟨Z289,Z4770,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5281,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z6270,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3232 u59 59) u61 61),(R Z7343 u89 89),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨Z512,Z4934,Z512,Z512⟩,⟨(R u32 Z1521 32),Z5480,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,⟨Z3446,(R Z7701 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z671,Z5024,Z671,Z671⟩,⟨Z1723,Z5784,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z6839,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3661⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5157,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1920,Z6040,Z1920,Z1920⟩,⟨Z2840,(R Z7118 u89 89),Z2840,Z2840⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z153,Z4084,Z153,Z153⟩,⟨(R u82 Z1030 82),Z5205,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1959,Z6102,Z1959,Z1959⟩,⟨(R u122 Z2988 122),(R Z7177 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z348 u67 67),Z4816,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1360,Z5337,Z1360,Z1360⟩,⟨Z2151,Z6334,Z2151,Z2151⟩,⟨Z3318,(R Z7436 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z565,Z4958,Z565,Z565⟩,⟨(R u32 Z1573 32),Z5562,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z6640 u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3517,(R (R Z7777 u105 105) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z723,Z5057,Z723,Z723⟩,⟨Z1796,Z5857,Z1796,Z1796⟩,⟨(R (R Z2650 u50 50) u51 51),Z6908,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4576,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 Z1159 21),Z5232,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1995,Z6154,Z1995,Z1995⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7220 u105 105),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z392,Z4894,Z392,Z392⟩,⟨(R u32 Z1420 32),Z5375,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2202,Z6436,Z2202,Z2202⟩,⟨Z3341,(R Z7580 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z616,Z4979,Z616,Z616⟩,⟨(R u96 Z1605 96),Z5653,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),Z6738,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3566⟩,⟨⟨Z764,Z5078,Z764,Z764⟩,⟨Z1851,Z5956,Z1851,Z1851⟩,⟨Z2749,(R Z6982 u89 89),Z2749,Z2749⟩,Z3800⟩⟩,⟨⟨⟨Z262,Z4751,Z262,Z262⟩,⟨Z1199,Z5265,Z1199,Z1199⟩,⟨Z2024,Z6212,Z2024,Z2024⟩,⟨(R u125 Z3151 125),(R Z7260 u118 118),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z491,Z4922,Z491,Z491⟩,⟨Z1466,Z5430,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6546,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3417,(R Z7614 u105 105),Z3417,Z3417⟩⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨(R u96 Z1651 96),Z5746,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R Z6786 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3635⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5133,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6006,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7046 u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3832⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4776,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1244 96),Z5288,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R Z6276 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3236 u59 59),(R Z7347 u89 89),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4939,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5502,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,(R Z6604 u105 105),Z2308,Z2308⟩,⟨Z3454,(R Z7708 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z679,Z5030,Z679,Z679⟩,⟨(R (R Z1733 u33 33) u50 50),Z5788,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z6844,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3668⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5177,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1925,Z6050,Z1925,Z1925⟩,⟨Z2852,(R Z7122 u89 89),Z2852,Z2852⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,Z5189,Z997,Z997⟩,⟨Z1932,Z6062,Z1932,Z1932⟩,⟨Z2866,Z7131,Z2866,Z2866⟩⟩,⟨⟨Z309,Z4783,Z309,Z309⟩,⟨(R u57 Z1267 57),Z5304,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2071 112),Z6310,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3255 123),(R Z7363 u105 105),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z541,Z4944,Z541,Z541⟩,⟨(R u96 Z1546 96),Z5511,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u61 61),Z6614,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3462,(R Z7719 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z695,Z5035,Z695,Z695⟩,⟨(R Z1760 u66 66),Z5811,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2484 112),(R Z6863 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3677⟩⟩,⟨⟨⟨Z159,Z4212,Z159,Z159⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5217,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1973 u118 118),Z6120,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7191 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z354,Z4850,Z354,Z354⟩,⟨Z1377,Z5347,Z1377,Z1377⟩,⟨(R u122 Z2176 122),Z6412,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3323,Z7444,Z3323,Z3323⟩⟩,⟨⟨Z580,Z4968,Z580,Z580⟩,⟨(R u32 Z1578 32),Z5583,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6676 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3525,(R Z7799 u105 105),Z3525,Z3525⟩⟩,⟨⟨Z738,Z5063,Z738,Z738⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨Z2673,Z6913,Z2673,Z2673⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4720,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5239,Z1167,Z1167⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨(R Z3077 u59 59),(R Z7242 u89 89),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R u65 Z437 65),Z4905,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1432 32),Z5381,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,(R (R Z6506 u89 89) u105 105),Z2233,Z2233⟩,⟨Z3375,Z7589,Z3375,Z3375⟩⟩,⟨⟨Z628,Z4992,Z628,Z628⟩,⟨(R u32 Z1628 32),Z5669,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z6754,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3595⟩,⟨⟨Z772,Z5094,Z772,Z772⟩,⟨Z1857,Z5978,Z1857,Z1857⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6987 u89 89) u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3817⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4759,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1215 32),Z5270,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,(R Z6250 u89 89),Z2029,Z2029⟩,⟨(R u125 (R Z3157 u121 121) 125),(R (R Z7273 u105 105) u118 118),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z501,Z4927,Z501,Z501⟩,⟨(R u21 Z1483 21),Z5469,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),Z6572,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3433,(R Z7691 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z659,Z5015,Z659,Z659⟩,⟨(R u96 Z1656 96),Z5760,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2463 48),(R Z6829 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3645⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5144,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1900,Z6016,Z1900,Z1900⟩,⟨Z2829,Z7062,Z2829,Z2829⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1017 82),Z5195,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1943,Z6070,Z1943,Z1943⟩,⟨(R Z2890 u118 118),(R Z7145 u105 105),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4804,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1332 u18 18) u58 58),Z5308,(R (R Z1332 u18 18) u58 58),(R (R Z1332 u18 18) u58 58)⟩,⟨Z2084,Z6318,Z2084,Z2084⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7378 u105 105) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z551,Z4948,Z551,Z551⟩,⟨(R u96 Z1556 96),Z5544,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 Z2341 125),(R Z6631 u105 105),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3498,(R Z7741 u105 105),Z3498,Z3498⟩⟩,⟨⟨Z704,Z5046,Z704,Z704⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R Z6890 u89 89),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩,Z3701⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4240,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u21 Z1105 21),Z5222,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u123 Z3035 123),(R Z7195 u105 105),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z360,Z4860,Z360,Z360⟩,⟨(R u123 Z1404 123),Z5362,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2180,(R Z6421 u105 105),Z2180,Z2180⟩,⟨Z3327,Z7455,Z3327,Z3327⟩⟩,⟨⟨Z591,Z4972,Z591,Z591⟩,⟨(R u32 Z1582 32),Z5603,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z6721,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,(R (R Z7823 u105 105) u118 118),Z3531,Z3531⟩⟩,⟨⟨Z742,Z5067,Z742,Z742⟩,⟨Z1834,Z5872,Z1834,Z1834⟩,⟨(R (R Z2677 u114 114) u115 115),Z6933,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4736,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,Z5253,Z1192,Z1192⟩,⟨Z2016,Z6194,Z2016,Z2016⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7249,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z470,Z4911,Z470,Z470⟩,⟨(R u96 Z1446 96),Z5414,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3385,(R Z7598 u105 105),Z3385,Z3385⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4996,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z5714,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R Z6768 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3616⟩,⟨⟨Z777,Z5107,Z777,Z777⟩,⟨Z1866,Z5990,Z1866,Z1866⟩,⟨Z2796,Z7003,Z2796,Z2796⟩,Z3823⟩⟩,⟨⟨⟨Z283,Z4766,Z283,Z283⟩,⟨(R u96 Z1229 96),Z5275,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R Z6266 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z7300 u105 105),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨(R Z509 u66 66),Z4931,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5473,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R Z6582 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3439,(R (R Z7698 u89 89) u105 105),Z3439,Z3439⟩⟩,⟨⟨Z668,Z5019,Z668,Z668⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5776,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),(R Z6833 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3656⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5152,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1911,Z6035,Z1911,Z1911⟩,⟨(R Z2836 u115 115),Z7097,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1027 82),Z5199,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1954,(R Z6084 u118 118),Z1954,Z1954⟩,⟨(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61),(R Z7154 u105 105),(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z342,Z4808,Z342,Z342⟩,⟨(R u82 Z1350 82),Z5327,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6326,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7416 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z562 u67 67),Z4952,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z5548,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z6637 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3505,(R Z7769 u105 105),Z3505,Z3505⟩⟩,⟨⟨Z719,Z5054,Z719,Z719⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5837,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z6904,Z2647,Z2647⟩,Z3710⟩⟩,⟨⟨⟨Z185,Z4536,Z185,Z185⟩,⟨(R (R Z1145 u85 85) u118 118),Z5227,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7216 u89 89),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z380,Z4871,Z380,Z380⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,⟨Z3335,(R Z7470 u105 105),Z3335,Z3335⟩⟩,⟨⟨Z612,Z4976,Z612,Z612⟩,⟨(R u96 Z1602 96),Z5624,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),(R Z6726 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3557⟩,⟨⟨Z749,Z5071,Z749,Z749⟩,⟨Z1847,Z5903,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z6960 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3794⟩⟩,⟨⟨⟨Z258,Z4745,Z258,Z258⟩,⟨(R Z1196 u85 85),Z5262,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2021,Z6204,Z2021,Z2021⟩,⟨(R u125 Z3141 125),Z7257,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R Z483 u9 9),Z4916,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1456 96),Z5423,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6536,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3395,Z7608,Z3395,Z3395⟩⟩,⟨⟨Z648,Z5002,Z648,Z648⟩,⟨(R u96 Z1648 96),Z5743,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z6775,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5122,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1870,Z5998,Z1870,Z1870⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7018 u105 105),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3829⟩⟩,⟨⟨⟨Z293,Z4773,Z293,Z293⟩,⟨(R u96 Z1238 96),Z5282,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z6271,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7344 u89 89),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z518,Z4935,Z518,Z518⟩,⟨(R u32 Z1522 32),Z5484,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2300,(R Z6601 u105 105),Z2300,Z2300⟩,⟨Z3447,(R (R Z7705 u89 89) u105 105),Z3447,Z3447⟩⟩,⟨⟨Z676,Z5026,Z676,Z676⟩,⟨Z1725,Z5785,Z1725,Z1725⟩,⟨(R u112 Z2476 112),Z6840,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3663⟩,⟨⟨Z967,Z5160,Z967,Z967⟩,⟨Z1922,Z6042,Z1922,Z1922⟩,⟨Z2841,(R Z7119 u89 89),Z2841,Z2841⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z154,Z4124,Z154,Z154⟩,⟨(R u82 Z1031 82),Z5211,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1963,Z6106,Z1963,Z1963⟩,⟨(R u122 Z2991 122),(R Z7181 u105 105),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z349 u67 67),Z4817,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1363,Z5342,Z1363,Z1363⟩,⟨Z2158,Z6336,Z2158,Z2158⟩,⟨Z3319,(R (R Z7437 u89 89) u105 105),Z3319,Z3319⟩⟩,⟨⟨Z567,Z4961,Z567,Z567⟩,⟨(R u32 Z1574 32),Z5563,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R Z6656 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3519,(R Z7778 u105 105),Z3519,Z3519⟩⟩,⟨⟨Z724,Z5058,Z724,Z724⟩,⟨(R Z1813 u67 67),Z5859,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6909,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4588,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u21 Z1160 21),Z5233,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨Z3052,(R Z7238 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z403,Z4897,Z403,Z403⟩,⟨(R u32 Z1425 32),Z5376,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,(R Z6494 u89 89),Z2204,Z2204⟩,⟨Z3351,(R (R Z7581 u89 89) u105 105),Z3351,Z3351⟩⟩,⟨⟨Z617,Z4981,Z617,Z617⟩,⟨(R u96 Z1606 96),Z5658,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R Z6741 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3572⟩,⟨⟨Z765,Z5080,Z765,Z765⟩,⟨Z1852,Z5958,Z1852,Z1852⟩,⟨Z2750,(R Z6983 u89 89),Z2750,Z2750⟩,Z3810⟩⟩,⟨⟨⟨Z263,Z4753,Z263,Z263⟩,⟨(R Z1200 u85 85),Z5266,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2025,(R Z6216 u118 118),Z2025,Z2025⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7265 u105 105),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z492,Z4923,Z492,Z492⟩,⟨(R u21 Z1471 21),Z5442,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2261 48),Z6548,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3424,(R Z7623 u118 118),Z3424,Z3424⟩⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨(R u96 Z1652 96),Z5749,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z6787,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5138,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6008,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2817,Z7047,Z2817,Z2817⟩,Z3833⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4778,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1245 96),Z5290,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6278,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u125 (R u123 Z3248 123) 125),(R (R Z7348 u89 89) u118 118),(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4940,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5503,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z6606,Z2310,Z2310⟩,⟨Z3455,(R (R Z7712 u89 89) u105 105),Z3455,Z3455⟩⟩,⟨⟨Z680,Z5031,Z680,Z680⟩,⟨(R (R Z1735 u33 33) u50 50),Z5793,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6849 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3670⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5183,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1927,Z6052,Z1927,Z1927⟩,⟨Z2853,(R (R Z7123 u89 89) u118 118),Z2853,Z2853⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5192,Z999,Z999⟩,⟨Z1934,Z6064,Z1934,Z1934⟩,⟨Z2873,Z7133,Z2873,Z2873⟩⟩,⟨⟨Z310,Z4799,Z310,Z310⟩,⟨(R (R Z1275 u9 9) u17 17),Z5305,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2073 112),Z6311,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3264,Z7364,Z3264,Z3264⟩⟩,⟨⟨Z542,Z4945,Z542,Z542⟩,⟨(R u96 Z1547 96),Z5524,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,Z6616,Z2330,Z2330⟩,⟨Z3464,(R (R Z7723 u89 89) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z697,Z5036,Z697,Z697⟩,⟨(R (R Z1761 u66 66) u114 114),Z5813,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2485 112),(R (R Z6864 u105 105) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3684⟩⟩,⟨⟨⟨Z160,Z4216,Z160,Z160⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5218,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),(R Z6126 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7192,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z356,Z4851,Z356,Z356⟩,⟨(R Z1383 u59 59),Z5356,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2177,Z6414,Z2177,Z2177⟩,⟨Z3324,(R Z7446 u105 105),Z3324,Z3324⟩⟩,⟨⟨Z581,Z4969,Z581,Z581⟩,⟨(R u32 Z1579 32),Z5585,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z6714,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3527,Z7804,Z3527,Z3527⟩⟩,⟨⟨Z739,Z5064,Z739,Z739⟩,⟨Z1821,Z5869,Z1821,Z1821⟩,⟨Z2674,(R Z6921 u89 89),Z2674,Z2674⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4732,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,Z5242,Z1180,Z1180⟩,⟨Z2013,Z6184,Z2013,Z2013⟩,⟨(R Z3078 u58 58),(R (R Z7243 u89 89) u118 118),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u65 Z443 65),Z4906,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1440 96),Z5389,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2235 123),(R Z6510 u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3378,(R Z7590 u105 105),Z3378,Z3378⟩⟩,⟨⟨Z634,Z4993,Z634,Z634⟩,⟨(R u32 Z1635 32),Z5710,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2409 48),Z6755,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3613⟩,⟨⟨Z773,Z5097,Z773,Z773⟩,⟨Z1859,Z5980,Z1859,Z1859⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6988 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3818⟩⟩,⟨⟨⟨Z276,Z4760,Z276,Z276⟩,⟨(R u32 Z1216 32),Z5271,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R Z6252 u89 89),Z2030,Z2030⟩,⟨Z3158,(R Z7274 u105 105),Z3158,Z3158⟩⟩,⟨⟨Z504,Z4928,Z504,Z504⟩,⟨(R Z1489 u61 61),Z5470,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2279 112),(R Z6574 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3434,(R (R Z7692 u89 89) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z665,Z5016,Z665,Z665⟩,⟨(R u96 Z1657 96),Z5764,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),(R Z6830 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3647⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5145,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1901,Z6030,Z1901,Z1901⟩,⟨Z2833,(R Z7071 u89 89),Z2833,Z2833⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1018 82),Z5196,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1946,(R Z6074 u105 105),Z1946,Z1946⟩,⟨Z2891,Z7146,Z2891,Z2891⟩⟩,⟨⟨Z330,Z4805,Z330,Z330⟩,⟨(R (R Z1333 u18 18) u58 58),Z5309,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u57 Z2086 57),(R Z6322 u105 105),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7379 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z554,Z4949,Z554,Z554⟩,⟨(R u96 Z1557 96),Z5545,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u105 105),(R Z6632 u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3500,(R Z7748 u105 105),Z3500,Z3500⟩⟩,⟨⟨Z706,Z5050,Z706,Z706⟩,⟨Z1770,Z5832,Z1770,Z1770⟩,⟨Z2628,(R Z6894 u105 105),Z2628,Z2628⟩,Z3703⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4384,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1121 u18 18),Z5223,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1978,Z6138,Z1978,Z1978⟩,⟨(R u123 Z3044 123),Z7196,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z377,Z4865,Z377,Z377⟩,⟨(R u123 Z1405 123),Z5363,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u122 Z2181 122),(R Z6422 u105 105),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3328,(R Z7461 u105 105),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4973,Z593,Z593⟩,⟨(R u96 Z1599 96),Z5610,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z6722,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,(R Z7833 u118 118),Z3533,Z3533⟩⟩,⟨⟨Z746,Z5068,Z746,Z746⟩,⟨Z1844,Z5883,Z1844,Z1844⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6935 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4737,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1193,Z5258,Z1193,Z1193⟩,⟨Z2018,Z6196,Z2018,Z2018⟩,⟨(R u125 Z3133 125),(R Z7250 u105 105),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z471,Z4912,Z471,Z471⟩,⟨(R u96 Z1450 96),Z5416,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),(R Z6518 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3388,Z7601,Z3388,Z3388⟩⟩,⟨⟨Z645,Z4997,Z645,Z645⟩,⟨(R u96 Z1645 96),Z5720,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R Z6772 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5110,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨Z2797,(R Z7009 u105 105),Z2797,Z2797⟩,Z3824⟩⟩,⟨⟨⟨Z287,Z4767,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5277,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),(R Z6267 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z7321 u89 89),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨(R Z510 u66 66),Z4932,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1519,Z5476,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R Z6584 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3443,(R Z7699 u89 89),Z3443,Z3443⟩⟩,⟨⟨Z669,Z5020,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5779,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3658⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5154,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1912,Z6036,Z1912,Z1912⟩,⟨(R Z2838 u115 115),Z7099,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨Z141,Z4068,Z141,Z141⟩,⟨(R u82 Z1028 82),Z5201,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1955,Z6086,Z1955,Z1955⟩,⟨(R u122 Z2984 122),Z7159,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z346,Z4812,Z346,Z346⟩,⟨(R u122 (R u82 Z1351 82) 122),Z5328,(R u122 (R u82 Z1351 82) 122),(R u122 (R u82 Z1351 82) 122)⟩,⟨Z2136,Z6328,Z2136,Z2136⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7434 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z563 u67 67),Z4956,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),Z5555,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z6638 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3506,Z7770,Z3506,Z3506⟩⟩,⟨⟨Z720,Z5055,Z720,Z720⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R Z6906 u89 89),Z2648,Z2648⟩,Z3715⟩⟩,⟨⟨⟨Z186,Z4556,Z186,Z186⟩,⟨Z1148,Z5230,Z1148,Z1148⟩,⟨Z1990,(R Z6150 u118 118),Z1990,Z1990⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7217,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z382,Z4875,Z382,Z382⟩,⟨(R u32 Z1414 32),Z5373,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2193,(R Z6432 u118 118),Z2193,Z2193⟩,⟨Z3337,(R Z7578 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z613,Z4977,Z613,Z613⟩,⟨(R u96 Z1603 96),Z5649,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z6732,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3559⟩,⟨⟨Z761,Z5072,Z761,Z761⟩,⟨Z1848,(R Z5934 u118 118),Z1848,Z1848⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6961,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3795⟩⟩,⟨⟨⟨Z260,Z4746,Z260,Z260⟩,⟨(R Z1197 u85 85),Z5263,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2022,(R Z6206 u105 105),Z2022,Z2022⟩,⟨(R u125 Z3145 125),(R Z7258 u105 105),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z488,Z4920,Z488,Z488⟩,⟨(R u96 Z1457 96),Z5427,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6539,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3397,(R Z7612 u105 105),Z3397,Z3397⟩⟩,⟨⟨Z650,Z5003,Z650,Z650⟩,⟨(R u96 Z1649 96),Z5744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R Z6782 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3632⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,(R Z6002 u105 105),Z1871,Z1871⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7022 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3830⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4774,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1241 96),Z5284,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z6272,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7345 u89 89),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z519,Z4936,Z519,Z519⟩,⟨(R u32 Z1523 32),Z5487,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,(R Z6602 u105 105),Z2304,Z2304⟩,⟨Z3451,(R Z7706 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z677,Z5028,Z677,Z677⟩,⟨Z1727,Z5786,Z1727,Z1727⟩,⟨(R u112 Z2477 112),(R Z6841 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3665⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5164,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1923,Z6043,Z1923,Z1923⟩,⟨Z2843,(R Z7120 u89 89),Z2843,Z2843⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z156,Z4148,Z156,Z156⟩,⟨Z1040,Z5212,Z1040,Z1040⟩,⟨Z1968,Z6108,Z1968,Z1968⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7182,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z351 u67 67),Z4818,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1368,Z5344,Z1368,Z1368⟩,⟨(R Z2159 u58 58),(R Z6406 u89 89),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3320,(R Z7438 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z569,Z4965,Z569,Z569⟩,⟨(R u32 Z1575 32),Z5564,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6658,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3521,Z7783,Z3521,Z3521⟩⟩,⟨⟨Z735,Z5059,Z735,Z735⟩,⟨(R (R Z1814 u67 67) u115 115),Z5862,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6910 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4592,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u21 Z1161 21),Z5234,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1998,Z6174,Z1998,Z1998⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7239 u89 89),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z404,Z4900,Z404,Z404⟩,⟨(R u32 Z1426 32),Z5377,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2212 u59 59),(R Z6498 u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3352,(R Z7582 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z618,Z4983,Z618,Z618⟩,⟨(R u96 Z1607 96),Z5665,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z6742,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3589⟩,⟨⟨Z767,Z5083,Z767,Z767⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨Z2754,(R Z6984 u89 89),Z2754,Z2754⟩,Z3811⟩⟩,⟨⟨⟨Z265,Z4754,Z265,Z265⟩,⟨(R u32 Z1203 32),Z5267,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2026,Z6218,Z2026,Z2026⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7266,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z495,Z4924,Z495,Z495⟩,⟨Z1472,Z5455,Z1472,Z1472⟩,⟨(R u112 Z2269 112),(R Z6552 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3425,(R Z7688 u89 89),Z3425,Z3425⟩⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨(R u96 Z1653 96),Z5752,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R Z6807 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3641⟩,⟨⟨(R u82 Z920 82),Z5139,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6010 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2821,(R Z7048 u118 118),Z2821,Z2821⟩,Z3837⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4779,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z5293,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6298,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u125 (R u123 Z3249 123) 125),(R Z7349 u89 89),(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4941,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5505,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,Z6608,Z2313,Z2313⟩,⟨Z3456,(R (R (R Z7713 u89 89) u105 105) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z692,Z5032,Z692,Z692⟩,⟨(R (R Z1736 u33 33) u50 50),Z5804,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z6850,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3671⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5184,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1929,(R Z6058 u89 89),Z1929,Z1929⟩,⟨Z2856,(R Z7124 u89 89),Z2856,Z2856⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32422 ok32422)
