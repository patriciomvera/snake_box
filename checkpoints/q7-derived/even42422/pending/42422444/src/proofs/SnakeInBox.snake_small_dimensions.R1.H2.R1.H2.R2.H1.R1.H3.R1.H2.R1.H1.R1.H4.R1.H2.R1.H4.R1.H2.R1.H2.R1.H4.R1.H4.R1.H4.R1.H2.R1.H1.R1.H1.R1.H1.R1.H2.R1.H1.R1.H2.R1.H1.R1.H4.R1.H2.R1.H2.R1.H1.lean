import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s37383 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1134992876326379548) (lf 548875) (lf 548875)) (node (lf 828759099802157192) (lf 9298122870339612098590) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12470404365078758056002) (lf 111061681315876) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827377979451) (lf 1098987168514752534) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 774704907479523460) (lf 954865381221621818) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134153036538020) (lf 1080980470881746996) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401625) (lf 747672307484491784) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 9224317884044176670758) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 7527091316375616405520) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 1144046261109768278) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 6125012663782550487052) (lf 8523604059) (lf 8523604059)) (lf 3211591)) (node (node (lf 86441664369572614550798350) (lf 6346391615862070296604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350214) (lf 1157562552718147598) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16443662547) (lf 1107996568537972750) (lf 16443662547) (lf 16443662547)) (lf 3309943))) (node (node (node (lf 13355835527) (lf 810740296400142376) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 7379517376979811090472) (lf 12684992653) (lf 12684992653)) (node (lf 1089988771796639890) (lf 1098969579348983846) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2072701) (lf 9076536759274302636058) (lf 2072701) (lf 2072701))) (node (node (lf 9961593105863934074890) (lf 1117009263874179139) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135252682408119) (lf 1080981570527608886) (lf 135252682408119) (lf 135252682408119)) (node (lf 1794139) (lf 7305649318299359805448) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 1126015369120530514) (lf 3211543) (lf 3211543))) (node (node (lf 17044376608779) (lf 8043483061248158040088) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564849) (lf 738678858701897736) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9002902897670079692812) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424597)) (node (node (lf 1315079681447624741) (lf 6862999529118679597084) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13826097355) (lf 135250735710228) (lf 13826097355) (lf 13826097355)) (node (lf 139104933028053) (lf 111061009383444) (lf 139104933028053) (lf 139104933028053)) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 927836086473351212) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719377) (lf 9297969755648862617644) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 1157560357452955718) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153061709118619838) (lf 7305658340891777351716) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1187857) (lf 5756068777307456864272) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 9298140900131284402234) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855819) (lf 1126010966644834312) (lf 138003407855819) (lf 138003407855819)) (lf 3359007)) (node (node (lf 102814874558611) (lf 7379454317788934766616) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295867593) (lf 141296639590412) (lf 14295867593) (lf 14295867593)) (node (lf 2900034) (lf 1098956382188765198) (lf 2900034) (lf 2900034)) (lf 3539297)) (node (node (lf 161631833489447) (lf 1144046257217454108) (lf 161631833489447) (lf 161631833489447)) (node (lf 6375989319) (lf 141301337702422) (lf 6375989319) (lf 6375989319)) (node (lf 1684415537923154006) (lf 1098987168514752532) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 702645109250031640))) (node (node (node (lf 24740957888523) (lf 837768491234181172) (lf 24740957888523) (lf 24740957888523)) (node (lf 20535787572) (lf 1080981569990737966) (lf 20535787572) (lf 20535787572)) (node (lf 119311441748167) (lf 1157562559563251828) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 9076743930354720194596) (lf 3227907) (lf 3227907))) (node (node (lf 14094123155) (lf 7379409277394614468624) (lf 14094123155) (lf 14094123155)) (node (lf 8389107765) (lf 9371909873022863589454) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 747674506507747340) (lf 8389369933) (lf 8389369933)) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 7600878297068635340824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 88520215674894) (lf 47834058006599) (lf 47834058006599)) (node (lf 197920146653224) (lf 9002749776382260445198) (lf 197920146653224) (lf 197920146653224)) (lf 3342701)) (node (node (lf 2751782949) (lf 7379517371482252951582) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 111061010227226) (lf 1712209) (lf 1712209)) (node (lf 9150697582724241866934) (lf 1107970178647539734) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1143997876692082712)))) (node (node (node (node (lf 1204359) (lf 810734798842003486) (lf 1204359) (lf 1204359)) (node (lf 1425580) (lf 1117024659587399710) (lf 1425580) (lf 1425580)) (node (lf 120410953392339) (lf 1098968479837356068) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 134153975529494) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 3825655831) (lf 9298140896832749518900) (lf 3825655831) (lf 3825655831)) (node (lf 8120901705) (lf 1098953083653881864) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 945866985710436422) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 7600959357463881646096) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325103) (lf 1135043461646352504) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 7305649320498383061004) (lf 8523604047) (lf 8523604047)) (lf 3342663)) (node (node (lf 999903581619609754) (lf 7526983236581629083676) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1646665) (lf 141297579147284) (lf 1646665) (lf 1646665)) (node (lf 1126035163149394130) (lf 9224317870850037137422) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 927833887450095656) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 9150404808059149271080) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 1157562554328760358) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 9002758790178584969242) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 113809185431687) (lf 1117010363385823299) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655833) (lf 1117024661198012470) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961242) (lf 9076536749378697986056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375385) (lf 9224471030620763357266) (lf 3375385) (lf 3375385))) (node (node (lf 50029725442059) (lf 6862900447727854010392) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548465) (lf 111061480046600) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 1098989369148997644) (lf 2105567) (lf 2105567)) (lf 3490135)) (node (node (lf 99517413531813) (lf 9297969746852769595420) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436448781) (lf 141297579147286) (lf 5436448781) (lf 5436448781)) (node (lf 139104664330421) (lf 891802890870751252) (lf 139104664330421) (lf 139104664330421)) (lf 702640711203520528))) (node (node (node (lf 7379382255801213173892) (lf 1116987273641484332) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702697) (lf 1144046258291195948) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470487) (lf 134153975898228) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105473) (lf 9076545771971115532324) (lf 2105473) (lf 2105473))) (node (node (lf 82208726765350394861289480) (lf 7379382255796850196496) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8254873627) (lf 1080977173688991816) (lf 8254873627) (lf 8254873627)) (node (lf 9224371956933029675210) (lf 9224470989938833129480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195173)) (node (node (lf 120407194820755) (lf 7379481339386699038744) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295834757) (lf 747686058225090572) (lf 14295834757) (lf 14295834757)) (node (lf 16242229476) (lf 747675606019391502) (lf 16242229476) (lf 16242229476)) (lf 3260771)) (node (node (lf 127005338443943) (lf 7895963155152276619294) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 141303753916438) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204444672231) (lf 134153975529492) (lf 140204444672231) (lf 140204444672231)) (lf 810731500307120152))) (node (node (node (lf 42334217707533) (lf 963869282075697204) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074901) (lf 1135039059170656302) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068499) (lf 909804099669688328) (lf 135804653068499) (lf 135804653068499)) (node (lf 3293443) (lf 9224480012531250675748) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 8043492064049366286352) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 1135039061318139982) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1098955282677137420) (lf 14832853197) (lf 14832853197)) (lf 3309875)) (node (node (lf 121506572230797) (lf 9150404799263056248856) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468220762757849154) (lf 747686058359308302) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 24428249132) (lf 909818393723715598) (lf 24428249132) (lf 24428249132)) (lf 3285391)) (node (node (lf 97318121824421) (lf 9150404802561591132190) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396576851988690042896) (lf 1098966830100152346) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147509) (lf 945846087204503574) (lf 8121147509) (lf 8121147509)) (lf 783712101566103580)))) (node (node (node (node (lf 1122437) (lf 927828389891956766) (lf 1122437) (lf 1122437)) (node (lf 3288702989) (lf 7379481348182792060968) (lf 3288702989) (lf 3288702989)) (node (lf 120410819158163) (lf 1125990077601628196) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067032763) (lf 1108000964973576214) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 25840603766799) (lf 1135017065582231619) (lf 25840603766799) (lf 25840603766799)) (node (lf 7986405415) (lf 1080966177364590646) (lf 7986405415) (lf 7986405415)) (node (lf 16711885015) (lf 111059801391112) (lf 16711885015) (lf 16711885015)) (node (lf 3408145) (lf 9002956972751445442630) (lf 3408145) (lf 3408145))) (node (node (lf 84628054252200188107194376) (lf 1135039057157390352) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 1157502079175065608) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 9076536751577721241612) (lf 17114587355) (lf 17114587355)) (lf 3244369)) (node (node (lf 270365) (lf 9371657643955939688476) (lf 270365) (lf 270365)) (node (lf 14027399367) (lf 141298384551956) (lf 14027399367) (lf 14027399367)) (node (lf 66528305913909) (lf 108856348950548) (lf 66528305913909) (lf 66528305913909)) (lf 3244411))) (node (node (node (lf 1188972293469110281) (lf 1116985074618228776) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702695) (lf 1080977171541508136) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262711230484) (lf 141300801781830) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1153060609606975676) (lf 7748524308352129875994) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 113810124955783) (lf 1117012562409111619) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639513) (lf 1080973874214535226) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439131) (lf 9002758780282980319240) (lf 121510733439131) (lf 121510733439131)) (lf 3195163)) (node (node (lf 50031738740763) (lf 7895918115857467949080) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 1098966828892192776) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 9076743917160580661260) (lf 2105565) (lf 2105565)) (lf 3490139)) (node (node (lf 810742502202318980) (lf 1080966175619760156) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14832738507) (lf 141298384551958) (lf 14832738507) (lf 14832738507)) (node (lf 9150688575524852891828) (lf 1125990074983677972) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 783705504496336912))) (node (node (node (lf 7379454317793767399556) (lf 819750794189783086) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686289) (lf 7896026214343152943150) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 141304023040122) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105599) (lf 9002902910864219226148) (lf 2105599) (lf 2105599))) (node (node (lf 114908697043081) (lf 5829873768000938803216) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819325083) (lf 1117024662674407500) (lf 12819325083) (lf 12819325083)) (node (lf 9224362949183415074970) (lf 6124958620587021942796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326245)) (node (node (lf 981871590655615122) (lf 7379508360984463310872) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15369609349) (lf 1157540562351046668) (lf 15369609349) (lf 15369609349)) (node (lf 16577781959) (lf 6051225688587089690638) (lf 16577781959) (lf 16577781959)) (lf 3211625)) (node (node (lf 127005875364007) (lf 7379481342685233922078) (lf 127005875364007) (lf 127005875364007)) (node (lf 122609439694991) (lf 738678859909857306) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775308983) (lf 1108000964973576212) (lf 136905775308983) (lf 136905775308983)) (lf 918817891968114712))) (node (node (node (lf 9887797121270329483274) (lf 1144013269854871604) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64324987297813) (lf 1080963978207084596) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917878962176198) (lf 6124958618387998687240) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3416479) (lf 9076689888258703278118) (lf 3416479) (lf 3416479))) (node (node (lf 30238650343447) (lf 6715371526736136437776) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 9298140914424935563348) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 738667307118805004) (lf 16980353237) (lf 16980353237)) (lf 3522871)) (node (node (lf 990895282853224602) (lf 7896134288639582126104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023060679) (lf 111061480095758) (lf 127008023060679) (lf 127008023060679)) (node (lf 24562876462) (lf 9224119712466432475150) (lf 24562876462) (lf 24562876462)) (lf 3178869)) (node (node (lf 101716168335497) (lf 9371783745845017919518) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 1157560354500165658) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554745) (lf 891803990382395414) (lf 136905775554745) (lf 136905775554745)) (lf 900805692213452828)))) (node (node (node (node (lf 9597689991) (lf 1116979577060089886) (lf 9597689991) (lf 9597689991)) (node (lf 11879686309) (lf 7379508369780556333096) (lf 11879686309) (lf 11879686309)) (node (lf 133605092909203) (lf 111061815795750) (lf 133605092909203) (lf 133605092909203)) (node (lf 1144052860663513274) (lf 7305649328194964455450) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 43432789794827) (lf 1135019264605519939) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802102669479) (lf 7896134305132256542774) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 909811796251197448) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 9224471024023693590598) (lf 3277077) (lf 3277077))) (node (node (lf 118759605141657) (lf 6346382606463792283672) (lf 118759605141657) (lf 118759605141657)) (node (lf 17114325151) (lf 141296371138568) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 7748380185467472363532) (lf 14967038111) (lf 14967038111)) (lf 3277139)) (node (node (lf 1319069) (lf 6715389547731715719196) (lf 1319069) (lf 1319069)) (node (lf 14564270217) (lf 17248632852) (lf 14564270217) (lf 14564270217)) (node (lf 1675407238955171892) (lf 135247849242644) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 810742495423397932) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819226767) (lf 1135039058768003112) (lf 12819226767) (lf 12819226767)) (node (lf 134705007206611) (lf 1157540566243360838) (lf 134705007206611) (lf 134705007206611)) (node (lf 2089087) (lf 945866982757646362) (lf 2089087) (lf 2089087))) (node (node (lf 927828394321764486) (lf 139654083887171) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622839) (lf 8043744288718243676218) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356819) (lf 9076689871766028861448) (lf 138003676356819) (lf 138003676356819)) (lf 3375389)) (node (node (lf 10404369013426366930954) (lf 9371657641756916432920) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105505) (lf 1157503178955145228) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 747675606019375118) (lf 1777825) (lf 1777825)) (lf 3408225)) (node (node (lf 1026919682631049348) (lf 8043744272225569259548) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14832738445) (lf 13557309462) (lf 14832738445) (lf 14832738445)) (node (lf 69827109511255) (lf 1098969576328445972) (lf 69827109511255) (lf 69827109511255)) (lf 954842291477438480))) (node (node (node (lf 1155085) (lf 1116988373153112110) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 1080977171944161326) (lf 16174686353) (lf 16174686353)) (node (lf 103366625961301253300994070) (lf 1157560358258262098) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3162371) (lf 1098989370759610404) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252850316) (lf 1080949682139791376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 8043744299713359953998) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 9002650696090946486284) (lf 8389369947) (lf 8389369947)) (lf 3260711)) (node (node (lf 1286173) (lf 9150395792063801491480) (lf 1286173) (lf 1286173)) (node (lf 125358017413252) (lf 1125988426924900364) (lf 125358017413252) (lf 125358017413252)) (node (lf 8120770601) (lf 6125057700878335901710) (lf 8120770601) (lf 8120770601)) (lf 3342697)) (node (node (lf 1035927981128999046) (lf 7822230222052832739358) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 936862535504150670) (lf 891801247240732698) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 135805189939383) (lf 747682203089190934) (lf 135805189939383) (lf 135805189939383)) (lf 981868287690825752))) (node (node (node (lf 112711552868493) (lf 131953609695286) (lf 112711552868493) (lf 112711552868493)) (node (lf 103366442524836) (lf 7822347327737772490804) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108007568553951430) (lf 9076437670186895654920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178761) (lf 1107996570148585510) (lf 3178761) (lf 3178761))) (node (node (lf 1252030385236410391) (lf 1080959577744588816) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091037) (lf 9298140915524447191126) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 945832893064855564) (lf 16980353181) (lf 16980353181)) (lf 3440961)) (node (node (lf 17044242358287) (lf 9371909843336049639448) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393151111) (lf 1098966829294845966) (lf 118211393151111) (lf 118211393151111)) (node (lf 17181843632) (lf 9076689875064563744782) (lf 17181843632) (lf 17181843632)) (lf 3162487)) (node (node (lf 828759099802173604) (lf 1080977170870419486) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16174948553) (lf 891802890870751265) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315055288) (lf 1107976775717404694) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 963856087936163868))))) (node (node (node (node (node (lf 17314627594) (lf 1144000075715338268) (lf 17314627594) (lf 17314627594)) (node (lf 12550791341) (lf 9371909846634584522782) (lf 12550791341) (lf 12550791341)) (node (lf 1522263958689046594) (lf 141300801503268) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727731871803) (lf 1107994367903711254) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 918820095555379332) (lf 131953878130746) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1098981675520925860) (lf 9298113875234985246772) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385289) (lf 891787497707831304) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 9076897053841562697766) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 7896026197850478526480) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 9298276023513268551766) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 909811796519632908) (lf 6376087583) (lf 6376087583)) (lf 3227975)) (node (node (lf 105014032031887) (lf 6420178592157042720796) (lf 105014032031887) (lf 105014032031887)) (node (lf 1035941177416278150) (lf 10804707348) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16846348531) (lf 1126010967047487502) (lf 16846348531) (lf 16846348531)) (lf 3342711))) (node (node (node (lf 13356032135) (lf 819747495654899752) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 7600878305864728363048) (lf 97318390243469) (lf 97318390243469)) (node (lf 1089990970819895442) (lf 1157559255793827878) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8389615733) (lf 9224110711864247484442) (lf 8389615733) (lf 8389615733))) (node (node (lf 9961593105864873598986) (lf 1135023662652096579) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135252279746726) (lf 9150548930943806783542) (lf 135252279746726) (lf 135252279746726)) (node (lf 67626072694811) (lf 909817293809418248) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277079) (lf 1108019662308687988) (lf 3277079) (lf 3277079))) (node (node (lf 32437673631771) (lf 9297861658262689251352) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 747686057956655112) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 9076689873965052117004) (lf 1827037) (lf 1827037)) (lf 3359063)) (node (node (lf 160531650773029) (lf 7822230220953321111580) (lf 160531650773029) (lf 160531650773029)) (node (lf 14631403723) (lf 141303753916436) (lf 14631403723) (lf 14631403723)) (node (lf 139104933028021) (lf 1098962979258581012) (lf 139104933028021) (lf 139104933028021)) (lf 3441023))) (node (node (node (lf 110512261177481) (lf 954857684640227372) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 9150539918246993887276) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1157562556476244038) (lf 1761367) (lf 1761367)) (node (lf 9445881521099733975230) (lf 909818395200110628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 9346855575561) (lf 5829855753602429288464) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 9371927876426256826426) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 9002956938666584981512) (lf 120410684874907) (lf 120410684874907)) (lf 3490079)) (node (node (lf 120407060603027) (lf 7895963151853741735960) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369609417) (lf 725164211797442572) (lf 15369609417) (lf 15369609417)) (node (lf 1892581) (lf 1107963581577723918) (lf 1892581) (lf 1892581)) (lf 3162467)) (node (node (lf 161631833538599) (lf 6641584558137745408030) (lf 161631833538599) (lf 161631833538599)) (node (lf 5302181903) (lf 134151224066070) (lf 5302181903) (lf 5302181903)) (node (lf 1684415537923153974) (lf 1107994367903711252) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 711652308504789016))) (node (node (node (lf 42333143932939) (lf 900818886352986164) (lf 42333143932939) (lf 42333143932939)) (node (lf 20535787574) (lf 9150548926545760272430) (lf 20535787574) (lf 20535787574)) (node (lf 135804250415315) (lf 1157562559697469558) (lf 135804250415315) (lf 135804250415315)) (node (lf 3252619) (lf 9224317882944665042980) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 7526983229984559317008) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 9298140911126400680014) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 891789696731086860) (lf 6241755165) (lf 6241755165)) (lf 3195187)) (node (node (lf 85837127663781805736280076) (lf 7896026202248525037592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027664488512367419458) (lf 141296773808142) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8389238829) (lf 9076536752677232869390) (lf 8389238829) (lf 8389238829)) (lf 3211631)) (node (node (lf 2751782921) (lf 7600878300367170224158) (lf 2751782921) (lf 2751782921)) (node (lf 5436465225) (lf 141300801421338) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957162926262) (lf 747687700647411734) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 711654507528044572)))) (node (node (node (node (lf 9798992004) (lf 819741998096760862) (lf 9798992004) (lf 9798992004)) (node (lf 1523884) (lf 1135039058096914462) (lf 1523884) (lf 1523884)) (node (lf 133605092925651) (lf 1157559255659610148) (lf 133605092925651) (lf 133605092925651)) (node (lf 1702429936633724986) (lf 135253487173654) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 17043571204107) (lf 963880277192015939) (lf 17043571204107) (lf 17043571204107)) (node (lf 4228309031) (lf 1135039059573309492) (lf 4228309031) (lf 4228309031)) (node (lf 8120901657) (lf 1107960283042840584) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 1098989373041311814) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 7896107262643771342864) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325087) (lf 1144050660901109880) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 909817294077853708) (lf 8523603999) (lf 8523603999)) (lf 3424585)) (node (node (lf 8191210140627843104910) (lf 7895918118056491204636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5973286983) (lf 90170758299668) (lf 5973286983) (lf 5973286983)) (node (lf 2007157) (lf 9076897040647423164430) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 954855485616971816) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719399) (lf 1080966176425066536) (lf 3288719399) (lf 3288719399)) (node (lf 64327672045589) (lf 111063962533921) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245789) (lf 9076545766473557393434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 113810124972175) (lf 1135024762163740739) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 1135039059707527222) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844770185242) (lf 9224110701968642834440) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3408153) (lf 9224480037820018114642) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 7379409281792660979736) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 141300801273864) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 1107996568403755020) (lf 1826977) (lf 1826977)) (lf 3539287)) (node (node (lf 95119098552453) (lf 9371756723147742019612) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495245659191222284) (lf 90170758299670) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9298276040563618513108) (lf 111061680554004) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 711647910458277904))) (node (node (node (lf 7379454313395251101828) (lf 1135001672419401772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702673) (lf 9298276000423524368428) (lf 11879702673) (lf 11879702673)) (node (lf 65426781003847) (lf 141303620386932) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 9224119724561060380708) (lf 1056895) (lf 1056895))) (node (node (lf 82209907429036952849055752) (lf 7895891089861657165840) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11585104751533025091610) (lf 1080981571735568456) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8191345281055680184474) (lf 639588114242846732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227941)) (node (node (lf 120409073901723) (lf 7600842268271616311320) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369576581) (lf 891801246301208588) (lf 15369576581) (lf 15369576581)) (node (lf 2007269) (lf 111060204044302) (lf 2007269) (lf 2007269)) (lf 3309923)) (node (node (lf 127005875314855) (lf 7527046288075924013086) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 137449758998550) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672215) (lf 135253487173652) (lf 140204444672215) (lf 140204444672215)) (lf 819738699561877528))) (node (node (node (lf 42334217805837) (lf 131953475477556) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557072917) (lf 1144046258425413678) (lf 3557072917) (lf 3557072917)) (node (lf 135804116164807) (lf 7748263089678137262088) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 909835987520634918) (lf 3318163) (lf 3318163))) (node (node (lf 1243022086335823893) (lf 1080950781651435536) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107357) (lf 1144046260572897358) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 1107962482066096140) (lf 16980353243) (lf 16980353243)) (lf 3326259)) (node (node (lf 121508719730843) (lf 9297978751853001097240) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393167559) (lf 1157516373229092878) (lf 118211393167559) (lf 118211393167559)) (node (lf 200119438377004) (lf 7748380186566983991310) (lf 200119438377004) (lf 200119438377004)) (lf 3309935)) (node (node (lf 101716168335525) (lf 9297978755151535980574) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448525) (lf 1157559254988521498) (lf 14027448525) (lf 14027448525)) (node (lf 8121131097) (lf 1098968476816801814) (lf 8121131097) (lf 8121131097)) (lf 810733699330375708)))) (node (node (node (node (lf 11074117765) (lf 954849988058832926) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 7600842277067709333544) (lf 3020201997) (lf 3020201997)) (node (lf 133604958691475) (lf 1157562554194542628) (lf 133604958691475) (lf 133604958691475)) (node (lf 140204578660539) (lf 1126015363751493654) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 43432789811215) (lf 1144024264971190339) (lf 43432789811215) (lf 43432789811215)) (node (lf 7986405399) (lf 9297996782744185028662) (lf 7986405399) (lf 7986405399)) (node (lf 14564384921) (lf 945830694041600008) (lf 14564384921) (lf 14564384921)) (node (lf 3440913) (lf 9076743949046417866822) (lf 3440913) (lf 3440913))) (node (node (lf 119309428007049) (lf 1144046256412147728) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 725157614459142152) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 9224110704167666089996) (lf 14967070879) (lf 14967070879)) (lf 3162451)) (node (node (lf 270361) (lf 6641584557038233780252) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 108862456250388) (lf 14564270279) (lf 14564270279)) (node (lf 68727329169461) (lf 13556170772) (lf 68727329169461) (lf 68727329169461)) (lf 3277179))) (node (node (node (lf 1188989885655154697) (lf 1134999473396146216) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702671) (lf 1080980470076440616) (lf 11879702671) (lf 11879702671)) (node (lf 14564368595) (lf 945864778902454305) (lf 14564368595) (lf 14564368595)) (node (lf 9445872513900345000124) (lf 9002902905366661087258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 113811198697607) (lf 1135026961187029059) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639157) (lf 8043708259921224646714) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139083) (lf 9076545756577952743432) (lf 138003542139083) (lf 138003542139083)) (lf 3244315)) (node (node (lf 50031738707979) (lf 8043492068447412797464) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105529) (lf 1157559253780561928) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 9224317869750525509644) (lf 1810593) (lf 1810593)) (lf 3539291)) (node (node (lf 1026919682631073957) (lf 9371783744745506291740) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13758980237) (lf 108862456250390) (lf 13758980237) (lf 13758980237)) (node (lf 9298262528114529304756) (lf 891803990382395412) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 810727102260609040))) (node (node (node (lf 1006739467) (lf 900815587818102830) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 9150404811357684154414) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907479) (lf 1098993768604794962) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105597) (lf 9076689887159191650340) (lf 2105597) (lf 2105597))) (node (node (lf 114910844559497) (lf 6420169578360718196752) (lf 114910844559497) (lf 114910844559497)) (node (lf 16845889723) (lf 1144046260438679628) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956382669815962) (lf 7305550241306580729868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162407)) (node (node (lf 981886983952629915) (lf 7896017195049270280216) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15369674885) (lf 1098966829160628236) (lf 15369674885) (lf 15369674885)) (node (lf 16577781927) (lf 6125012664882062114830) (lf 16577781927) (lf 16577781927)) (lf 3228009)) (node (node (lf 127005338427527) (lf 1080959578684112926) (lf 127005338427527) (lf 127005338427527)) (node (lf 122609439662223) (lf 738675009941438490) (lf 122609439662223) (lf 122609439662223)) (node (lf 135805995245751) (lf 1108019656671526932) (lf 135805995245751) (lf 135805995245751)) (lf 927825091357073432))) (node (node (node (lf 9887797121271134789642) (lf 837769590745808950) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93091568025198314593222676) (lf 7822257255745224917044) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568621101266) (lf 909805199181332488) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3449251) (lf 9224263840848648126502) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 6715398548333900709904) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1135039061720793172) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 747674506507763724) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 8117414157133615939724) (lf 8043708241229526974488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118210990497927) (lf 141300801323022) (lf 118210990497927) (lf 118210990497927)) (node (lf 24562483246) (lf 909835985910022158) (lf 24562483246) (lf 24562483246)) (lf 3277173)) (node (node (lf 97318121808009) (lf 7600959365160463040542) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432137) (lf 1125988427864424474) (lf 14027432137) (lf 14027432137)) (node (lf 136905775325369) (lf 111061814788118) (lf 136905775325369) (lf 136905775325369)) (lf 918820090991370268)))) (node (node (node (node (lf 11208302727) (lf 1134993975838007326) (lf 11208302727) (lf 11208302727)) (node (lf 11879686285) (lf 7600869298665473605672) (lf 11879686285) (lf 11879686285)) (node (lf 133605361344659) (lf 141300801519654) (lf 133605361344659) (lf 133605361344659)) (node (lf 1144052860663316666) (lf 909817295017377818) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 43433863536651) (lf 131955220398147) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802505322663) (lf 1080977172481032246) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 9002704737087451774984) (lf 16711885001) (lf 16711885001)) (node (lf 3293461) (lf 9224480031222948347974) (lf 3293461) (lf 3293461))) (node (node (lf 972878685320454280) (lf 6715317487938654404632) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 96718788214909369626001440) (lf 88519813021704) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 9002758782482003574796) (lf 17114587343) (lf 17114587343)) (lf 3293523)) (node (node (lf 1319065) (lf 7895981168451274506268) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 115459526115348) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136905641320661) (lf 738675003700232212) (lf 136905641320661) (lf 136905641320661)) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 837764093187670060) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105872015) (lf 1144046258022760488) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443416787) (lf 1098987171535028294) (lf 16443416787) (lf 16443416787)) (node (lf 8523833463) (lf 1098989370088521754) (lf 8523833463) (lf 8523833463))) (node (node (lf 927837190414786694) (lf 1135043453861691459) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416622761) (lf 9298122885732774887482) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 945866981549686792) (lf 122610245066907) (lf 122610245066907)) (lf 3391773)) (node (node (lf 10404369013426501148682) (lf 6420223625954293252120) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9445588753034933305504) (lf 88520081440780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 891790796242714638) (lf 2105553) (lf 2105553)) (lf 3440993)) (node (node (lf 1368103) (lf 1080983767806066716) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 13557047318) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69827109511223) (lf 1107976775717404692) (lf 69827109511223) (lf 69827109511223)) (lf 131951059558416))) (node (node (node (lf 15944059559947) (lf 1135002771931029550) (lf 15944059559947) (lf 15944059559947)) (node (lf 3959873589) (lf 9150512897748741242926) (lf 3959873589) (lf 3959873589)) (node (lf 103367511432038939215151126) (lf 1126015366369067090) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 1107996570014367780) (lf 3187075) (lf 3187075))) (node (node (lf 7674638256168252850312) (lf 6346391609265000529936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 1080981572138221646) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 76967290503180) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 15944730714125) (lf 9297969744653746339864) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554284164) (lf 1157562552583929868) (lf 125358554284164) (lf 125358554284164)) (node (lf 24160174152) (lf 7305649321597894688782) (lf 24160174152) (lf 24160174152)) (lf 3178861)) (node (node (lf 1035927981531652230) (lf 7896017198347805163550) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 999913480378728590) (lf 1157533966220705818) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9372063017957968363734) (lf 891797393312530454) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 131951596429336))) (node (node (node (lf 95118293049477) (lf 1116992771199623222) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098981675520925860) (lf 1080977172346814516) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1777753) (lf 9224011622776840503304) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1126010968658100262) (lf 3211529) (lf 3211529))) (node (node (lf 1252047977422454807) (lf 7379508356586416799760) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341815) (lf 9371927891819419615318) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 1098955282677153804) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 34636696870935) (lf 9298140881439586730008) (lf 34636696870935) (lf 34636696870935)) (node (lf 127007486173319) (lf 1157559254183215118) (lf 127007486173319) (lf 127007486173319)) (node (lf 140753663295664) (lf 9224263827654508593166) (lf 140753663295664) (lf 140753663295664)) (lf 3211639)) (node (node (lf 792726454291169416) (lf 8043735266125826129950) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399313) (lf 891802896977936420) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410180837560) (lf 1125991174495322134) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 981870486714081308))))) (node (node (node (node (node (lf 1106053) (lf 756691603313459230) (lf 1106053) (lf 1106053)) (node (lf 12483674284) (lf 1080983767940284446) (lf 12483674284) (lf 12483674284)) (node (lf 1522266157712302146) (lf 945846092506480676) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827243499579) (lf 1126008766681628694) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 918828891648401540) (lf 1116994970222878778) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 111059801374728) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 9224471006431507546150) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 9150404794865009737744) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 1117024663613931610) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 9002704739286475030540) (lf 6376054863) (lf 6376054863)) (lf 3260743)) (node (node (lf 855771900802187406) (lf 6715326497336932417564) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1035945575462789254) (lf 17247158292) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577880275) (lf 9002956941965119864846) (lf 16577880275) (lf 16577880275)) (lf 3408249))) (node (node (node (lf 891803995215036551) (lf 900812289283219496) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 103915460010125) (lf 7896026211044618059816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089990970954113170) (lf 1107976778603741222) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389615709) (lf 7305658335394219212826) (lf 8389615709) (lf 8389615709))) (node (node (lf 87420906365063) (lf 1144030862041055299) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974287311014) (lf 9371909859828724056118) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765696389844770185298) (lf 7748371176069194350600) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3293463) (lf 1126034060818202740) (lf 3293463) (lf 3293463))) (node (node (lf 50029859676187) (lf 6198817661073102192664) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 891801246032773128) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 9224263826554996965388) (lf 1827033) (lf 1827033)) (lf 3408215)) (node (node (lf 160532187643941) (lf 1080962877084827676) (lf 160532187643941) (lf 160532187643941)) (node (lf 14631420107) (lf 137449758998548) (lf 14631420107) (lf 14631420107)) (node (lf 136905641205973) (lf 1107970178647539732) (lf 136905641205973) (lf 136905641205973)) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 963864884029186092) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 9298113870836938735660) (lf 3288670225) (lf 3288670225)) (node (lf 48934106488855) (lf 115462278226002) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118423230) (lf 7748380198661611896868) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 26939175837705) (lf 6420151563962208682000) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622809) (lf 1117024661466447930) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 9076743914961557405704) (lf 138003407855771) (lf 138003407855771)) (lf 3522847)) (node (node (lf 120409073885339) (lf 1080956279746527256) (lf 120409073885339) (lf 120409073885339)) (node (lf 13758963845) (lf 738678858970333196) (lf 13758963845) (lf 13758963845)) (node (lf 1990885) (lf 693632409685639182) (lf 1990885) (lf 1990885)) (lf 3195235)) (node (node (lf 100617059377319) (lf 6715371534432717832222) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322848423588720590862) (lf 141303619682326) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1684412239320891446) (lf 1126008766681628692) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 756688304778575896))) (node (node (node (lf 24740957921293) (lf 927840484519862324) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 9371909855430677545006) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 6051162634893771505672) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 9076897052742051069988) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 7600770206279531741200) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 9371927887421373104206) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 111060069810188) (lf 8389369885) (lf 8389369885)) (lf 3227955)) (node (node (lf 85837127663781805736230924) (lf 8043600154838469885976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468216364308684866) (lf 725164211931660302) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 24428642380) (lf 9224110705267177717774) (lf 24428642380) (lf 24428642380)) (lf 3244399)) (node (node (lf 2751766537) (lf 7896026205547059920926) (lf 2751766537) (lf 2751766537)) (node (lf 5436465169) (lf 945844442769276954) (lf 5436465169) (lf 5436465169)) (node (lf 9372058511608756486326) (lf 891802890870751254) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 756690503801831452)))) (node (node (node (node (lf 9463472261) (lf 837756396606275614) (lf 9463472261) (lf 9463472261)) (node (lf 1523886) (lf 1144046257351671838) (lf 1523886) (lf 1523886)) (node (lf 118211795902611) (lf 1107975679092113444) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204713140443) (lf 137452510461974) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 25839664226315) (lf 131954817695811) (lf 25839664226315) (lf 25839664226315)) (node (lf 4228309015) (lf 1144046258828066868) (lf 4228309015) (lf 4228309015)) (node (lf 14564384981) (lf 738665108095549448) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 1107996572296069190) (lf 3244303) (lf 3244303))) (node (node (lf 84628054252200188107210772) (lf 7896134284241535614992) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325179) (lf 1144052859924365436) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 7748371178268217606156) (lf 14967070935) (lf 14967070935)) (lf 3440973)) (node (node (lf 999903581619609742) (lf 8043492070646436053020) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4899528713) (lf 141298250317844) (lf 4899528713) (lf 4899528713)) (node (lf 68727597867093) (lf 90162369576980) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 963862685005930536) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243495) (lf 7896107275837910876200) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262711230546) (lf 111063963279430) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067245757) (lf 9224119719063502241818) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 113811198713999) (lf 1144031961552699459) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639541) (lf 1144046258962284598) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 909818393321062408) (lf 121510733439179) (lf 121510733439179)) (lf 3424537)) (node (node (lf 32437673615371) (lf 7526983234382605828120) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105533) (lf 945844441561317384) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 1126010966913269772) (lf 1810649) (lf 1810649)) (lf 3391835)) (node (node (lf 125905692598437) (lf 7896026204447548293148) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027432139) (lf 141298250317846) (lf 14027432139) (lf 14027432139)) (node (lf 9298276040563618513076) (lf 945846087204503572) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 756683906732064784))) (node (node (node (lf 7379454317793297612932) (lf 1144008871808360492) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686383) (lf 7600869301964008489006) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 135253487526006) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 909835987386417188) (lf 1056893) (lf 1056893))) (node (node (lf 79724190736521) (lf 8043465042451602014224) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107355) (lf 1135039060915486792) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675162) (lf 639588114377064460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260709)) (node (node (lf 120409073868947) (lf 6715425574329711493144) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674957) (lf 111061480079372) (lf 15369674957) (lf 15369674957)) (node (lf 16443547813) (lf 1098956382188781582) (lf 16443547813) (lf 16443547813)) (lf 3342691)) (node (node (lf 127004935774343) (lf 6641611579735509680158) (lf 127004935774343) (lf 127004935774343)) (node (lf 122609439695047) (lf 141304022384662) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905775440087) (lf 137452510461972) (lf 136905775440087) (lf 136905775440087)) (lf 837753098071392280))) (node (node (node (lf 9887652997286160605194) (lf 1116991671687995444) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7852171301) (lf 9372062977818008420398) (lf 7852171301) (lf 7852171301)) (node (lf 135804653068487) (lf 9076428662987640897544) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326211) (lf 7748524314949199642662) (lf 3326211) (lf 3326211))) (node (node (lf 1243039680132481045) (lf 6420223621556246741008) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091067) (lf 9298276019115222040654) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 1125976880844013580) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 846764701413228684) (lf 9371765728147973521432) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127007486189767) (lf 891801246435426318) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523472943) (lf 9002758783581515202574) (lf 8523472943) (lf 8523472943)) (lf 3342703)) (node (node (lf 92919941079177) (lf 9371765731446508404766) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448521) (lf 1107974029354909722) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 1107975676205760534) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819740898585133084)))) (node (node (node (node (lf 1155205) (lf 963857187447791646) (lf 1155205) (lf 1155205)) (node (lf 4094009357) (lf 1080959579355201576) (lf 4094009357) (lf 4094009357)) (node (lf 133605361377491) (lf 891803996489564198) (lf 133605361377491) (lf 133605361377491)) (node (lf 138005018534075) (lf 1108019656671526934) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 43433863553039) (lf 131955086164035) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 7896107283534492270646) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 6051225685288554807304) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 9224317901636362715206) (lf 3178773) (lf 3178773))) (node (node (lf 101165808427144) (lf 5829873772398985314328) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819226783) (lf 1157503178686709768) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 7305658327697637818380) (lf 14967038159) (lf 14967038159)) (lf 3195219)) (node (node (lf 270353) (lf 7379454319987958022172) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 141300532297748) (lf 13490512009) (lf 13490512009)) (node (lf 1675407239156768820) (lf 115454224023572) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3309947))) (node (node (node (lf 1188989886728896521) (lf 1144006672785104936) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819226791) (lf 1080981569588084776) (lf 12819226791) (lf 12819226791)) (node (lf 134704738771155) (lf 945864784204152902) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153060609606779068) (lf 9076689881661633511450) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 113811198828687) (lf 136355548954691) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 9298086856935755857978) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 909835985507368968) (lf 121510733373595) (lf 121510733373595)) (lf 3277083)) (node (node (lf 10404224882845128286218) (lf 1080950782188306456) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1450145) (lf 1157560353292206088) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 693632409685622798) (lf 1777873) (lf 1777873)) (lf 3318163)) (node (node (lf 1026915284316102788) (lf 7527172387765978988572) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 121509793849485) (lf 141300532297750) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298276040562678857908) (lf 111061814788116) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 900799095143686160))) (node (node (node (lf 1812045835) (lf 963865983540813870) (lf 1812045835) (lf 1812045835)) (node (lf 11879653521) (lf 7600959373956556062766) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 1157559258746617938) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 9224263839749136498724) (lf 2105593) (lf 2105593))) (node (node (lf 6493974569610265067656) (lf 6641530507245635469328) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16845856923) (lf 9150539936938691559502) (lf 16845856923) (lf 16845856923)) (node (lf 6241869909) (lf 909805199449767948) (lf 6241869909) (lf 6241869909)) (lf 3211559)) (node (node (lf 981886983818403986) (lf 8043591147639215128600) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125358554317000) (lf 1157559254048997388) (lf 125358554317000) (lf 125358554317000)) (node (lf 15503777959) (lf 7305604285601620901902) (lf 15503777959) (lf 15503777959)) (lf 3260777)) (node (node (lf 819750800968704134) (lf 6715425577628246376478) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 999913480378728646) (lf 747686059164614682) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140204310323415) (lf 1126034055449444372) (lf 140204310323415) (lf 140204310323415)) (lf 954846689523949592))) (node (node (node (lf 95118293082253) (lf 900819985864613942) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 8043618184630142189620) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068102) (lf 7748272096877392019464) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3547567) (lf 945866983562952742) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 7379481334988652527632) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 1144046260975550548) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 891789696731103244) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 990895282853224588) (lf 8043744270026546003992) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127007083520135) (lf 945844441963970574) (lf 127007083520135) (lf 127007083520135)) (node (lf 201219084238894) (lf 7748524301755060109326) (lf 201219084238894) (lf 201219084238894)) (lf 3309941)) (node (node (lf 101716168319113) (lf 7896107270340352737310) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948557) (lf 1157562553523453978) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410315284696) (lf 945847186716147734) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 927827290380328988)))) (node (node (node (node (lf 13355786375) (lf 1144001175226966046) (lf 13355786375) (lf 13355786375)) (node (lf 12684992677) (lf 7822230227550390878248) (lf 12684992677) (lf 12684992677)) (node (lf 1089990970954121427) (lf 945847192018108454) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135045111048782010) (lf 7748371185964799000602) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 43433863667727) (lf 1135020364117164099) (lf 43433863667727) (lf 43433863667727)) (node (lf 104465954168998) (lf 9150512902146787754038) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564270233) (lf 9076491713382424199176) (lf 14564270233) (lf 14564270233)) (node (lf 3326229) (lf 1098993771356258386) (lf 3326229) (lf 3326229))) (node (node (lf 972878685320454280) (lf 7379400274593406222360) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 141296371154952) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 909835985775804428) (lf 14966972575) (lf 14966972575)) (lf 3342675)) (node (node (lf 1319057) (lf 7600842270470639566876) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 141301337702420) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664576213) (lf 747682203089190932) (lf 139104664576213) (lf 139104664576213)) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 900814488306475052) (lf 92919001325703) (lf 92919001325703)) (node (lf 855780697969049742) (lf 7822230229749414133804) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443449557) (lf 1157559257941311558) (lf 16443449557) (lf 16443449557)) (node (lf 115457138711704186634616894) (lf 1107996569343279130) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 927837191354318991) (lf 1144050653250650179) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 9371909862027747311674) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356811) (lf 1098989368880562184) (lf 138003676356811) (lf 138003676356811)) (lf 3440925)) (node (node (lf 87421711769747) (lf 6641584554839210524696) (lf 87421711769747) (lf 87421711769747)) (node (lf 581699) (lf 141296639574028) (lf 581699) (lf 581699)) (node (lf 1712289) (lf 111060204027918) (lf 1712289) (lf 1712289)) (lf 3473761)) (node (node (lf 30239724216359) (lf 9371927859933582409756) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 17248632854) (lf 1695823) (lf 1695823)) (node (lf 66528440148023) (lf 111063962533908) (lf 66528440148023) (lf 66528440148023)) (lf 1116971880478695440))) (node (node (node (lf 24740152582155) (lf 1144009971319988270) (lf 24740152582155) (lf 24740152582155)) (node (lf 168229171806260) (lf 9298086850338686091310) (lf 168229171806260) (lf 168229171806260)) (node (lf 103367511432038939215052822) (lf 1157562557281550418) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195139) (lf 1126010968523882532) (lf 3195139) (lf 3195139))) (node (node (lf 7674638256168252833928) (lf 6641539514444890226704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 9150548944137946316878) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 693631310173995020) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 51129237069845) (lf 6863008534118911098904) (lf 51129237069845) (lf 51129237069845)) (node (lf 125358554316932) (lf 88520215658510) (lf 125358554316932) (lf 125358554316932)) (node (lf 24160174120) (lf 909817294212071438) (lf 24160174120) (lf 24160174120)) (lf 3244397)) (node (node (lf 1384489) (lf 1080962877219045406) (lf 1384489) (lf 1384489)) (node (lf 999913480378695822) (lf 111061009440794) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9372063017957968363702) (lf 111061009383446) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1116976278525206552))) (node (node (node (lf 112711552835717) (lf 1135007169977540662) (lf 112711552835717) (lf 112711552835717)) (node (lf 134153036562613) (lf 9150512901047276126260) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 693629111150739464) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 9002956955159259398182) (lf 3293449) (lf 3293449))) (node (node (lf 1252047979033067543) (lf 7822230214356251344912) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341791) (lf 1117024663345496150) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 1107962482066112524) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 34636696870927) (lf 1117024659184746520) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023044231) (lf 1107974028549603342) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577896691) (lf 945866981952339982) (lf 16577896691) (lf 16577896691)) (lf 3252619)) (node (node (lf 828755251310133384) (lf 8043744273325080887326) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948497) (lf 111061680554017) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 111063962533910) (lf 2056315) (lf 2056315)) (lf 131951864864796))))) (node (node (node (node (node (lf 1204357) (lf 783713201077731358) (lf 1204357) (lf 1204357)) (node (lf 12483674284) (lf 9371927861033094037534) (lf 12483674284) (lf 12483674284)) (node (lf 1522266157846519874) (lf 1157540563961659428) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1702429936701104218) (lf 115462277578774) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 918828892453707908) (lf 1135009369000796218) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655847) (lf 1080983769416679476) (lf 3825655847) (lf 3825655847)) (node (lf 5973385241) (lf 945830694041583624) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 9224480013630762303526) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301641) (lf 7527172381168909221904) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325111) (lf 1144046261378203738) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 6125057699778824273932) (lf 8523604055) (lf 8523604055)) (lf 3293511)) (node (node (lf 999887088878043278) (lf 6862900449926877265948) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1035945575865442438) (lf 88521021014036) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846315731) (lf 9076743918260092289038) (lf 16846315731) (lf 16846315731)) (lf 3424633))) (node (node (node (lf 1122313) (lf 918826688061136936) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 1080963977401778216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 1157560355305472038) (lf 1744981) (lf 1744981)) (node (lf 8389615677) (lf 909818394529021978) (lf 8389615677) (lf 8389615677))) (node (node (lf 96216999387271) (lf 131955757334595) (lf 96216999387271) (lf 96216999387271)) (node (lf 135252682399910) (lf 9298140897932261146678) (lf 135252682399910) (lf 135252682399910)) (node (lf 12765570287955625000986) (lf 9002749773083725561864) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326231) (lf 1126035160329830518) (lf 3326231) (lf 3326231))) (node (node (lf 32437539397643) (lf 6641539518842936737816) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548473) (lf 1157533965012746248) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 945866981818122252) (lf 1827025) (lf 1827025)) (lf 3424599)) (node (node (lf 160532187676709) (lf 9150395794262824747036) (lf 160532187676709) (lf 160532187676709)) (node (lf 1679437) (lf 88521021014038) (lf 1679437) (lf 1679437)) (node (lf 136905641074869) (lf 747687700647411732) (lf 136905641074869) (lf 136905641074869)) (lf 684626312694005776))) (node (node (node (lf 6198790635083801870468) (lf 131952938606636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702701) (lf 1117024660526923820) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 141301338685522) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708849987774) (lf 9002758795676143108132) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 44531361882121) (lf 6715299469142098378768) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 1144046259230720058) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 9224317867551502254088) (lf 138003407790235) (lf 138003407790235)) (lf 3178789)) (node (node (lf 102815008776339) (lf 8043555118842196099096) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369674953) (lf 1157515273583230988) (lf 15369674953) (lf 15369674953)) (node (lf 1990887) (lf 738668406630432782) (lf 1990887) (lf 1990887)) (lf 3228003)) (node (node (lf 96218610196615) (lf 7379454321087469649950) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300615) (lf 135250735710230) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684415537855774774) (lf 115462277578772) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 783709902542848024))) (node (node (node (lf 42333143965709) (lf 954862082686738484) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639445) (lf 1117024660661141550) (lf 3825639445) (lf 3825639445)) (node (lf 122609976631495) (lf 6124949611188743929864) (lf 122609976631495) (lf 122609976631495)) (node (lf 3285391) (lf 9224471005331995918372) (lf 3285391) (lf 3285391))) (node (node (lf 46732801155093) (lf 7895918111459421437968) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 1117024662808625230) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 945832893064839180) (lf 14832853205) (lf 14832853205)) (lf 3277107)) (node (node (lf 103914386186381) (lf 1080963976328036376) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762355195970) (lf 738678859104550926) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 24428642348) (lf 7305658328797149446158) (lf 24428642348) (lf 24428642348)) (lf 3260783)) (node (node (lf 3288670217) (lf 1080963976730689566) (lf 3288670217) (lf 3288670217)) (node (lf 5436416017) (lf 1157540563290570778) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 111061680554006) (lf 2039929) (lf 2039929)) (lf 774704902311346204)))) (node (node (node (node (lf 11074084997) (lf 900806791725080606) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1080958479843557416) (lf 1417261) (lf 1417261)) (node (lf 133605361361107) (lf 1157560355171254308) (lf 133605361361107) (lf 133605361361107)) (node (lf 139105067229371) (lf 1098993765584617494) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 43431850270731) (lf 1117002666804314179) (lf 43431850270731) (lf 43431850270731)) (node (lf 3691307031) (lf 8043618185729653817398) (lf 3691307031) (lf 3691307031)) (node (lf 14564384969) (lf 747672307484508168) (lf 14564384969) (lf 14564384969)) (node (lf 3293455) (lf 1126010970805583942) (lf 3293455) (lf 3293455))) (node (node (lf 84628054252200188107210760) (lf 1080977169930895376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 725156514947497992) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 9002749775282748817420) (lf 14967070927) (lf 14967070927)) (lf 3457359)) (node (node (lf 270367) (lf 1080950782456741916) (lf 270367) (lf 270367)) (node (lf 12101460473106039095304) (lf 91270269943828) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68727597867061) (lf 91262015422484) (lf 68727597867061) (lf 68727597867061)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 131952670171176) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436111) (lf 1080973873006575656) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632852) (lf 111063963017286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153060609606975708) (lf 909835986715328538) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 96217938911367) (lf 131956025802819) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639529) (lf 9298276005921082507318) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 7748380183268449107976) (lf 138003542139091) (lf 138003542139091)) (lf 3490073)) (node (node (lf 50029859659787) (lf 7600770210677578252312) (lf 50029859659787) (lf 50029859659787)) (node (lf 1515697) (lf 1157540562082611208) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 9002956940865608237068) (lf 1810641) (lf 1810641)) (lf 3440987)) (node (node (lf 99517413499013) (lf 8043600157037493141532) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 91270269943830) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298276040563618382004) (lf 1107975676205760532) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 774698305241579536))) (node (node (node (lf 7379454317793767399558) (lf 810743594935025710) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686313) (lf 7600878309163263246382) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003799) (lf 141303754604662) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056889) (lf 7748524313849688014884) (lf 1056889) (lf 1056889))) (node (node (lf 114908697059465) (lf 9297843639466133225488) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845873339) (lf 1144046260170244168) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029609626) (lf 6051171644292049518604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309861)) (node (node (lf 837756402579759250) (lf 6862999526919656341528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295867525) (lf 945844441829752844) (lf 14295867525) (lf 14295867525)) (node (lf 1876133) (lf 1107963581577740302) (lf 1876133) (lf 1876133)) (lf 3178857)) (node (node (lf 100617059360903) (lf 6715398556030482104350) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 738675003700289562) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775440055) (lf 1098993765584617492) (lf 136905775440055) (lf 136905775440055)) (lf 900803493190197272))) (node (node (node (lf 9887797112474236461066) (lf 1135006070465912884) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7852171285) (lf 7896026217641687826484) (lf 7852171285) (lf 7852171285)) (node (lf 9076798002144061571270) (lf 6051171642093026263048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 9002902911963730853926) (lf 3350935) (lf 3350935))) (node (node (lf 1243039680132513813) (lf 6641584550441164013584) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685058221) (lf 9372062995410194464846) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 693631310174011404) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 990879889489084556) (lf 7896107267041817853976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113812943986823) (lf 1157533965415399438) (lf 113812943986823) (lf 113812943986823)) (node (lf 24562876494) (lf 9076545759876487626766) (lf 24562876494) (lf 24562876494)) (lf 3482023)) (node (node (lf 97318121824393) (lf 7896044219945569435678) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 1107970179386490906) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554777) (lf 1125990074983677974) (lf 136905775554777) (lf 136905775554777)) (lf 837755297094647836)))) (node (node (node (node (lf 1351813) (lf 131951999082526) (lf 1351813) (lf 1351813)) (node (lf 11068316686594672459788) (lf 6715425583125804515368) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410953375891) (lf 1157533967026012198) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144052860663513306) (lf 6125057707475405668378) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 25840603750411) (lf 1117004865827602499) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407757334) (lf 1080973873946099766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 6125012661583527231496) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 9076897071433748742214) (lf 3195157) (lf 3195157))) (node (node (lf 118757994471560) (lf 6198808653873847435288) (lf 118757994471560) (lf 118757994471560)) (node (lf 17114325167) (lf 88519813005320) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 909818393589497868) (lf 17114587351) (lf 17114587351)) (lf 3227987)) (node (node (lf 1319071) (lf 1080956280014962716) (lf 1319071) (lf 1319071)) (node (lf 14027399305) (lf 13557309460) (lf 14027399305) (lf 14027399305)) (node (lf 1675405039931916340) (lf 134148203397140) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3375485))) (node (node (node (lf 1188989886728962057) (lf 783720897659125804) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745419407) (lf 1117024660258488360) (lf 11745419407) (lf 11745419407)) (node (lf 14832804051) (lf 945864782056669254) (lf 14832804051) (lf 14832804051)) (node (lf 1153060609204125884) (lf 9224263834251578359834) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 783713206245908614) (lf 138554572243011) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639129) (lf 9371873833230728282170) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 7748524298456525225992) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 10404368998033204142090) (lf 9297870665461944008728) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105521) (lf 725157614727577612) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 738668406630416398) (lf 2105561) (lf 2105561)) (lf 3375457)) (node (node (lf 1026919682362613892) (lf 7896107269240841109532) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027432077) (lf 13556260886) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 945847186716147732) (lf 2023543) (lf 2023543)) (lf 918813493921603600))) (node (node (node (lf 1812062219) (lf 131953072824366) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 1080973873409228846) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151174) (lf 1108000967859552338) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105585) (lf 945866983428735012) (lf 2105585) (lf 2105585))) (node (node (lf 7674566190327676371080) (lf 7379400270195359711248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004373065261210) (lf 9298113889528636407886) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869901) (lf 7748272099076415275020) (lf 6241869901) (lf 6241869901)) (lf 3227943)) (node (node (lf 981886983952621714) (lf 1080962876816392216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 116561924391044) (lf 1107974028415385612) (lf 116561924391044) (lf 116561924391044)) (node (lf 135255433986214) (lf 909811796653850638) (lf 135255433986214) (lf 135255433986214)) (lf 3309929)) (node (node (lf 1035923583082487942) (lf 7600869293167915466782) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8191291231262545068174) (lf 1157516374034399258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204310192311) (lf 738675003700232214) (lf 140204310192311) (lf 140204310192311)) (lf 963853888912908312))) (node (node (node (lf 112710479126669) (lf 963870381587324982) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460773) (lf 9297996781644673400884) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568621101254) (lf 9002650693891923230728) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3383707) (lf 1098989370893828134) (lf 3383707) (lf 3383707))) (node (node (lf 47832447049751) (lf 7600842263873569800208) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1080983771698380886) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 111060069826572) (lf 14832738461) (lf 14832738461)) (lf 3408193)) (node (node (lf 1302559) (lf 1080981568514342936) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 1157540562485264398) (lf 127008023109831) (lf 127008023109831)) (node (lf 17181843664) (lf 9002902898769591320590) (lf 17181843664) (lf 17181843664)) (lf 3342709)) (node (node (lf 6789194545579406164104) (lf 7896134291938117009438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432081) (lf 747687708901818404) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812229816) (lf 1098969576328445974) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 954848888547205148)))) (node (node (node (node (lf 11208351879) (lf 783718698635870248) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 1080962877890134056) (lf 11611185293) (lf 11611185293)) (node (lf 981902380739747986) (lf 1157540564095877158) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1144052310303523002) (lf 9002749782979330211866) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 9961593097067841052682) (lf 131955623100483) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1107989974287311014) (lf 8043744286519220420662) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 6125057697579801018376) (lf 16711884953) (lf 16711884953)) (node (lf 3162391) (lf 1108000970611015762) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 725164211529007112) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 7748524300655548481548) (lf 17114587295) (lf 17114587295)) (lf 3391829)) (node (node (lf 1351717) (lf 1080959578549895196) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 141303619682324) (lf 119860593524939) (lf 119860593524939)) (node (lf 134706483601589) (lf 891797393312530452) (lf 134706483601589) (lf 134706483601589)) (lf 3359103))) (node (node (node (lf 110512261111943) (lf 918828887084392492) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719405) (lf 9150395803058917769260) (lf 3288719405) (lf 3288719405)) (node (lf 16443482325) (lf 1107994370789785670) (lf 16443482325) (lf 16443482325)) (node (lf 1153061709118619870) (lf 1126010967852793882) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 927837191354310790) (lf 1144052852273938499) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622837) (lf 1080983769819332666) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1107996568135319560) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 120407194837147) (lf 6715371531134182948888) (lf 120407194837147) (lf 120407194837147)) (node (lf 680003) (lf 88520081457164) (lf 680003) (lf 680003)) (node (lf 9445732885817342951584) (lf 945833992576466958) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3514795)) (node (node (lf 161631296618535) (lf 1117024659453181980) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436465223) (lf 115459526115350) (lf 5436465223) (lf 5436465223)) (node (lf 69826975031351) (lf 945864778902454292) (lf 69826975031351) (lf 69826975031351)) (lf 1134986279256612880))) (node (node (node (lf 42332338626571) (lf 819754092724666420) (lf 42332338626571) (lf 42332338626571)) (node (lf 20535754804) (lf 9371873826633658515502) (lf 20535754804) (lf 20535754804)) (node (lf 103367511432038389123694614) (lf 1157560360539963508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3219847) (lf 9002956954059747770404) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 6715326490739862650896) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 9298122896727891165262) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 738667307118788620) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 51129237020685) (lf 7379517368183718068248) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 141296773791758) (lf 1630279) (lf 1630279)) (node (lf 24159780904) (lf 7748371179367729233934) (lf 24159780904) (lf 24159780904)) (lf 3309933)) (node (node (lf 22542605918217) (lf 6863008537417445982238) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 111061480194074) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9372063017957968232630) (lf 1098962979258581014) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1134990677303123992))) (node (node (node (lf 112711552966797) (lf 1144014369366499382) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152768102564) (lf 9298086853637220974644) (lf 134152768102564) (lf 134152768102564)) (node (lf 8120901719) (lf 738665108095533064) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 9076743931454231822374) (lf 3326217) (lf 3326217))) (node (node (lf 1252047979033116695) (lf 7379517363785671557136) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309023) (lf 1135039061855010902) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 6051225687487578062860) (lf 6376087631) (lf 6376087631)) (lf 3162439)) (node (node (lf 86441664369572614550798358) (lf 1144046256949018648) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865450695) (lf 1157560353694859278) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846332147) (lf 1098989369283215374) (lf 16846332147) (lf 16846332147)) (lf 3277175)) (node (node (lf 828759099802173576) (lf 1080981568916996126) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1728595) (lf 111061681578020) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 945864778902454294) (lf 69827377979483) (lf 69827377979483)) (lf 1116978477548462108))))))
set_option maxRecDepth 524288 in
private def p37383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e9613881a69f47194428d853e8f0f1e1c37c4fa1864a14a40c541418282002a7cfc19902e13e761788199028605c27cbc19909da3e5a3cfc79f0f421e5a7cdc9f309953e662bf85489f2f143c29f4f95892a11027c9c3ed0a1e3e2452a853f073a3e4624a835c8af7195c1fc857a9f1f14a4295833a9f1b160c1504f8b8cae15ea7c4c4e709d20d725c6cb8d17160cea7c2c39d07ad29561f68f850a7d27ce20f84210b0e133a4e8c9f3012a024c4e849f393e6024452a4f878afa17727c2c39307ad3e0e1b7800a8bbf177c2a385e29f030a3c6dd4f7f8cea1d023c3c6730f0d3df618d82170dee1e6c36f4f7b8a4a0f5a358c6b10d431e3c3504f7983fe008c1cd4f77893617e2359c77d0d653dd61ff80e0968f2d1c5a2833a98233044609833a9ee7066c7b3853706753dc62c18548822b066c08a4f6f971e2e4419d4f6d89ea18da7b5c19703362492781cf030d413ace3538eb30a813da61a185489ecf066c08d4185832e0c2c0c24f658efa1a327b1c79b0d751c5e38b8f618efa1e427afc21f01011c8e3d087228eb71e343ad465b8cb61d6c2b24f5d9e2206fa7adc6d90d471da43514f598a520ce4192814903113d5e19b832d002e00541134f558a760ce419b807901b128ae32b8a2a973316145cc4f539e7a0d927a8c7350e0d19be36e84070cde1c727a7c01901713d3677386d29e9719843594f338cae19547994f498cde1b727a3c6dd1e8b0da47a1c66f0e113d0632f833d0e020da279fc33f1e511a2e3c7868a9dfb3bf40e14f3d8e0e1cd436d4f3b8dce199c79cc66500053cde008800a9e6b195c32a855915513cbe19f8f2e9e67156457e4f2f88963ca61b484071e0b1c04781c78f0e290976329865104ba186c30b857f0b06161c78146598cb2000a781c2c7064a06ec199829f0cae3c1462c82911e053c161638f051e520a4462f4f29867e0a4476e8ba29e0b0b1c79746d18cde1b42763c01507660d72514c33f0809267e199832d04f91a560018ec7034d19ae3c6869484bb14c42948a710996128432a86530ca228a42a185470c320b1c7828f0f17ce31542d6825d050a0a4462c85510bbe30e4221833d1e52267c36a86db0cbe19ac358870706d20ef41d083b3173a2d44798c05502b604e2794c333065a08a40de820904f22f9c32b853106720cb40d4821f02e22e745a8815b132d267e5f386570a620ce419681bf03ba07840f18c07165e003c0b88b9d036a080c10f8b5102b6267a12ec5430a8e194c32a85ad04ca2f9c12e86e10dc6196c32f86950daa3ca254dc56d15353ca62a185470ca619542d682650b56109c0e181c1045207841048c07043e2d4477c8b9c9e1f151c2a186550ca60cfc7878407080a110c21385ab1e523cbe1318f2d8dce199c795c749067e1502794c6550ca20a1414885df18bd3c3e19f85470a86195432986510a6e14c438a871b0cbe19ac38086e904c60984142829104ca16b462f85510bbe30f4221836707120e347878b329e4f0cfc2c7858d04c23c242024f258e6a1c6a782c2c71e0a0cfc77182c70942195c32a865304c23c8c584833f0b223c8278fcf1f0a813c8e19f85931e4315042028f1f8e923c563b487189e0b162c2a385430caa1944782855118720cf476c82850bbe110c78a8f1d8e02197c78dc7450a813c5619e85370a620d9c1c4838d165e3c3e008844106b53c160dd865506660c9414f8c5905223c0613186e70cce1d242f4887b0a8128a653885310a52132c0dd853706660c94780857f0b06185414f8f0f18b231541488a2908de3c141488f14945306ec192833714520f3c78bc23d041928a662c829103760c94199829f14523c5a78cc6570caa2aa278bc5370a5211cc1bf4a298376195419b8333072a2cbc0ff85e903c628a2787cf0f067e3c562a087450cbe083436a8f138452070a788c5410daa1e3c3a24f0f867e12841488c5f1dda199c38c840508522e8a780ca710ca6194430c82c71e013c3619e8ed89e170cfc20382631e131c6c39a86e89e0f08bc0e14f018376195432885370a520ccc192829d0bba3c042398ed91e0b1954328833f10f621fc43b85b918b129c60dd86530ca20ccc1928587098218641638a7117320a7c7808c4f0cae3c0e43c8efe9e030a447794eff85223b662a08ed904c53bc600a800a973319543288333064a0a742ee4a7194e2161c2608ef1189609bc5cc4aaf8b262aba77ec6d50cbe1b8c1314efb81ce2e7a538c5871de206ec1968333064a09f477d829d0cae29c277dc28f09822ef2778c5430caa194c7784ef982b603ba77bc25f0dc63bd632f86d503813bce1478bc89de310ec2d54eef8522098a776c7490a813bae37386670e9221ac2a04ee98dc23b9e3c686c69dcb3b7c771ced90a813b8613c85ac9dbf09b413046818f1a1a0276ec26f1db715041308ed98e923b5e3b486e68cc31df43304ed5819a006405d4a6d8b7e29b2577c5bd15dd3b4e0f08c029da300840054ecf8cc2000a766c6550ca211ac2ed4ecb83863af675e86d49d9315043a586698cd619a40014ec78d8e1e3432c4ec582b601ca761c01900153b061b48ebf8e023af632f865d8cba000a75dc54106d23ae63a28eb78f1e1c02331c6631d6b1d1c2a04a4d8caa194c5268a5b0b1e2972759c66f0e993ac63be87469d5f1e3c36a4ead8aa61772200c33f0801) (ReplayFast.packedGroup 6 0xac51d8acf047e06a452483410ac62b4a11fc33706660802052c6510caa195c58586ab014a03267da897e814b0ab40c8848b01c6043201cc6530ca2195c5868655161601647da897f0326122c15880a5151a08fc3d0823f002a194432b80c9141a00e47da897f032614c419c832d02e2047c0a0824100162b1c3cb814305fa19dc58386c10a0605fa120c6530ca2195c586865516160294546858f05c2005401c86490282002c5638143160e13643018628847f194c3288657161a195458580a5151a163c00a80c9141a00e47da897f0562122c02c864906660c9407980f116022ab415085b70ba617b43c286710d760c0c4e0823f0016037c12080a68607064c27280e302c908fe2988339065a05c2052c0a5002a0ccc196899f04f2153410f81b4814b194432b80c9141a3ed44bf8333065a09e413e819f0a9a06a4524823f155a03c405282e3060619543288f868607194432a8657161614dc2948bc908e63f92171c6550ca610ec2c085aa814b194432b80c9141a3ed44bf8aad01e2029432a8b0b0ca614dc29485470aaa154c2d5843b08de3f7c580423f8ca6194432b8b0d05c6032450680a50caa2c2c7da897f0562064c02c8649038a29ac181823f1ef91ab62db82a08d270c6c08786f90f121ab2064c333064a032415080391de2194432b83250a520ce40c4811f0b6e19545858fb512fe0ac4245819300b2194c58686490d26037c4e080a709ca0b942c581631ec617b2064c0a50ca2195c7da897f0caa03242a985dd0afa1614053c6530ca2195c5868655161614dc2988333065a09f422080a681932ab401c80c91de11e864e084e501c605947e7810c8f0f1be418d40c98ca2195432b8b0b0a6e14a419c8325019216f4580847301be0622064c6510cae3ed44bf85370a521e1c06f8bc908e603223c3c52906720c940c446938a620ce4196813d02e11a4616b8ac6814b005401c86510cae3ed44bf8333065a029400586910d2609f4116c6570caa194c32885370a520ccc192854d045a0a742d58aad01ea2c0420684711fde11ca349c6570caa194c3288a8d0d26153411685ac8d27194c3288657161a1954585858f1fb11a4632886570ca62c3432a8b0b1fb62a342c78fd91f6a0294328865712fe3f6c32a8653045a09062a585ac845b195c32885370a520ccc192857d0b020a9423987a0819303d458040a795ea3bec54640a5866e0c94052823d0072194432a865716163ed44bf82b10916064c02c8337066602240538027001a03340878913008e1ab433981f90d26087c06482431491029e58e8bb10cae194419b833303fe0902052cbb10ca2195432b8b0b1f6a25fc158819300b2194c586864914d608bc116822b16c6029c052819f043e29241718f7c8483078c51d40cb8f0e0c6a053c0890ca2195432b8b0b1f6a25fc158848b0326016401380cd021e244c35682410ce61a4c06440a5963a2ec432b8651066e0ccc0fb8bad03be28ea01cc0cb0072029c05480a5177a082403c83a0814b194432b80cb1f6a25fc01c80a5141a007c1998325200d00e632886550cae2c2c29d8339066e036c01d80391fd5032e32886571226401458a803f159e0f9c00d8027066e0ccc0fc819f0ca2195c7da897f032601643298b0d043e29241718243042e032c36f879b0d212c5680286510cae244c7da897f20123de4567802b20162c5459386570ca214ec29483dd07862baa805c009003e3f227bccf792009402619b83331fad4016328865712263ed44bf8a3b200a3f8c014853b0a6e0e6c00480050cae19442948339064a3e0c0108aeb162a06340498a0ca00b194432b8913147609147da897f0052195458582b10916064c02c852906720ccc1928019003a006c0c68a0d200a032c34986730d5a043c803c0f1053a2ab2802c6510cae14ec29483e507ba2baa801cf791475400629d8537066e0ccc0ff839b1fc51e8658080f515591bc614b86750de11bbe3d086ee8f17113458046af856217b4088878b0e7e1aba7ffc01f0015059617281649fb3308c1998325178a0a747ec4feb8cae19447f586570ca22b3a7fec6ad0f121cea7fdc6750e653fe63d086c09fef171c7fac6e30ef71e3c3bd4ff385923b627f8cf0904bd3fbe32a86510aa217727f0c6570ca619447f08b0c9fdb03744894feb8ab228ea7f4c54d036d3f9e23885da9fcb16f45804fe18cae19447f04fe38cae19543288b0b147615645674ef39de6309a7f0c56314913f7e2de8bc89fbb0ccc19282a09df7163c77d4fdb86660cb413c4fd9851e2ab2569c6510cae2b4a7bcc53b0a6e0cdc199803f1ef13f5e01181fe9fab14ec19c8337008603727e9c29115591c66373871904be16f42014fd18dce09823a1c7430a813f3e35d879b0d5516d600682268b5f16d42a285ae9f9b004c0054fcb802e00441004fc9866e0ccc0fc81ff1f8f003c7614aad8cae19445564fc5843e02127e1c7851f831e6c3cc4fbf8a760ce419b807901b93ef636881a69f77163c7d8cfb118153ee632a8653066e0ccc2a485ad0aaa06a40fc4f639ec61e127dbc78d0e853ed629b8339066604627d9c32d064a097416b4fb184d62e7a538c58714e13ebe203866580061c643b486649f5b00d47d5c6d30cf31e3433c4f439e22070a538c6530ca229c430b46dd8dba3d0c1b34fa9851e3bf27d3c0df0015)) (q (ReplayFast.packedGroup 6 0x2a3201dc6bb0ce21e1439c86510cae009c0628af51f6a25fc3298b0d09ca0b9406486551616122c158811101c62a3405380391172192429d8531066e0cb42f6854107761d2456986671fc2089c0d48feb00762d5421d871916a100ee01c80a70cae194401380c515ea0324298853b07762b4c5f1832d066e3f84113800f0b6e19545858fb512fe122c0528653161a13940c886490a6e14a41d4803b0a42037c2298473160104460c881108193195c32885370a520ce41998325023e0624506812506062c1a062c0a70ca6194432b8b0d05ca139432a8b0b0c9214dc298852906720ccc192858d090a031408f8189141a049458384cf099617f41ff86290f3a19cc3908241085d031632886550cae2c2c3298b0d05ca139429b833906660592053c6530ca2195c58682e509ca1954585853706720ccc062811f014e009c0648af502cb085c242819105620394088c1111f9e0582064c0a7018a195c3288165160e130c05280c90cae194429b852906720ccc19280110016006400e818d08e2283458080f3042d032626186570ca214dc298833906660c947ac811908822834064897e814f031432b865102ca2c1c26180a5066e0ccc19683251ee625fc1218f59014e2834064c54b01e203cc5568b01054208fc06442438cae1944062811f05c2090c57a42e18ca2195432b8b0b066e0c9419683331ee625fc2458653161a0b9427281910b1a03940b086bd0ce61c8421842438ca2195c19b8325065a0ccc0528f7312fe14ec19c803901ba244c0628165160e130c121800b05c20d4c014900286a7194432b853b066e0ce401c80dd12262c44033834115a50b863288657066e0c9419683331ee625fc29d83390072037448985370a522b3c7f1802b20122cbc238878b164d090e3288657066e0c9419683331ee625fc29d8339007203744898349159e00ac588806704862b4a0b2c6570ca2059427e8b010a6e14a427f8aeb064a0ce42818a0d031a0f3c23880c50942037c170416589420592170c529064a0ce4062815902a206341d183a50162090c0054165818a047c1d282e10072195c328853706720ccc08c8b3d02ca25fa170c0a50cae194429b852906720ccc196811912fe038c0728a8d15ea09e413e854d0b3e152421d823f155a03d4580837708e108fe1998325053a154c15040c5814a195c32986510a520ce41998325031228340628b07024a3ed44bf80f1155a08fc5fa8f8d0c2d08fe32986510cae2c3419683250bfa180c34841658ca2195432b8b0b0562122c3298b0d05ca13940c880390c9214ec19c833702c21aec33886ab0e7204442908027018e3fb2062c6510cae14dc19c8333042e194432b80c505c22bd40728b88818b08fc062816486070b8410b416582ca002a170c6510cae0c9429480a5067206245068653161a195458586490a6e14c424582b101e603c45808aad081211cc26685b70bb2174c2fe854904e6163c546854f1fb509ce17284e50c523f0c2f6423f8ca2195c1928529067206245068123158e0cb416b84c101c103163288657064a14a40528339031228340bd81910ca62c3432a8b0b0c9214dc1998017047e2bd42c68485023203144bf802701e2039435786ad155908fe3288657064a14a419c8189141a195432985370a620ccc196811912fe03cc5808409099a11cc220858306a63b82062c6510caa195c5858339066614dc08c897f056214ec19b803901ba244c3298b0d05ca064432482e1047e19c459e8b190dee031418d42438cae19440088345069e2b3c57a823f060505963288657064a14a419c8189141a02940bc803902ca2ce40ad8b5e82cb0064010801f200103262e98548814b00e45a086510cae00e41968337014a089c52482131759029606480a50ce21c7c32986510cae2c342728655161614dc19c833302ca0d0457a858d090a10c4120c0e5042f04644bf403b8cae194403389130076002a0b2c6510cae22e42a087450cbe1d8c5de83a1077a15ba08ec54f06b50326328865702ca3f8c08e8a8d01c6032208ec11d001e067c05286710f321b7c32986510cae2c3417284e50072192429d85370a620ce4199832d064a06a452482170032267c2c586290bfa3f8456983bb0016082410582d7029a04641d280ad0091085e32986510cae2c3417280390a760ce419b80d912260194121821682cb194432b8653161a0294338865516160b94376819f02ca2a3412081a91fd5090632986510cae2c3417280a50ce2139408e81910d76058408f800f0a9e06d40f68b911f66082a0b2c58f055a09ca08ec6570ca2029433882e115ea14ec19b83390072037448986bb0a6e0ccc0b2811d12fe038c546824106822b4c0338fe1162206a40148a3a8483194432b8339066614dc08e897f01c62a3429d8337007203744898acf1fc609040d480651491059632886570a760cdc19c803901ba244c3298b0d09ca06440b2806715a60d0456783038ca2195c29d8337067200e406e89130a6e0ccc08e8b19005625fa170c6510cae1c7c3298b0d09ca1954585858d090a10c411fc6570ca214dc19c833301ca08fa120c6510cae14ec19b833900720374489853706662c44015823f823a25fa052c6530ca2195c586819100721954585853b06720cdc35580a5151a3ed44bf848b0562043c086802701ca037457a89130052) (q (ReplayFast.packedGroup 6 0xec2a883390a6e0ccc1968325000e00245288aa71eb22b2c1e783a101722b3c06f841705ae04641c0820b00f22b347df4acf95960e842a883330012001c19c85370a6214a4266814d0232082c23980791f7e0e04566cfd504852b2e2988529099e2b2606f84c8954f03142a8832506660a7c1968ac701be0b5c4de8c510f2f1e5c3c58aa6958f15441928333053e26f455685290a6e11cc5638c6318ba2f342278a6a958f2ab455ec63b189d2a9e3298aad0f2e1804553403b8a8e150c32a86530ca200ec30c82c705aa097460b833d1dc62aee13082650b5a308c1378b909573188c45b4a338b1a28ca55ac4a50c7a1cc439f87a49563005c0da47478c4615043048f610e8d244e19e89129523195c5644a8d8ca6194456f8ae10bfe2b6253ac33d1ea6070a47cc6530ca223e43c58abd0bfe2aea532c77d0ec9294e2ac8ae691f3194c32888f915711e4630586638cc61e4201dcab114a600ec0b8479d858e3b62383c33d1d7505c632a86510a6e14a4546403b8076305c0b880df047e3f243ce89b3051e2ed20b8cc43182e0cb419282d717b6083416482291f522ed201dc5470a861954329833d0076037c7e4879d047e05c44d9870715220b1c3d086230a82308c3a485ad0ed209947e84a158cae195450a470781be1e747e4828f0f42188c1708bc48bb33d143754171985229944d9403b8caa194401d823f0bbd00ee196832505ae151c2a186550ca6194419c85310a520cdc19985d903121c1c55a8c2917ae0b245488417081a05c47b785ab0076308c13e8a74956b0c9419682d714ca151c2a186550ca60ccc196828f17520b2401c8a91082e10345c285ab04fa2f1453ac26f14ee17fc53a4a919f921e745154a65851e2f32383c32d064a0b5c19e870718523fcc5eb4707955a110c1068229067a195c32981c30db61cd4383836906ce0ef41c48a911556180462889b3074a105c7e44a5785923ea2529c6570a6e14a41998325053e2b0c529846f137a295c5504a3b8bfe28ea529c32506660a7c29b852914ca037c23b89bd14a62ab4627863b18a12996532822915860c94199829f156a26f419e8aad0c763d0c6144ab5937a2ad2561c32506660a7c6218c411492305a55bc0551d912ad66318c2717e20b2477e4a65864a0ccc14f85370a520cb410682d701be11dc4de8a5314ca2ab478c85b9189d299632b8aa094c7295c5328c4094af298c52b4ab18a7614a419b832516d608f41ee8ab09527195c5494ab1841a0b1c11f8ab09567195c56d4ab18cae2d8c1478a939dfa2a6c5564a5194a22e02547c2291df92a3611f84710bbd29b654c85bb15b929ae32b865515fa16ec5504a659872113c5da4a63889611545e04a358cae28d24dec9bd17620a4c7794a2b8072195c32a87a10c0228ac562855915611e8632b86550ca61e8252bcc59089a2f2251aca351e662b2a38bc60b0e2e101a50aca67142a156452b4a538a8e130c2124a51864a0ccc14f8b6b16fe292631d8fd294773c9c7874a27850a3b62506c4431d75281e19e8ec093e3112c4e9cf1f080d26ce32b89b31e6a2a5a4e0c71b080d26f61488ef29367195c513499f9e2207024c8cc4f1862194429b8529177a11dc22a8a648aeb18ec2ba411b8caa194408d497f8cae296208dc11b12fe16ec2dc8a5092ff194432a811b155a16f453247638f1e1d8a489cf470385242662f82e118b123e657c860115f51d363a685408f432c2451c855915991e7629d853707361e6600c8f368f2f194c5568a8f0bfe2a4a3c5c60500711e1638c8ae50c022b8a38fc543002a0d6238cc6530ca22acc55b85ff15691be647c809313a51bde29d85290aaa0f52376c56d00711b7e32b89f88dbb0e24362c5411d720d92330c9d1121101460bc80a300061984346404f80a2001402746c185ea05d235ec25101b1046e5298a6d14c500f601e811a8d770ff412c80da8d5f0be431a46ad87d63e12355c3f309d214fa348c19b031919de1fd80d882eb06640ba46758a46149c1dd4503891e14541f6853e81930cbc18f80c889530644281812501ee05fc2548ffb0d8919ce19585330672184431a467180063d2c09a410d8a423ff408646678926046232fc5830c31192636e81c089ff0eec1ab448b846e0832242c5510b0a3b32229cb3d1632030c5af44318766020a217c40d00150ea62be85da86a7003400543038afa085a171c011072a0d62170c54b05c5090e1ca804c845b15f42a442178a96152201dc03b137a26cc0988990807700ec4f88125158505963298651022315fc30c40c98aaa08f2062c3cf0749029e33a86c4814b0e54025403b8256048c50340398cae19442988339065a00e401d8175138100ee01c86510cae14ec19c833706660cb419280a5007603747b9891312fe029c56980671622040c59e40a78a7600e40538531077500ee05380390a7614c410b81650322194c3288657161a13941728027018a2bd4064803b02c63ed44bf86551616122c158811101c62a3405280390a760ce419b832d00ce01ac4898a4901b20064113800f0352002c116823703ae090611f81d482cb194c3288657161a13941728027018a2bd40648fb512fe1954585848b05620594088421787762b4a01dc6530ca2195c58684e505ca009c0628af501923ed44bf86551616122c15881110076162c0b2c0e3133e) (ReplayFast.packedGroup 6 0x2a720e9c3390a760cdc06d800d01b1046e08d85550a5214ec01d808907ba154c0b882410452074c620833d078628c41c48a3b06ca037c3818bc917e21df40bc80570d1a028a0e9c11b0aaa14a429d803b01120f740e9803914621bdc54983c30c76310a0e9c11b0482074c2aa85290a7600ec04483dd02e2150c19c8537066e0ccc196839b05c2004408c827d008e06dc06c890d0dee297e1d983a08483046c2aa853b0a6e297c1cd801b0481297e19c803b011205c408d85550a5214ec1ee8a310dee296c7d083a10cae082450a8f55012a02744754a3b8aaa14ec29b839b1367006c79b411b8076022419b8325047a046a482c9e90126241237cc5e90b8908fe32b865515cd046e0b8803b0112195c19c8209023608fc2a88c27045e28541b6897f189e0e8452d8f551f421be211fc03b011214ec294823f13660f74571897e936708fc10681710076022429d85291f660f7452d86f712fd08fe01d8adf182e0cf457186dd1475046e11f89b3023616dc1998325053d046e08d8371142926ce11f85b70076022429d852906660c9452f83dd15c60a7c4d94a5f847e16dc10681710076022429d852906660c9414f8fb307ba26cc37b8a5b89860e924d9ca4f0caa194452f85bb14b508fe2db820d0076022419c8ad915be1bb411f8a6b05aa3e845eb86df02f22ec211fc36d136608fa56fc22f00752b662db8556952705c42a38a918ca61944528c4c10c2d28d626082d68eff1da43bf47938ed21e4a0b8c03b011205c42aa8325066e08f41068a3505aa294251ac1710aa20c942aa8333053e00ec0448337047a08341638a35088629ac08d8c27137a3bf2535c22f184e2aec6144a519f662a4c52849b386660c9461380390b7e0a7c4d94a61867214a4192818c94a7131c12e4a35807602240b88555064a0cdc11e8551067214ec29b8529066608241068a3514c207e40ff821f0356007406c800b14d611cc5294a6b867214a419281470315298651a803b011205c42aa8325066e08f453083710dda2852530ca35007602240b88555064a0cdc11e86570dda298251ac1710aa214dc2948a3514d611cc5594a6b8076022419b83390a761554192823d04120ccc0fc821f01b207fc00e800f06da29767da8048946b05c411f8ab306e228c654886570caa28c211fc36d06ee28d20b8c5370a5205c42a9846f007602242a386530ca20ce42988a5d0c32185c16a84cb1f42298c11f490d86660cb413c86570caa194c5738ae91f7629ea11fc5290a7600ec04483dd0742154c11f81d1156600e41e18a6b188108fe01d808904122b7c7aa823f13ee02444864a5d82e2154c531817114ba08340e981c903a2082c29b85290aa611bc2988ad9099214a429d803b01120f741d08a35007602247aa83390a7614dc199839b068a04640234ad98a5214ec01d808907ba195432883a511f21bdc6318a6d94da2b8252ec1710aa6298c196832505ae14dc29481710aa611bc29d803b01120f7452e81c903a62acc37b83a1074a0534005834514692976196832505ae14dc29481710aa611bc29d803b01120f741048ab30dee0e841d28f550296294e56f823f812a0274473417182e208fa51dc0890a5214ec1ee86570caa2b8c5488a3194a6195c518423f807602241928337047a14a429d83dd06660a7c29b846f0caa194c328820d058e2b645618aeb15b608fc1e1822f0236297c52d8a5d1476316256cc03b01120c9419b823d041a0b5456c8fb315c52bae04485290a760f7429b846f15860f0c5594ae5898e185a11fcc43047e318a56dcadb184d2b662a386530ca2185c16a84a11f66305c56c8c2695c70f0c60b4adf8cae298256dcc170896307a56ccf2f183d1bde1e18c30847f112c62e403b8a8e194c328823f0c2e1bdc01d84c116e500ee11f86510a8e194c30c86f70076154c5bf855516de0cf430b84a1058e150c32a8b770896101c38d87350dd2098413285ad16be09bc5bd46f78076154c7ee8529047e19442a386530c320b5401d801f0dee002c11b820906720cdc199832503aa06ac56c46f78076007c11b823f0ca2151c329861905aa185c19c8529064a2b6c26086f7031202fa56dc03b0aa60ccc19282a115b52b7619e836495b700ec11b801f03aa155432885470ca608fc30c82d50c2e08242948531099614dc0038543067214ec19b8adb03da087c1cd80dd01760e741ac4adb8ca2151c329823f0c320b542948339066e0ccc1928ad98402062401d82370412007c19b832d016e0334113423f864a00ec2a98333054200ec56c8237041208fc00f800b065a0cdc19981d50b6b06ac2da820095b300ec2a98ac6847f002401d85550a7614a419b832d064a08dc104820d05ae05340a3823f017e02dc0ea83d5074601e47df81ed044d2b1e5c08b7f157718ec01c4aa7834e1b1e2a08fb70d8d00ee2a386530ca200ec30c861705aa09745288a930982306a549cf2d183d294616385470a8619543298aba807700ec2a88547154e29440108fc900162a4c563842106922b3e192833315570a7c5554ac78aa20c94199829f06e22aae4de89b295273f242a8832506660a7c32b8653158e0f3c5678ad918c6309c4de8a930c022aaa56cc551064a0ccc14f86570c7630a414889b31e320dc4569c5b915412b3e2a88acd864a0ccc14f89bd15592b2e13285ac954f)))) (q (q (ReplayFast.packedGroup 6 0x191632886448c87194432146418ca2190231fc6510c7d18d632986348c67194c31946318ca618c2317c6530c5d1aee0ce86ba8def13b47ce46e78c42187218dc31b0a423dfc37d46df819a021236ac0cd01710f7e2a08eb10ec90f661ef852707b1197e114820c8c930cf432445e38766089a19cceb70d910906113820882cb0a14131411b8482046c0b286510ca6161c30b84c1186105961208c43023600ec32a8651067214ec294832d064a05941ee8b6f0bc616142ee8285176a06346188a5b17b60b5c1648179101a3b622ecc2c7080b083c105416582361b541208c170bc6161438b411b8dbe09042ec8b6f0a5214ec1ee8c39023630c41d284a1098e2f6c02b85410e961d2439a87690d6e1c6c37384050dee0b1c0b2865e8def098409c80e917291b7e12085d90a5214ec1ee8c39023600ec32a86510a821d2c39a871b0bc630c41d284a1080e101422185db0afa197e61e84291729178e120890c8bb31b541208c17007626f4142811b0f3a122a120c5e304821954328803b0b0a176c22185dd050a0cf432983390a7614a419286df0cbe185c5cc82c705aa13040c483d511f21bdc2ec48f9846e007c05f46df8a5214ec2f182410b0a00ec5cc871707ba152432a86510bb6110c2ee832d064a1b7c52d83a105ae0d0c10681c51456289c51847178076152419b8333065a0c9411b801f091608240eb82d7035a037c79b82008bc7090401d86550ca214dc29485e30b063f9a2f1c5370a5211c42f1470787863aea36fc33d0dee3aea2f1c2410bc614a429d870707ba0cf436f83a509421c5c62e8bcd1702113451d471784821954328803b0bb614a429d83dd0742177c1428545067a0cdc1968ed90a820b1c3a4820d04161da40e286e71456097c1a28265076606dc11346df8ca219542ef85290a760f7429884c90dee270416386df18ba2f342268ab28e0f00ec50685e28d1b00ec32a86510bba0a1448745e38bc6090632986510e2e0904346858714a11a3612087170e0e1b5429d8529065a0c9447c8c2884831c5c34683a5094227e419e824107862ddc4f88b7e84831c5c34683a5094214a429b846f067a090462c8a631e51289e1e18b8093f327e438b868d074a128419e86d515b6274c60f468d807614a429d83dd077a1a34506c9bd050a08dc10682c71e1927061428f0c8d1b1b5434647178e0e0cf436a86530ca214ec29b852907aa306c4e089f90dee28342c38619058e313c23b8716941b0cf46318a0d04830ccc19282a10481270636a8c1b0a7614a41ea853708de27e437b8fdd0482313a4c8c01107351c5e5138241848219543288a6c8e0f14ec294832d064a17f438b8707138223e647c82d7041a082c11b83dd074a0e847aa8991007614ec29b8337065a0ecc7ab82270016153c00d85490736103c08e499180760ce429b833706660c94003800908360a8408c854903b206b41a1804904011c1e36a8c1b13f21bdc4c884430e0d264636a853b0a520f5460d89f90dee264419983250542090462749918ca22af457046f78dee2dca47cc53b0a52296c4fc83dc8e2f298c4e089910a6e14a4237833d0e2e23e410684a1046e292401c47178a6e14a4237833d0a760b1c4fc83dd074a128438b8a498c7631645bf8a3b87863ca238bc33d0ca22b841e1871716ed27e601d8333064a0a844de49c18daa309c31d8acc932314dc294846f0bfa1b5429884c91836298c29d852907aa2a3437b86ed16e6313c11b863b132101f603e800a937b08dc00f81da86cb0d9412e497f85aa0832487c5410e963b6439a878b13811e4619e8f1c8f0b18ec3c84745869a108a36ac1bb00761b545cc85e28e3308a42b9470184ba0b5432fc6530ca2197a36fc7190f16194c32887848dab1b7c36a80df037614ec294874514b6130c1ee83a31f921c0456747458dbe29c46288c4f03760c94199829f14911b567d981bb04ba2b0c1068229067a06ec2a087450f1e1b544de81c2921b310455d8c428e0314ec29b839b068a3b0a36fc1bb064a0ccc14f85370a5211bc32b89bd14c62a822ecc5d904c51a3e75b86e28bc700ec32a86510a6e14a41998325053a11c42f1468d984e305c19e86530ca214dc294846f183e2b6c1b487010f1e1b8c38a8407080612843468261058e1e2c30d8c288d1b109c32a865304ca16bc61185e90b262c0a2dac2c71df90d96329865105aa294c30d41cd9d7e0d920e5c7350d1d05c622a836882370cf419f8c38807705c40e583330aaa046c19b81ff003a07e4007800b01be15444de8325053e00ec044823d0a8e150c32a8209041a3ee41638fb318463c0461341cb8d1a046c0e481cd02e20cdc199832d041208340e580df0b6a002a0e5c5290a7600ec044868d07ba046c0e481cd0a8e195c329865106720cb41928fa105ae185c54986f70396002c0e9890d12fd072e294853b0076022434683dd0236072c2a98171082e243c559468d82e200ec044853b0a520cdc19283dd047a083434686f715c6296c7d9468d807602241928337047a0824294853b07ba046c2a385430caa194c19c833303f227e410f81a901b216b4346822f12fd1a360448325066e08f432b8c230dbe1a3452649f980760224530490f867202247d086df04822fc40bc8bc8921b27e4346c091121d014602b805084831954328824115de2ab2120c5b90b7e) (ReplayFast.packedGroup 6 0xd647ab9029141d40963d088b7204940b63298657116e0e243d090258e861d6c2b283a7205108fe01d9025047d299e01d83bd204a299a815cbb10ad540a61ac8fcb866e0ccc7e540a5803a0292813c1e1037d40968038382a04707b40da502184e2069280fcf15145140762988529081213227f5cfeb04c13d360f081a31e9a06fa80dc1bf20333d243ac5017850a097a79ac1dd1e69405619f8c4705c2312a809c33f188e313c17085e91895404600480070a620cb40a08f9ea01f0ef41c3844316072c0c1d245c18bd21702548c587152140360ba8150a0170e1c20a83a4a0133d4456e5007866e0c940109005804608f2801c6e904c5400611781be9ffb015c3344ffb803a0e12020c04101b93f067e08710847f299c11f4ff18cde070a775c77f1dd9308e775825e978b17a455449e7978a0a3c611496792ce03cc4f34fef851e3b62526c0531499174e2e98fdc8f1b014c3c64fed98b218ec62e4feb9e1228a27f4c1a31deb3bd43644fe79e361d042b04fe59d7a07027f1c57d088128c60f68a3094cf1bb432b865514cd28c600d81d6942b28543768a309fc30ae42fc4fdf89ce133a7edc01706b13f661268f8a9fab008c0ed4fd3862a062a7e8c04505823d9a7e7c495091a0dfa7e4c54b087a0e4c00a835a9f872ec42b44fbf8b7615727ddc587098a3ee606f84229f6f18e42b74fa18bd215727cec0bf01723e3612580dc9f0f149c2394f85889e101a7bfc56d0b8d3df62498f669ef3113c2014f77850a07627b9c29103811ca614a81c08de71ca43794f6f898a037c5c44f6d86520cbc13e4f638526098a7afc189017d3d66177824706753d5630f861909d630f25a8cb51169e0cea5f3cbe717ca0cea7a9c29104bd3d2e2f485949e8f005c2a78ef304ae2dfc1ac4f45893204627a1c2531f153cd613281b69e670a44796c1c103ba2e12794c77f0db12e165c281b69e4f28ac12f4f1987ee012a787c2b5036d2cbe2278b2e9e1b112c1b34f0187de0e0a77dc2bb03fd3bce00b854f0af6095c12981b484eb09d47f44ee9884e12845144ee387ee1af2770c44307093b361d3835c9d83179c2d54ebf88860da275cc54307053ac619082009887161c211842108c22f5a620c61f0c2e0bb431b4c3d85e618da524c2b90bed0a9e211841d000e110c52442a3854e0c7c1514c3988860d9a618c1e30381309e2a5843b06b9305e149878897c72e442114bdb891e11da5ebc4af097214fa5dac61d0c6e0c743234bb18eb61d0a5d6c54b06b12ea67738b14973310ec5cac4211723001c1ae4b898b0e10925c2c26504bd2dfe1fa8f8a96df0fbc7c54b6b83ba157a5b1cf5106cd2d7e0a8819902d214fa5a0c42908052cf61498afa9673109c5144b2f852a03fa593c427163b00441ca835a96330e441c14b1583be068a588c3eb06b12c3614a81c28e731a8407f46c38d861bca387c70f0e712c2e213835c960f12442fb4b038942101a580c2c7029d2bee136825e95f30e24213835a95eb18e430c4aef85e61bea575c38d06cd2b9e1428ae383ba0762570c5e90b2d2b7e39f854095b70d641ae8389084e0d9c782840295b3040c567c0fd0d463ce2561c6690dd2097a55ac2b505412ace13a81eb1fd12a4e12f80e708052a36137825e94e3153c39a4a6d87ee036a535c4f905f205d2531c73d0dc129861dc835c836309940d84a5186220632526c0c300e129261ad838906cd28ee2138a2b84ca16c2513c44b089e3792506c1e5034527e622189f1877a0e1a4e0cf250d9d243e17b8636921b09ac3be479d885209bc3cdcff108051e3e1c483bd07051e360618ecf0d0601c23c4c26d0efb097c3b9cee9034d1dc60ee822903ad1dbe2bf82168ed309ac34a47659e361dec2e2475d8a9e0d723a8c54f002e0d723a7c5e90852165a39fcf2508051cd600b81b88e630e5400e80488dfb171c20386390942187a337c33f0cdd09ce32682728953136c254403d858200f2121c0110485029600880a482c706440b141618322058231ec64b0c7917b632785ec86c70cf41b14367867a0d9a087c193021d18a632686288d7f1bf435f47298e7e1cc237ac73f0e511b0e39f86c280071bd400146eb8dea1baa353c6f50d4d1a7637a869c8d0f1bd4343467f8dea19fa35bc7350d6d1a9639a86a48d371cd434d46858e6a1a1233ec7350cf91c3e3b7870e8e4f1e2439347218f121c82385c7890e151cb63cd872c8e971da43b946b58ed21ad234cc7690d310fa63be83e88e931df43ae46838efa1a0a3a0c78f0ea119ee3c7867a8e7b1e343b8473b8f1a1d3a2a0c74b0a8114863a085208e731cf429047378e761482388c7390a4119b639b852087d31c441f440038cda000a360c64d0a0217fc26c8ab488070cfc2014407867e101a0bfc18f02fd06060c7818086d30cf41b446918a321a4203dc07b0d811ab628786ac8e3719547bb46af8ca61aba35ec19d0d7919de0ce86768863005421846678336199a08ec01702391c5e0098f5e8df7194c7b640dd833a037206bc19d01ad03560ce80d481b7067406d40d9833a03620b7c19902dd05b60cc816c82e706640b9418d832e06320c4c197031115e632b85788aef195c2bb41178336045a08cc19b023118de32986368bf719542fd46478ca2191a2fcc6550bf117de32a85f68beb19542fa4187832e061a0c5c1970315)) (q (ReplayFast.packedGroup 6 0xa1400b8b848083046c12e8021008208a411f803b0cae19441c183bd028a15cc44683de8ca3046c32b86550dda311c2428c4f0ca24054380c5e911691bb619f86518082046c1148c1b1eba078c1ca8b2a8083046c11f814518360ccc1928bbd00820a7432b828f152d01065de8c1b0cae1954199832500820dac01c8651189e0a9414a8ad31551194632a865106660c9414e85de808309740108529064a02fc05d81890082002c0a3820c808314ec19b80150081097660d823f00761954329865106660c943768c510a920974380857f0b0e0b544bf8c4f053e312c623861b04520a4425081c3155a1b6c36c8f251dae101c514825f0b722aba376cb730bfa306c298852906660c945de829d051e1bb42648797058e1e8613186e31d5e3c1a376caad0236121455e45bb8d16028211fc54f0b7608fc199833704020e5408d46df801a1b7a313cee7034916ee2a7823f066e0ccc0fc820100360cb408d86ed044e004411f85bb0a7614dc29483330c4e0f6c066811900911bb611f85bb0236189c4be8208847f08fc376811b0a8a00ec32b86550ca619445748a150bb60dac3d04a158ca6195c11f86ed15d2046c2a786530cae28e432a8b0900721e841ca836b15fe16e460781e5166908fe08d854f0b76195c32a854b1806312c3118c51142a313c2f488b5146e3bb47698a330efe08fc60d4a158ca2194c2a28619058e185c25085bb007619542ed85dd090a110c1428f0b188d1bb637683bd0236153c2dd803b0cae194c6018a1514d2401c51c8a3307052d6e3a48566946716ec1ca81e5165528562dd854f18060ef408d86570caa152c6258a15068e0e5459581e5146628da50ac03b0706401c50a4afd87be15d2572c02303b1291e776868d9dae097a331c33f1e4116ee2dd8a4715ca2d6c5238ae50b7617f401c8fed15fa1a3410786570ca622dc2b283a70cc62f22572c68d041e291c19f8ae51d6a1d247b0856517eb0e9c5e4c20b07460b1c250860895cb291c01c863b0c462b942a58c5e97630ef42b94ae5807217fc5724a698cae194c5344ac784520822346c0390b76291c3468ac715fa159c5adc6230a96315257ec7610dd61d2432a803b0ca215142ee8285148e195c3298eb504c6180445b468d948e1a345634ae58caa00ec32885450bba0a142ed84430c023c2a346c33f0a8a00ec32886550bb6110c3464ac7948e16ec2fe80391fda0cfc31d854b18be188c5d8856694a7099421385ae948f153c52386510ca6151430b8c13148e0e8c1d385bb0ca2194c2a2861714a6084c1d98b5a94a7317419f8fc2948f2b1c25085bb0a8a194c32885310a52291c266861914a60b1c57e8ae502352bf632a8333065a0cfc62c854f0a9609ec6038c5504da17a44364ae58e861d342a0873b0dd63c9457285411e4a1d3437587430e7600ec76c8261050a2bf462c8c1f18aa008c582c1d903ba3e8257ec6570caa194c2038a29007216fc62f8f2315ef16445844ae5807619543298ed904c20a1413285af084e28a462c8c1f004607640ee8fbf0071291e56384a10b76291c62e8c63067e3bb478a8407089e2f32563c4a10b76151401d86550ca2176c2218ac718ba274e19f89d2958f195401d86510a8a17742ed8443094216ec32985370a52186452382c708e214a41928189050a0cdc199832d053a2b1c5688f0b16ee1ac45f34ad1879e23e2358c17900ae04ec35880fe958f3c2c5e04ac59e223c1a523c5450ca619445724a0b889e274a504c33d1d911d1600c8fa68b77291c54886570caa14a4192811b090a0f3c0c68ac70e8a282c5e68c6317ea05e401c8817141216ec2dc8eb301fd282e55d8a4702360f3c3a28a91090a2b1c2948325031a195c3298bc917e205e42a58c5f0c46282a543c1cb01451d163a289de93df006c00549df89860e8a3a2c545148e0e7406f8744925327bc4ef80f51251291e548832d064a296c16b8337065a153c52f8163844e082a0a2c11b028a058c6284a0f80460e121d4c21f002606d211fc03b0a7614a401183850706110c1ed86f9050a26f20b1c3a902c60e2401d853b0a52311c533823f067e0f6c0108385088615242c18eb51e36313c53287410ef615cc2ae85c5045207740de81d7183526fe01d85488ecb0a4c3b245d3867e311c242901282c7174c0b184a10ca619444df861b05aa3ecc60d49bf828a31422e9c11b071200ec0118383070a25f40ed85d30a9125f629d8529046e0f6a484c01b001e07b402646b9801e408a0b1c3890cae194c0b190248c4f00ec19b8333070600747eb43a980760b862c3854882c7051462883890d72109c0b18c4b202a0b84776901f188d058e213803b0caa19442c585e90b1e313c2c185db0886058c623833f1e3e10020b1c65706660cb4204827d150d05161c485fd007240b430085ff0c4a189c3118a0f028a1ae40b18c4b202a3bb478a842705c20ea42218401188d0ea601c803b0cae19543288af70b720ea451489088d7314ec298835b081f0d540bfc0150775058e29885fd0a5213241ff803900761954328840f203a176c31d8908828b00e432b86550a7614c42948b05158a2b44267814502960eec08f89bf1412016400a835b060a142c0b1901d0d723ed457e8ff912fa03cc0bf4a0fa05a0e2432b8655074e158c5078a471eae0d62507c389074e40b42b185590cae) (q (ReplayFast.packedGroup 6 0x8025fac51b0c8d2fc62aa8fd497d70e345ebc103006d2f3624e8fd0978b143c28a8424978313045c44bbd841a0ba41044bb18462094c1044ba98a3619125d1c2cd029e2e7e17a820a973b27e407e4b8587fa09647c54b818ef62dee31d85c696ef123c1404b7385aa186c30f820b0afe243a5afc17502a52d56167820a966b0ec41c98140966715540118b3295e7082418382b515e52cce0eb82b5041a0c1c57bcaf704192cae1888b098a32063257fc22104152bde1048af3849e0ba408d4af183aa2ba6183820c95cf08641044ad3803e2ab2568c36b07ad2b365d58b1b157706740cd801b15752b065ea815b171d2aee0078aba957b040c59d4abb83da011a557c19d032e2ab611b80b69523113479f4a8b83be06fc5d486d292e3065c0cd8eb71d5e0da40e080f501ee2492498c19d032e066c4b888cb012624c2544ca8307de3e2c1ea83d904b2147405b4a8387de3f6253bcf510ead299e2aa838294ab0fe42bb4a538a32061a50ec0ff06d227e6353870893cf12344d4c5150281264e1858513029606224bdc28f1fc91b7e066800d0dbe1e86041879785ea3e7a3c5c0dd0d57092c1044657892217e232ac48d081211ca329c2c30bf5175e28b83130bae190a2c4c20d04120ba412882268a7f0bdc31a453b83c6158480c81c08a6f127c08c4531893e17ea294c93d143a03944c9450389820e8a229c2090612082a1efc4e909de108a1b2c0870106094406d433b8d161a8405189f901fd00e601c8f58866f00e45af43338072310a192c03917ad0a0601c86aa84ff00e4281423f80723e4a0e9c0391f2d059601c8a54828300e429f411b80720cea020c281064e09fa01dc2f104f900e608d804100720d945488141183e008c01d823f0a9215fc62a858318b2195c32a85e9116a3c6c3a087631f42156c0ee838903ae299c38c4141867e00e401d823f0a92050430a820b041a083c11480411f863c6c1d3876317620e820a0c041074a0e8c1de83a71f863c6c10787630e32082201cc1d307fe1e5c01c8589067e05040b280410caa194c5668eb50e9a15043a48f610dd63c9419286010bfe09845298a2880731e5c2be81d3067e05040b283330c4600e430089e71db10cce19f816500821d0c75a875b1ec20c92196c2c704190c962b38565041e2fd20e9c11b007601040e983cf0f2e00848058141183e14c41c381650cae194c29b852906660c9414e8473155a15f454d81c318aa3d24311887d0e99074e0a0811b00821e5c19b8333065a0c9411e8209041a0b1c16b845303a6161452d8f5700163e0c1ef41d3866e0c940a0823d041a0b1c0e94531851e2f02229c0df03a7307c5bb8bc1051e1e820a0c11b0f2e059401d86530a6e14c4199832d064a008c0e9820d03b60b5c29d800b02823f7406f857d04fa110408c845318aa2e74311826f12b5114e020879703a6083408d80230076076c29d800b064a0cb416b80df028e2b440a68fdd0a6e0ccc08c85310afa110413e833f12f6114c3c5453b83a63d5c10441d38236008c29d800b002a1e5c4d485850afa08dc08d80230a76002c0e981650a6e14c4199832d002e09ec7e5801108822a0c3118a8b0cae19543298af714ed2a0e199832d04f62dec5aa8b3318163ec406181e511dd29de32b865315e526a608d80230a7600ec1998325054207647e5800a8a7714ec557811b004600ec1998325054207640ee803b07fe14a429b8473070a0e2419f898a8a772abc3cb857d0a7625ee0b2862307fe0cfc0038041047e14dc2988333065a09f4220897b18163ec47638b551223084c553453b8f2e15f455783ff067e001c32985370a620ccc196853b122204645cf827d08821e2c0a1895b1f6225ee54483a70eb9256e541895b01ca26a23c5c3330f2e15f4196827d173e001c0b280410ca60e8c1d3897b0f162a247d88a8312b629dc072901113512a2611f81b9041e3f0a4bdcaf11512039c4bd491187fe059432985310a520cb419282d717d6133425182c9158114ee3cb857d000e08dc199832d04fa114e11f86570ca614ec19b8333065a0c94545826f04da2e340db81b903da087c06d845312212a2e32b865315152abe3cb81650cae194c199832d155e15f42c28c550c462e7413e826f15152abe3cb81650ca60ccc1968325155e31642c080df04fa317c5d182d717e2188c13782c914ed2abe55d8164955703c44ec4aa9834e2704514448583ba06da0b2c165067e121462e41658236010455483a707420f3c5c083bd00761d3475a86eb14ca15cc114822f041a30a4163802302ca076a554c11b090a3174554833f200e3f0c1078208890b2f3408d823f0076152432b865506660c94242858118c60a84630829317892aa6020811b0076317419f8eb50a823f0c5328f25041e0824114900f0ae5262e78d87410abd247e4c580f1123d26164c280f312352a5e06f84c502a129a620484ca94bb03340244a3385aa082a50ac2c704c126fe00b800a92fb00540434797847e26fa376c7410ef6158457385c48ca3078c0df45d3938a2894079893e87bf00740ff832515550976147825e828b0e2456e40418236010411f803b0a7614c42948023028a0e5400882e307060eec1ed80cd14b905161ef823f028a0104011803b04ba2caa1efc6570caa174c45a425d9dda1d0c76b873b0abe07740f281d91806) (ReplayFast.packedGroup 6 0x17446c48d78386098c196c229065902660278049001e07e2046c08d0a7a0cd47c580011d6a29940ce81970ae6026404788ea8cdf014c33748c991ae23224bbc19703362a844ff80f112ed25e60cb819b154a280c0788978925f065c0cd892f01ea27da337cb7d07fe14e42958331033a0664191847316c20a842278293135911be4e3897106460cc415283ff0a7214ac237866f080e1c5475b8eaf1e7a30945ab8bc71282070a79ec19d03360d9c79e8b1b005a00bc4654f3d833a2c345a48b23128200b448149c786460cc415283ff0a7214ac237819d03322d2c61f8bb3182a113c14a89ac8cdf0ffc29c852b08de271c61f8bb3182a113c33781be938f0c8c19882a5033a25c420387151d6e1a8475781bf16922ebc591894106ce240c01580fc92e3112c2268bc6928306740cb819903362502472cb4b00a62db204dc44d051e1e7204bc44d051e3c2a046c19d032e025c04d808d11c9250648f805b08f1241e0ce81971e9d1d7681e89710a7214ac198819d032e14f419a819b208e2d440299041208a2b4c3ae81ff0736241c79e903f183a2cb42388bbf03c628b44a080f3138d40fe19a833103fe14f47c584c317aa2c7c0f18a2e9e7b3cf426189b5871a2c7a483d03f1869235e0ce819911ae241c02d89b49e7b0e34596475d833a065c4b89047207a2d44029904115a6411419883350336006482580b7017207740fc8229077a0e740078ec300920e243ae8411186a30740df8f3d15b9411e81e8971066206740cb853d066a066c02b8055166e41145698b4b16923e2c82483bd208e02dc1148995209607740fc81bf001e1b6c0248f510289412e0ce819b0022011a4cac05516922d2c29c8331032e066429e8335161e07fc1cd81e3071a265409089c6a08f2d245a58539066214f419a9046a0932d245a58539066206740cb853d066a02e4823c019161e07fc1cd81e3071a28ba822c19d032e410e01083cf017126b6481805b135941065ba84c316c940fe2618bd8a07b25c481dc19d033210c25a8c33106560cd41918b5109862d0a4b8c971033a065c0cc8c4516e2014c02b8b4d17be1c5c06f8bff029e0b1c00a819d033202041078b9704d640e63b98260951700540414971833a065c4b880b7155e2a2a81bc26b04c140d658d81df17552a2e11481970332311460c8bb915162d3402a8bdf01be40b60a782c71f512a2e198819d03320cd40cd8717151600340fc804695172ee40ce81990e2e2ffc60c8331066a0c8c0cd8b2903ee077c14e828f172e040c49f4971833a0664002801f00320084816897104160834107822917be30645948055169a1c5c5458bfe92e306740cb819917be01545a680810e2e083c10180bd077a25c2819c28f182940c67778bc6a05f16142a44f3b967e3ea45a4497186620cd40fb8c19165230b45dc8bff12e23cea816c01f001206640cb814f058e000460c8fef177125c60ef89710d9140ae311902a9e7730645948b1517fd2ab619883350402006c0fc4a218a160c140c04a199e76098a4a8c19d03360774014804f161d24760cb819b138e03c44a048ff833a066c510895f005223fa47dc28f167d23260cc819b0022005459d8b0f1192254448e48c98022005458788c903ba23ea464c011002a2c3c59d88c912a3040c59f48c9802200545878017000a0cc40ce8197066a066c3e788c9128224ac0fb80370cf619740458aad166d23ee00a8017143223ec59d8323066a0cc41958b47033609e4135895091f72cec198819d0656038c014827911f5286659d83310656066c4a080e304f2286246bc19d0332017c03188d6a0530adc0ec4fbf87e23efa812c2bb05660762534c4e70a1a29a2811c047009a0fec35e48e79a6e05e46cd447991ce03c4465447588f2149423a501f856a09240e281fea03b147c0c65015894628a238fc3b30e3d404e24a848d070940462f285dd08ca17ea112c5230a5e0f6a111c223044a046a807c3cb07a6401c0a083930709402e1e783a0a00f0dac7ab8fdb09de0472780c57b1e023e2a7fcc24d150615ec5334fed8aa63dc27f2c4910be93f762268402981f153c0db4a87950e1daa33bc01b001e19dc15e82b7181e06da484c21f041519de023867712113f5e27586349fab18d42d94fd18416083410e82191f9708d408d4453843e114a7e0c3ef0aed31767d98644845b153411644538412082c2298c5c9f2713d47c94fbf849602b406c4fb58a22184c3214fb3862e3ec6186820c9f43126c24b811c95d30c3c5744f978c36187c2bf863698bf005c2a78c5e9f2714fc60d86349f07146c18986429e473c8c1d04f598a1a0504247848d02393d5e13f8515023a12340a04f23802e153c3ae83a31fb6125428784e707da0502774cee907453c861d083a507060e1c5bbc50d16ed3c7e229823c98bb004c10f83a9189e31740dc4ed38c461662759cfc10c51318e0028c5f841608240da81b918a20b9c62f4c5d85ce3172630c2d502a9317e1848c5d8492046a62cc4f702e93156279817498a306e415d81b48ec3003c0fa81b48d0f15a434387608d131a043444c4f843e004c1d482bb0371299e0118a669897003c0f68c28988f1bfc39d855e988713bc0a04c29836a0bbc0db4c1f80460e1a60dc2ed0415304e173820a981f150c0ec4c0b87d60f6a603c5dd0bca12442fd4c038586))))) (q (q (q (ReplayFast.packedGroup 6 0x14d41f6906d86b20d5c835c54b088141a61d990678862050c1d144d388761084003835a89a3134c29184d0a0cb10a4331506388aa0d9a377ca650dad1aa6176860f0c650a5e12b8b6e821f043c14b86ef0d5141762a183ad06b23e5e1f683a097eb184c2888644930706ec0cb8199066a0c8c044822f047a260a55fcef90cd61962376c5e90dd928062a9854893d7187430d858317e926ee2c2846b0849240e07980f11205261e26c8603095518163b185708253065c0cc815302522f7c0cb819902a604a41958533074a083410583bd074608a410783a7130e18dc5f48605137627ac2c1902b17e527ae0cb819902a604a4295832b0a660c8c5f6864715fa3e5c5f949bb8a560cc4195833506460cfc5f385850b0e2fb43238bf3136b18ec31188be8c0b065c0cc815302520c8c30e8bf31752188c81588b3117e1814443498784160834295819d03320cac29e8335136a2f5411b83dd16ca15544c383a7041e0cc419583350646087c2a68abb1686152458f858117ce0cfc3c649b5866a083411483bd04160674191819b037608f482280b317b226c400b8703071201244da470395ba060438149b1833a06641958335130f10c41134937832e066c49b89eb01ea2802095c331065609f2094c197033226ec0948131025641744c741299376065c0cc89b1130e04a44068ec8936306644dd81250a7a0cd47c589b0940b18dc30e49bb957e065c4dd81230a7a0cd47c58a04a0c315fc30f505f8b0618724ddc1990a7a0cd47c589ba88b71cdc393845aa0bb14f419a8f8a957f14f419a8f8b157d2a2e0ce819906560cd454582268b4b16942fd505b8766005452f83a3201608fc1ac505980121304281841d09de415e8098140a0ab091c113505389da3e7a473c8e71b191e5e2768796a0a31acc09b504f846e075a826c07f18b1169e15f85a70bf5094612880dca093015c0015047887a10fc0a0503f870a0fb41c3503d85de09e281ac3a307d60e92816c01106ad3fee27483ba9e9f00540404f418e821b2279ecf390d323b5c0778f05825609825acc3951ff52d1e28f8642955313a408e83f31eb12a8611c82330235298600a8a60945b16ac15f85b294070ecc1cf49ff84d6279e0d389c78bb209824dbc39306b526b61f5858707be161c5c489e708451a2602980c301421a2403649018d321b323aec4f50c5d1b0e18e82d31f663e5a17eceb5030329942b9416385fa0b2c3618180811b12840cd83230a6606640cb819d066214ac3ae83ff011a132c264816315a625fc114829d177230644d68b969193001c0414163811a14cc295875d07fe132c2648a33012e06740cc8717041e12845cb8bb917fe09ac3be8901051e0a4c2148c19189a31242a9876e812f2dc40298b4c811b1d741ff85390a66128404683bd073a025c0b18427119228a438a8eb70882152c0a28358919312843ae808d073a025c0b18427077a0d2400888c9080211341c68b1a83433d0438a416382c606740cc8431012e02341de875d094206820b1c08d073a1d440ce81990862025c1de875d094226dc003801102c606740cb8ad306620cd40fb81990656066c13c8f3f089a2ebc5d58b83206a09ac2944163832e06642378163029d26de046839d0ea206740cc8431012e0d7c3ae8539065614f419a84a106ae089c1cd89b70416058e1638162936f0cc40ce8197066a00648258ad303f119be10981a288030da4782840083433cfc2268b3e82c7014c1af83ff0a7214ac2388b61089a2504785409782c602341ce8751012e40ec48588e5004611bc0b1875d098e02342aa83bd07fe14e429984a1084e1104514854b002e1c542a4800b0ec615f40a6866f16ae08345ac82290ae9058e04b903b121623ec81d8097121626543ae846f11ca15540118331032e066419a8323094209ac0d0842902c6001c008814f058e09843748f25080e110c1c2834b040215240ec82a10afa2d4c0298b7882c70cac19a800b029a058a0d0ca291fd61c4c38e82c71dce1bac105825f041e0a1457181a0932b0cc4195833506462d1c0298b66921706740cb8ad2920309ac55448fb9676014c5ae4097811a0e743ae8331033a065c0cc83230336128404b88fb1202265402a8bd91216002405b829d17662e4c11489ad851e070c36d86d91e4a3b5c2038a2904be03a44c24995833a06644a8c4311695242e046839d012e23ec0cb81990002053c1638fef176524060ce81990862239247dc08d073a402c19a8323047a1d74198819d032e06640cd84a12076083416388fb166e2d8414e828f1e162614031805b120123ee029822f11f63bf2237c46f00a6015c5a1446f966e01545b24097833a066460a900b16d2014c2188b48811b06740cc843112a214e43ae83ff011a4114295819d032e02e42388335120e0cc400f81ff0a7a0e6c4ca890b012e2c8c2378bae92172c7c5d3846f871a11344854097811a241c0ce81970172007c82289510a721d741ff852b08e20cd419881ff0012001405e822903320c8c00084a1098e053c322829d058e080c23785df0bf615f42f28543036a025c81a8f5c92a302340ce81970172007c00480bd0452241c8228199182a2ecc81d8995205a2f62485c19d0332066c485896f136e28b402d895091d70b1c04b408d87420e9c0ce81990a7a0cd400084311f16023459b8fc300c2) (ReplayFast.packedGroup 6 0x3fa8a8c1e32037406c2af514f867a424e849874ca29b09b44f34d95867a419c6e78d9521b709b486d514b898e0e928a3c057228d452613581a48c4f0a3c31351478d2a428c02849e78d9e1ba44f350d984d643628a2c4350839450e003906ea2831d2c16386e789421b9c2cc4fb7877a3eda89fc33d20cd44f600484009ffb0cf47fe513b83c21b3c36d91398346428c81349ff8dd21b3c4ff5137878615ca0d8c6eb03ba06c4130511383c2444a89ac1db056a075a581c44d1ea23c9458191188e731ce43714ebb867a0f0c75d5133867a4122898c1dd1ee5444e14781c0a20f0cf4857c0571d91429e226833d214d41a619e8af299930a640ed4af380061e86384871d21491b161e18adc88032abc2a18237137a07f4579848a815b152c056414583ae076c15a8200815b1b1488383a1077a100405687a102891b7e19e86dd84da41a20a2c3a307420ef400386df0156444c208833d0dba0d5a056c33d07420e8c25090af0dbe02b466483a3094242bc13683a1077a0cf400480070a86291c78d8743050a3adc77381db226210440a25131990e32bc0f09020a15f0cf4857512f867a1502664ccc31912037c281826b19363b6c66450af994e329477680df0a061e4c64a90af1955311e11b82088f430e340f28c4715b91b161d083bd067a1b141d184a10f4105160a283568f430e243318007084e0d5a0a1c7a10285437686e8568a16f1b4485b511b8e2a3c2c350812d01fd441e2a59106a213446c364510788020ecc0a14ff785263fda0a1c00707460e8436f83f101b60d941948143221141a6776908f0e85419e3a18eed1dce3b5c4ff4edb85923b6a36fc00720ce021404182f5220d100636f8401019a41a284dc33d1b5a37a472f8e4504de426a480c90101d9442e13780ec9f7b00241ce81490171100636f80df080241c4885800707660e8c0a18fbc8dbf44bc1d986dea25f001c52f83b30746143c89587a1225b41bc1ee47a194be0ecc1d1850f000e1e82895c007151643b288fc2c91dc91e8625684110f4205041cc902c9e7b000c79e871d14511b7e06680070746447c36f49c19382408288ac3a7222944a60ee81fca24f124c08b4ed59daa148c29286df068641e60668009000e297483c804aa24b148c29783d4a20b4414023511b8cf6446a891c1e52236439e87390208ddf15cc3779026a24307840f28caea23f13b404146fb8df6187288ec0cd1daa144c05c4ed580123b5288dc38d03ca2f5a88cc44d06d1445e19f8ebb889a3aea88ac38906ad068622681a11fb9444e19e80091e360bf475b822915ba02dc1c680cd19493b560668ed5222302e418a8188a21f19947ee510d889a0d9a885c33d067e35d2200cd611abe356c69b8d47076611342148400a20f3e7c03f9106a2133e7c03b910789da0e8a882c1150232127402551038a4614b423851018102021427b8f9ea1ff14541d250fd8436082a7c7c11b1f1e14e423850fb8a1e3f7a87cc443183d43de1c48443141d43d61d78141078e0e82879c3a50742143427484cc94db0f341d74087810229b404350f1857e17ea877c3dd074143b60cc819d010143ae3a58598a1d31cf43a150e78cfa1b3a872c2b320e5438e1778c12a1c3188c30450df834e15ac86ec7490d95436e14790d984be1df4371820f1d5e3c4c1044f099e12100a86bcb3d21ab3fd437c50d38e120d9a868c52d08ed3ef60438fbd0e99421e183811a875f0ebc84347a1875e0e841f887a0a1970c1c86550cf84020762537c5450a8629ba866c5e90ec9432e1848bf0a1930bac7cf4a6f88c2404c21049d5849208024d4c3a5206a26a20f8c01b03e207624a6ca6f13aa03cc4a649db8a26061a4a9d0c713b603c44a950c781ee03d449350c581060bd404250c3862a0632845d08b0b2d430612580da9f7b083c7de50bf834a1a3634686cca17b13ac31750bb84da3dda531ca630b3142e617686309eef06940ee8f7704bd2b8e57181a4a16f1bac4ff4b158e9a1b440ef8b15216b428c7ae47a18f420212859c4b3074542c627384ef074542be31182c90c1142b60f090ab852a070479486f8a15319fc3ac50a79dda150478a8f51214b0da4581c3bd160510061d183a109420ef420050a3841e2b1a4d6c4c10a0626b41d250a189ce050284fcee70dc23b7a313c25f03be189c370509d84da069284dc28f148d4266827874ca12f1b4437589ff1a7942563a6828f21273d2476c9091865a070a847cee71dae279a846c5970886422e14285e70bc142261108b54a10f0ed40a05085899a04a2841c2c909463faa840cb77074941fe275890ea02320c47f3500f8a9e403a56fc33f15bd401e2a890108cef07b433b4b358a9e401a254c39116690bfe17f84a8a0df0fac83744d38b02134a827c33d00052bc611a8af08f1709443c54b3396662fc2573c23115cd29760068a5c9733152c5cc4171867a05c20fec01f209d07ee0fe832f03f519562868654807b066c01e4243803a090a5fac30d17e9413617a904c8b4f125c2d34c1f8aaa307a5a3c319168d407618c901c941f1554507507d8936194a298c2c50a6114de16285369f6b0c347da453f89ea14fa7edc54f1fb501ee279807a8d5f13e43574fcb83b2076c0f581e91f9541ee02490798582046283bc3f101b141d62aa8548a0e70b9c141507184da09ac6a0506f8a5e)) (q (ReplayFast.packedGroup 6 0x24040d245659d8215928ecc28f052639fa346c68d2291474e8e9874ca3af0b247b1515f84da373a597d15f165d475602b817923a23ce2379c40503450b2e37982caa2e3015c0bc91711e71474e37586d100123dda189c3130bb528ae2f38a2aa3a31a8c07f51cf9dda1dfc5bd51cd85ae04a2518cabb1461420682283cf2102402a0b4c16906c9472e1c48bd68e7f0aac227873ea393087c0dc51c79e9242428e2c11b1542470e16882049463312c51881ed0d7207640db8247061e409408d51c184de3b4a242c485038146fe8128038a3733c448dc51bd861a191a229c453043e43b2760c6211d8146ee5578237166546e61478a471e6a07020d0c2910341195e2d985ab057e195a8dbd0b10839106620c8548a36b188413285b29d970a3c76551b388d603828d8c5511ee146be6ed80df1bfd46b61378e50a3571b8439e8ae0a3530b1c13151a7851e2b0a8d2c2e704f9468e10f916d121146868b1822f0303060436b519f81ca03e28cec28f1431466e1c2907d0bc146661378a4683df0024003857914aa09640f7804aa02f09bc80b519784522a1a8cac78f0abd45ee36886eb22f5464e08180eca32318ac30b518f9e82157a8c6c141064a10e420e518b83ca45228c4c0cd2201461e871902504f146162358386a3070f4c1e58140a3033c4488950598012150c1c3903f0a8a0f3482c517fa2ea36128bec519017145668ac8262a2f7150c00490baa0f741ec0255179898e0e8a89cc1e1227145de02a8cd48147110c4f880a2a2eb150c004916895eb188457a517394da12f425990f4950f2a1c2b951718d6a04ea8b7c4ab0e5a2f745f08710a2db08241638a8e94db0e9453683a2a2d717a42278764a2d30f3c8228f20a2cf026c6e05165889e2b7a8b1c28f1e0d45861d291550741457e0978406a0af150c0049056a2b7078414791130da61b647738ed70346176413143138bc20c4c5d45155873a299c5bb8c1ea2a70a4c5bd514f88ca0e128a6c2130f19415e8589056a28741340a9513f871a040c0f18036a27b10a4514509b8786357276dc2b90bf53b5618581888dbf094c2bc43d9851e19a40d0409b8dbe153c1ec809b1bcd36766f480df1bad0f666ce854b0a9e44f4020909b0dbe026c19e8dab04de3b6c1ec8e5d1c860a3c0d0825f0dc63b5c75781c3038208a40f1820d19460b4c36f809b067a3ce47fe80551aba3b546854d9d8a9e367436f809b211544f62a78d9d0dbe026c72b4ed581be002476a80cd122202da84dc54b0dbe153c04d8e5887b3026c1af913d07b235726cec09b0dbe36742a78de69b3b152c2a7844d0dbe026c72c8dab0e1b10a456f470b8e161c3239cc73904c529ee6db80df1b391b7e36f909a87b30f645d883c314f5444608f8f74a13744fc84d4bb1976215e284dc09b0a96372284cc0ff0262098a845ce5701be386a6cac191032603aa66ccdc701be36825cfc0df1b59285609382608e671a1436746959ea24432056ca151211026e2a780ad0d2a282404d80552116015c8aa91428137153c04d80df0d2a28240568b9f00a6375c8aa8732999b366c02a8cde91af3d2437588d693cf444405d409b8a9e02b404d869519b2282402989e70b16333267cc17922a533662a78d0c999b357c89e909a93cf026c34a854b0a9e397a34ac6df1b2a037c666869519b2279c2a58d9699b3152c6ef49e780aa09ac19e89e6999b33e434a80ad19b2037c6778cdb229a3ff466681e12292341636486cd1d5e3b5c8138cfb865a3b7a67cc0ad0d2a33ea66cc0ad01361a5467c49118a3a062234ac33d0d2a244434a8d9501be152c19e9067229d1a5619e80ad1b2a037c36e854b19d23414135869519b239f688981e10da63b9c8a44d958dbe0cf484c80ad0136456c029854b1b2a39f28adc54b1a5d39f66c2913d1cf9453e3898da293cf19a44f3510f8a9e152c6f5508b8a9e33c267dc54b19f53cf61d88c4099e7014c6a84b9f8a9e33fa04dc3ff01352c0e1098fa495570cf488746f18cd61b820b6c16d05d62e7a0a4c25520ed050e11482fc8137153c04d814302922aac2a586f1067a15142a18deb085209bc56f8443089637b43a1914f0e7a422a555c6f11b191c4e02a8a088de32c0c155c28f03431b6c37488d68293050c0a4854b03421c4c15586f08e67385c89e8d508de3378c89e8d46855709bc214833d00a63cf40018f3920d21c743bb8ed70896111c51485990b2e098412f898705560bec37887328e2745748ad41a1a2ba457a0a4c143089a33cc07080530a9601048af915b085209bc3ce81a11fba0ef438983a5074219ac0a4834d155603b28afcda7227a34da04dc143015a337c2a58d0f22be450c04d8cf0a2bf02b40a18ebb19e145760298a08a2b7358489e8e46a287333c89e8d06a25709ac6744cf3889a41a2666cccd227a33ca66ccd1b227a33626a0c0550cd1050e2a5913f015a0cf40a18d9719b624461368910828702b42268b0320d2453467480532276350489e8db8815b153c1d9912b015a02248a180df0285027e345809ea287297c1d983a30a1e153c056808906be450c1ee515982761adc37440ad86be0ecc05651578dd209828a3c4c10749287622a829314390976137825c8d2b451c02b8179077a3b3c34a83a50d66083c250820b058e04ea77acef5229101461178050a2ab0a3c8a7515388aa) (q (ReplayFast.packedGroup 6 0x56c5a5493b942223b4015893aa51330541c68b2291e706740cb88f2a50f3ebc5ba528586ce3052941cf310d663b3a940c539066214f419a839b03fe23fa93fcb6d182a14ac0ce81970a7a0cd4191823d07ba08bc4794b8789862e1a346c26b0d1949f60cb819902a125be19e896e9823065c0cc832b0646023409481510846161c16b4529866a0cc40fb832b04f206640cd8c19172e2ffc594927703be14a25c3cb8718221ba293dc34f0845304619e8ba5811a19a25c3c25f04c60b1c09484c1182209ac5d282c9170d3046198832b066a0c8c60882c917a1260e5ae826b16cd23de19a8323047a14ac29e83d7139e260c11788f6a4f306740cc853d0a663f6c38b83baa3530cc40cc8335033606ec0ef81f70a51434e7b889a6a1073ebc33484a10dd246a40944a9588863eba52cc4a10251267656983dc93072c8c1178a5891a73054295819d033214f419a832316da0f7411e822f1306234c049899c93eb065c0cc89a313b204940918fea91ab06740cc80c302b623524f0c54b1f32269e295908292b3269c072895892df000c869495f800e14ac0cb81990a6604a40a784ca9257065c0cd89e112be24ac07b896e93c327d454a80f313c127d607a80f113e949de5cb826f189149d6226845518ad2a665948103172d27de295853d07ae065c4e78931153203c44fb527392d2258c2dc896c949f17a429d4a139dd61be24e7c3c318592316017802d1189252e1c48ff491e7293c4798093139d23de0ce819b129623dc0148a1293c705e4497c197125e278a938c5390a7a41d41cd48c9833a0664464526f8a56065c0cc853302a2053c16a84c8a4db0cfc622526b867a30b22f1c32b066a178a8f9cb690f1a2d22820cb69175e2f5460e91f318493fa61478fe896a30cac19a822693a307940f18bf691c3047c06f904116a21e345964661833a065c4e8866111ea02744704661833a065c330526987aa02e2933c4a1058e04a2932c24f03fd498e1ca81fea4c30b04333525f8932045a92ec4ef0881496e28a8472a4b33e842fc4a77871a158453b8366a4af49540ed8315023527e64fc83668eab1d2c3aa525583b209240ed4bad8c623f5c21c86348f3f095406e41ad835206b42d9462987da09fc1b5839b0a9600447c445078a0e180431e879f0c511c465d6844089571c4439684aaa4a716042d952518a9e06d203ac0750d79493e1fb807709ee0eea27cc4f90c6d493614e8aaf0541492e10f8204a49308640f981b4a48f1b640e042f185e205d221cc439245d491615b8f7ca10f0adc7b34ec18566421a4a9c33f0cd11d9e2148ec08aeb15d431d8766929b254c4a6524389ce14440a0508580ae4212782cf051451490670d8e5d0946395a5c2cb850175289e513844d1ca548fe2a9855508e9303e00b8c0ea44742c4911523d89d20e74267523b89d2133a3b3c60b0f261d9a266c4cd09a148e66b08deb02f2387a266c4cd09d20e82488c0b7122202ea91bc01f03a948d62798f9ea46714740558186a46316040048421000a152c90d522f8b02108a916c25f0dc63adc831522b893617d2914c08307e202a41b252278b0210ec21052258a8e0e8c211842509de488e24689a8839b0e340e6522189ce12342868140a437486c1ad521fa06a3e8c1d2521d96ee0ec413f83a4a4370d745bb842298870d6c1ac848d188548661d98358a42f128c8b8521580a6478a909c6390ae148462a8822ca41f0fec12852059a76014c671518d8b0e4632807c021201d312e00d8c4aa407004c9025059a0b22f028ddc33d0cd13ebe19f8fae9feb0cf40e64a31803628c233bc32f0ced2aa6554875089a7152c2694a5d80322972398c0110e612e662c08b9894db3fd425f8a6ca23712840ab4ff594da12d487a4ef7889a2bca55ac1b91dee06d2183c9bd03fa122c55783071569332612b8f00955f154c00f8237155e33249014b2f83c23fa239cc5510a91114e009845288030ef41cf4133803e1002097c44d051e2cbc7fa8133025e1ce2597c28f089a3ce47d7911b23392c3601191ba865b2cbc36d86e9161a0cb47b1520d84d63722901c1fd046e480c57b520b84de36f28b4c02122d1482638287091dae3cce7a48f32890b112c24251ff8266101a8fbcee7050a47dc0d148d788960a4446b87a09897312c55d81ed0d7208648ff52079dae3d2479645658aca156a88dc6a3026203fa7fac44d2236101a784c5b30b5609942f3825f1fea1712242cf0908061c5438e8eaf0dd612147a94f2d851e3cb2242c26504b61212784c44b1e123bba902c1b7037207ac1115203853608ec0ed52019fba3c9415551ff95e2046a8fec2571f1547ee2258402a3f3099407751b59dae1e4c8da8260a3ef07740ea51b5a36a18228fac57d14012ba64de81fd15d22ad28f9c293089e47528f8ceaf1dce44e2597cb2f0cd147be12a80daa3db145c31f50d9852243628f5c20f22db45b410551e9884e3be277bc26503ba3bda848d0911ddd1bce36886f2965f113c59751c78632191a597c6a51e4a2cba77fc2911dfe471c3a651e7889e0a4c79c8faf0d463b5c07f81311ec54796149844f0f353c1e1488f06a3c73af4783433b82f20cea8f0c10301f9477e3349156a3bb19f45eb51db83ba2f5a842c1790275420e191853306560b5c8424ec184de420a2f6d0dd0345032e06585ec9203) (ReplayFast.packedGroup 6 0x6740cb85ad17862eac0f0826d138623bc50b80931fe2286c1b583748b5b0c8c2d681af11d60aac19a8099047a237c10448f381320cd4191823d12fd16b6198833503f20cac13d8323053a14e42fd81af032e066c4a68375051e16b411481c30db623cc16a8f6f253a04a49368ba491e70a3c29c83310bf623cc1368197181a2f442f4817913d123ce0cb8c0917d207840bc89c491e309bc5c545ad86620c8c14e85ac91bf0d0c54545ad813214ac29e88df07b626c410443758b0617820d7c2ab01320cc419583350646150c2a385550aa20db41b8823d0412083c0d783750b5a09f447f81ff036e16d41988323053a065c0cd88f1175e30845fb826d129923c61988323053a237c5e18ff10f122eaa46fc28f045e23ca2dacb6916c22de486d8b668b5b001c1a4842086eb06bc19a83230aaa026411e897f0a56154432382ab06ea0db42a3832b0a6616b431b86168b5b14ac29984cb074203841a2800a865b2c8c60e833f23e506be19a83230aaa026411e897f041214ac2a886470a720cc42fc82ab06ea151c2a1832b065a16b42d5861704f206bc005841101c10cb619a83230aaa026411e820d12fe0cc414e82ab06ea0dc41b685510a8e18441d288f100162e249369041065a237c5d3822f0b69237e5dc819d032e0a3c4f1817911e6025446f432d96c22d945be832d16e923c6070843b083920168ce903085570aac53380990a5614f41ed82ab141e0c8c19888f10542008c94e88ff100a002c8d98a0e900b4a741918331054211ac1428443013220145b08ba7177e015c4894805a53a11ac14284430132201400a8b7508de244e19f9082900b11ac94e82850aaa23ac2218099066206740cc832b066a0c8c40291d517ce420c218846e900b11ac1988197066a0cfc5968be50a9e05e41008c0503ca201247fc19d125523c61558a0f0aaa23ac0118331033a0cd40cd81d90a9e1cc410048eb8a7214ac7b8891c8f6b1f2c56742ab833a066c155804f0f6a23ac58d8b23164239f458b48eb86620c8c14e87b5055602644e888ff11e223ac5d78bab1fe244ec4898bbf067e19a4046805702520b545d349138aa214ac29e846b06fe0e141ed8009178123c615589d106620c8c14e88eb06620c8c14e89d1065614f419a88f117ee0a4c61285510ede308413d8f8b04da287a475c19d033623aa478c19d032e0a3c51789c511e2024c51148ff93a20264198819d0646066c5b48b61053a0a3c475c8ff11e200ac49f47b5833a066438b819b0556013c04c81970a7a14cc19a80170a9e3f6c0da83a7041e3e2c1dd929d11d61ed458d8b13161e2c5c58f817902b6263a3dac19d03321c5c0cd87b516c22cdc5ae8b6503c6040c0ad89168f6b06740cc8717033e1ed459f91331686078c08181791ed51ed60ce819b0f1a030c3da87ad005e1e9a475c19d03322c8c5a48b691582030c3d491f28e070a3c90a42ab8662067419a819b03fe07e400e800f00910266198819d032e0cd40cd8ad311d6006448382ab0e060db404c4703833a065c4758019016e0cd41148907077a2b4c198819b209607740fc800f00920e2480d870318290aae4758019033a065c5698331066a0aac170904b0a9e07e2155c19d11d6066c39882aa8b6b0a3c2da895e855706740cb88eb003202dc1148907077a2b4c95082ab182a0cf417e42ab91d6067400c819b032e2b4c1988335209607e4007804907123afc05b8229120e0ef4489928105560a3c1018f2514ea04a47c28c3ea54323ac00c819d032e2b4c1988335209607e494fc54f1ee14a7616a84c702514a064a8891397663fc44b889129257066c398491d85c211ca475c19d032e2b4c475891d0042411405b80b9077a24aa517c331033a065c191819b051e0a7449f89c511e203cc0158a2506d623fa4a8c28f22d924ae60c822903c606040df491d91d606740cb8ad3066214f419a895124d224745d781ff071a078c7c58a2e923b23ac4a8838d24d22544475819d032e2b4c1988323123a0a74495491da4d214e42958331032e0664191844308e22a5c14e8331066a07fc0ce8199250224744e88717051e2f545a4805512dd4a6e0ce819715a60cc4191829ca4d314e429e839aa0070ef45034ff1978e0a445d7497192e249d45df4a8f974e11545f6495191d606740cb8ad306620c8c14e8a8f02520b1c16a8bd91766305414789511fe2400a4a8c19d033201544a88c2c9fe3305419883351fe12a3e5d9819d032e2b4c60a88eb051e0cc4191829d066a023454786db1fe307fc0f188230cd13e162508bb309823e1461a4a8f976606740cb8ad3182a0a3c61848eb91d62a3c2608b289d7f14ac0ce81970a7a49a2547cb1b033a065c5698b23051e23ac09482c704c61b8c75b8eaf1d7e2c940108a8f016d3afe0ce8197038608a405b80bd00120ef475f8b8891d72c6c0ce819715a62c8c59688eb02520b1c14782630dd62ca48228b25089a1e82475c8eb098e2ca2475c4a1165a06740cb8ad316462c6c29585330996411459288eb16364114592844d033a065c5698b23094208341148ff1051e2c6a94ccb3b01862d7294bc3a71fb54a560ce8199086249aa949c6790cb14a467d681c0a26706740cc8b3b0e2e2e2a362d1330e121b12947c3c301414a36002835a80db428c0364ebd867a3af40df48d391a64a2e5ec8a119726)))) (q (q (ReplayFast.packedGroup 6 0x14ac1ed833117c610ec028801700220d240fc85b50cc223dc9444051825224142c2832306560b5c04c82e10aa20cc45f1843b04fa49ac001870900de0d641c49269120e002401f8425181e110c2da928506ce273c0288bd8920f49ac1988323053a01bc0ce819b0016011c20681dd11da25ec5b449058aa640bc86948ff800e10441ae48ef899e4732476c9cf0a5614f41ed806f033624bc4fb80f701e62582471c55108e5237e29c85330b0a3f8a46ecfeb165923562138fdc900b06740cd804f155a01223b5c1031e721a64075468b8c7625e2340c33f1d91085e0378f390d6a085a335c19d0332020a32cc66b0cb1085e0bc813524ce085a335c19d032e0664335898900ca238a335c19d032e0664035806911a119962278fae8cb306740cb81991396260403388da8c6730d447e8bd88b5b0cd419190450479085e0bc90511d9d04862958197033214cc0948ac9029d028631d8aa480df01bc1d385ad000e04845e180a1184e0382050c06f074e16b4003821702422f0c06f8bbf067e152c1ae84271e723c5451484a1014116b65dc903b167e01bc1d3812117860cc419583230b5a10ec47e850317061d445d382d7175609e40ad826b11fd16b62d68217177e0cfc79c8f1500de0e9c77481211786152c03783a706620cac3a8835d06aa2eac0088b8304f22c6c938826b23522eba2d6c12117860cc40cb81990646151c2be8581054227840a8814f09420b1c5df833f042e01bc1d38331033a0cd40cd86691e723ebc3748f1512e220145148bb3175e109c39880230ea2433a10bc08d00de0e9c050c3a3177101be0ce819703322ee446f8b3f00de0004046805300aa0e945b08ba7077a05440048143016d01be0378b6111be2cfc0ce853d066a0284114822f175e08241078b51033e2b347c580c30f761e32050c06f16c216b43b580a1226e2eca050c06f16c2237c59f8121178614e4295819d066a0c8c0cd82171d9e3d942a587311636030c3c680a1041e0ef4104823d20ea47d460f858108e516b603788df167e46ec5d98669042f2d840908bc3033a0cd4191819b067e2efc2c0854b0e6241d458d823d01861ec2037c19d032e2b4c5dc9045176601bc0ce819b042e006448386650091085e46a8baf033a065c58d81cd077a02f411481e31d7901be5dc819d032e00140378b61016e411405c822917660ef4827876d0ae501be0378011163501be46f8b3f0186009c0448331033a0cd4191806f042e2ecc2aa8baf03fe08f411781e311d9085e46f8b3f0186085a037c8df167e030c0378bb3042f0cf43c6865d041e1a2c1048229251d01be5c188df167e030c0038005032e066410b8bbf067e1e3432c865d041e1a04345820900de08a40ad80a1174e0ef40a8838709422a5210bc1211786160410b412b8ec615ca090c1210b1604aa090c19d03322e0c3358b6102422cfc00a8633010643b45d583a7041e09c404c8bcb0c46437a090c5ad177e048402a8bb911fa2e9a090c66b16c204842d68bbf0a5614cc47788dd025210444828099099d24160cb8199029d23765c1866b16c2235446e48ef91de2e0c3358b6111aa048421385ad177e23f455f8ba691ff066409489a109820b245e548fd81be130c93e48d5867a2ecc8228bb88cd72e0c1378089124e048421385ad177e2e0c0ce81990336235458d873117660cf448e819703321964334866b0dd23be41308ba7058e23fa46acb830112249c2d68bbf033a065c0cc88df167e030c46a87b3174e19a406f86e91602098246fc19d033210c45dc46338332067438b4121970616b45df812104de245c47e892711be162c29c8331065614cc2fd89050c6613045dc492796c206740cc8053123b2ee42188b3e920b06640cd895b0b1a256247ec1210b5a2efc5c1858b032e06640cd826f122e23f448e80e5124e24144a7491d8a56066419585330646066c4d08099179618cc322895b0c0226aa47ec32b0646237460880df11f9245e0cc819b0fd6244e07287c8824316b45df8197033223bc43389a313b2244c16382610dd219a4608812101be2e9a489c19713b206644d18a73120b048c5d388ff81be053a47ec09905ad23ce2a7854891df09bc5c148df82522376163826f23bd1c0e1c4811c8ccb0ef44a545ad8a66162c29c83ff08822e0c214819d033209bc4d188fd13ea2e9c3328bab0b5a065c0cc808d00b604a40a88b3f058e001c876820f207119965c184290a66162c29c83ff088209bc0cc89a3033a23f42d6805b0e2e2cfa2d6c26f08520cfc332833f1452128409482c723bd0dd61558389033a066c1ba88dd0b5a1c0c5e18bc71fe217a429d873116351c0e1ba81af0e06153c475470391ba0a3c1ba833106460a7429c85fb0a56065c46f89e513d21c0c2dc864713d91c0e0cc8197033a202c38b870316ad237e0cd8539066217ec191829d11ba0a3c46f817906ea23bc2f48be9253a3122477c19d03321c5c5ab8bed00a625fc7b7929d045249b476548df92d203cc55148dd86ea0cc4191829d0a7217ec155819d032e066c5d78c210b5a309414985e9120a25a44f48a9d01e60dac55145ad835e4a7a1bac33106460a741558099033a065c1958335033609ec1ba8baf18422fdc136894d06d623cc5ea817913ae237404a823d13990dd6198833503f20cac13d8323053a14e42fd81af0556) (q (ReplayFast.packedGroup 6 0x10c40848af317c90d2e04c8199033a11e4218810700de065c26581790b6a19541a58a110fc50d2e23c8199033a10c408484cb0b6a0d2c32ac06f0c2b0cf422a829323a916d60cc819d08f210c40848051020e30fc19e8216899701bc0cc819d08f210c40848051020e2db45be833d08aa000c50383bd228e1e845ba44798996005404c8b7100a23134083926b17be015c32e86a120921c24295853d07ae014429c8477185a01bc0ce8197033633e422a9063052a11e44988389183200ac594801b0091132e5ef8109020e49ac028806f0c2a197475b80990996085e5ab8b7d1742056c10b44cba0c60e2493c806f020e16d4265843b00a214e429584770662065c195832303360a0c150927712991856084810724d602641a545b58212132c2138107185a01440379275020e49ac79c8f1508063112265c0510a7214ac08384770996174c198832301320a8423788ed0b69174e2c3841c8997041c93580510a7214ac23b806f0a7a14cc0468f9b000e13fc1c480990696197475b906318990d2e0838bd92516085c5b64107820e005c00a832300a20cc4150832b06960b5c1bac20d20aa082a1a5c017033606743988331066a06bc155834b040223ac57286730835041e1958323020e04a416b805109960dd22dac05100de2df45b28b75067e479a265c54f06460cc4150853d066a3e2c0d788eb04b90dd6191832b02520b5c0d7819b033a1cc4198833504020cac191812905ae026402882a10ede2b941ba85b4883719ac2e941078a5614cc20d84cf0996161c04680510c2a110c32a81070a860dc41ad4107864601442fe83310542066c0ce873100de1524083829315321ed230ac32300a20cc415081af00de0cc40cb832b033615243b7854f172e09f44a6826f04d6302220dc41b035e106c3c48615098223c4028904506460cc41508335041a0aac11e8389004607640ee88d291e30c8c0288331054201bc19f88f10526315a478c331032e0664195833506460cfc439880b0fda048c5f348d3811a19a43ab855e8f13106c295853900a213042398759073a1e24402c0e100151e2629c853306de41b23acc37f1ed20e8220dc32306560b5c4d3904500a20cc41508335041a08f42aa802303b2002c097841b0a911ce62a790748cd719ac037467393a22c840f08b228ba701bc0cb819b0ba519ae33580f701ea3daa335c06f032e066c4a180f1139109760378197033609744b389768a5301bc0cb819b12f203dc07a893884bb01bc0cb819b12ee03dc07a893482130264237407d96720d5a028c07d00a214e4198854b0bf6153c2a285430b6e14ac1958533064604242fe89a705ae19140948ead0bb6105c267828508d626cc5c3825c821304244d98107866a14f47c5832b0a960cc42a7827b00de0c8c0cd8201020e14a45908b8d04de040c4ab4529866a14f47c5826d0a5209b40cb819903ca2c7c43589dd134a048c772452980de065c0cd893d217e03c44e141098a96153c2a1819d0336001c004812f03b2011c1428529020f0cd429e8f8b065614cc2a586370a720cc42fd854f00de06640cd8c09166207944a28997147228dc083810904e514a619a853d1f160cc4195827b0a5223c4611452984da1e2485f820f21da07941098b0e84bb30ec5fd8b2504da079485f412f81360024003854f0a960cc40ce8335033607741008731009230ec5fd83890abe45ec3ac407d80a214e4198854b0bf6153c2a285430a560c8c14e85dd0c8a01f404c809b0b6a0dd4097407d866201442a7854b0a8614e42fd854506460a742f085dd0a56191403e80510a96153c191852b0a720cc42fd85450a860a742ee8645013216d42f0844308d6097409789cf140e11bc6088015069a19aa03ec0990b6a0cd4191833106560dd47c7405180fa0144482852904ba19cc09bc33d03320674218806f06560c8c04c82d70252082c10684a1011a083c1148739026e3b2c5ea473980de3b2c5a44137867a0cc4191829d00de04dc7658ac0826f0cf476786b30d0601bc0cb8199033604dc03983a707420ef450380f7130919ce0cc819d08620cc4191829d00de30545ec8b4b051e284402a87ed07b1097612e812e8a53161439c425d866a0c8c11e852b065614f41af83dd041a28d41d2412f86620c8c14e806f206649fa03ec051134e160c0cc819d08620c8c482852b0a7a0cd42a480990aa20f7411e83a5041a128416388d308de01bc19e807d17aa45c45b4407d867a4674037405186620c8c482829d00de14e4295805124da269c04c8f710aa211c44768b6916ca2db40978b7480a31614482852b06620cac299833506460144267809905c208f42a8825d00fa005c008820d04f218442d9852884bb023493586690dd20cc4191829d00de10ec53488ed16d22d7412e8b7880fb24142c280510a5614cc26782e10aa201f429e83bb06b901f6046926b1d9e1acc19a83230a5614cc2678099047a12840378331033a0664195871721da083413c807d058e19cc2d985b5210a2f7a028c585120a0cc40ce819906560cd4191819b02520b5c04c82e10aa2014400a871721da07e403e835b084649a4004804680fb0054335833106460a741a0843b100a16d401288ed081a01f2028c53d0a660eec0284661800e49ea028c323065604a416b8099012e241417085510b0a14f419a8f8b047a) (ReplayFast.packedGroup 6 0x6740cd832d1196231c07b88c2865b06640cd805d00b62462195c121032e0664028808d02a20ab60048ebe824301440cb8199011a0544004800702a6067429e8533024202e405b83cf046e4a6c101808107760a760cd819d0e62014406f80070a720cc4195853d0a660cd40ff925104f206bc1b5871109fd04860cb819900a202340a8810911920e8c04b410982120e9c10780011f8504260468051032e06640a88007000206740408097074a0ab410440e380a2037c0378b9b02062cb204cc1090132023402881970332054406f8129058e01bc0ce819b065a1cc409080f3131a23a402d80e3167610c454c4121811a0d2c0cb8331033a0c8c0cd8965053a2b4c0ce819b011a23340cb893301160664490805b024206740cc8431208a2cda1a5c06f032e066c07b80f512650cb60288197033202640468151001200040ce8c2d086223941d280b7055b0ef40a1409982120264196800305590cb6028811f067e18cc93542ad8212026438e8c2d02120264028811f0c6628a4084809900de014408f8633089e30fc19f8b93085230ec2a582ad234e47d460a42ad821202640378051023e18cc2278c3f085230ec2be854b084e0ab40cc819b04ca03a413585b312422fec26387350a7e1d42156c1090132014408f806f01ea0ab4319833f00062b0c38e8a2901ce2e4a156c109013230b212ec19d0332005494a871701022fec5c9820f0ed10266221806f013203cc12e833106460a7429e8335065909760cd819d0e6201440378197033214f419a80230aaa283c60f834b086241147c5825d000e005c1a2814f028a080c32c8abd161d09760cc819d0862065c005825d073a0d044c688e913f6039494c8b1684bb01441d1814d04160ab419883230a920d7446f82a104b90d2e60f819d0a56065c29e8ad307b50aae2a885da84e7150c1b68358813302640cd819d0e62110c028806f0a56065c1918121253a0d2c32282ab141e09cc163841b12661f6407b8a1888370b1c2aa833500a223f40cd819d0e620cc40cc814d0016005c1a4918704022b9414282630dd219a419f87c10f921f540748b9a84e7110c60f805111fa065c0cc81290416053c1ce800704e60ab62a789b084e7110c507806f0662065c0cc85330646066c83a835d1f2a237c2c5859d0b3e166c150894d0836246c4ae896924e625b44b5847f055a1804139441b888601bc0cb8199033603dc2948915125a24a449b85bf06020b7c271850685570cd419182ab1e2d0d2e22183310a7a0cd41918023053a0cb67c5825c824301440cd819d0e62110c198832b06460484004802324de0a74913827d035f0cc419a81ff0836303c3394121888614ac29e8121035e0f6c1c34121888601440cd819d0e6214ac29e812105560f6c60f42ab80a2110c0378331032e0cd4191819b053a07fc20d8673002e002c0a6893301ee259204cc19b033a1cc422180510662065c19a9045004202dc04c8ad3253604840ff8203083619cc09bc54f15610426028810911fa06640ce843100de066c1558731208a0cb409b92871f5e11bc5a780c308f2040c1a5447980de06740cd87a7159d11be1428051021223f41559045065a4a1c0cd819d0e6204dc0cc843100de3ebc149828f169e315c60e80c30aa22b940ee846f02061e9c949803088df0424155832d00a223f41a5432da08a01440cc819d08620234094927d058e23ec196855508de3c2c20382850e3a2fc457286eb040604bc130826504d61cd44ca446f80a223f40cc819d08622dd40298b4e865b41140cc819d0862014404688fb07460e9c09482c703361cc447e806f06620c8c2d6829d0412083c196828f135e038c4b242ab8212014447e8199033a10c4037833106560cd41918f8f169611bc4a0808d11ca242c14e8a9e821301440cb810903322a5c16a8129011a0d2c936806f06620674195819b0cba11bc33d8731035e0aac09b876f07122b6413e8bd7050a07746078ae513a111be7d78c3486973ebc5cd42a58cd21ba47b1421788d63dba09bcfaf165904266168051020e037c0378331033a0c8c0cd873124fa02340848a990fae11ac62682a105261ed2084c06f020e014406f927d011a048416386690dd23d8c1308c4d24ee11ac913410780a214e4295819d032e0664299819b099204a40838471021224844668137004249f405b8007040602044a38065169904de084819b033a14ac29984c90662066409b9287012e005438b90ed207a260c4aa4137833a066c4668197126614ac29e809307b625ca084c19b033a14ac29c810708e21cc454c806e81c701bc08180e301ca2372083c52b0a66132409482c700de0cc40cb819906560c8c0cd897513fa26e40788a9f053a041c08180e301ca2a1446e8abb04f1041e7858b9a80a314ac19585330646042447780510332067421882a516ae2fb402a8107187e0cf410b819715a604da152c199033a10c41a582a500a214e4295810708ee01bc0cb819903364a2c3e087e301e61fe2152c2a5020e06640ce843106962adc5a5434b941204241958323011a4732152c199033a10c4295832300a204243218539020e11dc0378331032e2fcc5ec8a8f069611bc56982a50d150d2e0838a0917b104260288107033a066423c843102120d2c5ec8a8f0996400c8a344cb88f201441a5810717b22a3c19e8199033a))) (q (ReplayFast.packedGroup 6 0x15540eb8ae5181e4944490c30f0cb1247e2198120923b452c26382d513d5246e573811b05a20cb248ccec70b3e280a48bc36f122b0fb41cd490b8742241e0a083a2920b0ecc0ce4903867a3c7478645e38876178a47ec3f10f3d23ee02a8cf291ef02d41068bbd05ad1a4e7fb8f628c97192c2408193060a03cc34948f1893623be1f6812091db0a4c7c048eb88da0e1a474ccb104da327a472ce0904da379a470c1e31b4d237e0f08c8091bb0a3c1488d9891b737c46fc844b1be9235672c826f1b55234e1358da2919b09b46ea48cb857a045201cc30f007123262aa8c1f207e143c09048c78a1e139c21984790242050458848c38a8e10823dac09b0a911e26147878783863d6c07f47698dc61c5454946058c0a3c6a399c733194e09bc63f473384da09ac64447118a2a0d641f586548d57108487d84248d17160421d805180a21082339c5350a4e0084238466b801202ea028c0512435196602891be8cab0144621464380a2488a319c051243d18a602889a88bc7014491845b580a218a22d6c0512449169602892428b3f0144910459d80a23b022cdc051243914f602892568a730144536453380a2480a295c051238914a60289154899701448b044a980a2463223cc051230511be0289056888301448b9441b80a241621d7c05113590d8e02883ae8697014487a433780a2411a19ac0511f950cce028905a86630144807422380a2088a196c0511fa10cae0288aa0864b01445bb432380a22aa2180c05116690ab60288af6853b01447ac428180a2318a13fc0511ead09760288c5e847f0144254422d80a23c820d7c051166506760288f228073014401c419b80a20cca0ccc0510649065e028828082cb014413f414180a208fa097c0511f4504a60288164824301440a0411b80a2046a084c0510a86490c2f282ab05721692071c0510a860e1c287903f084229bc8504099875a0e82040c05100420e0491083a480df192c180878680c301e4128405d81b21af4355405180c201440ce8199002a10c4040819700de017429e852b0a72037c19b84a101320cf433486e9029e0b1c10f8b97206e2ffa037c1090332067403080150102087c037812102520a3c0718b8f04d62fda094c199033a0184218926d00ba19a4374810900de420c131844d058e296404c40e380a206640ce806108620054040805d032e0a1412d80e3013209742508bf10406054a090c199033a01842188015010249b402e86690dd20424198821f207a01bc0cb819b1586098486382c714b23eba084c199033a0184218926d002a020410f820f00ba2e6c3b48c04820f238c1c1408d834e1ccc526406180c214f4299808d0775038e1af852b07fe14e4238806f089a017419e86690dd2065c0cc819b1556420c130891f01d22e5a046c06f01c6017419e86690dd21b6c03083a700a206740cb819911fa02341638129029e1284003809b1f7a041c105820f0bc623847968abb1839023602888fd00de038c02e833d021202348ce8c1c811b0234071410980c2014447e806f01c6017419e86690dd20e9c084809702423d8c62b412180a223f4037927500ba41a2084c051253a23f4037805d067a000c38486690ebe1ba429c8197033214cc084844d020e12840a883a5000e026c1de844106c60e241ad410998b6314c3118edf04c215ac6028265041e29c2071c0610a7a14cc1dd8051032e066404c84a102a2037c003810900c20e9c02e811f033a066c09086330e62410c59680e316ea030c3d3865d0f1a453433d820f180a00c40ee9250824301440cb8199013212840a8815300ba14ac191833f0cd2000c374871d02420e94116864500a2037c00382c70a7214ac198826304c20a14132812f08860dac2398403084e0d6c2a2854b200d04be0cd819d0e62001c1988335035e15545728bf1025e080410181b8845b065c0cc8051013212840a982c700ba01bc295819d0a7a46744ce8c148243065c0cc80510132128416a81528213014408488fd169904265a68051169e0cfc037805d032e066408480991696128433481530dd20b1c7b1826116762d5c135826f0aa22d141168b5282132d3c046c33f00de017477b406180a206740cb8199011a2b4c94d8061013212840a9927d0746042400480b9016e080c14e4061833a065c0468ad300c20174037833d06be0424250810707b23072084c05124fa0e8c156410780de113402e8fae811b0184028805d00de023416a9179025231142508faf089a0262046c05100ba01bc0cb8199011a0264250815307460b1c93686690dd209848ce8f6324ee306462680978a9647d2046c05100ba01bc0cb8199067a000c38e808d094205441d180070136311446a835c811b0d7c295853d21de01bc622844d020d0186028805d032e066447e80df24fa053c25082c701320cf433486e9172e098493b826b08761d445ff405d832e0664028808d02a20174464812100120e8c75f809680bb14ac0288197033202340a880df0a720484238800902a601bc0ce8109016e080c94d832b065a018402e805b133603d44cc432b8212065c0cc8051011a0544004819d016e08dc19583b30452054c1638f3a80c30cb42958051032e0664046815101be14e4090847100de0674481819d032e0664468806111b50cb62958051032e0664046815101be14e4090847100de) (q (ReplayFast.packedGroup 6 0x404c4644b338c46298a283c0230aaa00445ac8395090e269c1c14487a0de2c62154c1e503490436243810c82131514084410f8552043a16ec2dd0a0d2cc619f916a80f7131403d4707867a1c1a4e2c2b313892cb621489a0878b14141e24081879e0202594c33f242d2c9619e8eec955b0044556496781be259a4cbc0df132d232601188c8929f10ec4a749a38022268a4b0c58712c12c8e00a92189643003c9244a31801e28c2308c2ed0c2126e62c289b8935713a44d54b1f8a3e471a58dc3fb008647ba583cff914e5275e0048007017e02e44eb8b071f192c5e512859e961f3adc5878366962712440904b1187f6035a4ebc00913ae3e72587ceaf0d4203f401781c08497092c78f4b0989d2143c1ce84c901be48f2396c46502411c963968724960f0fdc1ac48db91b62c1c738844d1cfd2c1e22784551cd92c061488e1095ef1cec2ae4af395e609ac1368dc095e746b46d44ae583322e220c5c5130616052c0c54ad98a2e46f2567c4bd07492b367d9864691c30a4c784449f893e07944704ac989d214340904a0b867e282a560ce4f1b7e39f473644b38a1e12cc1e38120957f1544235837e94c7298c1304abd84da084c3b9c7731dbd2aee5b1912e956f27ec558c4bb02412ab61cc811d0932012214ec19d075a0ec414e827f07492aae14d829902352aa6010855123092a8e260839e954309b45318ede946b28d4137826d19bd2a760048007134e0e1219dc0570675106e2a8858508d6152420d8313153a12b48db4a9d88d60f341e38551024223c424b83850012266254cc3f51e852a5e1c48a55105e262a32dc65b0e852a562c284249527147405a8938951f417419b835c95170064066891080c301843cf83fb06b12a16160811494eb1154081838d173a418a539c0230aaa075a536c0170a9e46e2534c62b0775073619e81cc94b3082c30d84f5121d1a2e1c49296815f152c345407b80f60b544bf800b02ae02bc18ac315161119366f5826f1b190f9e1f3864c91bf283c15147918f22418a24fc8df18fd0b1624f82c50bf1293673a90db1c0d28e60738a37a2be36b251ad12b1a1d18463088fd6945f0c942868015076e1952512c5270a6a11c2511cef90b321a743bb4a1f879600841c8838094370eb40904a19a45617d4219835a933b297c90c8ec707da267250bc33f0e85284611782fc940710ec9174099878e02623b8c77105f9038e2a280e293fb010443649eb85ce008c2aa90cb24aa27aa4fdc425084627de23389f5886e04824f6c05525051e5e1d883ad079a08fc2a8914f0241020e0418797010927ae812811a93d31d4408e89e587e60eea4f1c54d0b0210ec3a8811d0b56126c0cb49e181de05640aa49d98a86151c2d848eb8aa223aa4ebc3ed07f602e24e8c3c90741273e1c2925b0705234628e80b5218519862a5843b0b020d54330835a9183077460741958136002a0c9c193032a3654019867b0d2d1a461c48032831f064c0c88195031e036c460869111a11a7e33c869e939b07640db81d7039e06d24e5c2932459272637282608f0f0a543c349c585420c7413e49c38a6a3dea04fc0530186027c32e49b9800e00142a8846b084a10841c3903f0a1e139c8098120936348dc0c6459d85ce16724d7c5050902064c1f18361135b19b439184589357143c1f581209353092419783210559269e28a86549347153c51849a184de46ac7a9499d866e0d0425e83a293370a4c39ac00704be1bc437184270cf6472c1ad46f184be1bc48c94703802e153c39a81b504ca07748c98bd70d1f109c381417182e21a3c7b149998b0a108c21084ad08c604824cbc4c307660eb41d88433024226444cac51d14b526460ab815105d631624b3c4c30b5a259c4c8800b132a0d041b9841e932b0eb41d8835b0866048423383cd06fd26461d88005068a0e1423086288b9f0ae42e7871a92430fc409041d18bd23f9a01cc2b3041a00e410541cf839e0744490498f8aaa2b924c6c25501a926261488c308eab17a47a587550ac11e8e39387a2930b299c50783eb0601260e10990de9303054449c815492f33d042b049778522293a03dcfbb098a28cc16a807b02a925c6105820905a20b344b8408d842602324bac4c718c125ce727826d1d21058616d816092cf15142618967084925c6118811a92db43a42cb40e381c610924b5ce0b12d311ac6fe49678a8a130c321842292cb0e1c81f812e92c31304211495f87660e8a1ebc50f00120014356835706ba0fb42a283d712bb1084256816492b705c422a87050efe454a49bc319126d05860918160821b064c26f80e502192456247836b1229256600e82e3072a3ae2428c24b01b10c5e117863b10a221fc18b864092ab143c1ed48ed85ae0c2410448dd91ba23b46c7493d927a18c24a7c54b0b022f8a4a5c437128a251c1b583a32249251e1ab8355000e15142114945883a107c2a28b9092870d744c8835492831444264493f85a6046a2bdc2570af50f161b083c4927b0bdc60d49398616063249bc51f031124d61f9812080c30fdc0304925924a24d44a180f7127d24d607880f3144924964e4892501ea2712326c64d09b214042ff8eb29267172c58349318a960d52497c58508d21092496c51d181524ae17383090235182676b8f150f26098451485930c1124a62af85690e921d4a493c0170046) (ReplayFast.packedGroup 6 0x193604d8ec71646297c2add0b1092a13e61e8812088df026c76383b308220e8a19dc29121210aae21a8463083907c649d848b077a0b1c0b841db80122e2404d8007070623ac11f81211f120e7a051c76901f9026e05184f90a9e076c6f484f90146153c0f8854b008200242a1809b14aa1934887886b23323b7415582c71bc60a441068ded045211ac4f882fc83b7028c27c854b0a9e19340f884f90a9e076c05184f9221d076e19f8eed1dae0984163874b1e2a10a457081db0b321b9c3118e688137028c27c854f013637920f8c0a30a9e13e46c641ef872611841c241db867e15142a1826f085246648468b408147028c2a7809b09f20cec7208da916c6152c02085430012076c650810303de0a1452387c9170604520f7c1d924aa2a142bc895683b7026c27c854f01460cec7208b630a9601042a28543001207bc4358a471e360a14149876303b607c472982292426301a19dc4f90136028c2a78da916c6152c0208e51051e2a3476b8eed10d61b7c8b64143851e0a4c72440a38012150c2379175028613e42a78a55014625241de855b05562e7c5c3833b11ce205a2adc4f90a96153c72f8d6101be387c91c8b6488df152c2a784f91cb2028c004854314aa13e42a782ab1b550cee78d814309f2153c5cf80a30a86366c09981af067634da155c54b0a9e09bc020886b11a5050e051814305560cfc00388d30e861dc42c885930e76109c2ad91150cb50aae004854317120cfc2a585450a823c6c79287630dfa0a1414c846f0bf6101c22183871f6e0aaa37ec1d903b60774114878e88df13e419f854b0e861d6c2a785451db20b1c2378e670c0610142b3446f89421874310865b074e0e8c72c414389f20cfc051854b0a9e15142a18009028611bc73285410526473c78d8ed91e4a1bf4733446f8012150c2a780a302861e742374143867e110c1c38b59077a050c5be479d867e028c2a18009050a07640ee88d30e861dc42c88af688df13e42a7879d1b5e0cfc8b287650b22291a051c0090a86295405189dd22ea02644a483cd14820ef423791a11485291676b8a8c948713e42a5854f1c8e385c06f80411b4e391413784291501290627c854b0a9e35846a88d5901be0a3c69b8b611abd277627c854b0a9e390c72c908b051e0cfc8cc8daa814713e42a780090a862954051800100ae29048ba90951ab1028e051817913b9290627c854b0a9e390c5208e588147028c4eec4f90a9e00242a18a550a9627745208d6122ea3962520c54f0a96010427c8a4122ea34dc84a826f10d52906147854f0a96010427c8dab04de21ac8cc49dd8a9e152c02084f91c8e369c1378b711d91028e08f84f90a9e00242a18a550a9602245c380410146391c6d3826f13b9028e8b1822f0db6028c3c44a3f87660d5a51eca3d147e290c2c98a4a947f16442c78a44947b290451f858d14792e2e296849314ba13fa474c925129a07940f088e897130e4c8a74b8794a6061c28e838697070b04814482383ca463c506478f85fa1e3c4c544f989f2208a5bec1db226a051419082a096ef05e440b48d38a8600243a18a470e760a140ed81d9045207748ca82fc9047234c4118d0511a6078484e882296eb079454b4b6787720d5a411c8d30a9607844118b67067e1b1c2a58b67067e46046cb4b6796ce39f45b6cdcf01be368a5b3cddf01be383a411c1e10a9644444118b6d16ce0e246cb918f22912db62a5809b1c012d9e2a5854300120e142218b751c2a0a445b6868d16ce1b325bac46b1c1d2db68a4924716cf152c2a28ed70efe3bbc2e382c7059218e41058dd50c3e41fc30c4823a22207842a585450a86002473e9113051e1b6c36986d91d5e1a9439d8ed70efe2dd45b685b71dde0a8c16382c910460e1422180ff0b8e05e431c8b67082e187c6ea48238a9e0e540fd88231e352db65ba81e116da0e242af4b758a96459a5b6c6a50a96150c0048385088603fc0bc8b6708d6374a5b3c54b16ea3a725b1c54b0a9e026c5794a87876242ca373c5450dce28a2469cb6d09f3152c2a7809b16ee2d9c1368af3026606bc838822909f22d8c19f80011b9e2a1c06f88d302f2365a27cc54b077a25246e442f985f213e252aca551f820e0a5bcc24d0af12dde1358b678a9e152c0208bb110d62d9a5bac54b013645fc7484b6d8a962db46dc826d013636cc2a780410a8600245b887431dca3b9c16382a919020e541c183bd0cbe0bf25b6c54f0a9601045b6826b20ce2dc65b88fc110d52dc62a18009070629544354b6d84d6026c85b874d10d639ac2bb83ad16d70fbc1d04b6580ae2d9219dc22906752da60298f3896cf150c8e9433b8e82002417e833b077a0a141c181d907122daa0e5c229035d028e0e580a28d8f1b1c8a449c1938244f25b2d197035d2d8e0a181ae8ee30cfc2a180090e862b7c39d8443070a0e1c1c483bd0ee2157a5b0c33f23312d76864852f01b51bf6163877b0df92d5e00480cd15160c2c05b4b5395560cd24a4c54300120e0c2a18009070e0e9419283a092770e9447c8993091523d60f19000918b24ec46288f5005225225a8c32f064e089c5a7c8ed04152d362568120969709b41544b4988ca0dfa5a2c6450b06191a5a1c4950b490c461888188967f0fac56889a6967713a433a84ce95a314545684b3781fa3d6c0e14b35841a422419544e789ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe241cb882319691b9e21f84c1081204442628323067a393402c8e2f0dce3a2a3bcc33d1c9a38bc74580151a3a1b9e6de816f04e2056c02087ea887f044419f833d1d123a4421f8015002e347c6df8e4f04262c0c13886cf0d6e2de437384a1098e38c40b7815b1e621fac3f382c712e51b9e0888b7907f231042c18474887f0cf419f8e89087e0a74727443f867a0cfc74483f90222000421f86cf0d0a1de468f821316f211d42c186e7188238c42868b1708e22a8a5bcc33d067e2a1c7444b5f86ba0c941ad4aa386ae0e9c7628dbe933b0e5c0904779867a0cfc7448a5f076642cc0b2835706b21234835443f867a0cfc744843f14be0ecc1d190b30b83059458b8356887f0cf419f81110b823a421fcc43f07f211d22e0cd1f160636fa2b5c00701360d6a1fcc43f0a2e0fe4003809b081a11dc247835a87f310fc31c8111067a110c1d78e8b1d1a0fe42a1854f1fca39342e087791dce36f419e85e904e2408415481dd03c232d473588b500362de40eb43f9887e0ebc08885170ad63eec262848d086e04841fc8ad90c8e2c7c18e8b5e8ad70ebc21f81110a2e26742468409086e04841fc8aa3163e15aa1fcc33d1d1a3a2c00a83b706b20fe42fa870095470cf47178dbd087e34740b7815b0ff604c456c87ee933b0ebc19e8e2f0b0e36f40888e8b087e108c02884af1f6a0c8c00a8e4d1a3a05bc109827102b61fac3f3897385de2f1a2b5c33d1d1a3a2c246856a91df0cf47178dbd1a3a05bc316c15b0fc518ae50d8437154623bc1ac456b8bea2ee221fc5d51ee2153c2ea843f1ee2026c2b58111075e16d619f833d12e515ae2ea843f1ee2026c31c8111067e0cf41d78e910a9e393c2b58b4b034a32dc0f0801113de39b22b5c6c90d9a1d8c76b8cfb0ae110fe2ea85830b6e044419f833d1d1225ac2a4833d1d1636f42a78e4d04e2010473e886b176239aa1bac881110e163444241118a9615fc2a481110baa145c5664111822210fc2bf833f067a110c2f1854b087600547d385b514c2309c1ad83a7076e28bc247812108d2119c5b88dfd11c20a4c310862d06ea3d8c163861e86eb0cf47178dbd0dc61b84350875b23c203fc2b58cb502f2083c8c48d72822310fc2bf899d06ea185c21f843b0a9615fc4ce83750b5616cc15f850d13c60444173827886eb10ec315862d13ca0c8c3088374978f415410649e5929e2794330499d887e1304471c94f0b36198221fc33f067a238c744854b087e16d600a899c887f0cf419f88e30ede15fc68f8bc7179610fc2bf88e3067a0cfc744876f1a3e2f1c2da83a0973715b442b45b58afe05942da9190887f15fc471833d067e3a243b78d1f178e152c6df8bcb22f20d545cd8e31087e0cdc0ad816f07420fbc3fe4bcb867a0cfc7448a1b0a1a43fa5e3c33d067e152c2478491091a0d542d589d9023a0e9c31082651306393a471c57f11c614d42478491091a2f1c2a58fc90b5629a41aa4bc791c63f245e383770edd2f1e2468491091e15fc2a5811d0b560e94308820d11a6082a54dc9e701ba3e341908f5e91c7238c2a58bc7058e1454286846d0a4e0cfc19e84431f320e942aa82a316e2381c73a85771f520a4454d8692978f238c286906091c7152c4718f98978b084c0f085ec94370ec450d4bc382b61ff25dfc3a109660e8a5dcc5e910311006250840097670e841d183c715ed2e0e8f68b82975f18ec2f485f511792eae31d887e974f2e7441f4ba5a3c2371a4fec3552456449c1ae801507121d4403487d103ca2e923e8cca3197e32f413885e913f901a60348ca3197e1f4465e406980d22e9672c8de71cb625e62f481030fb901a65d280691c121f464bc902080d3040c5eb87d10f8a19ec3cf86c90f4e068c81080691a512e9619e896b1d46439c5eb48c598d2335468b822f11892e863f287f10ab21ffa41fc1030f4d1fce3f9806500ce20fa3f9c7f300d21f9a5cec33f1a4e32ec0618d7c9737143428a839e972f3e5c1aa4b93914a039c072887105e2200a5c8c63b02b6200a4bcc5e912f12e3e86a8a8c971b1f7c2ff87e0970718ec3f044ab89aa12aa5b8ce9f08ce3a325b2d00b09d20312481cadf15f2240a5b1d12f078640225b0d1e11e062d025a6c553137611ac27384208b5b130c2d64af7896e2d32576cac907492b5e14a87291e52171a56ac1e321552a06029805719b929fe5bf8f430652440253ec1e30abd14ce0f481eb023509de0f481eb0a9a14cc13b811a81fb2f5c08183891dc203f253cc1d121ee284a2c7c58f14f229f42c68a7e8b1f2a042c78ad4950316442c98aec8b1f163c56b4a7786b649741ac4a4ba21a2be47ee4a43a1ca00e24aec09b0a8a29041ea89f112ba108a520c09b0a8a2f124f8d0b1092a04824eec05719a11ac614a86b089cf008c273433985520ce457549ad83ca29da4abc09b001e27ba241c09b090525262eb8f83070d25060108fa68d7f037c1d7452188961e82241c46b01c5064600a83b706ad03260e3837f0042007406481fe82c3137c0c8848301d2148435f8160820f14d42938107144923ae021920e91cf01e477148d385ee41521b0c50506c211f44d6479d87ee035a3c7ca5f07921932238c48f08e11dc684f8b4a8ed332946af8d0d01ae030c3dd8ec88dcf45e42638f3c8b8717a477585c289db2d1c0a7815709da250236fc09b0665) (ReplayFast.packedGroup 6 0x542308467024210bc0c8483f807a208c1b9c37308ce118400a83910242186c34f4823804e00f4086833d1d1e3a3400a880f091e0e6c29783b7184e3f94745862f104513c619e8e8d021a3a3c7f28e8b0c4617a445d90bd0c5e13c427a89469047188c408c5e91175203e19e8dfd1d1a0434747803d1b7a4984081880f08ee14d424886550fba152c2f48e8a901f0434291850d0a2e19843ec87e10c5e17fc3ef47ab8c5e3a2c6de87798c461dce08187de8eaf0a4c2078dbc8d3f10dc530440fa3c21a7c5eb40f18f021a948f0403d867a0cfc744803d01e20dcc1b88cc907970cfc74f810d0eae3a82078c33f007a3a7c0868ea101e23a747f286230bd222ec31784f10c620474193877281e300f419f833d1d1207742a580f1101e49843d5851506f21de423987cf079614b4246840e8f570cfc6e38cbb1c0e040c74f833d1d12299c73a829505461f2a3bcc33f19760cf4744851506f21f3c3d581110ef1203e19f803d1d3e0cf4744810d1d4215540fd91ed1e8e1192078c54b067e0cf4744810d1d42110c28380f11ce91d5e8f684658c7622e2078c33f1d3e381c31d8ad6807b0cf419f8e890aa211b423280f1007a1d5c1ca80110f9d1d5e19e833f1d1211b423280f1007a381c2a88cbb1b8e498452a86728ac315f427a85ab0bce15843ab867d17ae371a3e7c54b090e19523d5c98d04aa005424380da8ef30cfc7038dc70d63498441f403d8a960cfc703833d1d12001400e8373004200f432a835919760fdc1db8ba71b8d03c619e833f1d1211b42a8810d1d423a7431180f10d62008c1bc801d004207fc6be832904920954318885b0f7e025444e46b1821a0cf419f8e890aa211943298ea11d3a188c52a88b5116e18bc318852f05e61ac4435477389ea18c4816832904011ac619e833f1d1210fc0868ea10c46164445b84f1113d03c619f8ea11d3a188c703833d1d120c7c1978327056a0b04318887d0fbe03c440d818d00423c0445b460d9f163f6412b8a72822300540088b9c821b043419f83f902f61834011855514aa044474e86b10a9e395c136804110d51ac60bd810d0c1a141c1fc833f021a32ec703817b0c1a008c2aa8a551b8e449c339c1030fb5186e04d800a8c1b183430d833f07f2043474f81111d3a3f942bb87008c370fe40868111067e3a740bd85510c35199e80c8a7c8c370cfc7b8854f149a395a306c10d067e0fe473a817b0a5e14d41c8860d045e35f40108479020d183619f810d07f205ec3068e070b061544221861b003a19cc65d8d7d11ea078c36d86d30dae1a9439d8a650aba15c42f386390bba0a145d2461b82f60fe40868391067e041c1de83eb1fb61bbc72b460d821a14d47c3450b916a20bc2ac888c895f05e4405410d82f611ac2c3810d0a5e12bc28584f509e2066c2fbc09b17c5142e30e8ad90c2d124e17c8093082f1ef42c687be85f320642c6881a856305e440887ab012a201a13dc98113220be449c901d0c3505ce1c8835b06aa00142fb410d82f6119c23585870222105c204810d0c8e0c7418f8173064609ea0b9c17b021a119c235864702220c7c4998321063a161c20b860d0812118409083f90af20e441918191044e0ac4249410d8222161c0bd846708d6105c0868619059e05ec230844302220fe4235840906463f94233812107220644285864f1ece131483982c70942199c002802300420d5c35883f702e5199e2628409022205ec230846702420c8c22183f908d63f941c881910a1641cc3278f6713260b1c25086670a860ddc2aa835507ee279c0b986b19c7638247518d7f0d6239da333c64f0722064458c8a5508f20fc40b98e3b1c122ddc6bf417382e60ac40b08203044e093c2f48ba114e6231471e815b1b95193e1c8801d163a40b42a185f787d62c62285c32f064e15e4113850b05620af415982bb13d6090c42385f71cb6390c6f38ad5194517de1098cf71a5642b468b450b864e0cbc1138579092739646948213108d0ac651e81610bd2396c1098d2a82c32284436859311750436088858702f6119c2358417098a11840908c3d0c6e0c74194832703120a84088817b08d611842fb861105f210241f085790722199c45a864f021a227c45c8817110621ac0b087fc821b193c44987cf1112203c3f888750a160ac4078810c82c3142c0b043f982f6044454383f90b0e119c23584c1082f310456c8bb487f32a1c0bd809907f205ec54386e7082e026421f8111091e1234249856b0e5a1dc400a8a3e8ee315dc19f80d7111a1f6c3dd802b198a17a4661472d803a3cda373c099004203141e791692102020428684c714be150c58e8a9a882f05ec5438417013215dc45a4629867e010451c886c887f11b43964417813212441fcc1210a1a18a20bdc3f9087e161c20b84af02f6185c27a850282f7105c21f8587095e14b429183f9067e0cf46de84371f76108c7178007013629841ae8dfd08ee347427a84f70b6e056c30d88030ff6200476a86c102f61f8a20bc43f0b0e0fe40888c41067a10fc2608409064639340888e8b082e13143bc86e7041e082c163826d0ee2098465a86e30dc227bc7578ee7227239aa373c43f09820cf42c3840902220c8c7268e8b07f21b9c7468fe50bd22284424890f0c3222ec16385930ee51b9e21f84c1067a1b9c68e84090646393423181990322)) (q (ReplayFast.packedGroup 6 0x203a01fc027007e00f4068843701f60e3c08e81ac871f009c068852f007a0e3c34f803f01f60084291836b07560d144a08a9a85f30be440943ab807a034421b80fb08d61d541b88389071e1a7c01f80210a5e009c0ee84430ea227f40fd8dab1b9633946e4866f0dda1b221c7c03f01f6009c2a781ad961a07ea07dc03d01a210dc2978523004e49840ee810d067a3a3c65a8dfd08ee0eac2c2879f1a3a03ec726866f0d9219ec0d6809b0a96108c745838f073642f4217c6230f7106b62c28437067a36f45eb83890ad60f7c1aa40fb87360472068c027007e00f40ee833f067a110c0d6842f196a37f407d80d1023a1d441c483b7075611a43ab8b7081a303ec01f833d007a009c0d6842f1bfa32d40868e8f24c2077472687ab067e0cf4068837281f70cf401e803f004e06b42178dfd196a49840ee810d088634744f48e4d0cde1b2433d86a10b22048432785e30a9636f40818bd7006203ec1c480c102ee0d541f580b88c9f0cf43d58e8e8b230cfc19e80d188d203445b8442f88ce008423c812116320e442aa811d03f506b60139261007e00f40ee810d088610ec317804308d627dc23c839114ce07ec7a388b7008a01a4067c6b11d4604345c18ea480d3188c75390ab1cf5011627f8e0880870cf40828dfc804f498401f8069004e0044247848d1715009e01f926100d200f4013843713ee04842348042804f009c01e833d0c9e37f4022804280d3004400c8397019e0122022c33d004e34740868e8f002200fc01e81dd008a393433782130d9e1a140348e8b0c4618b40d2c09b1d8501a62c28001067a152c6138051074e36f406f8ec51c5d011601e8585067a04347478027002207b42a78e6b0c5a18843118e8b051e06b455a4043867a009c21784770b22393433a8750804f00fc00c9261007a29740138043019a123c23b851522f900fe01e804508c201a44fb9261007e1cc41fb83f112b100fe022803d08c201a44fb839124c2043421d84370c5e069401f898d081e181c3b987870f7213fc0818fe50fba17a43118ea68f731f7c01588908f0f04346608623197e3f9440847738f7e1e9c27f81030c46330227fc6231c19103e6bf8cbd1a521ac406187a680d300f4022846708c2069401f81dd021a110c327898d09fe0e241c881210eaa48ac03484f524c2103c65e8d291b921ac43b987a6881f105c30387870ee633dc2078d2a8f0f32fc6488293171d1dce0618d811a96103e149840e882f105c3dc46079b9a33946428d3d0c46181a034c1a5008a13fc01e846708c20e440908755245600fc327838903ba04343a8926123da01a46e68dcb175e37223aac54b0b02195c27a84eb129d13fe0d28045007a00fc32784ff0eaa0d5408e846703f6302c5334755807a4984002856b023a04342a185450a960e0c2118fe503f642f436583ef0c191b2e45b87db0d6222d42c6889e8d63382465e81031b9113fe2b5811d0c9e0d6c1ab81fb0a8a0f7c53383eb09fd193e00883950c9e2c742b5835709fe15141ef4045834a00fc01e81dd067a3a3435886cb00221c2c3b98e8b09e23f942f48389008a22843ee875501ce36f23b9c54b184e0d6c33a8bda8e170cf40868e8f0c421c2a365c6b1067a00fc68e8d73021a3a3c0d2803d196a263406186cb0f7e1c2e3118e8b0a96160432b46cb8f72043419e86af0f5236f407480e50f661e9c15d8f7c8d6306942c8460781861efa2c8c33d021a3a3c01e843b1d16188c21b862f09e2124e19e8e8b1d1a48ac40841a5807e00f4086833d08d611a423189691d1e35cc68e8493087610dc0828e8b024218bc0088623072e16441ac8b3f07ee22743df8093012a069440d459183ba0cf42a78e4d042619bc5ad86ca89270cf401f803d08d634740868e8f08c6161424980110c0e3a2c32986230c5a026c2a784231c9a42f410988bb1146212c2c8824f044e0bbc437462d867a34742c2835d06b601446de83f30776037c27a84f71c5e056c4004607867a11ac68e8d7312d216142a58c2706b601441f983bb1b7a037c27b8e2f14a617de0bc862c89270cf401f803d08d634746b98969196a263406186b11b790e3e19e8e8f1d16188c3df90bd0c5e13d42fb8422807f00f4086833d007e11ac234846312d23a3c6b983731d16188c0138105075614bc317838e875704841cd8874871f228c0c88915163641f444e87bf092602540d2c31510b5041619e8cb51d1e3a2c311843724be18bc3b98dbc804f0cf401e846b021a3a3c234846306e63a2c311896900b2009c0d28409086e04843178dbd24c20f841db839711661f7c44c8891020a135c1c7870b0755069619e8e8f06e63a2c311858503ba194c34685430136153c2118e4d094242f445188bb0b2206943658f610c0e18e42ee8285217d1a3600a869f133a0d6a1b9c0150a9610ec613869f126a0d6a01fc03d067a208c1b9803f00863934217c33d1d1a07746fe80d1867a36f4149868c80871184233839510ea048406892610e6100fe411837303da003401e833d0886153c34f842f091e0e541cb8043007e05946b98e8d1cd604847d385191c5e37f40bc82b104521e1a217c11d1fb6123421d8409081a102c1db89fb09e10dce01e833d196a11842338373085d208e01e802710461184233883f085f21d409083b71fb607ec011842e90eb005421b8b66885f) (q (ReplayFast.packedGroup 6 0xcfc1f583bd076608fc7e0814901ae183408e8499087a18bc3dd85c11b0a10bc63a45c1867e170406187b90c4634ba2e0ccaf2342324a0a4c72d0ad6126412181490e6109ee1e783cd073a0fac1ef83b3047e286c50785b50b8209ec08e872d0c1b3f041bdc1fb00020cfc3b49121105d09ee1ef839d079a08fc50d85b5141e0f3c19f83bd04f6384c6c491a11d0109ee1e68a1b1f8217041a7800b06f610f41a683df073a08fc50783b107660f3c13d8f71030e05bc15182fe8bbb22f445485bf10f50bfe19f88af102e229c43c82ff0ff9172e5388c51234917061ef839d079a08fc50d85b5076200242b58797070a3f0424b843d0a8e17046208647063a0c3450245c1867e3aac3808ea88b6b10cc2d6c56b083d16463fc88030b721ffa2b0c981030d14de04d85488a53210454c889a89e32a6445c448d8a6e16aa239c623103510fe31d869287bf0eb41d881a302ca0c941d243cb8766037c4c842a183460c9415083b102ca0e92158c33d1c0238cc1588d768543068c24783cb07360d041928343068a043419f833d1d123a3c15084690b0a048434683df1b7a13dc27a8d1d0c5a037c3118e2f1d16056c2d587fb0b9617fc40142a1867a0d04192833f1d12043474783430e163a3421c858114061d5432b80df0c6a37f4717831d064e0bb414982c9054221ca21cc75d09250f2e0d1834106860d142478161163a0f2c0c7846708d6048427a87551432449c20c912702c2043421c878703ca078c1d589271cf20a8c6f985e9052621ea21cccbd03ca078c1d589271ced1066415883310621f142c686b08797068c1a08343163a123c1c48161021a0cfc1e5846d087e286c27a8cbb1d42381c20a88330ac2188c74e441583ca078c72b89271ce90f2e0d1836b064a0e9420a81a3074e0f2c3068ef3087110561d985770795068e0b0833f034612341a6859f069e13bc09089a7082a0ecc20c89f714ce10fc73a8e9f1c0e0a542bb850b1fc221e220cc33f067a3a24330846909e10de61bc850b1e8606d220ac1a309de0d341a789a70b3e0e941dd427f85da18d20d1c1a304fe15ac08e83a7082a299c20c8ffb0cea10e421185470a8a0e0c002865488730cfc72b8e75178a349a20cc27f082a299c0d1856b023a043419f8443002a0ee41ad843f0a8615142a58383003a10642118e571cea3a7c74e8e07224242aa20cc50d099211845644415834615ac19f833d1d12105400a835b0a8a152c21184f108c62b2220ac33d067e3a241dd8ffb07be10e42c284f0834709fc0d18aec86f30cfc19e84191c9d09fe08e8161067e0cf428a827f082a286c248847306f2393a239c515143612441d983a702c210641bcc37706f229542854419867e0cf468f82130a163d0c2f6883d0ab2212220ac27f0a2a04741d3833f067a395c744837706f210543e78dc7002a349c109826b21ba069a20ac27f067e0434750811d1cae14540b08e9d0c461054090862f092220cc4488559117510561d3833f0772349c10990df04e2371a13fc5150ad60474086827f076221d427484f709ea0f7c21c85450b0a19540088041224e0eac15d83e7053a084c69443e7842633921d5ce5d1bce328c72c87791b550aee15d86b1241a1f2215dc29d1b26305c6e5429d84e21fac489886684ff145409081a3892205840d182091fb2142a0d1cf430a150586086802702c2068c28a829d05be0aec1d983b1073a059413f856b0846151432a80110756093c113832704010eae1ce820b04122a4c124899116a2080215dc1610346145414e82df004e0aec247816515ee252a16fc48d13e90aee7ed8355205a07ec14e81a30a2a009c0b0818f02660f7214ec1a3004e058408683ed07d63f6c14e8947032240b42618b5113aa0ab214ec1a307d6009c0b084090745068e086802702c2068c247848d074a0a7452f84c30ad604741d0835100162d441568249038e07e2156c2ad04122ef41908226853b058401381a30a6a123c24683a5082a130c08e810d16be2464008854903f607245a88eb10559068e01381a3075a2bb20d1c3a1004d063e23084671436063c233846114360f1c1b589f715ee251a0c7c09915ee0e7a0b0c02703460a7404c83ab02c20e94265859f163a07ea0b0c3ab004e068c0b0836b06f2026421f879721620d520b0c1a3004e06b404c83ab06d6269c008829d03f606bc124820105760b0c193823524c2043428a8c5d079e0524239852d08f6123431a817506aa16bc3b887ff031e14a444788bd117622c40b087bd10da0b7c1f343ab8346009c0d68099053a04342a185450136152c8b4893d075614541bc836b18ba002c008835124c207ec0d78249203e080460183270bba089c3b888491176158c44b43ab845a132c00e81fa835b1b7c00a800b06f2297a0d1c027053a0cf419f8dff08ea009c0ee8e4f03460e3c0d68d1e871f440c1d9801514be17041d141ad867e0cf43378abd0d923a44757854b23ea444c73641a3867a0cfc7278475021a3a540ee82c704160834107822903461b2475781bf1cda48fc0e38097046a3a4449e86590c4616d4437406780ce1eea07dc6df1de1034606f85ac80cf019c3fe403f8546188c43e403d81361062013d261007a043419e8027007e14b429a848f091a118465a8dfd01a205fc498864e81a30cf4013803d007e118465a8463091e) (ReplayFast.packedGroup 6 0x21ba039c433228e296c19e807310861f9c41d884b11da438c41c80e70a96494a039c433074a12dc8a38a5b0292045410182e905ae0c7c190830b04fa089c08e8fa1181e0e6447580bd00e5045608a87ee8293152c4f185810b6604965a8903c822b2204443833d01ce2184871804104fa3e8415e83750f9a03946e040e781d2164c6e040b185e618d2039c68d0562049420b82f90126163a037c20f009a0f7c038914714b60eb41d9833d074a09741058f9309422bdc163847b086623b416c82eb21c601bc6718d251a1209ac433886f0fd6039431187c91a421274269406f867e0cf410882131caa38645fc8da902b63cc440087f70fd61acc35b86230c4a10b413386e50f2a1c84131806f0c1501c61d9833f067a347c08a80b1067e0cf40738dbf097e131c1d98d1f074e00042b4875f0d0a01cc0388c5d07660cf419f8d1f02be02c407384bf143611ec2638e95186e30cc02683df029214a41f2833f067a142439b863b0e4e115c4538a9910890526278884c81cf0cfc19e83b31a3e0e9c0008e311b7e031e3438ec481630e94026c3b3009a0f4428e851b0a4a13ec2918149073a0f7c19f833d016226440b780c71a3e35d46df8e3102b61f8c40187f902f205f407385fd02ea16dc2c885bf1fc21fb20bac33f067a0962073c15b0fc61fec09887ef10060cfc19e8e950c7609fc0ba40c787be0e740a4804d0a460ecc058851d132205bc1e8851b01562f0454a862f018e039c092413d84de0b2459940c7867a37146e189b51b8102c61d9804d07a2147428d852509f6148c0a4839d07be0cfc19e80b11aea031c5b98f931d2a3f04457827b116d031e19f833d1b7e347c04d8e3102de056c3f188030ff21fec0bc817d02621fbc06385fd027a0bb430786370a9207cc12cc45f0f4618f20f9c7f91006026c00385910b7e16843f685cf06b504f60ad87f91006185c0ba85830afe16442df8a490fd9031e19f833d1c62056c4018e950c763e4c0ba40b181360ecc02683d10a3a146c2918149073a0ef41ef833d079605bc055813d082631042a4862f016237146e08d3b018e11ca058c0b1067a0494073855303e605d46ed91a11c4905d60ad817483e733d48d08d1482eb0cfc3f188030ff620040be86c0824b0cf46bd8cd31aaa35dc0ad8623100102c619e80b11af60494669413d82de0cf42e9841d0c5e16140738d7b19a635e4092cd3b17223552073c33d0162348c6e18e350bee380a058c33d0162031c0738e37136a38ca073c33d02f233d45c88e04818f36440bc8d9e81630cf440e87e30c7619646e240ab8876160420e40a796fe096453f404d82920e741f583df074e0cfc19e83b30762286c2178d1f01ce01340538e4f063232dc00883990156006415b800b093215aa055c14907d60f72053c42f08f6153c00b8fa1014e0e6408e8379093207cc15b80d9031a2ab418e800902ea1582053c33f067a347c61b8c33196e0f7405580b11f8222d400588af114e22e43dd85010b72031c74984570bbe1c8c188866d027a136c3fe404d82920f7c1f5839d07660ec450d842f067e0cf40738d1f08f60e9c0268cb70632393c7d083dd01123f0445788a71172205c45a8501060a16e422b86c10e561bd445b80a70f4a288431e81250bfa1abc3fe4319842607942f6404d82920f7c1ce83b30762286c217833f067a347c0088399009a002c00c84d51bfd01361ef839d02920ecc1d88a1b085e013215bc0ab0162012208ac20f04260974727404d87620ecc2b5843d0099039e0a483b3067a0cfc1ef839d0762286c2178d1f01ce0c646ff8dbf132238c40b7815b0ff21f8c07980f702f21f043f68d75056e1e6408a45b582b636fa26acd751b7e2644718816f0bed129e19f833d03c2079473689b3196d0d460f19290863305241f583dd0632039c1ef839d02920ecc1d88a1b085e0cfc19e80b1163e2ea46ff800b06a2005c7f68ac081cf05241d983df073a0ec450d842f074e039c21e804d126e0f7c1f5839d02920ecc1d88a1b085e0cfc19e83a701ce36fc21e8e91009a0c64137814717522d1430e857715de21aa026c149067a0cfc7488dbf0932125421383df094e047c8d7804d0fae442c3e1869b01ee1ba4546404d867a0cfc0a491af0012001c1f583df020632dc02691fd08b1129e19e833f1b7e126468f8e3102de056c3e087f90fc603cc6ff40e78136001c19e833f085e11ec1de835b07120e64478849d196e039c6df4459914e03cc40b40e7867a0cfc68f84a7023e056c0b780e70fee1fe43fd87c109aa13f408184a50e4a1162253c33f067a46bc08187d70fb21f543ee84fd09aa129c39787210e4e10b41f4c5e908ad039e19e833f1a3e30dc6198e3102de056c3fb87f90ff61f0426a80e709fa040c22c87230cda0b2406383e9139110be2da8433073223c424e841f0ba6107406f85850b0218bc217468d867a338c6e08c831a76030c20b46599a4a056c71b442f82de0cf431f86930cb23a6c6928dc5085e38da32cc33d0cb21a3431d8cb90206370a349c33d0b8222f46e185e91b811a3619e8e031b2219be31d85c082930e741ef83cd029208fc2da8a1a8cb32e343ec464f851e1bc2316c63b0bba22b42de887e8b832e4c3f0442f82b616420a4c3cd07be052411f8a0e82930f340a48a1a84f717fc45c41498a5a09ec2fe83cf079a)))) (q (q (ReplayFast.packedGroup 6 0x382a063c4d3009a1ac40838031009a382c6f98c9103c617a44478831005647bc3de4071809a00c460f80710702134c55f837f018e045400280090a86151c2198a19084a045c4ed80c1013a1ac40838e0b1be632440f185e9045e21640378830820f041c0a4ccbf0206372a083c149102a0a8c083414982f203cc64c8e27111600bc855409d80621f4c3e18175013a1e9c0a487c6818300c40268d3d18e636046a589791afd01c660f804d00620e241f9834306820d141c98395024603040048387022e151c2a8841d0546276c0cb851100e209ec6b48d831a960a545d5427b854609ec13f8295101621dc07987ca84ff389c14984ae84f70a8c7068df305220c5a083c0f501e6202a038c031009a36047058cbf1cf2372c038810302e903060269227020a108420f89f30b0a14441518a190c5e15dc0538ea315723a9a053c62d1cf63a944bb8cc0808705d43d3403f89de247a018c03f07d60a84018804d00860d342778341086610ec23c89ab025e030400482bf014d030619e8e8b152a2b947468baf1d1d029e19e8d1d1b7a037c5448e2f02de2f0a021c03f07d60a84018804d067a010c05383d50a1e02ac13d8e8a814f013401f803107d60a84021834506860f4c1c98395032e11e4055841d09ea16142bb811714321b2a021c3eb0ad6107c210850f1356151c1ea802103dd00c6026833f067a3a240108043007e0fac0d183850aa23a7c2a183d31c0e00c40088b1d09de0cdc0908e9d0932125c2f482b700ef22a43ee806581e62062018c04d067e010c19e8e89007e0fac0d18a0f1cea381c01083850aa23a7c14a8dc7077a32ec0f1810318621b6c36b867d0d4a299401880f9018205dc38c80b68087013419f803f067a3a241f583a707260e5423c8cbb077213dc2bb8d270ffa010c0ee841480870e2454b892911fa01943dd403f809a00fc19f833d1d120084026833f067a3a24703804307120fcc1a18341072a0a8465d8c1f070e39d42a38551051e3a7c618853b12ee1b642f38e9d1dae3c9a021c04d067e0cf47448381020e0a8201fc04d007e01dc053834f069a13bc1a08433087609fc1db82bf15ca3b0c02142bf867a3a2c6de826f1bfa41e465a925f02061f2415ec453008109fe19e843b1d1636f413784271bfa30bc61580891a3a09fc15e80df082238bc0b7815b14461fd43fc87f10ff6141423e83e3078a136438742bd84de0af419e82bf051e0ba65008e6a857f09bc19e86f11d8632d213fc33d04fe37f215ec33d0b0a09fe74682930de2097c65a86e904221a6c77c8e2e814f013419e80771bfa00fc053856b09a604742108e8b1c9a151c2c2826d1d1a0a4c02090bf10be07740fe82a2824706642e940a7868a0fcc026833d00ee37f401f81231d1602ac91385e31b7a037c7fd80a7223a0e6c65a849d0ce5048e03b804d071200fc091833d0012006400f8421196a39ac2c289771d19048e1f9804d067a01dc6fe803f02460e6413d81971ff6144c36a427b809a0cf42c5841d0ba6161474786230871048e2c583f3009a0cf41cd8cb5093612746de826f02061f543ee87c90b1a2bbc3ef4077807e013450f8aa9004207cc60f838707120e4c1a18341068a0e5415185471282108420e811709d2065c0cc85130a22275c05c80bf00f201dc05380c104520ac413f812304f50ac62a380b10bf20c9c15f8fd48163151c4ec80b10b5509fe65e91511ced048e2c5922b217a0be40918e3d0c5a38fa13dcdb5190a23741a841238b161ff4091837511da172c173829d0755041627484ef083d00fe086804d067a00fc4b589691bfa383423382a107ea18fc232403f82c20434026803f155200842338461054214bc1db83f307ea0fdc53380a50c7e045c0828267887606462fa850a820b043422180b9017605dc11487891cf239ec3378db4807f041401f82a1020a0584026833d0a5e14d41db89e91c9a36f41088cb5022e079408187c4820b0584086804d069e0d0421d81050346006478c403f809a0cf40868e8f04ce0cfc0c8852308d2143433a8b7114063bc41498e8b0c5e007c01f4191821a013413f81a3032214d459d827a84ff0c94247827b8846161423b4267881a15ac12cc3f305410846008874483e700841c0417d8ada22e20bac7c301261f4a0a4c3f72181045600e838081930cfc19e850508ad01c647a81e31f5901be12480c8809b01341ef833f07660eb4037857700e20d041bf83810aa2007401083a501ae04940a48a1b0b4a144c25e8115117105261bf83a5024a15442928497159a0e04010801d0aee307c1bd850b04ba0864064889b173622e2092c43315ed039e062851313ae3b42039c53f0c6a0bcc538407180de0f7c02680c7072a01cc1d6833f0aee0ecc1d280710a22144c25e8f930f16410c45c88b7024a15443ac857d01ce36243118d84824b0cfc08ac0e501cf226c3dd8093102d03966c4863b1b0d031e1bf83810a864a32039ca1b047e0dfc1c08543000a26da038c4b7047e0dfc2b588c280df0ec41d683b3009a0e9c19e807114b6451c037816f074a3e4c25b8af7086601cc163820b029205d40638c5d1006170445f88a5093a039c08e812510e1031e19e81750002039440086011c6e031c69240e5867a05d432c81150c02438c13e88a3057a03943ef41759b8a0b246cf4115867a196430088a301d2) (q (ReplayFast.packedGroup 6 0xcfc01880651afa0cf4744806f16b215542a88e751d3e3c1c026833f067a0194744807100de0e5408a8b590062155473a8d7d045e0ef40c0406f80de0ee403b8107025207ec09fc54f08a504f662781fe82530774038804d067e00c40328d7d067a3a245078c1f071204a458d83bd0a3a157c3a987bb102e29940488572820f0194026833f1976041619e8e8901831054417409d8a9e0ea203bc09d0aed01be026833f00ca32ec018879d173a01bc03b825716fd01be026833f067a01940378e8880ef00c43ce8065009a01da04ec071009a0cfc19e80651d1200c41f583b707e60fd41fb811500ef2e743dd4071809a0cfc19e80651d1200c40b082a1076e0fdc0528cbb173a01be20a87ac80cb01c4032806f07e60a84083406f80de0194018804d00ee04340b0846b08c20a841db83f507ee029404e8d7f027a34a204ec52f0a9610ec158817280ef01bc032807101be0134913810500ee283c1a784330182027209eccbd026b030c3dd409d8016007408b809c8183037c2c28abf07d62ada04ece771d460a4415186b10f9501be0328071013a041c037409d82c20272037c58b00ca01c406f804d1ede041403b8427069e0d34219806f007e2adc25d892f0a8e2d641bf88df24be14740ab815113220b1c354807f0b960eac020826d1542253427f406f809a01c40328077069a0d3c50780df020a3dbc2c5803107d60edc1fa83f707022afc08a862f1432181c92f8773116e0a8c06084ff0a1607740378069026a1f4c04a87c6826b040c07a8cad197e0c5c660410781be04141f9834107262ac420f409d8b16019423582a107e60fd4083407781be041420f84210976151c2a28173024205fc4db4065809a0cf403b816100e2037c0328a031d160274026833d04ca09b46078e4c813b013419e8077021a3a3c03880df00ca280c745862302c200c46de808d084e108c2a2893d10de010422981370cea41344c0408d8b32298c3ba82c70d36278203bc04d067a01c406f806514063a2c6de826f083e109c7b78e8f0c46298c163820b209a0552032c04d00620cf46b9807101be0e9c0328e8b0a961604913843b145e01441918d1d1b7a0044726826b011a32d2032c04d067a01c42628e8f074e019419284090346047431183b71c9a3474136898280cb0194038833d009a037c03b84210b0a024e74682931bf901de2c58065009a0cf403884c51d1e12ec01886ad185e0cfc2138341007e36f41db826f217a347409a86230eea2244455889d0d36442c07780f502be26ba032c07101be013419e8077244e01947458585084236f4546826f0dc21cf409a4077809a0cf41928409034604741db8e4d1a3a084c4868dbc80cb013419e8e8d00e2131401886ad185e30ac06f92271d1601940bb813f168e024c6de8a8d04de1b8c37086a10e7a04d408e80771c9a010407c81010539024e038804d067a037c9138e8b097600c40cb849b0bd229442ee4065809a0cf403880df244e3a2c25d80310d5a35cc09e8093032e126c1cc849d013a17a40324093809a0cf403880df244e3a2c01886ad1ae636f4546826f0dc21cf409a811d084201042a2886510120d6c049801500221e743d94135809a0cf403884c5026a3a3a09ec04d067a37f209ac4271da501de19f811d00822194434886310ce0f8c215836080e3013419e807100ee05741a083431c5e00c46b980011b7a061474782c9026a3a2c2c080ab094213a426785131bfa05e48ac880d102a03d4308848d0f8504d6026833d00e201dc0ae83411c5e061474782c9006235cc000826f027a098437186e90dca1a8435b8f6121c2128420e85851bfa3a340bc8293233e04d20c2c15d0682096403b804d00620cf40388d730246174c25c89c30732127465a8dfd030e040c04e415d84b201dc026833d00e238bc0188d7309a63a2c6de815d0b5a109c1a6813d09de00fc74785871bfa05e413f851f030a187a13fc33d1d1636f413788ef057a20220aec07709a60964038804d04fe144c25c804d067a3a3c01886ad1d1638bc6b98c2f18560cfc6de90bd0c462244455889d10360f8c049817906c21efc0ae924f10010a5e208856a84ff13a401f856b1f350966038804d067a0edc68e83f707d6149c2978e2f006235cc6de816f02b61fd43d48093012a23bc7e987e880ef0134018833d00e235cc08680771d1e09640d1852f0a4e0edc1fb84cf13ca18bc74586230f7e22740498a53103501c60388259009a01c4235846702c204340d1852f07ea133c33081079fca142a03bc031009a0fac56881a280e300c4026807107d601dc4aa80c78b0a15441f589bb083a026c1a08a9c80ef013403883eb006201dc16283db0a4a045c08c8395065e0b045b7850a80ef01340388031018e352c605804d00623604292851d0a1e02ac2fa8d7f0bd201da063c04d00e20fac01880c700222d641ca87310486150c2aa829709a648cc1ed8a190a36041c151845904f7382c07b85dc818f01c40268031018e0e241a18341068a0db41b781410ba62e1c055922b020e1ac40ba8e0b1bba32446c98e0d01ee25dc13782c91be621b444289c513d505d603281498bd20522032c0651151041e3ee87c301ee05e471e85e91c7503de70585e91c11031e03883eb009a00c42698a0f07b624b4292851b0bea0a8c06387e10f961f0c3eb85bf01ee) (ReplayFast.packedGroup 6 0x2440528067006207dc016830f074208f404c860d043602120fbc067000a00540c5860d070d00b603a80010f620adc40f8091014a0cfc03381df005a00a442987c70726421a0efccaf03c2329203ac03100ea058415a8b1b04aa057c7ed81f680eb066c00e80750132035a03ac19b14be007435d800502ca00c41e3922900ea1abc083419b81f6062c42886bd026e16220c5c3c7163105f62a88023171203ec14c829b02ca019c01883a1074606740d782310132025c1e68ba903a6290c54181c5218621445558121014a0b6485885fb1ece142c1b5818b033605f445c419b867e208441587e501d228da0c5c8a10c521f720bec2af102e1eec45387db048a00a4325416580620e840b2803102fa00141b7835682fb0f1c0b283f900ce00c43a8815f01f618345078393177d059601883f907420e8c1e383cd096627c424b8577141e00c412c850a80cf00c414e806682bb0ca411e41558b0a266425b842282970054041406780620e841d184ad00ce05262a5843b173205941aa406780620e847e08066820f00c442388b70ac62252033c031033a019a04ac2c904c1019e19e804102b9000600080310296309c083809500ce094c11483a107462ef410489df02fa049491a815507e210c40a4886a82fb0d5c1ae83ed12b9055601880010296309c04a8067067a2bca0a5c1550296019c04a8253067a0576579886a82ab041c00080310a9610ec12b83548297005404a8229041205261778283065e089a09dce8b0a9616ca083c067012a0cf47268001045200c409d810700822e6461385e302c2005468e82130efa0a140ea8e6b051e0a444b5413b80ce025419e8e4d04d636f2083c25310d502f61f6812e812b02440188fdb0002019c1298229067a041c0bd8f6f02760fb41fd889b0f7605f404a8d73126e02f209dc067020e05ec2fe833d000200c400b8c2701223a2c6de8fdb0ea2125421b8253067e04840cc84fb04de225445388af10d6135c25285a70e5e22d4393847f07d1041e033833d000200c400b8c2701223a2c3a8843704a63a3c3178ab881830f2427c409180620672000c06700620cfc19e8e890122067400040918182019c19e833f1d1208a40188d7507420834287818b07ba0fc4048400180ce0cfc19e8e4f0452000400f80191cda32dc6ff81df0412083c7f4400180ce0cfc19e8e890062274472780c1094208a400081071cda083403b82c70b1202dc0bb814b1c6204ec35b913a820f019c19f833d1d1200c41d083d113a2393c06084a104a608a400080771a3e084c423820d177a16241638227016e0c841278177029626c4718828522b10306033833d067e055474440778c9a3bc2033c25300ce00c4060806f020e01dc1ac83551372099a03bc0c102ba161c2c28031020e019c1148389054201c41c8807702522e640378a73022e0a8c0a48fb10c81057601881070182094c033822907120a84038839100ee04a45cc806f14e62e541a484370242045c0ae842502a2037c15181490a3e2ef41069235061a19042fe82fe8293094c3ed88b504f60524358415d820e00c4060806f04a6231c2d2817d1135041e018806705420304038806f045229cc2a2809b0a9e152c0ae8391068e27ec210819b08d642f4915810682bb019c114825300620304037854b013615142a1850b0bea17ec23589bb057217945fa820c80e301bc00882e312b20e5400e804b04e6151404d83f100e20d5a060c2a104a6019c018815d01810a86018900b00620a7415081ad00ce08a4539819d074202642c480a50c190a86018900b02be094c033822914e60cfc417819d07420e8c10681cb01320824306818b0436036c04840c184a6019c19f80c11975072e6b581e318e9019e0e5806680d71fcc3db87a900d61eba048c2530f76024440b4067867e019c01082b7054200c40b0815f03f63f6c1c8838900ce008415b8229177a1d4400481dd04a601bc5cc84370c6e2b9415e822f1afe2ae46c142bd995a37cc6da855f21522f5a15bc1610062096214ec06f176509660af819d03f5019e018816102be07ec0ce803102c2057c0fd8fdb0722153c03382550f3e313c9314067806205840af8259001607ec0ee8229067e019c33583870aa20a74150ce75045e35f214ec0311fb60e242a78b99053a08bc6a58d8118e635fc1478a4e853b32b473c8e771b6a37cc137899a80cf00c40b0815f03f63f6c1c987510a9e094c19f836d00ce39d45cc8129086e037c2088e77179a05441988df3170e09fe0ba87da80cf08bc0188fdb06da0e4c1c8816104a6019c19881210a3a205c5e68d4b114e03cc3ed406780621d44129833f086e13cc38b8d2700ce225212cc01703f5094e2bc8253158d038e04d80e284af00c40c08b9902ca0e820d1c00701360d620c2c90b06b10606256894b073d05fe1c982e3003a40b42a1901282bf0b8c2a18b5882bb0b8c1ca82430a9614c4285415580620e8a0a8c5510b0a2a542ed800912c904a65cc839100de48ac2fd85511372161415c835d0bca10dc4b285a500122a52083c1170756106424f81e50fa101de018806f17660584233846b05be29cc09087510eaa27f47f28dcb1b92127c2f49010804f009c50781fa80e310dc4fb8ae5156e1aac1bf406f88660e4c2b5835506ae001453740659de63f6a026c9b909060d72018c071009a))) (q (ReplayFast.packedGroup 6 0x19c2938391143e2afc7ed8a0f06ae01342fd85a705720c7c197818d047a01ac472884e80cf00b4022858508d600c40378067013626ec084842080cf00b402289b908d600c4037835d06b204a403a4045806200a4016802700e201bc0338467008a27dc090875100d20d543aa89fd190a2dd46d54069806200b40378067008a27dc3a8846702420434014802700e2045c2a2809b0a9627ec06785f509d61e1c20c81e507550116033810d088602cc018802d00de00a40138071022e14bc1c88fdb14ce01a42a5804480d302cc1c88a6700623f6c2978067021a110c016806f0052009c038811706aa10ec022c0cf0c5e17d43c383ab008a0794034883280cf02cc018806707220e041bf80050a860d62033c031005a01bc5cc85f50166307c014802700e215dc0338091002e3f6c3a8854f026e303c614809d0712109c101824704ca0944151827d063e08f40108387001602e42a38411163e187c13d80a7197e39e43278dca812300c40168027005201c40378117173217d40598c1f0aee01041518091114e1f6c07a88788167009c018802d01ae2e64014806f00e2045c059894b09d610dc2fa8419044a0084071869f0ea2010429781d303320eac15d81e50fa20f9a06bc0b3006200b44a584eb0a5e01bc21b8029004e01c408b836b06aa152c2fa85770d9502ce018802d00de009c0a480b308ce0dac09083ef032102ce018802d029201bc23c8029004e01c408b85f5009a04840978a410a3a02cc4938b07008202443ed802902ea1ac2059c031005a01bc2fa8029004e01c408b8001054609ec0358017181e30a47b6827d063e08f442a87c701e6201a035c9250052010424f88e9129a09bc72c404d804e0e441f7850a804f01ac018802d02c2057c0fd802301c600a4013806f009a23244a2834920ea00b4209800a809b01ac018816102be07ec2aa8023009a2df40148c1f046e0892026c03102c2057c03581fb004600a40138391005a01bc5cc8653009a01d621b8074812300a447280f710d901d62a885850bb62d0c0a8406b80623f6c1c4816102be01ac0ee8029057a000480d406b80ea00c4016806f02c2057c5cc8fdb0a9e0e443a8843700d604845e686530052008c2aa81e9183e139c78083310a3a054420782e10c5e09fc022c02901ee011445d4075806205840af80170ea200b40378fdb0a9e0e4421b8fc500d7058412a8b1b0f3e11e460f813c805b00b403a80910af62c6c0354091806200a419f833d1d1205840af8fdb004d01ae014833f00620cf4744807502c2057c65d802d00021eec0888b9d010a01ac107821f1cea395c60f8a0d077a04ac364407580520cfc03a8cbb00520cfc048833d1d1200042bc8415049a207a048c029067e041203ac02d00520cfc19e8e89006225640af817f014a089428a892080d700a40008031067e0214107821f1e9a395a016c029067e00b419e8e89000200c42b983bd12b232ec0358233046e15e473a81e322a220bc1c48fdb03f501ae014833f067a3a2401680010ae60ef40108b8500cd00b6014833f067a3a2400080310eda3d240168067161a39d481380651cad019e0008856805b00a419f833d1d12000401882371cea06fc0ee8415204e32ec72b83951fb500a60358075005a080c0148067067a0cfc1238d1f00620e841d1819d0a1e2a0c7df822705ea024471884b50166001c008814f196e02d409a8d748167019c018906f024202cc04d8f91034502ce03a800b029e02cc86140918052019c19e833f00ea00c41d08a8300d6091c016819d044e0bd43fe85b51a3d01ae0338029067a0cfc0168d1f012201ac53580750062041c54183a080d700c4035409180ea00b40188fbf074101d60338029067a0cfc0168d1f000200c442b80651c9e084c41b8b6b1e8500b652f8075005a00041f7885680eb00a4033833d067e00b400a80010062297c0ce83bd07da2a0c72781a30dde002c2538e6d038e20ba016c031074600a4000802d14be15dc28783dd0166215a016c029006200b403b83dd14bd00b628783a0805300c48058031074200b4018809900ce0f34014800500460dbc2bb8fdb06ae07ec30690b10696125c285402980ea0f3401680290062026407280fb01ae15545f89255141e3fe41c981210122080419383a309d6415408340e58052263c06bc091005a026403380fb0c1901d601680290132019c0b081ad0602263c306402d806200444ac801d02be09cc0b0819b014900a6018809902ca00040168029002a0d943578577020e215c1878247200a03ea014c031005a0594033802901320cfc6638d891a66030c00080d70f623f643dd402d80220b8c00e861a805301d40b28067005a008c2aa818b01f6252406b8029038a249c7ec817d01ca1eea0bec33f02fa22e2072c33f03be030c07281cb1abd077e19f8d311a1a18ec0e5c1e5106900a601685550046062c07d80d700ea05944a4833f00ce000489a802910ba1ec4507885501ca05f4061871b1a6216e442c402d8062067403a802d061e08f4197829e805b019c000833f005200b42a18333013207ec06b881f0f62072c0ef80c303c63462014c07502ca0cfc033800102c206b42eb9245103e21743e3817d005200bc3d88b1110a505f631d8cc480eb15440be8075056e0294048802d035a019c01883a101321832016c075056e) (q (ReplayFast.packedGroup 6 0x4401e89ee820f040404b80908203386c04e84431c7a040471d86f90f061bac57d41019c7a386c04e8443011638bc71c85810876152c6d08105193200441ad838904d60402082c9ad14560ce2080d22d1bb903ce0008a46813b0244142809d020207b400d81d90aa603ca080c0010886022c7178c991e3a2baa04ec0910886022c7178e391c36027471d826d06723264008801b01e616142a987b50015027670d82850122110c0458e2f1c72178c2a5843b1b4209ac19c8c9900220d6c1c48ddd05260d9c71e86ff0aa6027207ed1491b4103ce71e82931bb902767738ae28123389c04e8e2701e6024470d854f011638bc00b8e390b0210ec19182a70e0a1c249038ddc8123078404840f783c6192207ac00112d903ce6ee828f1c4d029e86c8da08117000471c80a70aaa008c0798a0f16b203b40718389193238ec07a8e1b124e07740e88e3d0b0a022c8cd8da11bba0a14137873481eb32645a581e50d9219ec6d08bd71bb903ce05385551c72110c23580e51bba38f471d8293019d029e71380f50a86154471e8da1014e38ec07989a1164e3262053c0f50a8638e46d085511c7a389c053843b09a62c741c48c99131237740f191dd0db503d671c8e27014e2d6464c80ed1c7602fc2a780f3205e38f2079c29113121b6476b8a8d1b4102fe71380bf1c3503b62f180ab173207bc4d58386814f110c230846708d6377471e80ed0a860df41b8837701e638ec05390ab1c36078c00b8fdb193241ec1fb865481e7000471e8ddd052a10ec3aa837306aa048468183f7242a279c6ab40ed88d638f46ee844301ca38ec05390ab1c36078c2a78c990a92102c58e40e588d6119c230854b08761d540b9812081af00048f1409d9c7602746ee40cf971e3682064ce3b21b6377205fcda11cfa377205cd1eb165d02ce23c838081271a8c04940a7888611ac8568e3c813b000414791991b41024e8f08da081233bd46d0408d89d6133a045c585169901d6000844b142501c60008eec80df0e644ce406b811600ca034c1c10db619f435280fc80cf09ac480406589321254024404f8b0e0eec21d84330c663102026c183017d01162868b12806300047ae402f8a6a0462016c5850846190c54a402b80023b22014c0011f861a2c4c54027800218247764001809a009c19e8029005a00ac21d8e8b084e0004746802f0d9a1d2c570402f804e00a419e80311c9a00b402680451d1e05ec7b7802b034e00bc1078b55246900c60148027067a00b402680451d1e05ec7b78e2f005636f421b80310a9e114c68e816f02b601943fe404d804e0cf4014802d005610ec9058e8a808b00b40158437087617f43178027067a00a474586231b7a109c00080310b321dd43bb869b0da203bc0ac802f1c9a124c7ed402f804e0cf4014802d005610ec7458dbd0062069c581820f12fa3472015c02b004e00b4018817b0b0e108404d8b948057009c014833d00621d44726802b1d1609b40168e8f0c4600bc0228944805f00a419e80271d1609b474780011d1a110c017825f17021b8a017c027067a00a400080928057009c014833d00621d4472680011d1a00b44a785811732152c61385e3094204340b08355002a3a3c6de848f1a3a09ac10981a7121a1b341428291236a39ac16481d91c5e12c41584001804e00b40148001067a16140158443021a05844b48e8f005e39ac3c4828f02ee070c77e86d9058e0b2476b8e2f04be037c0a7815704ca1abc2048c0f1c9a09b409d402f8aa6009c014833d005600b4231846902c200c4017843b0bc60dcc3a881d91a3a36f4726828504262432017c029067a009c6de802700520cf4015810d1d1e3a2c311802d04de00bc1648e2f01be01342138409011901360168029004e0cf4015810d1d1e00bc1648e2f01be3a2c13786230b0a00c43a88423008b010485e886e805f009c19e80291d1609bc0868e8f0c4600c453184270ea2010443790b910c100ae0168585004e00a4018833d17323a2c6de802b013637f41748001051e0112015c02b006200b45cc8585004e00a419e8a95084210dc219812115ca169425d8e8f1c5e010c2a98e6b005e37f2022c1c3148a1b62021c5db1db61792017c00114ad00ae0168585005e00ac210402f8a6a149c013833d005236f401680310012068c06f83ed07f60e5c6fe811713ce061c65a8103008635ca015c42707c200c40168b99004e00a419e802b07da0e5c65a8045005e169c6078e4d15e60794410402f804e0cf40148031005a36f45cc8e8b0b6e30bc6158001005e39ac0f18651104e20c441688290db61b4c2f5850501921a6c7738723204219b472684e323f2303a022c38900520cf429a8dbd1d1600040ee8653005e39ac32886db0cfa2f5c6fe402f805a1614014833d0aa6178413782850de237f2015c02700520cf42138535006200b46de8b991d1616140008fdb1c9a09c4017802b03ba408436486cd1d5e3b5c8138e6b0aa6405c2f0402b804e00a419e80311fb63934000850b07fa00ac08080ed0d2e1a6475786cd204e0aa47358cb50022006c025402b80520cf40278cb503ca1eb4412802b0f8900be014833d084e3a2c2db85e70ca617ec29885a70572165c3e4886910c6208442f8777090200bc0f080f50dd6098417d810e804f00b40148001006201bc0138071008a11ac4dc8b99022e) (ReplayFast.packedGroup 6 0x912160c2c120010d2670c85551c2d0d1e1c4819a868738842a98e16867f083c19ec3a703150ce607e913a83fb01c40fe8148866705cc135908f00e107f676b89c6828b008c0fe8133046e04640a283210652093c16b820485f7008c17d4331852603ca17dc2fb056d02f601180bc86470a4c09a4319803e3bc218bc45504650c3e135830580e205d476b86d11eed0c060ba86d100e23b5c85d42ff850a04d217ec29304e50bee14280f285f30cdc2d542f596961b440ba42ef9d6e0582155c5850a5a149426782aa818f039423585851376108421982ef1fbd02f6072846b0b0a07bc1c2903f070e010c0cc80c7129602f2179c22f00610bbe288804285db14bc26742e981363dc216fc0fd22ad0b7613580f285b33c5459c91b4858b3c540bd42c181fa1b6a15fc16123e205ca000c00116d10af600085c28577000450842b980021b1a15bc0010df90ad60008f10855f000486642a98002196a152c00113d90a86000876a853f000488f429b800229b214cc0010e8d027e000809e8507000415241d18002074213fc001158909ee000860484e7000456142678002350212cc00122e1095e00083d884a700048d3424d8002424a123c0011fdd09160009214846700048e74203800246e20fbc001215d077e000919883a700047f941cb800241220e2c0012055070600082fc834f00044bd419b8002262a0c8c0010ec9062e0008fc2830f00043c2417f800219720bec0011d9d05ee0008f3882eb00043a6417380021d0a0b7c0011d690596000854082c3000478d40038002000a0a8c0010f1905260008aa6827b0004338413b80023b7209ac0011db104be00086dc8257109c33141298876198426983550a1a48ea08cc011003a2d641ca8711070504460008b1481cb039407640fd800219a2048c0011dc901d60008efe807b024403a81110aa6268c64c803d01fa38bc08c8e3b02520a146ee844d16c23682094c00101fa38bc04880750222154c4d18c99025207741c6898a8253000401e809100ea04442a989a3193203f471780170a9e04dc0ec820f1bba007c2268d5715b60e9c3c6821f1a0504660488097022338f407e8e2f007a01d400b844b0a9e240a087c9851fb503f604880750046005c01e83ff1009022e22780f080eb000470d809100ea154c776874d1dae1b440458e3b04da2d2c64c801b1eed022e048809700eb000470d8091007a38f407e8e3b0bd21d0c39d810f1c5e01d404582851932006c0888543160904460088e2f1c7a043401e410f800238f470d80fd1c7602442aa810f050a29e450981e508862d6464c410f8002024401185550df903f6000803d1c7a152c07e8e2f089615047a88aeb19320044481410d8896240a078c0f116f503f60008e1b007a0ffc2a580910a0e32640f2874d0da203f2085c695225d02fe0008a73131e08a41428afd239e0ef487c40a78852285c39e91c08123000405f80911c4e42d40144091800202fc2a7801703ba303c09b8265041e024471f810d0215024600080bf03ba303c132803d07fe02442a780a7020238bc6d085fd021a38ec21490651dda150456f80f509fa1d2c7a8847f0ab2166456e84d9077e45ba086c001012202fc2a780a703ba04dc1078c0f04ca389c01e83ff020238bc00b85b70b161d0c7e18b25148e1d6c1d38ed7037a0a2c2b38adb04c2181427082dc814f326408680a7017e32640868029041e29c44d48efa814f02fc0538136821b078c713410b9c7643a4084c0012056188c1d38b0b0b3104060088551072a007408041078aa2001c0048101870a121c2368654819f09b431340918002033c048854f007a389c71e809d1c5e2c7417184ef072a36845968e3b087a04042218115077a11e45088d568203033c048854f007a389c71e809d1c5e2c7421382910f36100c1328715181e3abc89840cf9c7a389c64c82910193078c033409d802e153c904809c814f083c014409d802e153c242868f1e19024e227829523c23d6c394408b889626b2033c001133d00f6033803d0116024c71385531345024e00080670a9e022c00791b91bb9022e71c803d0b0a019c045855311e5022e64c808b1c5e389c6d08ddd051e44fc7d58c30807b019c01e808b1c5e38e471e8093013a07b460782651bba0a4c22a89cb019e0e242698e3a813b019c2a78093001e38f40458e2f007a38e471382911bba115455a80cf1c76160421d84d3173223841cc8397024614fa049ce3d011638bc64c8ddd052629d46d04067811638bc71c8e1b012616140338cd91bba39f471385530f69019e0338011013a27bc713409d9c7200f470d92270191019e70d808b1c5e32640f2806719b245248848ddc80cf022c7178c99071a386c0f28e39012616142db803d17ba2f8421084271b4209ac8a4806706721b2436786cd0206042c75b867b0d361d2c9138add006a03bc71d850507ca116c27285988127386c0458e2f1c7a024c71d8ddd0526115486b4093807a022c7178e3909a636841c4826b13963772048ce3d1c36029c713403d812200f408085530126268c64c4093811638bc6ee809d08862bac0498704820302742218e3d0202033c71d41019c7a00f404e8091011638bc71c85810a9a005c21d8ab3023a49641c485b11bba0994916403d8122110c0458e2f1c72386c0808553020e38ec13683391932))))) (q (q (q (ReplayFast.packedGroup 6 0x15c1648282861b0c34130437f8886107a0cbc55108d616144dd841b084212dc1d0837f1f9e065a1facd5d1c860ad46f343ef852609fc07983ed84d636d21f1c30f1b250c4e6b482bf1ab909b606c832f04aa3d14121426984de391a0c6cda704da36e2076c18d16560c7429e40c7858e04d2021c5850aa2010c29b80c68087154423580ed0b0a037c4dd8421097610cc134804307222afc3228313063e17ea033c0671e6a03ca15ac2b522c5094e00b854f0b02309c21d80e500e626dc32b841d1f120ac20d3c1a707c6094a1f5c54d002e309c21d80e5023a26dc1f983e986e2048a1f3c1b724ca06e2139c2731ee60f8e13288c087b7069c0ee81b704ca094a120cbbd0481033e6c58c79019e358a1a3c927057b043c0ee834683df16142418548823318ec15e40d3804615540f78b59023200441ca84670136299c83d835307b6034c83b424b8b7a092c2ca43e19d06475c74243df8a9e172a1ecc4330c550ade01182b6820f026c08341298a9604a2058c54301610f5621d875483b715440ed43d381362a72027c3b3009d02f62aa80bc87970eb45cb407389ea01ca1e4c4c307950ed60029228873f255c625436d802a0db20c0c3b103010e3e2a88b88870f259c4ef4377813623fa1bac543151d0d3e14981d2869b09ac46642698242037c258841f09e626020f0c44313a5024e15f800d0126379a051c38d0335024e15f800d1cae36ac04d828f014639340498ca3163a0404213873f1cb5024e00481e300d2024c2a88e5a81470a3c15f800d1b561134051910d071215ac21392008183002400380c081471c1475b86a30145058e134816280f7037c03d41ad83c200c2085c44d021606b456f40c1818241e20d6c38903590cee1998dca867305d485b8d92861b3b5c03842bba11224fc59a42b982ee446a125c73d02e501ee03d8f6e83f3026c8d841ad884e15aa0bccf5115d504467a486eb0675036e0bc8a1c81af078417940a9a12e05d2024c05722ed003600684c112be035c00640478b0e13041a640418a2a0ddc1ee400d857e01040dd811101b606b4727800d02da3292006c0a90032033400680490712127402381dd033506b61c180db80820afc0dd811101b638746af8057057e010405a8de882230afc020807d1c3a0df4686407f898e45e48a5807f00f9035e2c384c1069d02d614780d68083044402091792296131c0d6807f85aa25fc51980b500fe054a0d6c1bb01b745e41da84c705aa25fc36190fd047902168bc897500fe28ca020c11107fe01dc04280411aa2036c1c28e1881b7036c088408582220ffc03b8041022206b40dd835f002a297c1d983a303f2065401284a1077a3cbc04241f9802a0504591408587fe0d7c1c7801506da1dbc1d983a3097a128452f83bd216601bc5918545010a2a446f041ad87fe01dc1d983a3002a0db43b784a101b638cc0f089c11b3d044603e81ad022201045e98bcf19fe235c710912f02e609340b78f510e760a145328d9b03f207041b4856f037a110c31c855d0bce177a0fcd12f1e4a17f41de83c1077e0e841d283a7075a0ec425084bd03160aa4090913d0cc6085426e847b1d6506b603e8041022206b470c815f00ea38820d6c07d008204446a8811319fd044603e8041035a3dd43cc8111057231f20d6c04100fa06b48ad8cee835b06b48ad8d44835b014c19c407da2f20ec403e41a1a2f2452c1e6823f07620fac263809b153a041c2b58547066e0c34620407d898e25fc51986c300f9044e029802a80fb234c48e404187fe01f40fc8113057e01041be8c6502db0e340f1819a808301f408982bf023e1e64008809b034205b41258f7120ba15dc1be8cdf02ca2c947928ed7035a01046878a3508523c144d2424b86fa3442089c07d057e0e0c68481131bc906b67b88583070e0e9c154818b0c42083c105820916aa0b1c19582610be22b2a0afc55122d101f615d835f057e06ec1cf8375002a0ecc52f876f07460ef42508f2f1e7e110c03e8d630b06021203ec057039601f206dc3b3002a06b404c824b02be0ca406d90c485770afc1cf8a5f077a047c84482bb0497110436f872d04950aee15d8d5a878b00ac1d5c05500ae333a1cfc2bf073e07dc667439f857e047c47d802a873b44bc1b1cf251ea2112c8524359874e3b120fcc11f00ed03060668064815302a41d083a5097a0d8a054c3d101820d8c859407980f207e2042c3a3097a0f7429a83f1008602147d9861304363c5a03bc0150766297c83783a3015201da03ecff50e3a0e2403e41a186b21484225829103421bac1318f2523fd0e1e1d184bd151d09ce1488272870b0f0c15d436ba3f62be4786404f875a13bc260804e86cb145c620424b8a6a14b400a83b31f3e0d920fcc24b0411012e1b5804a8227015412b404b94362efa024c0490096044c4d481f88583015c160435786ae12840954383818a12f41e7900b00421b9c11f8380829700541d9890b164502a6054814a86fb0154015437b851e09321bcc79900de068a162c2c514510ae60f082b886db0db41bac5430e3e00541d9890714bd0db62a1871f1d8e297c82e855a86d70f34567436180ae035a1acc0fd03410d562a384c106aa0e9481a8377079a12a21aac46122890d4647180aa869f0ebc1a6c503206a0ec4027856b0b361072186c647063a0c3437d434b8522) (ReplayFast.packedGroup 6 0x3fe1518e5b089a3974149835f08ea18ec1f58aa5058e13b2036c06d1aba122c16383eb1cb901b61e1895b1cb900de2008037001a10340368e611c8a38740f886151abd01b6206800d089a1e8435386eb00da050c7248e1701fe04b4131406d889a1e84206839d1c4201b400f81cb1ac504b684c812d0cc900de01b8400839b454c1b18780806f00dc0a181cd06b3398c7308e4508aa2dec0888782839b050c22687a11e921bac13182c7041a08a40e1839d1c9100de01b8e631cc2256c0f883c31abd00de22687a1006e0e7422687071ac500de375867f136608dc24581f1058e32a46d7826302060e34142803703ba48da0bec17d0896396a0becca31a160154150406d93663bc42078ca51a1a36b402a815b02fa1a0c0e68d5f0786030c03683d4839b015411b848b04120b1c10783590399103e1ce87131a211036042807c85eb015468542218766297c11082f48807100c6f444019bce10046f4440b80a63442204cd5900a6341a201cded11ae378a200c39d1bd90fde1d083a5097e286a1f6c00d1fda39121f5c455087d0fa66a38d6512b6358a1eac0c30b7605fa1b4c44b1efe0da2184c2c9061103c614980f0878b363409d8dea8773037c2618a02876b10a48e043b19b62388c1528d12870f36bc71082a51a210dfe6a8879919290dc65b18d46839b073420082a486ab01540bd430989460a92182c4c314b6277c1de899706fe0da217ed0e11ac10bd61d190530769085e1de83c314be085a158c6671861055621d854b07960552150c38d12dd0a0e1c68b6282d300541dc816881170a4c045427f859a4032134c26b1b6d063e1668204823b0074060800f072a153c08e8fdb09de09fa060c18f037600441ca801d0016068c2b5826909de0a541dd80c100f1063e0088395003a0004141800b013615ac0838507084e39e40c791e51be50a0e008801d00020a0c73a429f9c860a761998db484ff114c13f429580ca41ea136c011072a007421e907b07ee09b2141c61b0a0d09fe1dd82698a6a0fdc83d425384de36d20f7c6eb1e6502ce8ec8b011be900060008021016615440f741d383c631920e8c15b054103968e8817a81c73f3405fc09b08a502ce00080bf0166382c1bd80b300022c3473c80bf0001033e00991c8817f45a406880e2816701d400080e50166033c6fd81730e7a363c0e880bf1bed0746311826f1e95063e1f68e4282bb0a4c0798a2b032103962aa8ae8819f0a4c00080b301ca005c05f894101c600f409a82c9019d0396059829300022c340ae80bf81ca037c05f415d831a03ca059c07500022c3403d818f03a237640b281730d363b9c0598c8f1b1e462c6f183eb0a9e114c6fb82e11a2e09bc8f4815c816700043cc809b0165074614981d08167000401083950f322c7421b8433081a02ca0e8c587026a05bc16387490416069e106820f045209ec57a8566831b0634135826882bb005c08e89b707220fa2071c00100420f3c04c80e3018a03ec25b8a9a81cb152c072815d017e04a4003837101563e242014197841e1c0a0c7c001079e451a0aec00122d2000401083cf018a2d941d08355096e279c1fb8af708c210d41c08119893602c205ec28f03a5000600080bd053a04561d380d784ba083c0c540438412082c184815d11d9000600080bd01ae36042a8854f0085035e00080bd002e153c6a5829301ae04541018d6881af000405e8d4b0a9e161c03d845301ae00f46b48049034d035e39c80bc8003000405e854f01ae382c2a880439ee2010a06bc00101ae09fc6f940d7800202f42aa8927021e03940ee838903a23822000c001008602f42a7801701ae080c0ba8e790cfe1554493810f134607746e5838917ae32fa06bc001017a0a6c14980d7022a39ec08c8e76822b035c05e8017004604d406782c91f4e00f206bc04304a602f2000c0bd0a9e161c1f5807b05c2114c01e90750aa2015c00081a71cf1000614a8d171b6a39dc00082931489033e75281df1b9902f605e80d7070e063c14e819701c60ecc1d883ef069a100c08a821701720a440678d4e842f0f146a841159ade0a7c6ac40d7817a0c4c05e855501ca35fc0118555017a357469e8271060902f605e80d7022a065c13f82b51bd9045606b80bd0506396c2a8846b0086085c5ac803d1946078c16040e3853a063c04c801d00220e5408a80e306b60f3401f40d781ae02f2141c27f017902fe2a580e50876489c1ea8461056102f605f8283017a063c14e819707de392205ece431cb602f40214283817e0bd41c3818f053a0ecc1f7834d1c96385c1418de285eb02fc721855501ca034e6d58e5904de0bea05fc0bf01a60e1c0c7829d07de065c0fb8e2a81a702fc17e80431cf2010c2aa80e51d460bd40698cbe85fb102473c855108d603945ac82fc8813155405e8dcb04d60bea05fc0bf070e063c14e83b307620d341f785b708060a7e0388ed7053d0f86109818a853f0f846fd8dd9053e37da201c54b01ca10ec269839305610f862db8b3d07c238a21f7ca0f183e0f3411f434d808e2f0205fc3fd017e0fbc6f942fd995a0bd473b40bf80f6037c2aa802301ca3bc4011855507c602fc17e80531a590bf605f834d05f90ff60fb803c852b0a541b043fb84d634f21fcc30f1a7902fe19180bf02ea0b1c0ee86f2832f15442c28537032d09fe148827e8507)) (q (ReplayFast.packedGroup 6 0x1be013806f1c820dec6f2406f860e0db403740db872a2c7404c808081b3007404c8011072a03ec005856b0346026c14a826d01b229dc12a8499048500b62c0802c81430bd401e406f846e01bc120402d82220462013c027005a028403d8155007a036c8838d5c81b701ec0aa803d155e390c06d80551a16379c147895104360aec0be8161063e3abc7898a8a81b705545578e4304ae379a050c02700f6055401e8e5b0142426c6ae80db1bcd0286013807b02aa00f472d858706be379c22a8293039a36ac3da80a100aa342c2ab8de7046e122c5ab8a751945028612b80e5140e028472141cd82aa01ec01e8de7052611543cc8ca3054201546858015063202bc7218e59161e1b8c5468daa827b05dc09e4155875e11bc02341118876152c1a8854903020f2c0aa8111052d05366d881f1040102f647c8ad307e21e2a037c48b05a208dc104832f049e493491b402d804e02f40168e5d00de35740a6803d1ffa1b143748389012a04a446a414d9aba037c1c28b631c860e344d98ca280df01bc6f38e5d007a0b2455782471c8501be0138211155e05f2016c0bd00de009c078814d0b0a03c42db8217005a11bc0e6402d84720b242c2802d02aa1284118822684730b242c28553012e1ed401684a1078a01c412c879305f9085e6a88dd70786468470b834316c61ed41c689b31929053671191071ac901be05e8aaf004e03c40a68007013611bc037802b02ea01c410b8ccd0dd61d2c0ef826f04c20b1c105820f021207c6725828f1bdd05362c2808901e200b43cc84a103e20534164822702aa08c614c82471bd5089e14c80711c8e152c21d91b4829b0dfc6eb814d1c2d07c67258def1956053614781f081e3037c261802c817b02f40788e5d1cb6426c4ad8de681e30d7c01380d101e204661af854b087616041a88227030215ac1e587b5022312dc08c812081e303c408883e9029a441c710414d92b60532113c54b044d03c67348e231bde18546b240d18986296c4ef903507ba26541e440bd804e034405e8e5d1cb60a4418b8de6817b03c405e406f81360024003843b184e0d440c0856b07962c2425b806f153502f603a8e691c4202f46f642278876160450192270302152425b8477092202c210bcd0f00aa387a100c1df1ccd03c606f82ef0609034601380d11cba396c078803d05920fac6f340f1804e36ac1088ca31bce115407840d1819a392c72480d11c2e0b241f58de281a3296c6f183bd12b5033600f848b046e0c1c1048bbd01a20b5c18f832115e20c2c1008227019a2b4a0e6c147005505368838dd6828f0eac47d8cfe821b0b1c17f40a1877a05dc47c4037889a0732013c027006e028205dd06114b1028672b810b1bcd00de013809b006e028400683ed1fda042c6f140a18136001c05d818507660284686915d1abd028608580bb0136001c0c283b3014234340a381648143026c00380bb030a0e9c01b80a1013615f459282a90316058410787630412082c11482c71bde04342b840bb806e1e3c55780bb1a1a39140b2837b028f099c6ce40bba14e00dc050878f013615f43da8b2502c21d8c05d83a70552062c1078209041608a416385730ae20ef41d2814d021a12841d8410d8bfe0b6205dc00707420f441ba40a19b1a37bc0538dea806f026c0038037017601fc0c283b3014234340898d5e814300dc05d807f0142051a07bc29319f101fe3c7807e8177003404d80071c8a0434724407f80fe002411b848b041216245de80b701760b4c11383d113520c444d8403781ee00dc0508e611cc6357c1e1895a81433aec04d8007021a358a01bc35f01ee11d43c7803702860d641518143089a1e847a486eb04c60b1c10682290472070c3208e490142392a0a3c09b000e04346f640f78136001c07b81850766351c0898cf081ef1e3c2018037801208dc2458589016e19ac0a3830b11ed009e07b8037004e357c10b82b51c89085e6af89b30506329201bc0f7004e00dc10b909b222d085e118840d042e445a118c231222e0f0c1bd8d588463025c88b8111877a0f0c1d083a51aca35841d384a1022103de01380f7006d0886722800d1cad07c61c682b081ef03dc557837b1c8903de853844d0f32328c1c68aaf1c860a3c07b4027804e379a0becca302da390a07fcd0b061236aa013c037004e003407f800d1bc626cc646838d06e103fe5578de2804f37a401b802701fe351c1c28de282e308847784159863a0ca411e8bbc8263053c0988111053201c431183a7058e1e4c5e38bc8826332ac6b28d130262392a0a7cd611c8e343c6538131845e04b602983d482230a642ec81c481ff009c6f1879902da3232036c54b0afa17bc17c4027812e009c6eb8def1bd61d9c6c6402780da0f0c04b8def1bd61c1c22180ff094212fc62e8111058e009a088c9b3191a2abc2a9820d041608a411882352186083c5d1814f02362aac0ac85e50bbe1a242a282c30be633c40ec83f7122e2c8a07fc3a3076605946788053237501b65578d46806f100401b806d1cae396c22685fd052604b41e083bf213630045fe879901fe328c7218111161e1c2438e87830dc644341b48fdd080e17147b184890f1204c4255412d952228740b88131058e00f454882b9143903fe11b8799063225fc0be803c80db395c1af8475089a396c149806d054603fc92084d1153d) (q (ReplayFast.packedGroup 6 0xe8c4ef83d7024a0fc404140c18766297c1d1850f02f902f60898085017a0ccc90240bd81fa27fc671408b867a0612042c0850116008c2aa83f88127113c8a94085811602f4011811301263bc4011855500020794042819b1f920e2408389ce8127008c2aa8092817b03040118555061e321205ac2eb010d02ce137874e814b026c0a540a198721082049c30f19c902262e3877b02c1021618783011b9101fe1998dbc80db007c0068237041a0824163820f00d901de225844d19f901be227823280db05cc8fb813480d3062447c40658666003202ec38d1575012e4fc91e08087006c1a940218022161c21d8c270ad60e5c1cc8199024611a42ea837314d2185a006c027001a000402181551c9900761d7878f008d00360218021001a047400e8011072a020404c80fb0016012c02e80650ad500360138e4d004200440138043001a390400d800b013601fc0c283b302ea01f40a3800280430084034804300da01bc03b8ca31c86078c17940778056003402b84091c2e1b7c042406f862600346ac406d8aaa1dbc036873305f501b60ba806d039615543b7806d01a601bc059406d804615546ae81af00da08b2037c0230aaa452c0d084c722f203ec1f7879713220c545be4021808601a4586822100420e0c6518dab1c86024c778806f014200aa037c0890bfa047c4bf822900ee379a034c04300d2009c6508d5b00de393426380e480d3009c02180691c8200347264077851e040c77e81c3166e1b6c36c84490d4a3b5c07c816304bd01a60dd8237060e25fc1a48e4d09160b1c11b897f1b5201dc684805502b604f405e4043808601a405280270002356c013800100dd02960138043000239540348e190592029405a8e40814b009c0008e55059204d414289bd0aa6394c1498de480d3009c021800100d20292061c011015d01a6021821100d102960358e4c80d3009c02180011caa01a472080a51c320b2405ac2471bc9029600080271c9a000407880751ca501be0fb8e1880d700040684069808600040138ca100d2356c72a806b1c320b2402b817b1dae0254579843b0b02152c8da84a101ca3932035c0430002009c65080691ab6393400084c301c901a6013804300020334726404380de01ac08e8069016a030c0ac8043023a007404c80fb16a2415402e82ad0149030e26583c70aaa0e541e989b2816b0474040d1690a86036a035c06b00d2020472b8e5d007a357405a8daa810301ac03480811abe07dc70e40b580ae0b2425181cb12a605ec38e86e90d6a02d480a408180d201bc035808101860b240648043018a036469b8b291b19036606483091a0e333c0e982c081930b242518023035e132c07d8229077a15d40648c7f1a6e04b466f40c98ece0b242518309070e025c68740c380d201bc0358c951aa202cc0218e17041e08bc06183a1077a04b467f80c58dbe05c2061c3a70766054467f40b3804606bc26580fb04520ef40968cfe8103388c6b280b31c9607c41b0406b80de01a40618e5700d201bc061803d248201ac01080c501023bc40fd82c91946390c0f18a97030e041c72d40c580de01ac03480c301fe00f2061c3cf22d2031480590f30a8613340f983411d8e0d1407340b5818604e2035c06b00dd02062aa814480d72c34035406f80d2009c6d48e551c9e386403780b51c9a1d9c728854b0022128c164818507660202061c0e9012902d670c8e4d0f32393c25182c91b521e3c040c2a51a1101be0138da91caa393c0348e190ece3944650854b00de356c1848e4d1a122c8c52f80e5002a0502037c0271b52395472780691c320c2468480771c9901a6034806f023a007400880d9072a026400580810ad501be034802700de395204fc3b314be0e8c83784b5097e0de41ee406f804e36a46f2806f06f63902037c0111c9e27bc04d81730e7a01c41da877f1ca247d47298a2722a501ae7258cab03e20322034c06900de01ac72b8d5f0116391415a8de8811706bc265806d84520ef40e0406b80d201bc03583f5011601b464f8c6f18ca014c12b8c8c811703ec00a83b314be0e8c1b7835680db027c0ac8099011602d41de83cd0186128425a8fd7024201b409840b58aa20fdc1c98b488117022c7248d631bda102c05a408b8232053404581431b4e091466f414d9bc60d2c67841199a6e022c6a340c3879a0ef404c83a3074e08fc62c89810ad60cdc1548623029d027e6b28db11c9607c41228d130a723f24100406b8aaa008c05981191b56328c6ae8de70206022c72d809f1de2041c15b8389005605cc0b282850cf21a9403580f8813f35746858053018605fc33d80330712299c08383bd044a027c0bb814d0a1e13220a6c27f02ad04660118555013203ec0d7822d079a234408c84a1096a04841c981e1141d04661e680990746264411f83d28167008c2aa8d651cba32ac07d81af045a344c11483bd025901a6037811900d2395c722815f01660932034c11900de05340d18dab1946068c7218021039a15446f3828f03c601a20e6c1a31cb6022c6f341a380420f3c06283f709420e4c0f08380829b39741e7900b22d2057c1fb8f93029a150c2a38e69087a37bc22788e082332c34037c0271c9a009c650806f1ab6039425f817d023234220bec015225a297a08cc0270226356a072c3a3074a0e9c1d983bd1a12014c0a890a307a9) (ReplayFast.packedGroup 6 0x179c51d8e6e820301f400640e7a2f2131c8a582d512fe28cc4689142811302240568df28113378c03ec08901762abc03e40d18aa20c0a05dc089010a15440cf830301750216042829c804300843b7408581a202140aa8100810b034407381011cea02146568011018237cc0d2844d0e0e35a2060c011018237ca080c1fd04d603a48538d8e81cf0a740cf80450175008601080c281b316147dc40bb831a07f2044c19f00da0a740cf806d01ce036400080e9033e0ccc0fe8265031a363c8b2844f14160c8c1498191084e128416380890bce0e8c31c85af01763e4a073c19f00da03640738333073a36ca074c26903f9039e0fe826b1b66067c135818d005a36da06cc3331b7503461998db28197032c6a980531a01032e02a89dc814f0afc04ec0310019020606880ee806302b4018407585c62c74040826c806301d408880312422029a026c0af184e10ec34f80df076e04041ad403180620132033c0730b6501360268017014e15341018dfc809b03a40738147009a0e1400b80a70a9a080c6a5404d813a005c053854d0b161a040b0820300ce0154757874105160a1c01e8bbb176e05b406580d903ba06f45908109003230a40e0832b02360ef40264111802e029c2a682031c1504260fa827481d3005c053854d0b02309c21d835b07e63fec15386ff0e761d6c21d835b0712309c1d385810ac9029e05680170a9e029c07440f5819e313c13e82e715fd03be590800f0412082c3b0892b037100fe1d6803f022103a61018d9281a30cfc0ce40a7814e02b608a819c814f00c408480a701de02b40a380170a9e034402a842904de01c40ba90650e1a080c09d80f50e9607bc27e847f02321662068c0170a9e0f6c214826f01d205ec16f80d1058a1a6478a874b22162d042cc848109fa04664c3872508b903be13780a70a9e02b46938d1d0852046459691b11a55029e056814304de051c21480e9014e10a4137807120ca1c340ef813b0d321d2c223828b01de166417282cb130d051e14d8e06828709bc6938429013a0464695858300e241948a0813a815b02b40a191a3051e38220a1c143015b02b4084414580f60df401e4109802e153c1018e08815b02b403d803d06fa039e00b854f040633da056c0ad007a005c2a7826f000205d410186eb19ee025402a904f1d1d02b6137801701be002c038837b0e96383400b854f01ce0422018c21f0026468c056825b158e00c20a1c26f015b01c476b80ac828300041ad835d0cea0fcc7fd83bb21a2174a082c54f020904f606f803c827311a420e4131865e3db41f340d38026034a014c1dd005104be51284710ca904b67d090f0816f060c05b4125802e153c060411f98aa31641ae4119822634b2074c0e906a9044e31190eb00e104461ae835b0732286a065c1bf033600a42ae822b07160854065410784ca0c32082c047015e00d2080c0fb073500d62c38047006a258207fc43b015e309c1ad804707e60eec296839a81f7149424784cf015503e600b80ae81e3001c1d740e98d323be2073c20f0501000e0ba80490005039610c81b504920812024c0490079036e2e48618806305d40d8803081b3080c64840d3844606d2068c17f1d5e09ca060c16100e23c5475b8a4a816306dc0da8265041e0422054c5850221029600b83de813f000424340998a5e05a204bc6bf0341024604c81da811f1e3c052408b80020402041c677002901fe0368e4480fb067c00a406d80da0052022c5810a9610ec1a885490796060457b80b1093601142694077a25e11540bc40578aaa154c74940439dae2c9200ac07f002a009a01bc44d0896382a01ac43709820d341b283d8802b005401a808300ad00d600a8011003601fc01a80371afa002c03e80a519ad00de01b8035002a01fc00d804300ee0d4c0858d4a80ef335410983fb0291010e008801b06be027c0214037806a005403b8037015101f61098195011501de01a807f00ee00f40248a0880ef005403f80110036010e0ca8185074e0ccc1f08cca806b005403f8035008601f400d8353023e01dc1998cd880fb006c1a9801100ee44bc04d8f511e4a0dac03e8553067501f61e1911907c501de008835f013d010e00a803507fa00de00880430766026c0c24035806a00ac029833319cd00d601a801500fe00dc01580531366042c67b403780fe00ac029807d011e025c03b87a1216e336c675803719d9023e0158053146a07f201ac07f14120ccc5404015812200d402b8015077231cc03f858101be152c913843b0886041201ac015012201fc1998d3f1a7a025c06040158122005402b807f01be489c2218706802b01fc00a808f006a32ea047c08f006b00d4015408f8786445c6484015812201fc0158053002a00d60b28f510cfa00d200ac35f011e0054635408f82ca0ccc1b18097191500d60f2838d006a023c56e409181a603446bf80911a79034e09780d1197a0a0c03f40d1818a04bc03f835f22ba00541998ce8805b055401640cd80120eba064c0a51de1031683881fc812305d404886d1058e10147d2405780fe0d7c199802b00ae34d454080150079015e1af805700aa34f400a8cca81830e746a14085871a07940cd407f801a021403f83331a75020e06f89b280ff0214041807e817b152c21d8ec680df0a4c0374083817a021400ac0150766297c0528ef10182)))) (q (q (ReplayFast.packedGroup 6 0xe441c9809b000e048403081530076087410f811e8077026c00381b9040a00ec178823501a5018628e8519183d009608783910726026c0038f89004900760f58ae7013600240038237010614cc295801d043e0182041c21d031d01e603680a7011101d6027833880e72acc035c25d043a246a033c21d16a5013e053804f015a01b46f1404f814e01f2026c1ed0751011e33d8160808b023c03a40398b3a00e201fc0bb1c8100b608381b2803b08ec05b401588aa0aba008c00f019a007407880c90069003e00885fd0b02152c21d8001005a011400784d3244e02ac5ca834501be13a403e80fb001a00fc00a400f808e00b400780110bfa16042a5843b00fa00340398656808f00b421d80010ea2019a016c1bb002b003c2c0854b0002155c2a4400f8876152c00780df01f200342c0802d145a16cc13c903d05ce0052016c43b002217f400780df01f2003406c8bad0c220bdc00ac205045206b403e400f887600442fe80a9055604a42a58581005a11a41b98047145a16ac2d985cd0ba201341928015137a003c0068279207a01f417382050452013c0008dbd1cfa25a2027c5810a9610ec15387091e92409a00ac001002217f40548129055600b4234804d07e60e6c1a285810876152c1b980470b6628b42f1801521c609e4007c031001d013600885fd0a9610ec000894f05da250a023c0110bfa04a4023808d129d011e19284f513c900b600885fd0152152c21d85810bc6000491380ab172a001c5848f89009e013488e8015005a18d43088afe805b28b42d986f700f2114c81e8f4e80430e3464840118042004407c806c80230084008858108760004003856b184e00b4036803f87e6152c559839b13461ae42a9853f24b216aa016c43b0ad6037c02280110a5a03ea010c0a700220004739802d00850046053854b0bc6011c0358011184e00840218015802a1ae40f68ab30231008621d854b00220d6c1cb83990246178c000802108ee00fc28c85150da9011e21d8961017a011a035c5e300d6038c080406b8a96000407f801700cf01b4035404f81be2cec1bb403f818600442a5843b008e0502010c011015e15ac1cc854b072e013c01040198b0a0064008819506ba00fc25b813880ab01540e840518086019c723819d0766014419e407b874e067203bc0c70415019e1998db880a3083c0a3825d1c8d010e001800f1ce9000e0218e7700060a7a021cdb502e61cf40ba86eb04de02cc83284290b32098473c84a10c420b1c301905f1cf5000e001854b00f5000e001802a801f0a7c03b8e790b0a003c73d80170a9e36d403380431cee044c09d8427059204f40284043801e01dc73c85851b6a019c00b8e7b000239ac05780df007a010c04a40678a9e005c132826f1cee10ec0338c2680ef0a74721854f000239ac007801700ee39dc2c0843b184e01cc6f9845511c101de0008e6b001e39ec03b842704a6044a03bd12f1ea2188c00b835b06ba0e241d381c5041e06e41328367049603ca007c00f00ee01ee229829e80ef153c14f400f828a345a001cd1700a6000c03d8e7500ee32b400781a5023a0304735407b9a2e014c0018055007a000473580df1f8e32b41c6807b1cf603e46da8e771be62c940b2874b0cfa476c02540779a2e37cc038816f02ca1a643a4867d1b6a040c381820f0ad20e9c02f86911fb501ae03e8065804e390202ccc7500ee361a025c54f00950096464859f16bd000e6b480031a72005c032400380d600940018d6b00b235c450b873d076a34e2035c06b1ade03440018d6b02c23adc2a580711e2a359c5258d4880d701c43bf80591ae2000c6b580931a9101660808059120a334202cc05901ce032c015404b802e02c2017c4550526012a012cd7f004a005408a8d6c804b00c46b6854f004a36140008d771a9a00bc3c88d8b0b0a2802017c0311ada153c00b80011aee0e241c68b2318ee07b400d8083005d00966a6802500d604946bb406b80620d1c6b6402f805e1ae2012c0c50019000e03580251ade000c6b881750dd6354c1648f631a9101ae0358d68804b000c6b8802501be354c1648d391ad2059409d82671ada02f4668404f984e00fc57b8469015500960278001004a34e405089bf001902860508d6d009e31c40008d492246359a050c0011ace00b46b4404f802202bc6b6804f001a161469c80031ae201c43a581750da205947a886230002359c13890210226165421385590141013e00880af1ada16140018d710a9e014469c842704de044a020c137014a07241034003800600040278d728007010400a854f00823fb40278d810006013c02080a302ae0412051c0a30029055e02085e315e1028e0ee81ed014631ca001c04f1b02010400a810501a601ec0014105809e34f46bf826f0662352a027c1050083161c0ab809b02b21304281903505c20e94020804f083905660538d6882af029c1d78d68808b0554022410f821e01b20a8c3e7026209f40ff8c28829f004c10f8909010e2d748804105820a007400a410581e2241408240d380261534559827701a505360f68957073e003c0db8083056608dc91b414b817600320a4cae70285051e1098d1a82870cb4167893e8233239c882402fa20a408c01786bc822b0afc006409d86660272088ce29038a38b2084c1651e4a39c46f888db052606445988f7901e6) (q (ReplayFast.packedGroup 6 0xe00a800d0006014400080111e561d2c0258e870032010a001c011002a00340108029000600c46598e871b760074012816500e2099433e869b1dae1c0c130820f004d00c6068800e8007000400a800d0032000a017c0bb1c9100a600a800d0295004600a800d0002007404d8007089e0a4c59880510322004401780f315be179c163857f04ca109c2d7820b0a7e0d72010c00f0136011408e4009801202443cb819c8033003c00083ff012e038200ac06d001e155415e8018801f0034007800107fe007404d80210b6e2cc400a802900da01442bf8108805f0074000844f01362b7c213815c805300740148020802b008400a800d001e0074739806d00530094132833080430054006800f004239cc0148e9a80430084006800f00da00fa010c0711dae059434d867d001a003c00e809b001200941328261058e0084738802f146200ec65c87031b8500be04d80070a8e00c47aa86190c4216a476682a8804301c476b802504ca098416380f3050a0ba4010802f006318e432f827a805f160c00083ff0136001c30f85df0a1a04ba010c583025a168c06d4015802a0004036805900e23b5c0b2869b0cfa0084007801d004a01bc1328cb904c2370c0cb8026802b003400a806500e23b5c012826504c200f4013c00102e61d6c04d80070ad2159c1d3860302560d72012c09b000e018200ac00d01090046191801c801f00740858001800200361bd801c800300c403e8001001a0044007806d002a0084014806d003a0094149817500ae04d43538265058e0b2407b8027091631ea012c03702ca099c636401580da00541328024802b007404d8007036e077400a4025803a040c50481750d3a1bac50a80ea801f0044018807d00020034036801d01be026c0038035007206dc1328025001e040c1c6802f03262fbc0ba816501e619fc34e86eb1ea20a241468bd70066464c075826115d62b740f383e509be0b6c2288445063500e603681ed03ba007406f800f002b011c5f5400f993a00540078c9a806b0034014c05900d9006604d8009000e2732008c00d006201b406f8011003201646d24019806201f40008011003a00540078b6c802300c403e8001001a0064036801d00220a4c00a8029001e3752014c02704ca03ca00cc03100fa0004006801d05920fac008c06d004201646458165071a3d445b18add1b96350c1de893a801b01f40068a7b1b4e02fc1be8ce0801b00c403e8029001a010c000801101360064229837d18cd006604d80808023037c64b80df0136001c007805104de004402180351c5a00e4089802b084e00640654011801e0042014c03100fa00a405f800c8053003c028826f0002037c00e80291c2e01546834029801e0144137801d020600a40ba8a0902761a740264029801e037c0218155033a09741d3820f0221004604d80f48003037c000801d002236cc6cf8da900b2370c1a7833100823712008c029001e014406f80011c4a026c09d82c91ce60044021402980520032020c265004d00a602c8001001e008406f801d013600a4170804104de013a020ce971c660d3c74c402980b2003c003802101360104107804f04ca00a40db404f81be000400e817502ca03cc34e86eb0526098465c8e35020603f4026c12701d500e602b8e2a80630134027803900ce00c42a8805d003a026c0048007013a01fc045838f013e32bc08b810303f23a040358051027e054409886231a3203741938631023e233c491805b005501ae033804f007200c4068804c80cf013c074915b00390136027801d23b2013419980b91b6d0136006804f0136001c026826500c306e40db820f005100c672780311cd90176070804f1b6e00c45cf403980ba00e400e80e1051e018405c8b9e80c3007402e828f05ba00e4006405d807201fc02780e880af0cc400e4039809e00c401c8db6809f00740dd806d00b2013c02b84550072374202bc06d0042013c02e8060809f01b402c804f003a3a4c1918057058e07ac196405780da007404d8009000e06d40db826500760cc402b406180da06ec01c8c8680b30024003809b15ce01840dc8c1315ce154c5a9404f80da038449381eb00d500e604d8009000e013c01c8059037206dc0f480618aa6019a02cc553001203848128971007706a40ec81cf03ad00e60278021007200ec1428e9f197629d400e403b803a0d7c23a8059150a00ea02cc01d06be11d404d8007036e232c01dce9f052611544b18103197500e602780e1000e01cc07080e7007603840b280710e9601848dd8053001200740358ae700420c9c0f58039066a07542a9823700b101866978d3300d607ac025404f815a010a026c01d23b203ca01ec20f04b900e604d800700723c3a01dc90500d900de05f806c804f026c00381b9036e093c0f58142804b01b4010c09b009a053200ec02501c2007401b807d004e0094027800f00e205bc76b87491b2600f4704804304de04ec0108095058e151c02081a71c1900de0188078804b037c012804f1c0d009600e804f013601d40138031008605947a880210aa6114c01b814d15d63242010c9a300422d8c0cd91291a9500760278dfd00f200c4044804f124e0004070801d21960b34299401d823a249c00080e1003a00940f5855501360024003803b0a4602641128c1f01da054c0b5811e8077009449381eb021e) (ReplayFast.packedGroup 3 0x6c0118009188e001c00a805318d20a0c68e40159ae6028c09b4011801e0024008854312e2082c0f582c700590046007800900220c9c19a828500ed004600789710013003c0088237000206ac0044011801e087c0a68ae70af20874107800701aa0044029818b074e3f6c1a3838916c63472008ccd50316018c02f88d9002e153c08f400f800e010a000c0011ffd002e000800a801b007c62381ab043a2bc408d40098916043491b4007800e01ec080400781ae0402001c32d00d9000600a800d008600a40008009001d00060088015001a00bc00a80010136001c0128f2b04ca3b5c13082c701ca000c77d81a901dd))) (q (ReplayFast.packedGroup 2 0x200ac011000a003c003831f064e313c16b848b00910046002800f000e052418f81eb00120ea40a68049003e311c11b891104a2149c1f880688013003c193800515ce001c0998957029e0122002c00f15ce00246238011000a006c00a808702ce005c299925080330b1c1864017846a470a00ac011001e) (q (ReplayFast.packedGroup 1 0x2b9c0028011000204cc4ab80090006012410f8013016a2d3a000c00f0002004c1d480cf04ca002c0e38019249500060078015000a2b9c0038049001a) (ReplayFast.packedGroup 0 0x14e00ac080800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37383 : (runProg 6 (evenMask 217) (s37383,get4 s37383 0) p37383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h52 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u56 := (R u55 (R u54 (R u52 Z2841 52) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37383 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4183,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1041 u116 116),Z5301,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2105 u9 9),(R Z6371 u37 37),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3109,(R Z7367 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R Z294 u69 69),Z4527,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z5634 u56 56),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6751 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,Z7617,Z3372,Z3372⟩⟩,⟨⟨Z565,Z4840,Z565,Z565⟩,⟨(R u32 Z1579 32),(R Z5859 u56 56),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),Z6933,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3644⟩,⟨⟨Z748,Z5058,Z748,Z748⟩,⟨(R Z1813 u97 97),Z6168,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2927 113),(R Z7150 u37 37),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4263,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1129 85),Z5353,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2133 u97 97),Z6438,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3158,Z7409,Z3158,Z3158⟩⟩,⟨⟨(R Z323 u3 3),Z4663,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z5694 u56 56),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2295,Z6797,Z2295,Z2295⟩,⟨Z3424,(R Z7802 u37 37),Z3424,Z3424⟩⟩,⟨⟨Z620,Z4916,Z620,Z620⟩,⟨(R u96 Z1645 96),Z5974,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7006,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3710⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5116,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6226 u74 74),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2984,(R (R Z7194 u37 37) u74 74),Z2984,Z2984⟩,Z3881⟩⟩,⟨⟨⟨Z180,Z4339,Z180,Z180⟩,⟨(R u32 Z1209 32),Z5441,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2185 u74 74),Z6596,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3259 u119 119),Z7492,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z353,Z4733,Z353,Z353⟩,⟨(R u96 Z1456 96),Z5745,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2338,(R Z6862 u37 37),Z2338,Z2338⟩,Z3460⟩,⟨⟨Z650,Z4942,Z650,Z650⟩,⟨(R u98 Z1749 98),(R Z6040 u75 75),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7050 u74 74),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3764⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5189 u56 56),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u55 Z1994 55),(R Z6268 u75 75),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7262 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4051⟩⟩,⟨⟨⟨Z255,Z4427,Z255,Z255⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z5573 u56 56),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2217,Z6708,Z2217,Z2217⟩,⟨Z3321,Z7550,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4774,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1532 32),Z5827,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),(R Z6904 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3553⟩,⟨⟨Z694,Z4994,Z694,Z694⟩,⟨Z1770,(R Z6106 u75 75),Z1770,Z1770⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7092,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3817⟩,⟨⟨(R u52 Z993 52),Z5248,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z2030,(R Z6319 u37 37),Z2030,Z2030⟩,⟨Z3049,(R Z7305 u75 75),Z3049,Z3049⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4203,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z5307 u56 56),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2110,Z6390,Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7374 u37 37) u75 75),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z300,Z4563,Z300,Z300⟩,⟨(R u25 Z1363 25),Z5645,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u48 Z2259 48),(R Z6761 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3382,(R Z7769 u37 37),Z3382,Z3382⟩⟩,⟨⟨Z574,Z4860,Z574,Z574⟩,⟨(R u96 Z1600 96),(R Z5869 u56 56),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6950,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3651⟩,⟨⟨(R Z773 u75 75),Z5064,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1818,(R Z6176 u74 74),Z1818,Z1818⟩,⟨(R Z2942 u89 89),Z7157,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3861⟩⟩,⟨⟨⟨Z158,Z4283,Z158,Z158⟩,⟨Z1148,Z5360,Z1148,Z1148⟩,⟨Z2146,Z6448,Z2146,Z2146⟩,⟨Z3181,Z7420,Z3181,Z3181⟩⟩,⟨⟨Z333,Z4683,Z333,Z333⟩,⟨(R u32 Z1419 32),(R Z5702 u56 56),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2318,Z6804,Z2318,Z2318⟩,⟨Z3432,Z7831,Z3432,Z3432⟩⟩,⟨⟨Z627,Z4926,Z627,Z627⟩,⟨(R u96 Z1649 96),(R Z5998 u37 37),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),(R Z7013 u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3722⟩,⟨⟨Z920,Z5125,Z920,Z920⟩,⟨(R u54 Z1940 54),(R Z6236 u75 75),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2991,(R Z7206 u74 74),Z2991,Z2991⟩,Z3979⟩⟩,⟨⟨⟨Z189,Z4359,Z189,Z189⟩,⟨(R u96 Z1232 96),(R Z5505 u56 56),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2202,(R Z6618 u37 37),Z2202,Z2202⟩,⟨Z3264,Z7499,Z3264,Z3264⟩⟩,⟨⟨Z374,Z4741,Z374,Z374⟩,⟨(R u25 Z1485 25),(R Z5764 u56 56),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2342,Z6882,Z2342,Z2342⟩,Z3489⟩,⟨⟨Z657,Z4969,Z657,Z657⟩,⟨(R u98 Z1753 98),Z6050,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7055 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3771⟩,⟨⟨Z969,Z5202,Z969,Z969⟩,⟨Z2007,(R Z6288 u75 75),Z2007,Z2007⟩,⟨Z3030,(R (R Z7269 u37 37) u74 74),Z3030,Z3030⟩,Z4071⟩⟩,⟨⟨⟨Z263,Z4447,Z263,Z263⟩,⟨(R u25 Z1313 25),(R Z5582 u56 56),(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2227,(R Z6723 u37 37),Z2227,Z2227⟩,⟨Z3325,Z7566,Z3325,Z3325⟩⟩,⟨⟨Z478,Z4779,Z478,Z478⟩,⟨(R u96 Z1547 96),(R Z5833 u56 56),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R Z6914 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3560⟩,⟨⟨Z706,Z4999,Z706,Z706⟩,⟨(R (R Z1791 u3 3) u51 51),Z6118,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56),(R Z7099 u37 37),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56)⟩,Z3823⟩,⟨⟨Z1016,Z5255,Z1016,Z1016⟩,⟨(R Z2053 u56 56),Z6338,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u52 Z3054 52),(R Z7313 u75 75),(R u52 Z3054 52),(R u52 Z3054 52)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4223,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u54 Z1111 54),Z5330,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z2116,Z6398,Z2116,Z2116⟩,⟨Z3141,(R Z7381 u75 75),Z3141,Z3141⟩⟩,⟨⟨Z308,Z4583,Z308,Z308⟩,⟨(R u25 Z1375 25),(R Z5659 u56 56),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2274 112),(R (R Z6771 u37 37) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3393,Z7779,Z3393,Z3393⟩⟩,⟨⟨Z591,(R Z4899 u56 56),Z591,Z591⟩,⟨(R u96 Z1604 96),Z5956,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z6957,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3691⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5072,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1845 98),(R Z6184 u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2962,(R (R Z7179 u74 74) u75 75),Z2962,Z2962⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4303,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1175 85),(R Z5393 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2162 u34 34),(R Z6572 u37 37),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3206 u118 118),Z7454,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z344,Z4699,Z344,Z344⟩,⟨(R u32 Z1432 32),(R Z5713 u56 56),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2328,Z6815,Z2328,Z2328⟩,Z3443⟩,⟨⟨Z634,Z4931,Z634,Z634⟩,⟨(R u96 Z1653 96),Z6018,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),Z7020,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3739⟩,⟨⟨(R Z930 u81 81),(R Z5144 u56 56),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u98 Z1955 98),(R Z6244 u75 75),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2996,(R Z7214 u74 74),Z2996,Z2996⟩,Z3995⟩⟩,⟨⟨⟨Z193,Z4375,Z193,Z193⟩,⟨(R u96 Z1241 96),Z5526,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2207,(R Z6628 u37 37),Z2207,Z2207⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7536,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z392,Z4751,Z392,Z392⟩,⟨(R u85 Z1506 85),(R Z5811 u56 56),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2346,Z6888,Z2346,Z2346⟩,Z3496⟩,⟨⟨(R Z666 u69 69),Z4981,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u98 Z1757 98),Z6076,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2615 113),Z7068,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3794⟩,⟨⟨Z980,Z5225,Z980,Z980⟩,⟨Z2018,Z6294,Z2018,Z2018⟩,⟨Z3035,(R Z7276 u74 74),Z3035,Z3035⟩,Z4087⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4467,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1327,(R Z5594 u56 56),Z1327,Z1327⟩,⟨(R Z2237 u75 75),Z6735,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3331,Z7603,Z3331,Z3331⟩⟩,⟨⟨Z518,Z4787,Z518,Z518⟩,⟨(R u96 Z1557 96),Z5845,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R Z6918 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3579⟩,⟨⟨(R Z720 u74 74),Z5030,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1799,(R Z6138 u37 37),Z1799,Z1799⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u56 56),Z7106,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u56 56),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u56 56)⟩,Z3842⟩,⟨⟨Z1023,Z5267,Z1023,Z1023⟩,⟨(R u112 Z2065 112),Z6344,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3082,(R Z7323 u75 75),Z3082,Z3082⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4243,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1122 85),Z5342,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2125,(R Z6418 u37 37),Z2125,Z2125⟩,⟨(R Z3153 u117 117),Z7402,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z315,Z4615,Z315,Z315⟩,⟨Z1395,Z5681,Z1395,Z1395⟩,⟨(R u112 Z2281 112),(R Z6785 u37 37),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3417,Z7795,Z3417,Z3417⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4906,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1608 96),(R Z5964 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),Z6964,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5090,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1859 98),(R (R Z6204 u37 37) u74 74),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7186 u74 74) u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3874⟩⟩,⟨⟨⟨Z173,Z4319,Z173,Z173⟩,⟨(R u85 Z1188 85),(R Z5413 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2168,Z6576,Z2168,Z2168⟩,⟨Z3211,(R Z7461 u37 37),Z3211,Z3211⟩⟩,⟨⟨(R Z348 u69 69),(R Z4719 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1446 96),Z5738,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2333,Z6854,Z2333,Z2333⟩,Z3451⟩,⟨⟨(R Z643 u9 9),Z4936,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1657 96),Z6032,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R Z7040 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3759⟩,⟨⟨(R Z934 u81 81),Z5178,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u98 Z1968 98),(R (R Z6262 u37 37) u75 75),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3005,(R Z7224 u74 74),Z3005,Z3005⟩,Z4023⟩⟩,⟨⟨⟨Z247,Z4411,Z247,Z247⟩,⟨(R u96 Z1247 96),(R Z5562 u56 56),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2211,Z6648,Z2211,Z2211⟩,⟨Z3317,(R Z7543 u37 37),Z3317,Z3317⟩⟩,⟨⟨Z403,(R Z4764 u56 56),Z403,Z403⟩,⟨Z1519,Z5823,Z1519,Z1519⟩,⟨(R u48 Z2351 48),Z6898,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3503⟩,⟨⟨Z671,Z4988,Z671,Z671⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6098,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u52 Z2648 52),Z7082,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3800⟩,⟨⟨(R Z986 u81 81),Z5240,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z2026 u119 119),Z6314,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3045,(R Z7294 u75 75),Z3045,Z3045⟩,Z4103⟩⟩,⟨⟨⟨Z289,(R Z4499 u56 56),Z289,Z289⟩,⟨(R (R Z1354 u74 74) u89 89),Z5625,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2241 u75 75),Z6746,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3351,(R Z7610 u37 37),Z3351,Z3351⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4822 u56 56),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5855,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R Z6925 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3616⟩,⟨⟨Z735,Z5046,Z735,Z735⟩,⟨Z1809,Z6158,Z1809,Z1809⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),Z7143,(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩,Z3850⟩,⟨⟨(R Z1037 u116 116),(R Z5288 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u112 Z2073 112),Z6365,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3103 u116 116),(R Z7330 u75 75),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4187,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u85 Z1070 85),Z5302,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6372 u37 37),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3115,(R Z7368 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R Z295 u69 69),(R Z4539 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1359 u74 74),Z5636,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2253 48),(R Z6755 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,Z7630,Z3375,Z3375⟩⟩,⟨⟨Z567,Z4843,Z567,Z567⟩,⟨(R u32 Z1580 32),Z5860,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z6938 u37 37),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3645⟩,⟨⟨Z764,Z5059,Z764,Z764⟩,⟨(R Z1814 u97 97),(R (R Z6170 u74 74) u75 75),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2930 113),(R Z7151 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4267,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z5355,Z1133,Z1133⟩,⟨(R Z2134 u97 97),Z6440,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u54 Z3163 54),Z7410,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z326 u3 3),Z4667,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5695,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2314,(R Z6798 u37 37),Z2314,Z2314⟩,⟨Z3427,(R Z7815 u37 37),Z3427,Z3427⟩⟩,⟨⟨Z621,Z4919,Z621,Z621⟩,⟨(R u96 Z1646 96),Z5978,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z7007,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3716⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5120,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6228 u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2985,(R Z7199 u74 74),Z2985,Z2985⟩,Z3883⟩⟩,⟨⟨⟨Z186,Z4343,Z186,Z186⟩,⟨(R u32 Z1215 32),Z5491,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,Z6600,Z2189,Z2189⟩,⟨Z3260,(R Z7493 u37 37),Z3260,Z3260⟩⟩,⟨⟨Z354,Z4734,Z354,Z354⟩,⟨(R u96 Z1457 96),Z5746,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2339,Z6866,Z2339,Z2339⟩,Z3465⟩,⟨⟨Z651,Z4946,Z651,Z651⟩,⟨(R u98 Z1750 98),Z6042,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2506 113),(R Z7051 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3765⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5195,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u55 Z1996 55),(R Z6282 u75 75),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7263 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4055⟩⟩,⟨⟨⟨Z256,Z4431,Z256,Z256⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5574,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2218,Z6712,Z2218,Z2218⟩,⟨Z3322,Z7551,Z3322,Z3322⟩⟩,⟨⟨Z471,Z4775,Z471,Z471⟩,⟨(R u32 Z1534 32),Z5830,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R Z6908 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3555⟩,⟨⟨Z695,Z4996,Z695,Z695⟩,⟨(R Z1787 u3 3),(R Z6108 u75 75),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u54 Z2754 54),Z7093,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3820⟩,⟨⟨(R u52 Z999 52),Z5250,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u48 Z2035 48),(R Z6320 u37 37),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3050,(R Z7307 u75 75),Z3050,Z3050⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4207,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z5308 u56 56),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2112,Z6392,Z2112,Z2112⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7375 u37 37) u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z302,Z4567,Z302,Z302⟩,⟨(R u25 Z1371 25),(R Z5648 u56 56),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2261 48),(R Z6762 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3384,(R Z7773 u37 37),Z3384,Z3384⟩⟩,⟨⟨Z580,Z4862,Z580,Z580⟩,⟨(R u96 Z1601 96),(R Z5870 u56 56),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R Z6951 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3654⟩,⟨⟨Z774,Z5067,Z774,Z774⟩,⟨(R u52 Z1826 52),(R Z6178 u74 74),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2946,Z7170,Z2946,Z2946⟩,Z3863⟩⟩,⟨⟨⟨Z159,Z4287,Z159,Z159⟩,⟨(R u55 Z1155 55),(R Z5369 u56 56),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2155,(R Z6569 u37 37),Z2155,Z2155⟩,⟨Z3190,Z7421,Z3190,Z3190⟩⟩,⟨⟨Z335,Z4687,Z335,Z335⟩,⟨(R u32 Z1420 32),(R Z5703 u56 56),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2319 u37 37),Z6805,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3433,Z7832,Z3433,Z3433⟩⟩,⟨⟨Z628,Z4927,Z628,Z628⟩,⟨(R u96 Z1650 96),(R Z6000 u37 37),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R Z7014 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3724⟩,⟨⟨Z921,Z5126,Z921,Z921⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z6238 u75 75),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2993,(R (R Z7207 u37 37) u74 74),Z2993,Z2993⟩,Z3983⟩⟩,⟨⟨⟨Z190,Z4363,Z190,Z190⟩,⟨(R u96 Z1235 96),Z5506,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2203,(R Z6620 u37 37),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7500,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z379,Z4745,Z379,Z379⟩,⟨(R Z1490 u21 21),(R Z5775 u56 56),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2343,(R Z6884 u74 74),Z2343,Z2343⟩,Z3491⟩,⟨⟨Z660,Z4971,Z660,Z660⟩,⟨(R u98 Z1754 98),Z6066,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7060 u37 37) u75 75),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3773⟩,⟨⟨Z971,Z5213,Z971,Z971⟩,⟨Z2010,(R Z6290 u75 75),Z2010,Z2010⟩,⟨Z3031,(R (R Z7270 u37 37) u74 74),Z3031,Z3031⟩,Z4075⟩⟩,⟨⟨⟨Z267,(R Z4455 u56 56),Z267,Z267⟩,⟨(R u25 Z1315 25),(R Z5583 u56 56),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2229,Z6724,Z2229,Z2229⟩,⟨Z3326,(R Z7597 u37 37),Z3326,Z3326⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4780 u56 56),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),(R Z5834 u56 56),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R Z6915 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3561⟩,⟨⟨Z707,Z5000,Z707,Z707⟩,⟨Z1796,Z6120,Z1796,Z1796⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7100,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3824⟩,⟨⟨Z1017,Z5256,Z1017,Z1017⟩,⟨(R u112 Z2058 112),Z6340,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u52 Z3066 52),(R Z7317 u75 75),(R u52 Z3066 52),(R u52 Z3066 52)⟩,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1114 54),Z5332,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2119,Z6400,Z2119,Z2119⟩,⟨Z3147,(R Z7382 u75 75),Z3147,Z3147⟩⟩,⟨⟨Z309,Z4587,Z309,Z309⟩,⟨(R u25 Z1376 25),Z5661,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u112 Z2275 112),(R Z6772 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3394,Z7780,Z3394,Z3394⟩⟩,⟨⟨Z611,(R Z4900 u56 56),Z611,Z611⟩,⟨(R u96 Z1605 96),Z5958,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),Z6958,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3697⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5075,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1846 98),(R Z6198 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2965,(R (R (R Z7180 u37 37) u74 74) u75 75),Z2965,Z2965⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4307,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1177 85),(R Z5399 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u98 Z2164 98),Z6573,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3207,Z7458,Z3207,Z3207⟩⟩,⟨⟨Z345,Z4703,Z345,Z345⟩,⟨(R u96 Z1440 96),Z5727,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2329,Z6816,Z2329,Z2329⟩,Z3445⟩,⟨⟨Z638,Z4932,Z638,Z638⟩,⟨(R u96 Z1654 96),Z6020,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),Z7021,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3741⟩,⟨⟨(R Z931 u81 81),Z5147,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 Z1957 98),(R Z6258 u75 75),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2997,(R Z7218 u74 74),Z2997,Z2997⟩,Z3999⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4383,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1242 96),Z5529,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2208,Z6642,Z2208,Z2208⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7537,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z398,Z4754,Z398,Z398⟩,⟨(R u85 Z1507 85),(R Z5813 u56 56),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2347,Z6892,Z2347,Z2347⟩,Z3498⟩,⟨⟨(R Z668 u69 69),Z4985,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u98 Z1758 98),Z6090,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2616 113),Z7069,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3795⟩,⟨⟨Z981,(R Z5231 u56 56),Z981,Z981⟩,⟨Z2021,Z6295,Z2021,Z2021⟩,⟨Z3041,(R Z7290 u74 74),Z3041,Z3041⟩,Z4091⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4471,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1333,Z5601,Z1333,Z1333⟩,⟨(R Z2238 u75 75),(R Z6740 u37 37),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3333,Z7604,Z3333,Z3333⟩⟩,⟨⟨Z519,Z4814,Z519,Z519⟩,⟨(R u96 Z1558 96),(R Z5848 u56 56),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R Z6919 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3595⟩,⟨⟨Z721,Z5031,Z721,Z721⟩,⟨Z1800,(R Z6140 u37 37),Z1800,Z1800⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u56 56),(R Z7137 u37 37),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u56 56),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u56 56)⟩,Z3847⟩,⟨⟨Z1027,Z5269,Z1027,Z1027⟩,⟨(R u112 Z2067 112),Z6346,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3088,(R (R Z7324 u37 37) u75 75),Z3088,Z3088⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4247,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1124 85),Z5344,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2128,(R Z6420 u37 37),Z2128,Z2128⟩,⟨(R Z3155 u117 117),(R Z7403 u37 37),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z316,(R Z4635 u56 56),Z316,Z316⟩,⟨Z1404,(R Z5683 u56 56),Z1404,Z1404⟩,⟨(R u112 Z2285 112),Z6790,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3418,Z7796,Z3418,Z3418⟩⟩,⟨⟨(R Z616 u75 75),Z4909,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1642 32),(R Z5966 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),Z6968,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5096,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1869 u116 116),(R Z6206 u74 74),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2975,(R Z7188 u74 74),Z2975,Z2975⟩,Z3875⟩⟩,⟨⟨⟨Z174,Z4327,Z174,Z174⟩,⟨Z1191,(R Z5414 u56 56),Z1191,Z1191⟩,⟨(R u98 Z2170 98),Z6590,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u55 Z3222 55),(R Z7465 u37 37),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z349 u69 69),Z4723,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1450 96),Z5741,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2334,(R Z6856 u37 37),Z2334,Z2334⟩,Z3452⟩,⟨⟨(R Z644 u9 9),Z4938,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1658 96),(R Z6034 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),(R Z7044 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3760⟩,⟨⟨Z936,(R Z5183 u56 56),Z936,Z936⟩,⟨(R Z1974 u118 118),(R (R Z6263 u37 37) u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3006,(R Z7225 u74 74),Z3006,Z3006⟩,(R Z4035 u56 56)⟩⟩,⟨⟨⟨Z249,Z4415,Z249,Z249⟩,⟨(R u25 Z1255 25),Z5563,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2212,Z6650,Z2212,Z2212⟩,⟨Z3318,(R Z7544 u37 37),Z3318,Z3318⟩⟩,⟨⟨Z404,Z4769,Z404,Z404⟩,⟨(R u32 Z1522 32),(R Z5824 u56 56),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),(R (R Z6901 u74 74) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3505⟩,⟨⟨Z676,Z4989,Z676,Z676⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6100,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56),Z7086,(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56),(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56)⟩,Z3810⟩,⟨⟨(R Z988 u81 81),Z5241,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z2027 u119 119),Z6316,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3046,(R Z7298 u75 75),Z3046,Z3046⟩,(R Z4107 u56 56)⟩⟩,⟨⟨⟨Z290,Z4503,Z290,Z290⟩,⟨(R Z1355 u89 89),(R Z5628 u56 56),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2242,Z6747,Z2242,Z2242⟩,⟨Z3352,(R Z7611 u37 37),Z3352,Z3352⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4828,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5856,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,(R Z6929 u75 75),Z2401,Z2401⟩,Z3619⟩,⟨⟨Z736,Z5049,Z736,Z736⟩,⟨Z1810,Z6160,Z1810,Z1810⟩,⟨(R (R Z2892 u116 116) u118 118),Z7144,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3852⟩,⟨⟨(R Z1038 u116 116),Z5293,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u112 Z2074 112),Z6366,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3104 u116 116),(R Z7331 u75 75),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4191,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z5303 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6374,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3121,(R Z7369 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R Z296 u69 69),Z4543,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1360,Z5638,Z1360,Z1360⟩,⟨(R u48 Z2254 48),(R (R Z6756 u37 37) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,Z7631,Z3378,Z3378⟩⟩,⟨⟨Z569,Z4846,Z569,Z569⟩,⟨(R u32 Z1582 32),(R Z5863 u56 56),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z6943,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3647⟩,⟨⟨(R Z771 u75 75),Z5061,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R Z1815 u97 97),(R (R Z6172 u74 74) u75 75),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2933 113),Z7155,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4275,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1138,Z5357,Z1138,Z1138⟩,⟨(R Z2135 u97 97),Z6442,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u54 Z3166 54),Z7414,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z331,Z4671,Z331,Z331⟩,⟨(R Z1411 u75 75),Z5697,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2316 u37 37),Z6799,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3428,(R Z7816 u37 37),Z3428,Z3428⟩⟩,⟨⟨Z622,Z4921,Z622,Z622⟩,⟨(R u96 Z1647 96),Z5994,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z7008,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3718⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5123 u56 56),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6230 u74 74),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2986,(R Z7200 u74 74),Z2986,Z2986⟩,Z3885⟩⟩,⟨⟨⟨Z187,Z4347,Z187,Z187⟩,⟨(R u32 Z1218 32),Z5492,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2198,(R Z6602 u37 37),Z2198,Z2198⟩,⟨(R Z3261 u119 119),Z7494,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z365,Z4737,Z365,Z365⟩,⟨(R u96 Z1458 96),(R Z5747 u56 56),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2340,Z6867,Z2340,Z2340⟩,Z3467⟩,⟨⟨Z654,(R Z4948 u56 56),Z654,Z654⟩,⟨(R u98 Z1751 98),Z6046,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2508 113),(R Z7053 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3767⟩,⟨⟨Z967,Z5196,Z967,Z967⟩,⟨(R Z1999 u37 37),(R Z6284 u75 75),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7264 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4059⟩⟩,⟨⟨⟨Z261,Z4439,Z261,Z261⟩,⟨Z1307,Z5576,Z1307,Z1307⟩,⟨Z2223,Z6717,Z2223,Z2223⟩,⟨Z3323,Z7564,Z3323,Z3323⟩⟩,⟨⟨Z472,Z4776,Z472,Z472⟩,⟨(R u32 Z1535 32),Z5831,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R (R Z6909 u37 37) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3557⟩,⟨⟨Z697,Z4997,Z697,Z697⟩,⟨(R (R Z1788 u3 3) u51 51),Z6110,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56),Z7094,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56)⟩,Z3821⟩,⟨⟨(R u52 Z1005 52),Z5252,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u48 Z2039 48),Z6322,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3051,(R Z7311 u75 75),Z3051,Z3051⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z5309 u56 56),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2113,Z6394,Z2113,Z2113⟩,⟨Z3134,(R (R Z7376 u37 37) u75 75),Z3134,Z3134⟩⟩,⟨⟨Z303,(R Z4575 u56 56),Z303,Z303⟩,⟨(R u25 Z1372 25),(R Z5649 u56 56),(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u112 Z2269 112),(R Z6765 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,(R Z7774 u37 37),Z3385,Z3385⟩⟩,⟨⟨Z588,Z4877,Z588,Z588⟩,⟨(R u96 Z1602 96),(R Z5871 u56 56),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),Z6952,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3674⟩,⟨⟨(R Z775 u75 75),Z5068,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u52 Z1828 52),(R Z6180 u74 74),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2958,(R (R Z7174 u74 74) u75 75),Z2958,Z2958⟩,Z3866⟩⟩,⟨⟨⟨Z160,Z4291,Z160,Z160⟩,⟨(R u55 Z1166 55),Z5376,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z2157 u34 34),(R Z6570 u37 37),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3191,Z7422,Z3191,Z3191⟩⟩,⟨⟨Z336,Z4691,Z336,Z336⟩,⟨(R u32 Z1426 32),(R Z5704 u56 56),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2326,(R Z6810 u37 37),Z2326,Z2326⟩,Z3434⟩,⟨⟨Z632,Z4928,Z632,Z632⟩,⟨(R u96 Z1651 96),Z6002,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R Z7015 u37 37),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3735⟩,⟨⟨Z922,Z5132,Z922,Z922⟩,⟨(R u98 Z1951 98),(R Z6240 u75 75),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2994,(R Z7208 u74 74),Z2994,Z2994⟩,Z3987⟩⟩,⟨⟨⟨Z191,Z4367,Z191,Z191⟩,⟨(R u96 Z1236 96),Z5513,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2204,(R Z6622 u37 37),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7531 u37 37),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z380,Z4746,Z380,Z380⟩,⟨(R u85 Z1500 85),(R Z5784 u56 56),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2344,(R Z6885 u75 75),Z2344,Z2344⟩,Z3493⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R u98 Z1755 98),(R Z6070 u37 37),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2557 113),(R Z7065 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3774⟩,⟨⟨Z972,Z5222,Z972,Z972⟩,⟨Z2014,(R Z6292 u75 75),Z2014,Z2014⟩,⟨Z3033,(R (R Z7271 u37 37) u74 74),Z3033,Z3033⟩,Z4079⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4459,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u25 Z1316 25),Z5585,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2232,Z6729,Z2232,Z2232⟩,⟨Z3327,Z7598,Z3327,Z3327⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4785,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),Z5835,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R Z6916 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3564⟩,⟨⟨(R Z718 u74 74),Z5001,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1797,Z6134,Z1797,Z1797⟩,⟨(R u55 Z2807 55),Z7104,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3825⟩,⟨⟨Z1018,Z5257,Z1018,Z1018⟩,⟨(R u112 Z2061 112),Z6342,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3075,(R Z7318 u75 75),Z3075,Z3075⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4231,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u54 Z1115 54),(R Z5336 u56 56),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z2121,Z6414,Z2121,Z2121⟩,⟨Z3150,(R Z7395 u75 75),Z3150,Z3150⟩⟩,⟨⟨Z310,(R Z4607 u56 56),Z310,Z310⟩,⟨Z1380,Z5666,Z1380,Z1380⟩,⟨(R u112 Z2279 112),Z6779,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3412,Z7781,Z3412,Z3412⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4904,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1606 96),Z5960,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),Z6962,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3699⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5078,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1848 98),(R Z6200 u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7181 u74 74) u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3871⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4311,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1185 85),(R Z5404 u56 56),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2165,Z6574,Z2165,Z2165⟩,⟨(R Z3208 u118 118),Z7459,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z346,(R Z4711 u56 56),Z346,Z346⟩,⟨(R u96 Z1444 96),Z5730,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2330,(R Z6848 u37 37),Z2330,Z2330⟩,Z3446⟩,⟨⟨(R Z639 u9 9),(R Z4933 u56 56),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1655 96),Z6024,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),(R Z7038 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3756⟩,⟨⟨(R Z932 u81 81),Z5148,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1959,(R Z6260 u75 75),Z1959,Z1959⟩,⟨Z2998,(R (R Z7219 u37 37) u74 74),Z2998,Z2998⟩,Z4011⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4399,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1244 96),Z5543,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,Z6644,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7538,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z400,Z4755,Z400,Z400⟩,⟨(R u85 Z1512 85),Z5820,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2349 48),(R Z6893 u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3500⟩,⟨⟨(R Z669 u69 69),Z4986,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6092,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2617 113),Z7073,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3797⟩,⟨⟨(R Z983 u81 81),Z5235,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z2024 u119 119),Z6298,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3042,(R Z7291 u74 74),Z3042,Z3042⟩,Z4095⟩⟩,⟨⟨⟨Z287,Z4475,Z287,Z287⟩,⟨Z1348,Z5603,Z1348,Z1348⟩,⟨(R Z2239 u75 75),Z6741,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3339,(R Z7605 u37 37),Z3339,Z3339⟩⟩,⟨⟨Z522,Z4816,Z522,Z522⟩,⟨(R u96 Z1559 96),(R Z5849 u56 56),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),(R Z6923 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3613⟩,⟨⟨(R Z723 u74 74),Z5042,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1801,Z6142,Z1801,Z1801⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7138,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3848⟩,⟨⟨Z1029,Z5271,Z1029,Z1029⟩,⟨(R u112 Z2070 112),Z6348,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3099 u116 116),(R Z7325 u75 75),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4159⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4251,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1126 85),Z5345,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2130 u97 97),Z6422,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3156 u117 117),Z7404,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z320,Z4643,Z320,Z320⟩,⟨(R (R Z1407 u75 75) u89 89),Z5684,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2286 112),Z6791,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3420,(R Z7800 u37 37),Z3420,Z3420⟩⟩,⟨⟨(R Z617 u74 74),Z4911,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1643 96),(R Z5968 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R Z7001 u37 37),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5107,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,(R Z6208 u74 74),Z1899,Z1899⟩,⟨Z2978,(R Z7189 u74 74),Z2978,Z2978⟩,Z3876⟩⟩,⟨⟨⟨Z175,Z4331,Z175,Z175⟩,⟨(R Z1199 u119 119),Z5436,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u98 Z2176 98),Z6592,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3234,(R Z7466 u37 37),Z3234,Z3234⟩⟩,⟨⟨(R Z350 u69 69),Z4727,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1451 96),Z5742,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2335,(R Z6860 u37 37),Z2335,Z2335⟩,Z3454⟩,⟨⟨Z645,Z4939,Z645,Z645⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6036 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2485 112),(R (R Z7045 u37 37) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3761⟩,⟨⟨Z941,Z5186,Z941,Z941⟩,⟨Z1977,(R (R Z6264 u37 37) u75 75),Z1977,Z1977⟩,⟨Z3009,(R (R Z7257 u37 37) u74 74),Z3009,Z3009⟩,Z4039⟩⟩,⟨⟨⟨Z250,Z4419,Z250,Z250⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5564,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2214,Z6652,Z2214,Z2214⟩,⟨Z3319,(R Z7545 u37 37),Z3319,Z3319⟩⟩,⟨⟨Z405,Z4771,Z405,Z405⟩,⟨(R u32 Z1523 32),Z5825,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),(R Z6902 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3506⟩,⟨⟨Z678,Z4991,Z678,Z678⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6102 u74 74),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56),(R Z7087 u37 37),(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56),(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56)⟩,Z3813⟩,⟨⟨Z989,(R Z5243 u56 56),Z989,Z989⟩,⟨(R Z2028 u119 119),(R Z6317 u37 37),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3047,(R (R Z7299 u37 37) u75 75),Z3047,Z3047⟩,Z4111⟩⟩,⟨⟨⟨Z292,Z4507,Z292,Z292⟩,⟨(R (R Z1356 u74 74) u89 89),Z5629,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R Z6749 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3357,Z7615,Z3357,Z3357⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4831,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z5857 u56 56),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R Z6930 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3620⟩,⟨⟨Z738,(R Z5051 u56 56),Z738,Z738⟩,⟨Z1811,Z6162,Z1811,Z1811⟩,⟨(R u113 Z2921 113),(R Z7145 u37 37),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3854⟩,⟨⟨(R Z1039 u116 116),Z5298,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u112 Z2076 112),(R Z6369 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R (R Z7362 u37 37) u75 75),Z3105,Z3105⟩,(R Z4175 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5306,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6376,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7370 u37 37) u75 75),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4547,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u25 Z1362 25),(R Z5643 u56 56),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2255 48),(R Z6757 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,Z7632,Z3380,Z3380⟩⟩,⟨⟨Z573,Z4859,Z573,Z573⟩,⟨(R u96 Z1599 96),(R Z5865 u56 56),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6946,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3649⟩,⟨⟨(R Z772 u75 75),Z5062,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1817 u97 97),(R Z6174 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2936 113),Z7156,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4279,Z141,Z141⟩,⟨(R Z1147 u118 118),(R Z5359 u56 56),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,⟨(R u54 Z3167 54),(R Z7415 u37 37),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z332,(R Z4679 u56 56),Z332,Z332⟩,⟨(R (R Z1412 u75 75) u89 89),Z5700,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2317 u37 37),Z6803,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3430,(R Z7817 u37 37),Z3430,Z3430⟩⟩,⟨⟨Z626,Z4924,Z626,Z626⟩,⟨(R u96 Z1648 96),Z5996,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z7009 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3719⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5124,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R Z6234 u75 75),Z1924,Z1924⟩,⟨Z2988,(R Z7202 u74 74),Z2988,Z2988⟩,Z3975⟩⟩,⟨⟨⟨Z188,(R Z4355 u56 56),Z188,Z188⟩,⟨(R u96 Z1229 96),(R Z5503 u56 56),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2200,(R Z6604 u37 37),Z2200,Z2200⟩,⟨(R Z3262 u119 119),Z7498,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z366,Z4739,Z366,Z366⟩,⟨Z1466,(R Z5749 u56 56),Z1466,Z1466⟩,⟨Z2341,Z6868,Z2341,Z2341⟩,Z3488⟩,⟨⟨Z656,Z4961,Z656,Z656⟩,⟨(R u98 Z1752 98),Z6048,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2512 113),(R Z7054 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3769⟩,⟨⟨Z968,Z5198,Z968,Z968⟩,⟨Z2004,(R Z6286 u75 75),Z2004,Z2004⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7265 u37 37) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4067⟩⟩,⟨⟨⟨Z262,Z4443,Z262,Z262⟩,⟨(R u25 Z1310 25),(R Z5581 u56 56),(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2226,Z6718,Z2226,Z2226⟩,⟨Z3324,Z7565,Z3324,Z3324⟩⟩,⟨⟨Z475,Z4778,Z475,Z475⟩,⟨(R u96 Z1546 96),(R Z5832 u56 56),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z6910 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3559⟩,⟨⟨Z705,(R Z4998 u56 56),Z705,Z705⟩,⟨(R (R Z1789 u3 3) u51 51),Z6114,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56),Z7098,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56)⟩,Z3822⟩,⟨⟨(R u52 Z1008 52),(R Z5254 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u48 Z2048 48),Z6324,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R (R Z7312 u37 37) u75 75),Z3052,Z3052⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4215,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R Z5323 u56 56),Z1095,Z1095⟩,⟨Z2115,Z6396,Z2115,Z2115⟩,⟨Z3138,(R Z7380 u75 75),Z3138,Z3138⟩⟩,⟨⟨Z304,Z4579,Z304,Z304⟩,⟨(R u25 Z1374 25),Z5658,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 Z2273 112),(R Z6766 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3388,(R Z7775 u37 37),Z3388,Z3388⟩⟩,⟨⟨Z590,(R Z4879 u56 56),Z590,Z590⟩,⟨(R u96 Z1603 96),Z5954,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),Z6956,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3684⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5069 u56 56),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1840 u34 34),(R Z6182 u74 74),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2959,(R (R Z7175 u74 74) u75 75),Z2959,Z2959⟩,Z3868⟩⟩,⟨⟨⟨Z161,(R Z4299 u56 56),Z161,Z161⟩,⟨(R u55 Z1167 55),(R Z5378 u56 56),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2159,(R Z6571 u37 37),Z2159,Z2159⟩,⟨(R Z3205 u118 118),(R Z7453 u37 37),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z343,(R Z4695 u56 56),Z343,Z343⟩,⟨(R u32 Z1431 32),Z5705,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,Z6811,Z2327,Z2327⟩,Z3437⟩,⟨⟨Z633,Z4929,Z633,Z633⟩,⟨(R u96 Z1652 96),Z6004,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z7019,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3737⟩,⟨⟨Z926,Z5133,Z926,Z926⟩,⟨Z1954,(R Z6242 u75 75),Z1954,Z1954⟩,⟨Z2995,(R Z7213 u74 74),Z2995,Z2995⟩,Z3991⟩⟩,⟨⟨⟨Z192,Z4371,Z192,Z192⟩,⟨(R u96 Z1238 96),Z5524,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2205,(R Z6624 u37 37),Z2205,Z2205⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7532,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z386,Z4749,Z386,Z386⟩,⟨(R u85 Z1501 85),(R Z5785 u56 56),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2345,Z6887,Z2345,Z2345⟩,Z3495⟩,⟨⟨(R Z665 u69 69),Z4980,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u98 Z1756 98),Z6074,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7066 u75 75),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3793⟩,⟨⟨Z979,Z5223,Z979,Z979⟩,⟨Z2016,Z6293,Z2016,Z2016⟩,⟨Z3034,(R Z7275 u74 74),Z3034,Z3034⟩,Z4083⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4463,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u25 Z1317 25),Z5592,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2236,Z6734,Z2236,Z2236⟩,⟨Z3328,Z7602,Z3328,Z3328⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4786,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),Z5836,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R Z6917 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3572⟩,⟨⟨(R Z719 u74 74),Z5015,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1798,Z6136,Z1798,Z1798⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u56 56),Z7105,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u56 56),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u56 56)⟩,Z3830⟩,⟨⟨Z1021,Z5262,Z1021,Z1021⟩,⟨(R u112 Z2064 112),Z6343,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3081,(R Z7319 u75 75),Z3081,Z3081⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4239 u56 56),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1116 u21 21),Z5340,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2122,Z6416,Z2122,Z2122⟩,⟨(R Z3152 u117 117),Z7398,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z314,Z4611,Z314,Z314⟩,⟨Z1385,(R Z5668 u56 56),Z1385,Z1385⟩,⟨(R u112 Z2280 112),Z6780,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3413,Z7794,Z3413,Z3413⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4905,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1607 96),(R Z5962 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),(R Z6963 u37 37),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5084 u56 56),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1857 98),(R (R Z6202 u37 37) u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7185 u74 74) u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4315,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1186 85),(R Z5412 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z2167 98),Z6575,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3210 u118 118),Z7460,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z347 u69 69),(R Z4715 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1445 96),Z5731,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2332,Z6849,Z2332,Z2332⟩,Z3447⟩,⟨⟨(R Z640 u9 9),Z4935,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1656 96),Z6030,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),(R Z7039 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3758⟩,⟨⟨(R Z933 u81 81),Z5151,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u98 Z1963 98),(R (R Z6261 u37 37) u75 75),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2999,(R Z7220 u74 74),Z2999,Z2999⟩,Z4015⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4407 u56 56),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1245 96),(R Z5547 u56 56),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2210,Z6646,Z2210,Z2210⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7539 u37 37),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z401,Z4758,Z401,Z401⟩,⟨(R Z1515 u89 89),Z5821,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2350 48),Z6894,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3501⟩,⟨⟨(R Z670 u69 69),(R Z4987 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6094,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7074 u37 37),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3799⟩,⟨⟨(R Z985 u81 81),Z5239,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2025,Z6300,Z2025,Z2025⟩,⟨Z3044,(R Z7293 u75 75),Z3044,Z3044⟩,Z4099⟩⟩,⟨⟨⟨Z288,Z4491,Z288,Z288⟩,⟨Z1351,Z5606,Z1351,Z1351⟩,⟨(R Z2240 u75 75),Z6745,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3341,(R Z7609 u37 37),Z3341,Z3341⟩⟩,⟨⟨Z531,Z4818,Z531,Z531⟩,⟨(R u96 Z1560 96),(R Z5853 u56 56),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R (R Z6924 u37 37) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3615⟩,⟨⟨Z724,(R Z5043 u56 56),Z724,Z724⟩,⟨Z1808,Z6144,Z1808,Z1808⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),Z7142,(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩,Z3849⟩,⟨⟨Z1036,Z5286,Z1036,Z1036⟩,⟨(R u112 Z2071 112),Z6350,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3101,(R Z7329 u75 75),Z3101,Z3101⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4259,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1127 85),(R Z5348 u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2131 u97 97),Z6424,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3157 u117 117),Z7408,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z322 u3 3),(R Z4659 u56 56),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1408 u89 89),Z5693,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2287 112),Z6793,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3422,(R Z7801 u37 37),Z3422,Z3422⟩⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨(R u96 Z1644 96),Z5970,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),Z7002,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3708⟩,⟨⟨Z883,(R Z5111 u56 56),Z883,Z883⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6224 u74 74),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2982,(R Z7193 u74 74),Z2982,Z2982⟩,Z3880⟩⟩,⟨⟨⟨Z177,Z4335,Z177,Z177⟩,⟨(R u32 Z1203 32),Z5440,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z2179 98),Z6594,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3258 u119 119),(R Z7467 u37 37),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4731,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1452 96),(R Z5743 u56 56),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2336,(R Z6861 u37 37),Z2336,Z2336⟩,Z3458⟩,⟨⟨Z648,Z4940,Z648,Z648⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6038 u75 75),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2487 112),(R Z7046 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3763⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5187 u56 56),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u55 Z1983 55),(R Z6266 u75 75),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z3018,(R Z7258 u74 74),Z3018,Z3018⟩,Z4043⟩⟩,⟨⟨⟨Z251,Z4423,Z251,Z251⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5565,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2215,Z6704,Z2215,Z2215⟩,⟨Z3320,Z7549,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),Z4772,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1531 32),Z5826,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),(R Z6903 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3528⟩,⟨⟨Z689,Z4992,Z689,Z689⟩,⟨Z1765,(R Z6104 u74 74),Z1765,Z1765⟩,⟨(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),Z7088,(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56)⟩,Z3816⟩,⟨⟨Z992,Z5247,Z992,Z992⟩,⟨(R Z2029 u119 119),(R Z6318 u37 37),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3048,(R Z7304 u75 75),Z3048,Z3048⟩,Z4115⟩⟩,⟨⟨⟨Z293,Z4511,Z293,Z293⟩,⟨(R (R Z1357 u74 74) u89 89),Z5630,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6750 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,Z7616,Z3359,Z3359⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4839,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z5858 u56 56),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),Z6932,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3642⟩,⟨⟨Z747,(R Z5053 u56 56),Z747,Z747⟩,⟨(R Z1812 u97 97),Z6164,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2924 113),(R Z7149 u37 37),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3855⟩,⟨⟨(R Z1040 u116 116),(R Z5299 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2083,(R Z6370 u37 37),Z2083,Z2083⟩,⟨Z3108,(R Z7363 u75 75),Z3108,Z3108⟩,Z4179⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37383 ok37383)
