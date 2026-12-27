import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s14849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896044233139708969014) (lf 90117) (lf 90117)) (lf 8389107771) (lf 139104127639757) (lf 981891931620196380)) (node (node (lf 114908697059469) (lf 82472767504396) (lf 114908697059469) (lf 114908697059469)) (lf 7181295627) (lf 136905775554793) (lf 6862999526919656341528)) (node (node (lf 87421577519247) (lf 1900648) (lf 87421577519247) (lf 87421577519247)) (lf 1761367) (lf 3457297) (lf 9297978755151535980574)) (node (lf 11879702697) (lf 8389369933) (lf 3359063) (lf 7600977387255553949740))) (node (node (node (lf 92369178460297) (lf 9298140897932261146678) (lf 92369178460297) (lf 92369178460297)) (lf 9298010295745849426076) (lf 131957436039342) (lf 900827139937992756)) (node (node (lf 47832447000599) (lf 108861181181966) (lf 47832447000599) (lf 47832447000599)) (lf 100949364644900102929432590) (lf 139105067229371) (lf 8043699234030272217112)) (node (node (lf 98967590600869) (lf 137454792163436) (lf 98967590600869) (lf 98967590600869)) (lf 135804653068439) (lf 3359007) (lf 810740300359565352)) (node (lf 11363716799950966136868) (lf 6376054863) (lf 3342691) (lf 8043591159733843034158))) (node (node (node (lf 24740957921293) (lf 9298122893429356281928) (lf 24740957921293) (lf 24740957921293)) (lf 1564861) (lf 16846332147) (lf 1135023667417153620)) (node (node (lf 10268893321) (lf 9224416950041839468558) (lf 10268893321) (lf 10268893321)) (lf 5436448841) (lf 139105067180221) (lf 1134990677437808664)) (node (node (lf 15637815465) (lf 135256305746036) (lf 15637815465) (lf 15637815465)) (lf 14564384921) (lf 3424565) (lf 8043735271623384268840)) (node (lf 135802505322647) (lf 1810649) (lf 3219847) (lf 7527109350565335220276))) (node (node (node (lf 9961593105864873598986) (lf 9298140914424935563348) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 117661167575234) (lf 1135043461982863540) (lf 8043699229632225706000)) (node (node (lf 981886983952629915) (lf 115459056353306) (lf 981886983952629915) (lf 981886983952629915)) (lf 185823237144659) (lf 3260675) (lf 7822338307344378200092)) (node (lf 11142328850567662002190) (lf 138003542139035) (lf 3342663) (lf 6863008545114027376684)) (node (lf 12416524441) (lf 136904835670185) (lf 3539327) (lf 8043708256622689763380)))) (node (node (node (node (lf 872488965) (lf 8043681236124437119030) (lf 872488965) (lf 872488965)) (lf 4094009373) (lf 1135039063399416012) (lf 900827138461597726)) (node (node (lf 936845489248256136) (lf 108861046964236) (lf 936845489248256136) (lf 936845489248256136)) (lf 7315496973) (lf 1121531563521933528) (lf 9297969744653746339864)) (node (node (lf 122606218076303) (lf 2015350) (lf 122606218076303) (lf 122606218076303)) (lf 65426780905495) (lf 3326231) (lf 7896161313535881281566)) (node (lf 11879686289) (lf 14832853197) (lf 3375457) (lf 7896134299634698403884))) (node (node (node (lf 900812294652559497) (lf 7600977394952135344186) (lf 900812294652559497) (lf 900812294652559497)) (lf 8523341879) (lf 13577312605488242360368) (lf 918841538850160698)) (node (node (lf 1252047979033116695) (lf 134149948997646) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 131406606491847) (lf 1135045110511911098) (lf 7896134288639582126104)) (node (node (lf 12282355881) (lf 135256305746036) (lf 12282355881) (lf 12282355881)) (lf 9076770979996205891734) (lf 3309861) (lf 7379535391378320605224)) (node (lf 12685058213) (lf 8523603999) (lf 3375473) (lf 9298113871936450363438))) (node (node (node (lf 42334217805837) (lf 9298113888429124780108) (lf 42334217805837) (lf 42334217805837)) (lf 1548465) (lf 16846315731) (lf 1135039060579942512)) (node (node (lf 972878684850667656) (lf 129752439291926) (lf 972878684850667656) (lf 972878684850667656)) (lf 14027448525) (lf 1139548161054572732) (lf 8043537106642709839900)) (node (lf 8560118009301034107016) (lf 16711885001) (lf 3522871) (lf 981877086199955496)) (node (lf 3825655861) (lf 2900074) (lf 3375485) (lf 837768495193604148))) (node (node (node (lf 113811198713999) (lf 1135024762298269782) (lf 113811198713999) (lf 113811198713999)) (lf 128107132035271) (lf 2023543) (lf 9298122862643030704144)) (node (node (lf 1279072875734867994) (lf 108862657576996) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 1089988771796639938) (lf 3326211) (lf 927827293601644572)) (node (lf 12819226767) (lf 999920078253867162) (lf 3293515) (lf 7822239236948668891180)) (node (lf 8254873627) (lf 136355079848104) (lf 1135014318145765392) (lf 8043735278220454035508)))) (node (node (node (node (lf 1122313) (lf 918834387998048310) (lf 1122313) (lf 1122313)) (lf 12685107373) (lf 1135039063399170220) (lf 1135014319085289502)) (node (node (lf 12080873624) (lf 135249326424076) (lf 12080873624) (lf 12080873624)) (lf 120960239378572) (lf 1121530463204868280) (lf 9297978751853001097240)) (node (node (lf 999903581552427150) (lf 130855172161606) (lf 999903581552427150) (lf 999903581552427150)) (lf 103367511432038939215052822) (lf 3490073) (lf 7527046293573482151976)) (node (lf 16174686353) (lf 16980353237) (lf 3490145) (lf 8043735273822407524396))) (node (node (node (lf 1812062219) (lf 9298113878533520130106) (lf 1812062219) (lf 1812062219)) (lf 12819325111) (lf 132507192107185) (lf 963880284506996808)) (node (node (lf 117658348617879) (lf 115458251046926) (lf 117658348617879) (lf 117658348617879)) (lf 1071978771065200838) (lf 68727732084845) (lf 8043735262827291246616)) (node (node (lf 1491118) (lf 130855977467986) (lf 1491118) (lf 1491118)) (lf 5973401673) (lf 3506479) (lf 7600977385056530694184)) (node (lf 1098981675520925860) (lf 14967038159) (lf 3309941) (lf 6863008549512073887796))) (node (node (node (lf 112711552868493) (lf 1135019264740130892) (lf 112711552868493) (lf 112711552868493)) (lf 1728707) (lf 1675407239156768820) (lf 6862963493724590800912)) (node (node (lf 10404369013426501148682) (lf 137449020801046) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 14027432137) (lf 14093884496544902529086) (lf 774704906270769180)) (node (lf 130304007577741) (lf 1794139) (lf 3408193) (lf 7379508371979579588652)) (node (lf 3825639449) (lf 16242262210) (lf 3506557) (lf 900818889976905780))) (node (node (node (lf 927828394321764490) (lf 78074452492296) (lf 927828394321764490) (lf 927828394321764490)) (lf 128106595147913) (lf 136905775538359) (lf 7822131139562495524888)) (node (node (lf 14832345243) (lf 108862657576996) (lf 14832345243) (lf 14832345243)) (lf 1531274456747122770) (lf 3449251) (lf 981870489130188828)) (node (lf 1450033) (lf 1126021967331868826) (lf 3227987) (lf 7527109346167288709164)) (node (lf 104466222637210) (lf 893035) (lf 878300893853155356) (lf 9298122882434240004148)))) (node (node (node (node (lf 9740061028098951421956) (lf 954863185017077814) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 12685058205) (lf 132507192090831) (lf 981891932425502760)) (node (node (lf 14228553884) (lf 84671925010446) (lf 14228553884) (lf 14228553884)) (lf 7449731143) (lf 69827243499579) (lf 7822320290746845429784)) (node (node (lf 1315075283132653572) (lf 130855977467986) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 135804116164807) (lf 3293467) (lf 8043564134837543878696)) (node (lf 20535787574) (lf 16980353181) (lf 3195235) (lf 9298122878036193493036))) (node (node (node (lf 10403029131) (lf 981886981804605498) (lf 10403029131) (lf 10403029131)) (lf 12819292319) (lf 1085498367919390896) (lf 981896882039767116)) (node (node (lf 1261056275853262856) (lf 134149948997646) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 1071978770998018190) (lf 14020088513050138345532) (lf 9298122867041077215256)) (node (node (lf 12416524453) (lf 130857453863016) (lf 12416524453) (lf 12416524453)) (lf 5973286937) (lf 3277107) (lf 918826691416653864)) (node (lf 12416639127) (lf 1585318752055656528) (lf 3277175) (lf 7896026217641687826484))) (node (node (node (lf 918828892453707914) (lf 1135020364251758670) (lf 918828892453707914) (lf 918828892453707914)) (lf 179225630408775) (lf 139104664576181) (lf 7527109330774125920272)) (node (node (lf 120407194820747) (lf 9224263832052555104278) (lf 120407194820747) (lf 120407194820747)) (lf 14027399313) (lf 3162371) (lf 7527109337371195686940)) (node (lf 130304812884109) (lf 8255135771) (lf 3522881) (lf 7896017206044386557996)) (node (lf 16711622839) (lf 1621361843598065704) (lf 3408255) (lf 8043699249423435006004))) (node (node (node (lf 9346855575561) (lf 135249057988616) (lf 9346855575561) (lf 9346855575561)) (lf 1044953874766045320) (lf 136356019716278) (lf 9297933715856727310360)) (node (node (lf 990895282651873420) (lf 135250937036836) (lf 990895282651873420) (lf 990895282651873420)) (lf 16443416787) (lf 3178761) (lf 6715425577628246376478)) (node (lf 3288703017) (lf 6241869853) (lf 3391829) (lf 8043618180232095678508)) (node (lf 1548349) (lf 16846266603) (lf 918841536836894748) (lf 1135006070600597556))))) (node (node (node (node (node (lf 17314168836) (lf 8043618185729653817398) (lf 17314168836) (lf 17314168836)) (lf 4094074925) (lf 139104396091597) (lf 1080971123422527516)) (node (node (lf 97316511015049) (lf 84671790792716) (lf 97316511015049) (lf 97316511015049)) (lf 7181393931) (lf 136905775554777) (lf 7379508360984463310872)) (node (node (lf 105014032031895) (lf 1933420) (lf 105014032031895) (lf 105014032031895)) (lf 65426781003847) (lf 3211543) (lf 8043618172535514284062)) (node (lf 11879702673) (lf 6241755165) (lf 3424599) (lf 7896125292435443646508))) (node (node (node (lf 109961364504713) (lf 981884782781349942) (lf 109961364504713) (lf 109961364504713)) (lf 1564735) (lf 131407344681134) (lf 981891933230809140)) (node (node (lf 47832447049751) (lf 115458251046926) (lf 47832447049751) (lf 47832447049751)) (lf 131405666967751) (lf 1135045111048913114) (lf 9298077831044803428376)) (node (node (lf 11544101029) (lf 134156391448686) (lf 11544101029) (lf 11544101029)) (lf 9076798002144061571270) (lf 3490079) (lf 6863008542915004121128)) (node (lf 12416622757) (lf 8523604055) (lf 3211625) (lf 8043618181331607306286))) (node (node (node (lf 42333143965709) (lf 1135017065716875336) (lf 42333143965709) (lf 42333143965709)) (lf 1564857) (lf 16443662547) (lf 1135024766928781398)) (node (node (lf 12416393367) (lf 90170020102166) (lf 12416393367) (lf 12416393367)) (lf 5436448785) (lf 139104664527069) (lf 6346436651858344083484)) (node (node (lf 12416524425) (lf 9076743949046417866822) (lf 12416524425) (lf 12416524425)) (lf 14564368585) (lf 3408183) (lf 954855488435683368)) (node (lf 16577388695) (lf 1810641) (lf 3277179) (lf 7600896326860307644468))) (node (node (node (lf 113809185431691) (lf 981901275455766612) (lf 113809185431691) (lf 113809185431691)) (lf 117661570228418) (lf 1117027414004367540) (lf 918813497277120528)) (node (node (lf 981886983818403978) (lf 135250265948186) (lf 981886983818403978) (lf 981886983818403978)) (lf 185823505580115) (lf 3285391) (lf 8043699236229295472668)) (node (lf 1360147564766552078) (lf 138003676356763) (lf 3195211) (lf 7379517379178834346028)) (node (lf 16711622825) (lf 136355549880520) (lf 878304191582781456) (lf 9298086853637220974644)))) (node (node (node (node (lf 2483101701) (lf 9298059833138968330294) (lf 2483101701) (lf 2483101701)) (lf 8389107757) (lf 1135039063399415980) (lf 954870333990141982)) (node (node (lf 936845489248239752) (lf 115458116829196) (lf 936845489248239752) (lf 936845489248239752)) (lf 130306155323533) (lf 1121531563521933496) (lf 810731504266543128)) (node (node (lf 999886538786652302) (lf 2048122) (lf 999886538786652302) (lf 999886538786652302)) (lf 103367511432038939215151174) (lf 3375385) (lf 954849990877544478)) (node (lf 16174686381) (lf 16980353243) (lf 3408225) (lf 8043708252224643252268))) (node (node (node (lf 1138699) (lf 7896125300132025040954) (lf 1138699) (lf 1138699)) (lf 4228243487) (lf 13577312604388730732592) (lf 963877535123947578)) (node (node (lf 118209782161559) (lf 135249460641806) (lf 118209782161559) (lf 118209782161559)) (lf 122609439662223) (lf 9298289549712696230074) (lf 9298086838244058185752)) (node (node (lf 12215238824) (lf 137455329034356) (lf 12215238824) (lf 12215238824)) (lf 9076798001593970114710) (lf 3326245) (lf 7527109343968265453608)) (node (lf 134702859460773) (lf 14967070935) (lf 3457393) (lf 954858786970566702))) (node (node (node (lf 81000834017446539126980612) (lf 954875279644983372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1515697) (lf 1126035163149394130) (lf 138551552360572)) (node (node (lf 1269787) (lf 130851950936086) (lf 1269787) (lf 1269787)) (lf 14027448521) (lf 1139548160517701820) (lf 6641602571436743295004)) (node (lf 59926403915789) (lf 14564270233) (lf 3391803) (lf 6862972516317008347180)) (node (lf 3825655849) (lf 1990891) (lf 3391869) (lf 7896107282434980642868))) (node (node (node (lf 96217938911371) (lf 1135026961321525338) (lf 96217938911371) (lf 96217938911371)) (lf 114912455614601) (lf 69827109511255) (lf 6641530511643681980440)) (node (node (lf 1279072875734867980) (lf 115459727441956) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1089990970819895490) (lf 3350935) (lf 7896161312436369653788)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 3342667) (lf 8043600165833586163756)) (node (lf 11585104751533025091610) (lf 1925227) (lf 107212048416784) (lf 9298113875234985246772)))) (node (node (node (node (lf 40133852209157) (lf 7822347328837284118582) (lf 40133852209157) (lf 40133852209157)) (lf 12685107357) (lf 1957999) (lf 900827139132686376)) (node (node (lf 14228357272) (lf 137448349712396) (lf 14228357272) (lf 14228357272)) (lf 129756332400780) (lf 2056315) (lf 7896044216647034552344)) (node (node (lf 1351717) (lf 134153707094086) (lf 1351717) (lf 1351717)) (lf 119311441748167) (lf 3522841) (lf 7895981175048344272936)) (node (lf 3959873589) (lf 14832803997) (lf 3514795) (lf 9298113870836938735660))) (node (node (node (lf 122891) (lf 954865384040333370) (lf 122891) (lf 122891)) (lf 12819325103) (lf 132507057856721) (lf 1135017070347386952)) (node (node (lf 117659959230615) (lf 127552879132686) (lf 117659959230615) (lf 117659959230615)) (lf 999913480378695822) (lf 68727732084829) (lf 9298113859841822457880)) (node (node (lf 1384489) (lf 134154512400466) (lf 1384489) (lf 1384489)) (lf 5973401625) (lf 3522863) (lf 7822338313941447966760)) (node (lf 1499191) (lf 14967038111) (lf 3342709) (lf 7379517383576880857140))) (node (node (node (lf 112711552966797) (lf 7896161339924160348238) (lf 112711552966797) (lf 112711552966797)) (lf 1630279) (lf 1675405039931916340) (lf 9297933711458680799248)) (node (node (lf 102815008792731) (lf 115458787917846) (lf 102815008792731) (lf 102815008792731)) (lf 16174948557) (lf 14093884496544902398014) (lf 7527082315773431414812)) (node (lf 103915460010125) (lf 8255135827) (lf 3440961) (lf 7527082324569524437036)) (node (lf 12416639157) (lf 1908841) (lf 3539325) (lf 7600977391653600460852))) (node (node (node (lf 927837190414786698) (lf 90169080578056) (lf 927837190414786698) (lf 927837190414786698)) (lf 128107132035209) (lf 136905775308983) (lf 7895918115857467949080)) (node (node (lf 103914386186381) (lf 115459727441956) (lf 103914386186381) (lf 103914386186381)) (lf 12544308438262711230546) (lf 3482023) (lf 9297933719155262193694)) (node (lf 3288719405) (lf 6241869909) (lf 3277139) (lf 7600896322462261133356)) (node (lf 137451705696443) (lf 909419) (lf 878301993364799516) (lf 963869284760207412)))) (node (node (node (node (lf 9740205152083657170948) (lf 8043744286519220420662) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 16980091061) (lf 132507191861423) (lf 900827139401121836)) (node (node (lf 1237015) (lf 84671925010446) (lf 1237015) (lf 1237015)) (lf 5302181903) (lf 13946297033705294348346) (lf 7896107267041817853976)) (node (node (lf 1315079681179164676) (lf 137453047332946) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 118211661586583) (lf 3391773) (lf 7379508369780556333096)) (node (lf 1482805) (lf 1826911) (lf 3228003) (lf 9298140892434703007788))) (node (node (node (lf 10403045515) (lf 7822347338732888768584) (lf 10403045515) (lf 10403045515)) (lf 12819226783) (lf 1085498367650955440) (lf 1135019269370642508)) (node (node (lf 1261056277933662230) (lf 135249460641806) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 5436465229) (lf 14020088509751603462204) (lf 963853891597418520)) (node (node (lf 11342749833) (lf 135255768875116) (lf 11342749833) (lf 11342749833)) (lf 14564384981) (lf 3309875) (lf 8043708250025619996712)) (node (lf 16577405111) (lf 1827037) (lf 3342711) (lf 9297978767246163886132))) (node (node (node (lf 1171471) (lf 8043744303011894837332) (lf 1171471) (lf 1171471)) (lf 179226167279687) (lf 139104933028053) (lf 7600896307069098344464)) (node (node (lf 120409073901723) (lf 9076897045045469675542) (lf 120409073901723) (lf 120409073901723)) (lf 16174948497) (lf 3195139) (lf 7600896313666168111132)) (node (lf 846773498580074636) (lf 104576584825608357357961242) (lf 3547567) (lf 8043591158634331406380)) (node (lf 12416622761) (lf 136905372803273) (lf 3441023) (lf 9298077846437966217268))) (node (node (node (lf 10035389090457605750796) (lf 135249057988616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 6107553869) (lf 1117028513516011702) (lf 7895990173451506008088)) (node (node (lf 1302559) (lf 9076743930354720194596) (lf 1302559) (lf 1302559)) (lf 16443449557) (lf 3211529) (lf 7896017198347805163550)) (node (lf 3288702993) (lf 6241820749) (lf 3424597) (lf 9297996777246626889772)) (node (lf 4094124085) (lf 16846282987) (lf 927848736091652124) (lf 7379535399074901999670))))) (node (node (node (node (node (lf 1597579) (lf 7822320307239519846454) (lf 1597579) (lf 1597579)) (lf 4094074909) (lf 139104396091565) (lf 1135014318951071772)) (node (node (lf 114908697043081) (lf 90169349013516) (lf 114908697043081) (lf 114908697043081)) (lf 1486246156383649802) (lf 136905775554745) (lf 7527082313574408159256)) (node (node (lf 122606218076311) (lf 1949806) (lf 122606218076311) (lf 122606218076311)) (lf 47834326425623) (lf 3277079) (lf 9150422816960100646942)) (node (lf 16174686383) (lf 8389369885) (lf 3391835) (lf 918828890439909420))) (node (node (node (lf 109962438246537) (lf 1135007170112225334) (lf 109962438246537) (lf 109962438246537)) (lf 4228341815) (lf 1974385) (lf 981891933365026870)) (node (node (lf 1252047977422454807) (lf 129751902421006) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 114912858267791) (lf 1135045111048913082) (lf 918817895323631640)) (node (node (lf 12080971941) (lf 135255903092846) (lf 12080971941) (lf 12080971941)) (lf 8191327264458147414166) (lf 3178789) (lf 7379517376979811090472)) (node (lf 134702591025317) (lf 6376054815) (lf 3211631) (lf 7896161322331974303790))) (node (node (node (lf 42334217707533) (lf 7896161338824648720460) (lf 42334217707533) (lf 42334217707533)) (lf 1564849) (lf 16846348531) (lf 117660831432790)) (node (node (lf 12416393353) (lf 9076536757075279380502) (lf 12416393353) (lf 12416393353)) (lf 5436416017) (lf 139104664527037) (lf 7527028272577902870556)) (node (node (lf 15637881001) (lf 9224471024023693590598) (lf 15637881001) (lf 15637881001)) (lf 16711885013) (lf 3424567) (lf 8043744278822639026216)) (node (lf 1107989974287310998) (lf 1777873) (lf 3309947) (lf 7896044232040197341236))) (node (node (node (lf 96217938927759) (lf 1135023662786642004) (lf 96217938927759) (lf 96217938927759)) (lf 1646665) (lf 1135041812513849524) (lf 8043708236831480463376)) (node (node (lf 981886983952621706) (lf 137449289236506) (lf 981886983952621706) (lf 981886983952621706)) (lf 185823505596499) (lf 3293443) (lf 918820094346887196)) (node (lf 11879702671) (lf 138003407855771) (lf 3244363) (lf 7527091331768779194412)) (node (lf 16711622809) (lf 136355549880488) (lf 900827137522073616) (lf 927840487741177908)))) (node (node (node (node (lf 2483134469) (lf 900819989488533558) (lf 2483134469) (lf 2483134469)) (lf 8389107741) (lf 1080994218401956012) (lf 963877533244899358)) (node (node (lf 12147990681) (lf 130851279847436) (lf 12147990681) (lf 12147990681)) (lf 130306960629901) (lf 1121531563521802424) (lf 7822239225953552613400)) (node (node (lf 999903581552459926) (lf 115462009143366) (lf 999903581552459926) (lf 999903581552459926)) (lf 103366625961301253300994070) (lf 3408153) (lf 9298122870339612098590)) (node (lf 11879653521) (lf 14832853149) (lf 3440993) (lf 927836089694666796))) (node (node (node (lf 1006739467) (lf 7896161328929044070458) (lf 1006739467) (lf 1006739467)) (lf 8523341871) (lf 132507192107241) (lf 981891933633462330)) (node (node (lf 118209782210711) (lf 137448483930126) (lf 118209782210711) (lf 118209782210711)) (lf 131405532684431) (lf 1130536563082215610) (lf 927825094578389016)) (node (node (lf 1425576) (lf 137455463252086) (lf 1425576) (lf 1425576)) (lf 1777753) (lf 3359023) (lf 7600896320263237877800)) (node (lf 16443220149) (lf 14967070927) (lf 3482023) (lf 9298122879135705120814))) (node (node (node (lf 95118293082253) (lf 9298122895628379537484) (lf 95118293082253) (lf 95118293082253)) (lf 104466222612656) (lf 2007157) (lf 702640715162943504)) (node (node (lf 50031738724379) (lf 134150485868566) (lf 50031738724379) (lf 50031738724379)) (lf 16174948559) (lf 1139544861982818492) (lf 6862963500321660567580)) (node (lf 97318390243469) (lf 16711884953) (lf 3350935) (lf 7527055302971760164908)) (node (lf 3825655833) (lf 1925315) (lf 3416479) (lf 8043681235024925491252))) (node (node (node (lf 113810124955787) (lf 76974940848136) (lf 113810124955787) (lf 113810124955787)) (lf 128107668906183) (lf 69826975031351) (lf 8043483061248158040088)) (node (node (lf 10537361549) (lf 130852890460196) (lf 10537361549) (lf 10537361549)) (lf 1089990970954113218) (lf 3391749) (lf 8043735265026314502172)) (node (lf 16040452239) (lf 1126021967399051418) (lf 3359055) (lf 819749698637578284)) (node (lf 138001394393243) (lf 7449976939) (lf 878288799225069596) (lf 954862085505450036)))) (node (node (node (node (lf 40133852274697) (lf 9298086854736732602422) (lf 40133852274697) (lf 40133852274697)) (lf 16980091067) (lf 62129856700463) (lf 918841537642201128)) (node (node (lf 116560313417880) (lf 135249326424076) (lf 116560313417880) (lf 116560313417880)) (lf 129757137707148) (lf 69827377979483) (lf 8043618169236979400728)) (node (node (lf 29140078370853) (lf 135253218738246) (lf 29140078370853) (lf 29140078370853)) (lf 119311441649815) (lf 3244315) (lf 8043555127638289121320)) (node (lf 20535754804) (lf 16980353229) (lf 3539297) (lf 954857687458938924))) (node (node (node (lf 221195) (lf 8043744288718243676218) (lf 221195) (lf 221195)) (lf 12819325087) (lf 132507057856689) (lf 109964250038344)) (node (node (lf 117659959279767) (lf 129751902421006) (lf 117659959279767) (lf 117659959279767)) (lf 1071971074416623758) (lf 14020088513050675347548) (lf 954846692342661144)) (node (node (lf 57727112224777) (lf 135254024044626) (lf 57727112224777) (lf 57727112224777)) (lf 5973385289) (lf 3162419) (lf 7896125290236420390952)) (node (lf 7986405399) (lf 14966972575) (lf 3211639) (lf 7527091336166825705524))) (node (node (node (lf 774704907479523466) (lf 954876379156611150) (lf 774704907479523466) (lf 774704907479523466)) (lf 47834058006599) (lf 139104933028083) (lf 774698309201002512)) (node (node (lf 120407194837147) (lf 130851950936086) (lf 120407194837147) (lf 120407194837147)) (lf 14027432081) (lf 14093884496544365527102) (lf 7600869292068403839004)) (node (lf 130304812884133) (lf 6107586587) (lf 3473729) (lf 7600869300864496861228)) (node (lf 12416639145) (lf 1621361844068098088) (lf 3359103) (lf 7822338320538517733428))) (node (node (node (lf 927837191354318991) (lf 1114120) (lf 927837191354318991) (lf 927837191354318991)) (lf 1044953874766045382) (lf 135805995245751) (lf 9297870665461944008728)) (node (node (lf 121508719730843) (lf 127554355527716) (lf 121508719730843) (lf 121508719730843)) (lf 1531287651155116117) (lf 3514795) (lf 7822203200455068467230)) (node (lf 3288719401) (lf 6241869901) (lf 3293523) (lf 7822257251347178405932)) (node (lf 137451571470490) (lf 1007723) (lf 878304192388087836) (lf 9298140896832749518900)))) (node (node (node (node (lf 92919001391241) (lf 9298122883533751631926) (lf 92919001391241) (lf 92919001391241)) (lf 12684992669) (lf 131957436268718) (lf 981891932693938220)) (node (node (lf 30238650343447) (lf 90169483231246) (lf 30238650343447) (lf 30238650343447)) (lf 7449731087) (lf 13946306040904549089338) (lf 9298059816646293913624)) (node (node (lf 1315079681447600132) (lf 130857722298476) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 135804116164759) (lf 3440925) (lf 7527082322370501181480)) (node (lf 3825639461) (lf 6376087639) (lf 3260771) (lf 981879285223211052))) (node (node (node (lf 84671925944459) (lf 7896161336625625464904) (lf 84671925944459) (lf 84671925944459)) (lf 499769) (lf 1085497268139327664) (lf 963886881576763476)) (node (node (lf 10330573028832560988168) (lf 137448483930126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 5436465225) (lf 139105067245805) (lf 9298140881439586730008)) (node (node (lf 15637749925) (lf 134156391448686) (lf 15637749925) (lf 15637749925)) (lf 14564384969) (lf 3326259) (lf 927833890671411240)) (node (lf 12819292311) (lf 1827033) (lf 3449251) (lf 819754096684089396))) (node (node (node (lf 43433863553039) (lf 9298122900026426048596) (lf 43433863553039) (lf 43433863553039)) (lf 179226167328839) (lf 139104933028021) (lf 8043618164838932889616)) (node (node (lf 837756402579759242) (lf 1261594) (lf 837756402579759242) (lf 837756402579759242)) (lf 1728595) (lf 3227907) (lf 8043618171436002656284)) (node (lf 1433647) (lf 138003542139091) (lf 3211591) (lf 9297969755648862617644)) (node (lf 12416622745) (lf 136905372803241) (lf 3473791) (lf 918833288486420532))) (node (node (node (lf 79724190736521) (lf 78074720927756) (lf 79724190736521) (lf 79724190736521)) (lf 7181393999) (lf 135805928128694) (lf 8043564126041450856472)) (node (node (lf 17044242358287) (lf 1622086) (lf 17044242358287) (lf 17044242358287)) (lf 16443482325) (lf 3244301) (lf 6863008537417445982238)) (node (lf 7583703057) (lf 8389369941) (lf 3490133) (lf 837764097147093036)) (node (lf 4094124077) (lf 1941613) (lf 954870333855924252) (lf 7527109351664846848054))))) (node (node (node (node (node (lf 1589386) (lf 7896107283534492270646) (lf 1589386) (lf 1589386)) (lf 8389107765) (lf 132507057627309) (lf 107212853723164)) (node (node (lf 936845489248256140) (lf 1146892) (lf 936845489248256140) (lf 936845489248256140)) (lf 1486246157188972554) (lf 136905641238745) (lf 7896017195049270280216)) (node (node (lf 105014032031887) (lf 1998964) (lf 105014032031887) (lf 105014032031887)) (lf 65426781003799) (lf 3293463) (lf 837756400565698590)) (node (lf 11879686313) (lf 14832853205) (lf 3318163) (lf 7822347323339725979692))) (node (node (node (lf 109962438312073) (lf 7896107285733515526202) (lf 109962438312073) (lf 109962438312073)) (lf 8523341883) (lf 62129856946281) (lf 900827140340645946)) (node (node (lf 1252047979033067543) (lf 130851414065166) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 131405666967695) (lf 1135045111048782010) (lf 7822347312344609701912)) (node (node (lf 12081004709) (lf 137454926381166) (lf 12081004709) (lf 12081004709)) (lf 9076798002144061571222) (lf 3260709) (lf 7896026211044618059816)) (node (lf 16443187381) (lf 8523604047) (lf 3285391) (lf 8043735274921919152174))) (node (node (node (lf 24740957888517) (lf 8043735291414593568844) (lf 24740957888517) (lf 24740957888517)) (lf 1548473) (lf 16577880275) (lf 119859854688346)) (node (node (lf 14563877001) (lf 1228822) (lf 14563877001) (lf 14563877001)) (lf 7583965201) (lf 1139548161054703804) (lf 7600815248872875294748)) (node (lf 15637749897) (lf 14564368537) (lf 3506487) (lf 963862687690440744)) (node (lf 1515577) (lf 122060556402896) (lf 3342715) (lf 9297996781644673400884))) (node (node (node (lf 113810124972175) (lf 9298140915524447191126) (lf 113810124972175) (lf 113810124972175)) (lf 57729259986953) (lf 1135043461982617780) (lf 7896161305839299887120)) (node (node (lf 1286173) (lf 1343524) (lf 1286173) (lf 1286173)) (lf 981902380739748034) (lf 3318163) (lf 8043708243428550230044)) (node (lf 16040468655) (lf 1126021967399051474) (lf 3260747) (lf 7600878308063751618604)) (node (lf 1531963) (lf 131957033337000) (lf 963877532305375248) (lf 7896161325630509187124)))) (node (node (node (node (lf 1170955695131000837) (lf 9298077847537477845046) (lf 1170955695131000837) (lf 1170955695131000837)) (lf 12685107381) (lf 1135037413930401964) (lf 981891931754414110)) (node (node (lf 14295474329) (lf 134149814779916) (lf 14295474329) (lf 14295474329)) (lf 129757137731789) (lf 1121531562716496056) (lf 8043600154838469885976)) (node (node (lf 999903581552459918) (lf 129755660517446) (lf 999903581552459918) (lf 999903581552459918)) (lf 103367511432038939215151126) (lf 3424537) (lf 1134993975972691998)) (node (lf 16174686377) (lf 14832804045) (lf 3473761) (lf 7896161321232462676012))) (node (node (node (lf 106507) (lf 8043735281518988918842) (lf 106507) (lf 106507)) (lf 8523341855) (lf 132507192107217) (lf 918844288233209928)) (node (node (lf 100066162573463) (lf 108861181181966) (lf 100066162573463) (lf 100066162573463)) (lf 131406606491791) (lf 2072701) (lf 7896161310237346398232)) (node (node (lf 1491112) (lf 127557442535506) (lf 1491112) (lf 1491112)) (lf 5973401685) (lf 3457327) (lf 900812292907139112)) (node (lf 16443154597) (lf 14967070879) (lf 3277173) (lf 9298140893534214635566))) (node (node (node (lf 112710479126669) (lf 9298140910026889052236) (lf 112710479126669) (lf 112710479126669)) (lf 1630403) (lf 68727329169461) (lf 8043537100045640073232)) (node (node (lf 10404369013426366930954) (lf 135249997512726) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 14027448465) (lf 69827243729007) (lf 7527046286976412385308)) (node (lf 130304007577765) (lf 9150562459341049888920) (lf 3375425) (lf 6862999537914772619308)) (node (lf 3825639465) (lf 1990851) (lf 3441021) (lf 9298059832039456702516))) (node (node (node (lf 783713206245908618) (lf 78074452492296) (lf 783713206245908618) (lf 783713206245908618)) (lf 119310502125705) (lf 1684412239320891446) (lf 6641539518842936737816)) (node (node (lf 12684861595) (lf 137449960325156) (lf 12684861595) (lf 12684861595)) (lf 1744981) (lf 3416479) (lf 9298122869240100470812)) (node (lf 1071961176731410574) (lf 1126020867820241050) (lf 3195219) (lf 7379535393577343860780)) (node (lf 138001528610971) (lf 8255283307) (lf 878297595318222876) (lf 8043744285419708792884)))) (node (node (node (node (lf 40134926082057) (lf 7896161326730020814902) (lf 40134926082057) (lf 40134926082057)) (lf 12685058221) (lf 13503521126143666798638) (lf 954870334661230632)) (node (node (lf 14228553880) (lf 82472901722126) (lf 14228553880) (lf 14228553880)) (lf 1695823) (lf 69827377979451) (lf 9297996766251510611992)) (node (node (lf 1315079681447624741) (lf 137452242026566) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 122609976631495) (lf 3277083) (lf 7527055300772736909352)) (node (lf 20535787572) (lf 14832738461) (lf 3162467) (lf 8043744281021662281772))) (node (node (node (lf 9597722763) (lf 963872583295090746) (lf 9597722763) (lf 9597722763)) (lf 12819292335) (lf 1085498367919587536) (lf 963882483530252364)) (node (node (lf 1253401) (lf 130851414065166) (lf 1253401) (lf 1253401)) (lf 1071978771065200782) (lf 14020088513050675216444) (lf 8043744270026546003992)) (node (node (lf 11879653541) (lf 137453047332946) (lf 11879653541) (lf 11879653541)) (lf 5973385241) (lf 3195187) (lf 8043699242826365239336)) (node (lf 11437512784544570728470) (lf 778321) (lf 3252619) (lf 7600878312461798129716))) (node (node (node (lf 918820095555379338) (lf 9298122896727891165262) (lf 918820095555379338) (lf 918820095555379338)) (lf 1468220762757857351) (lf 136905641320661) (lf 8043591143241168617488)) (node (node (lf 120407060603019) (lf 9002902903167637831702) (lf 120407060603019) (lf 120407060603019)) (lf 16174948553) (lf 14093884494345342271550) (lf 8043591149838238384156)) (node (lf 130303739076749) (lf 67626072694811) (lf 3506497) (lf 7822230229749414133804)) (node (lf 12416639129) (lf 1621357445551554600) (lf 3383707) (lf 7896125296833490157620))) (node (node (node (lf 927837191354310794) (lf 129751499767816) (lf 927837191354310794) (lf 927837191354310794)) (lf 972891882211819656) (lf 136356019716310) (lf 7895981166252251250712)) (node (node (lf 14832345229) (lf 130852890460196) (lf 14832345229) (lf 14832345229)) (lf 14832804051) (lf 3547567) (lf 9297942726354516951070)) (node (lf 7583703087) (lf 8389369947) (lf 3342675) (lf 7896044227642150830124)) (node (lf 137451705688218) (lf 16040960235) (lf 900827138327379996) (lf 981883683269722164)))) (node (node (node (node (lf 110512261177481) (lf 963870384271835190) (lf 110512261177481) (lf 110512261177481)) (lf 16980091037) (lf 1080995317913600174) (lf 981891932828155950)) (node (node (lf 47830836387863) (lf 1163278) (lf 47830836387863) (lf 47830836387863)) (lf 61028197523471) (lf 139105067229403) (lf 900803496814116888)) (node (node (lf 99517413531813) (lf 135255768875116) (lf 99517413531813) (lf 99517413531813)) (lf 122609976533143) (lf 3490077) (lf 8043591156435308150824)) (node (lf 7852171301) (lf 8523604059) (lf 3309923) (lf 7896017207143898185774))) (node (node (node (lf 1155085) (lf 954873080621727816) (lf 1155085) (lf 1155085)) (lf 1441185969646010416) (lf 16577896691) (lf 981901280086278228)) (node (node (lf 1261056277933662216) (lf 8560235084195285319694) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 7583965263) (lf 139105067245757) (lf 981868290106933272)) (node (node (lf 11879653513) (lf 135255903092846) (lf 11879653513) (lf 11879653513)) (lf 16711885015) (lf 3391797) (lf 7896161319033439420456)) (node (lf 16577454263) (lf 1827025) (lf 3187075) (lf 7379535397975390371892))) (node (node (node (lf 43433863667727) (lf 963886876946251860) (lf 43433863667727) (lf 43433863667727)) (lf 113263121064130) (lf 1135043461982863572) (lf 7822320286348798918672)) (node (node (lf 981871590655615114) (lf 137449289236506) (lf 981871590655615114) (lf 981871590655615114)) (lf 50033618231379) (lf 3252619) (lf 7600977378459460927516)) (node (lf 1360147564766560303) (lf 121510733439131) (lf 3293511) (lf 810742499382820908)) (node (lf 16711622837) (lf 132506789159081) (lf 3506559) (lf 7896134304032744914996))) (node (node (node (lf 97316511015053) (lf 78074720927756) (lf 97316511015053) (lf 97316511015053)) (lf 6107553803) (lf 66528440393833) (lf 6715425574329711493144)) (node (node (lf 10551960982613777367054) (lf 1720402) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1098999269854716114) (lf 3211535) (lf 7822239229252087496734)) (node (lf 11879702701) (lf 6241820701) (lf 3539285) (lf 9298059827641410191404)) (node (lf 4094124061) (lf 139104396091627) (lf 963877533110681628) (lf 7822257256844736544822))))))
set_option maxRecDepth 524288 in
private def p14849 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf62519c13b025928c61fc89a8945f07642474a2d81f2086404b4439830a10e2515c23b021d0bae224836505d515762ae825887ab11fc1ea45c18b8201da514c10702d201da4ffc1b313fd289e0d9812e944b06d40cc4a2384a2269a510c2511371287e10b817f049912b625684a507162842228c47f08a1287605783410645286e181825a94330b3412f4a17827a04b24c6c98d09a928564a9858e94270994180826094130d44504830113f1284610d84cc941f07642464a0d85ee0baa505c2d7068609d2504c44905d9281e03f8054940b0a6c501c55f04b928060a281b9025d03ce07980dc93ff066c0ca49fd850e25a41714141828204b22ebc3550bad12a60da89f0894f12a41e584a693f716ac4fcc29904b9095e14c825693ef002c27349f58ac60a1a1f1c3e707c6078c19f848c93e70d4417245518a9615424f8c19f032914be29784d4928f06bc4a3445388fe114a2d1c5a3079115962b282e093df040403749ed826204b408389eb83aa07124f3c1ed13cd25be1fd84ac834b06944b749e985aa02224f3c1ef049927961a68096939306a409349a182ce04dc096498f84720442025c079009525ee166818f0879254e180829704c5175e14389690b1d173601d81010bae17060388165011516f60b6812c823b06544a9811c8b6f05740964119801a04622dac5990b6a11ba2d7c3fb049e26a22d6c0c1012514be2c885de89d314bc27445a781da01622d1c57505c1167e01c89e48b2b093c4d3428585120a122c9c1990a7a15aa2c7c35505c9162614d825c885710ac2c445878452263a28ec2050a39156e12889a08a9b076c4bd45338ab614ca291c5930a45000e2a680028a7b153429e45098a9a142228cc5870a31141e2c385068a5f16b429745838b7a160a2bdc5bd0af515162de8544801f173400745858b9a16122a5c5cd0a9516362d385ae8a2f169c28b44fd8b6e13f22c5c5c10b4513ee2e084fa8793167c1e443b98b2a0ee22c4c58f0771155e2c683b88aab162c1dc44ed8b120ee211fc557047d13a62aa823e801f13b4007400389d2000a26dc4db0005266610389c885d3094417442e784a20b9a130c24f04c1097e127825e85d7094417542ed84a20bb2029c21d00a5156611f83b9133215624f2c0ed01c5153e2a7823e93c708fc2ad855893c3040403849d5855a098a4dec1011379175e01d89d485730c0c4f042b585720efc15a452d8bae14b24f0c35312b5277e2cd8536822f067c08b49dd861209724edc47f08dd16e62d385b88b87169c2e144e58792000c272859e93b3040405a49d784ba1576001855d0b82136a4eac10100ed16962e085a48b4316841e449d38312021a062c0c5012d274616d81910111273e10f84ca939b0fdc21149cb8666027c05d40eb8412010407549c986fa113c25d46d18886094417c82ea8b5304a4412451f870a16a428f84ba8cab0e1410684bb01d2147e2e885930a3d193621f83d08afb15f432680490ca915f602180450da1154e2e784f189e215ec179450f8b7a143a2a4c553047d13d627a857c89ef13dc2a445118b2614424e3c0ab019116a610680ea8a030ee428785bd0b1913ce27985008a4316a42eb852080db01b400349bf937e15ea4e2c5370b6b17042da44e189c2000a4e1c0c10165251e09d81248b57251c1e445978b2e0f22215c4f30b5505f60be82c70855172e2e685ca9383110c1e849bf8b7a173a289c4f70a2526f601d80e48b7f0b942b9c0030ae6169c27044f98b7e13e24ddc31b04c526e601d800681af0e3406b80f8936f0f742484263849e098a1cbc39701d526d606b800693270ee44c982f493670ee426b898b0b11269612883248a7f0e344d244ef89de14fc0d049b1931a258a2eac5d50bae17224d7c213135b08c412649ab83a604ba4d4c44107a1269e01c8006934b0eb41e349a385ae10f22a8c551047d268617382e908920db24c6c98d047d267e08f8148933b00e402a499b888a11da4ccc4f70b29265e0f0851b83ae04ba1cbc3b90a3617342c542f186e60e741784053872e014c07c4995824e0522178c32f05be0ee417889938b1615e62e685788b2313d42c883b893230ef4159498f839211b411f84d7131b153c4c5c5d70ba9140e2e0850293130d242474987846208cc098451581a215c42db8514930b0fe4207498387c212424c0c187042e047c0ad451d81d6068428e85418b7a15024bfc44507a125f600588e692f7085c0c3824c92f30fe41e8497783c204924bac23103e125ce127800692e3068c4b7c139024925ae048896b013125b60f0896b868e03224b4c52b0ae1259e1d184d692cb0fec1e84963874e135a4b0c5cd0a35138e00080d10a2e138c2b382868b03175c2c0456d8bae15b24afc1af024d16662cc83c88a0b169c282455f8b0e157a26ec4dd0005139e00184e589ce139227fc5c109fd2576181895b84ba0b942b2c55d0b8215ba295c5b70ac913ae275852a89b3000c26c811c8aeb161c2ba459d87920b8c2ce89598b4e15ca4abc2e5033215d42c3853a929b0f244a6819892ab16741e449538a6a14962df852492a3253c4a683c8929f067c0cb494d8b3a14e62d385389297000c2b285b709b9137e26f82868ad3161c2b444df89be15922b1c59b0ac5136629285bf09b1252601b8006928f16642cdc5c10ab9137e26f859b0791) (q (ReplayFast.packedGroup 6 0x2d462228b4f849e25e25a6c3bd06d12d2e10881f096930fe425e844109492cfe1fc84a495c3066c5704b3395662b7c138814707620fa419f83269573140c2b782e493af12044cd49c5956609c40a38b3e930b10fc55c4283897a2612140c441166509f6182827d05020a0c4ad427d93ae09f42df446f938a11ba5a3c125024e04e45444b45837e05a4098441f82da107a258c3ef09612d0e1fa891685730a6415c4b4182ae257a526c35514992cfe096806900492cf60c68088942b0d542bb856b142a293219ec2ad13aa05b458f825f067a108413c4b3b885a0f9a2e3c5c709392ce6262846694bf297c59bc42d15412cd625e84a2966712f4232406181fa0182565c3c90aea163c1aa803515952cc61fa891a965f0fd44954b2387ea2482565c3011596098a513c4eb144d2a1e28985e0947f06cc5914a33887e1204231417f950e28cc09d8a3f025e04940bf8237165b26ac1264b2b942e04f454bc125152e048a594c2d115152c9e4d58a1e95430ab45504b25837219fa591c1e703311c0e1ac8702851b0a2c14642a585560a941e340d181a2066214ec3f3053a137a48ec3f312392c861f983c8961b01f402b4a5f93aa0ab40b68a850b7a2c7c5868a5e963f2754156816d150a16f452f801f04bd2c7613782608b6b11fc18385b48a2b14541714b1b83b2124258cc29b13ea162213fc30509ca0f242af857504ba09fc1724b178536175a58ac3b502192c4e28985d281a3034428c853a96230c240da8a68961f04c40ea812c961b06345834b0b837604c2584c04f01292c1e096813103aa0522582c1c3025d171e29e85c696070c145724adb86aa00d456d42b187760f0c158425d860a0972580c30504b52bfe1dd83c106490a3614683c6951f03044e18a8f015d27a6076809280b301544f4805895fb06c410c809295f70fcc4fd40e781ce033a258c4b109352be60df8af782d604c257ac28f14b127ae09889eb02592bce0a3812e95e311fc2da4aa987862aa45454a7d8f8609543df4a49837229f4097467f828604ba337c7b90df2027c33f45278a4e1bec04e86868a4f028c050866e88430a8c217842082b3046c524852682a305640a8824c95df13ac29e8a2695db067c5134aeb8a5214ec513c11b0266289c0ca48a787e6229a574c3030b4509b6136831504c12b9e17f834701212b9657185770b1d2b8e01a800295c302dc04b401b816e006a56fc27104c12b760cc81b308f9255e0f4835712ad2b6e2b982e2956308c40e2451f80662ac220ac20d0a3d05de0bb841486570754195404b8012012a536c02d14d92b661fd897e94c307445304acf88ba2b3a566c1e31599107e1fb841e94cb00d45324ad7888a11f24dbc1e3136d260e1a4898294b7079452d4a0f867e283a4e7c399139d2b561a8830105d90dc621683e486df0dc41dd836e95a70c2412d4ad1838604c2567c21b03be13241e08490959b0d144db44a1842a1284264442982ae048a20ac415085115e62bc850c8857140405e42c7870a12ea0bec2c7085605f2326c3f70c992b2e14b84de95930fdc216841c94af0ea452b4ac78aae0c3e2c1830e952b0b2c54a4ac587560c92561c18901152b061a382fe957f00c40014abd83862a122ebc0350bad0b2e13082cb04c512ae1fc8441097a12aa55dc19b05de02622b1c035053227e42b18a648233052c08c4ab98902118228dc1430a3600a2034c2cf00d126ae0ed89aa956f0f2c10b821b081d2ad60ab8126956709c412f4ab18536275a195c1d302490ca619583bd06512abe1ab82e2955b0d0c19d826095570dbc1b683ad062e098a554c3bb07860ada553c155029e0932544c14d02a6093250cca89143210ea4d1c9a3143210f2552c18514de2a2412f4aa38a360082550c16d08412a7e18282e0953b03b406e4a9b837a04c254cc1bf02612a5e097823703a6287a54ac27904c12a4e1c584ca80d3060c03480869523061421e4a8f876628aa4fec35313f92a3609381db024516c617185b108a52a2e12f8263067a09e2544c2d708752a1e09d8a82950b05b40984a838246085c0924a81827a04ba14ac2c9056d0a4e14a83c3052529fe23c847d067e124253ec1e1015d29ee07780dc94f3051c0964969850e25a41724a77945e11c41e840ad847202b41d98110856b08e41da82b5056e044416580ad04c129d60c38211049929ce09e812292b70c144ad4a718816103410d8395099129be166841b030a10ea536c00909b529ae1d9810a94d302a412e85090ac125ee20e842312f604b2533c235075e036c0864a6587ea0d641434a0f88e6283a531c33f091d26a61fd89a8863b0c7422382e89307078c4c14a61866602ea52fc07500e60ecc05682390076043252ec33d069602ca52dc34d0921107e216841e94b3016402b8189011103de1e080f705ee13fe04c809303ba0322030c4ff0a0601844a980a8828b05140fbc1bb025d07d60fa824103ed16c62ba85b094af08bc26a4a55875208bc2ac4a5393161352521c449148529462ba82e293c300ec4f04a4f86360bb2526c035050d292e4aa8a498a7206522d3c0390b4d291e0768098948b0be41744a43849e25922dac1b50b69018e0318006948300ac0034a3f8276048a51ec3f707a115962b2825c9477157c12c4a398062139a51bc24f07a1012e016804a946b262c26b43d98b16) (ReplayFast.packedGroup 6 0x115424f81c704f61bc40908748893f1fdc13d87e48913198c3c28041839e045402044558f3a09ec3c641c78dd21cf4090c1cf0a39005e00b848f09160f0422a83d107fe10f421b824907f62ed200bc24b048e071c0f281df03c6076421e843b07fe100c202841307a2048422a8b6309120f04196833f068a132425084930892127c28080170a5e1f2439087d10fba1fdc3de87f303fa08940bc82c106ea0e742ac452f8b0e14bc406881110462064178881e8b0f1ce43a487430e5e0bc43a3452f822a064c4198839106e0b7c47940178cee14bc00b8203074616440bc85870bbe200c3fe87ff05e30b0417845df844e294c5b445918d0213542ef85e113c605cc2c8871306ea0dec3a047138e6e0dcc39945918b222e54160873114de1c5a340c22704521c8a00bc3a30e3613542ef80170e3e1c741ba82c10b21005e0bc83a30e3613542f089e303fa1a0400b87128e37089c11487b08e270e8c26a85db0bc2143c4f180bd03fa02843d8452f8a5e05e438987ef0fae1f141cf83750582089c0fe85588a5f1c9c39a873f0e8a08a4160852e8e27080c0bc87131002206c113839f0a651c4e1148193106a20ac1cf83750582156233bc677100e1f2c0c988268cef0e8c33b87b30f7e1c6c11481fd02f2263233bc6770e52064c3924677840605e408a87130cee161c40247138b0e202233bc3a305be23ec23687fb044e14ca280c5010eda1d7c0c9877c8a0314043b1875103261dba280c7650cee1e3c38987830f2e1d6400b837b05820e7c28085568ecb0e8c3b282c10ed20b041bd877105e21daa3b8c3a3045211b44d947658eca1dc40c987528ed31da43c8822908da0dd44d94bb58992132c22a8a3c88030e5420084ca864b0efc1e28324976711041fc8b348633111c18c4b2d841e261c0c08b2c87970f2c2314a0396e60a7c5014ad384c22b4c12f4bb184a225225d7c0c1015d29061288a4096fb0fd45be42a385520a8a5d6c38f078d2eae015897284ff09f413f49db93422dc22ddc1b50a1303f44ed80a90a1216ea5d4c1bf14fd21de1f88876974f2d140c0824c953705a454d4b7192e22dc25d2cb8b047603725d1c16b12f52dc65a38ae1835209320cac1b50329281e0e18ad693a3274404482d50819277e01b8a0692cb1124128896493230f144c848e5836a2dc2079c24d13ce03ca18cc3190b870bb4174c2e904c60b2c1d68387155a0f1a2b9c1cd014202ea199c20f11c90c361d08333057a09542768581061914161d682c9078d12361a4848c8963141429c8ae085c315cc17043ef87de25542e184b093bb27744ef8a2487b311fc1ec859897432adc0934b9f80de236c03b4b9d953606f411d80ae85b3009c01082d904e92bf657e80969723037c5c880e2963b0a6451d8b20862b0c5458e4a2d945a024a290c18f03aa09320ffc39f03fe14825cdc18f136e0f744e34b9987f61072150c2bd054114ce0fd8521893226320bbc4d70a66058202fc17700be08ac2904a75846229d25cbc21504992b9e1288ae7013129162218a44858f08341634b95874e264e15e859093130cd44c943db87b626221cbc043072d14be1cf852e8dc30ebc087437986f22e5437083730dc52e561ba837b0dd90de61bf838306f2211a563c2df073a2b1a5c9c1e5069a03225c8c23502212b0e16a8ac285430e841504b8f84aa0284188490f91d2243c0a58888971b0ddc25d4b8b841e08cc1264a97952e04b250dc5ab1435236e167808a8a43148407f48c5918a067c46d420983fe0824102874e8a3b045428e473f8e7e0dec39a42598b560962151c2a3078d155e0e880be89e30e7416f832f09e2155a2aac3330aa92e261a28094970f04040584b8581be084c0f94b83827e050c126496f888a25ba5c0c251089225e25bfc271004903e612381db01f12df61a984de96470fc4591462f8c5e0f42561c051158520be4308863092e20ba2e0c03b021217025bdc3f309bd09762d5825c96f30a645324b7387da0f22142c02f07e20a124acc95912a9046e5b9811a96ef002427345b993b616e44aa4b7586a2137a5b9c4e70a51128e22284a295a70ec419349e5868a2792034c181026208ec126402980d200a2531c3510da113a62478a63068a0ba20afc4e902bd06060978181026128ae09f816502590106020851c8117063404549d3823e11924e3c43b0c9a10f24d6c33b07220f1a269c21b099112de1d1849709a6175425b429385920a44149839508150a8612a82a0926f08740ad466f85aa0a42026c04d13a50b6e16d8ad283af075c33748e583a626b21c9c16b153503e60488097072603e2337c341138d149e293866e91c323841aa8359126d2386472835311c10ad615a83b5145604c221cc2cd083610e25b8c30715732ae40544b6f83ba02ba48ec30112392c560378b1500e52da60fd8b6896db0b6c21d4b6b873203e227bc4f70bc12da60e7854e8a6714cc2f04b67818202c2569c191010d06560ca85370b362b4a5b2c237030a09325b1c3490911128e1fd84a296c3099c2ae4b5f87560f1a5aec9e508c50b5e16b840896b707cc11a80de96b303741d780e2963306bc092429d80660a722c3c3a30b0d24760198b18857f0fc448e4177857e05da5abc35101c92b860538ae103292d56076809096a7093c4a4433d954216f419e89a3831e268a5a7c441169d))) (q (ReplayFast.packedGroup 6 0xf6c3268982809b063c21e80430876005c026806308ae28f2031c465087e012404b405d83a2266410380bd0b9e00442a0814902260682026c18f087a101c021843b08260ff40f1801714b6122c2488acd08d20f041de833f147a1114223847106ce04d40088095043a0934111804d00ba0dcc1be837b109d017602e8063011603ac4cc85c90b9e262c28784d109ae05c424a83a30d6d03ae0c280eb0d0d06160ba83b70582135c3e587b30f9a176c16f80a1061d05d606989b3073e1fba045c0cd09ae176c287808b02e226cc16087ce81171ae404580d2819b0e7c1d1886680c7018c435884305e221a2031c0630d161fdc3f987d10f7a0b040508ac680c7266422785cf0a1e05c435d86bf05be24ca02ec05d0fba1a9405e885080bb018c3ed884d0d46203c02e817080c7018c3ec86a1017b05c4589899880c70e7c24a84d70bb2176c2e5850f0972266411e87d70d0a1ed405080bc809b0874126822308260ff40268847109621243ea8377073e125426b82070baa12e2026c21d049a088c008841302ea061406682bb05820134031883a830b061442d885f073e26ca0c2c0d310c61ad440c87ed073a0724050842a82eb0dd41c0886081d71a1434180eb0d1504d60a48af7154d0456227865481a70e8c4d940cd85820b0c32f408b8d460b0434e4043802e0f3c021846506f101560f684a480872b3417e81e3031e10ec02a843d068a093c505848f01a62b342268017078e0244021801d01162ad40a440438736101c12883cf07ee104c1fe81e3022a04d410884a504960dbc021863b0bf218e431480cd0ca9010e128836f08d205d42398043032618b4113864682eb09441b78193030904d60c7824d02d60f3c4e683b1037e11f2021c0430be2180430285ff0c0e17d41038375096d010e1608383026a010c20a86430c960cc44d941358bd2178c2f385eb041a12da08ac3cf0c5e17dc03d80430bc9034e10e8af9049901561e7824f031e10f421d83f703c6005c093840f0292034c08a8465071e282c02a8291011e013c011411583c6049c0a483cf14b6122c248898300462ea41e0866f049a013c11040d383c6049c0a48987049a084c04c8055800a0e3c1488091003a015203dc5f7082a18ca00bc07b13ca045410a801700f60944127827504120d6c0ba81350322009404b804917260c8404c81f501a602d40e081f28323045410a81350322123c12181f2832306445b681750776045410a81350992132c00b83cf090a071c118823308fa0ec44e641358412073c25e8134839f005c128839082eb005c1e3839904a20d6c03d8098822b08141048395022a0f1c2618135952204b208ac395040a082400b824f04ea04d40128191087a12f40f28b6d038e09441ad811503fe0cdc03d8005079a04bc11b823908460eb407281930c3e188c30c86390c3a18fc307864702ea080c0e782c106f60cd452a4135840a0e54226801703fe09441ad8209066e045403d8127120204d413d8872826b0e6c43a81350c2e010430a41e5802e0944102835b00f6079404b4395802e0944102839186b601ec1bcca5b012d0d6e22d839105fd07fe1ca81fe8413078c0c789b7091e071c21d816b041204c219bc18b080a10f213dc24f04ce23c2125c00516b1064e12888e0830b188c31681930c4904561028115030a26dc0974185822a04bc0f1818f038e2bdc21d4115802e093c102827500f6188431381fb03b228bc2488635044e082408a81850259045600b807b0c42082430981cf08e618c431a83a3089a11a421e843b080a104c30d84d7022a13bc2ec420983b2063c0df81c6840b279403dc0170436077c22e807b09220f045088405040a048c0d84205879e063c5d4824c83ff100c14741c7887a13141264177874e0ee20b8c3370aad0486116854880f7077c22e848a80930d340f2848e80830b041bd8988802f005c020844500f60924125812109220f0402484cc8243010400b84bd15b210da03dc041002e2b6421d4041802e2b3c020843f14b601ec123821f17121242075c3a3058226ca03dca5b159e13241c883990129017654380458452259a020c041008a01261ff83d0808b10f412484c680832b3c00b8469089a120c22d89c717360f4412281710492062c0c2819107fe100421b89cf1526104c20c81c7008a01043a687530d9e1c443c0822d040a073c4d8404186f211a402081f3009201ea020c3790dc61f6439b80410cc1012602e804880f71f0439586d90082196202ec2270932258c2ec898b0a9601743628b690da5012639886df0fa620a40e7822703fd01161bc846903e605dc024827b00f6196c3e186db008a1cb203dc27b073e089c24c84d70bb2262c2a5805d08aa2da436a405d83fa03340f5404980ba0124113822d0f4501264b185d90092258436e80eb0cb9017633286e70fc21cec022c045024101262ee84f313160aec02e8b690d92193c024871880bb0aec36b86570f420126024805d00f505de23481770ef21d6c38a878b044e0e9c51a8b6882ef11a41cf820908e60d6c32887730ec21d2c02e822902ed0d6e13d875503261d9a104c39f0412089c24c848909ae17642c2835b04f61e2416f878684131ddc32886cd0eea0cbc1618209072d12261cf8499019a1b2c2ef86c288ab1b2413d86c6838f0de40e387390dca12243ee41c78afa) (q (ReplayFast.packedGroup 6 0x122c2348015010e0ef402783a3082629bc094816b02da027411480450142176c3448545039206dc04d80a3022219d204ec6910f762054405819103a2095405d83110b02142a043c1e309160054234806306920d3419683bd0826021c3608843009e29bc42c83a104aa0274285856d0b020a845c7831100b6209404d809f046e0444387409d8ae616a2043c1e3091600540318349069a0d1419683fd010e1ad434f868b06fa26642e8806714de0704356408783c6122c00a8063068a021c0c2804f00c60d241a2883f08d20cb41de83c107fa29bc42a809d10c628f456c844706cd027615e825507420ddc2aa84ed0b96160425c83530615021e0f1848b08d2018c1a4832d077a0f041fe818f06fa01743af87d10416019c53787e50742095415e855509da172c2c084b90616124c16e82df06ce1fda033c1e30916013e0bb8130802b018c1a68345067e0ff40c781e3002a217c43487f300ba1aea00ac46900c60d241a68345067e0cb41de83c108260ff406d804f10ba1fc44208015045208b404340158f32104c0c7809d0e1a005403387ad10ce0334537837302be215a04ec1d104060ea426b85db0bc2143c4f180bb02e60274043c7ad02522072033c1d10826063c00a87ad14de08ec42b83a7057a258c4d985db06fe143c37780bb01aa026c086401583a21e6410183f702ba05cc4e6823f0a2205c400880150cd2019c4e8404f87fa104c03183c1077a0cb419f8345069a0d2406d8469031e0484027815d02ea06143c787e7026a05cc0e8854f1316135c26883a90926125c3848087105905d60c78063067e0d140908469065a0ef41e0841307fa078c1be805d0eb2082c0b9817b076e0ea40ba86fb032612e42ea84d08327124c24b80870f8905ee031833f08d2104c26b85e113c607343dc817788e228f2027c41307fa063c0f1804f06fa01743e5879f14de1f7c1d3815f857a26ca027c413030a1e3c3f3883d0f4a07445378853074e0af44b189b30bc20e041c289e3108a1bac0bd8667009e05b416d412187fa078c114822d0242017440b81290f4904863dc81290f3d0176227805c81b71abc343869b0d7226641be85c90ba2262c06d822d172a19ec53786a881b711a426b84d107520e7c24984970ce61adc349808794ce036c18e836a80db063c21e843b0086018c1a4834d068a0cfc196804d08260ff40f18017089a120c2328281088601b4043812102ee1a1c34d86b913320df42e485d11316064c53780eb0cf6057c35b4193972a1aa20bbc18f07fa113409083f7065a0ef41e0841303261e643f888410342108c42b812902d62074126817706e60dfc43386ef01de0daa0bbc229057a0e9c0e881771366144c0da80ba83430744101832d14de03ac3d68867045a05cc1b989e30afe0bd20c9c32d031e0df402e87590f96082c0d085c90ba2262c5ca87df14de03ac3cf87ef02bf08b41cf849509a9048643487f300ba1aea043c01703c6010c026818f087a10ec031833f068a0d341a4848300da0ef4140846504c2110c226832d0782104c1fe808714de04a40b5816d049a07e409081610326057c1b3886a82bf0df40d0805d02be17443f281c18742264a0c9c24d03f202840c981c106ce20820e0c37d034201742e88b950f6d064e405805d0f6502862368229039a028402284f7036d05860b081930b9206841b386bc83430df425d4193931601141b3868e82c30d9c35f404588da0112090c24d03f20dcc16f81150242058434e86910d5611b412a894282c306440b087cf061a1f8a0c8c09b013e02840888700824320943fc86c10142058208ac2df06e60642043c32d077a104c1fe89cd026203ac043837305be045409081918aa62e320afc7d100ba1a7a090c2df02421fe40af89af0129057e0c887c68243045416f837302be06840e282310472064c0e8816105e6027c2bd870f0dee05cc090419383261b020d0c2df06e6026c0b086c1012a26bc0c9c6970323126448d416183a20bcc2bc80ba82bf0b7c1b986790efe074427882f3058a15fc3298513139602ec379809b0472019c088411583f20934118811502be080c0fd877a82bf04543ae81fd0f8d0456105820704021d3a043c087022a082c103875a822b1e6c10187f4810f021c3d786bd10d61e6c3fa822d02e607440af408787fa0df425d85c9131614b404387a10fee1d6c116817302c2016c4c8408780ba19f435f822d0746135424b869503ea26bc06581150cd901b60c7843b087a0a0423282610886113420983fd010e04a40758135030a01b43c886b110c21fa443187a703a20e8c116817313c626342e9882f058e26bc3764185830a1e4c10187ea830b082c103875680db01b435a81850d6501b60c7843d089a0ff40c8879510ca1fb43d58b8d03a205cc2e989e3045601b43854191873a063c21d8413030a1e4c3f587a903a208b40b9823f0a6614444188231038a026c5304185873a063c21e844d0876104c1fe8495171a17244c58a5709aa08b403686f4826b21743c787e710be1abc3d2885b041607441168173073e12544c640eb877a0f041b3406d831e10f421d89cd00da2642043c18f087610f41fb840f150a049c0438148817b02cc088408780462c24043408b813e028437f406383c6022a026c043031e10ec21e81e300c60134196808b936e1934247406383c6) (ReplayFast.packedGroup 6 0xd161218ba884b30c4c12c434183d2164c532406187ea0d64030433f86b208fa11dc03304750b2e18d82cb056e0ef408282e7152908d611a81fa866b0efc57a4083810601ba05cc30301710cc61f9890484b30c5c12c432d833e2332192c24f13710c7601d80ed1619025e08080c1012e2eba188c04113ae24ea187c2ef14a10c3618189590b1d0c2e07d8b5685fb16ac0ed42f3857e09ca178c355006a0ba614c8b7a81430fec0508b9885cf0c6c5b342df8536256a042cab315be2dfc1d88085056d0b6e4638903120a0fb412e42d7860a29a2073c2ef05be039a168c00d110d0b361338b1c858b0fcc162406d8da201b452242c7860627ea162c2990792137c2af8a08858700bc44142c1836a292a036c30106a201b215ec3030b7d0aee5ba821c854328141e4429d80161392116c44904590a3600684e4828305940a0428986062bea111c223047d0a060cf800b13ee2baa0fdc14714f209c4559843907cd036e06d8aa103f616f213dc19f04e909de273853a84eb25542d08539144d09ce0ea83c884b30f1c134820c84ab162c2cc424589d6168211fc94b050d08f614c825c84770fd4272420d841a098200dc0b30266006a11ac14704e22cea119c24712d508be1c6836c841b083412f422d86360ba4527422783862bca111c9530b7d0056166801484430b245d6421d86360b9a10bcb8501c9083618982a4812f27fc04b40d984720364370420b88ee2c6c23e4209843e2daa030c4cf00c1039e0738098840f11241ae8a0c840b10cc1f14203888628f2100cb73053e28ea0ffc2ef096107ee1ef89a283f3242c0f488dc83e307c4006800910e507c6442800b10d907be09b81390499079609b8139168e06ac12641e3941e0764246826083bf0f6450985b883b70c0c2c441d58066139a0e7c033053615720e6ca5b0922078c16c41c98386270a0e3c305015107061198b968343078400e80c88327093c4d24077807601da0c8cb830259062e01c8a9c830f079c4ee4185860e1422085ca6b02160ed4131418382622c3c5838245038905f623f8307036a11bc254417b81fa23920bbc3f1149905d6592824c82e70d5414e417182be24120b0c5a5082d057e1f98aca82b7002c43a415188c211941a28a2e829705940318ba6816b070c05a4135848a2e92090c2fb16b901b61f9806c822b0efc2e0410d87ea27f204fc22f013d01460ed805081d703ac069401587ba0052074c1d514e9036e156825e81a70e2428240cd890210fc22f821b146502f6552812c817711f423c8aff064a0ecc19f83c68173256417240a1859a108a04fc3a901fd014e03882af00a502761e389ad06822bf2045c20f0121017e25f805480a70a9c1e3404188820fe402083d080a3061c4cf40418502028422084bd08be0fe41278251017601440298b3f00820c0402f8245169501ee1e083c50521017e0ef844106662ecc23e848f07822d32029c09f05a20b5a020c0a10176010411a8b4a8083014422084bd0502117c05080bb042e0ff42268493035e07c44ba824502b62ecc01f804100a60a2c04980b908fa0122020c251049e027402f833f158a02bc046807b0116190432580410c75022e20a808b0bf9014622084bd0502117c0ef80a1042e01440c5824d130e2d2204ec60b0c221824045c3350139017e30686370c7a18c4322804187520102028c441097a02841fc840900a2274c21483e705a20a441c48bb280a312f41fc84090882117c24380a10502077c05e808b07ce09cc028815105220e2459a4051888212f422f83f908120a040508487017a022c1f38273017202ec02983d3042e0ff4226824502b600fc028828d07362ecc1d683af094a0ccc119805f082a190432486430bd20cbc066408b8176028425e83f90812014c220845f090e0f4c14083fd089a0f842a68981007e0a2c028828d01720e6c5d983ad01160ebc252823300f6017c20a86410c9217a419a80cd86fe05f202fc5ed0c0617bc2fd85ff0be6028c02f40bd87f2102405e83e70a9a261c25240bd849e0b4413b40bb8502028422084bd08be077c1fc80bb081202f41fc84bd088212945d981ef0712054414840bd897a0fe4220845f0502077c05080bb08120a2c25281ef1302287c09640bb87f212f4220818b13ce1292050c441097a117c1fc840b0502077c05084a5041e08c45b28521025902e619f8bb307122d7a002c00500ee01c40c18b8a81430fe425e844105022cb4252409f869209d204ec37d05ea26fc25a409b87120eb41b4408b87f212f42208bb306c61294043c20f12e901b614c89f513f1019e1af82f705cd018e0df81bb049901862e38a2480bb00c4030404f835e0262026c26704b1012e01b807d16290116076899c808709442238a3c802f052c144804a802b005c0f1818f087a10ec1fe84130086013403183c1077a0cb419f8345069a0d24036848b08d2005404383a304c2013c0338a6f025205ac0b68a7f15ae111c059811100ba022c34686a70d3219c402282550146176c2c183108117028404588130dfe201411782bd04aa034c46b84b311b1017612681f900ba026c008899480bb0174227811502c1026e1be80b3022207e41d1809b09ae17642ed85cb12c2143c2c184b9092e149c1888a7d042607d405c866b019603a204dc22f045202f437c404f80c60cb41a6834903c6)))) (q (q (ReplayFast.packedGroup 6 0x8d6060826a838f071c11a426b807609ac2cf80ed130e037c4f581f300ca0844022426b84d623f2136c1c7119909ae0f8841304fe08d2134c27b0b3a0f2413a82ef0aea066c1728301060a09a421f88cc84d311f423b8063172603bc04a426384f6244a12cc03b00ee01bc46d812c8183104c080826304b20304122425982020964109820716cd0966131810100762a6c524815f02ca093407780dd01be079c12c415f960e01bc03f815e84c70404209803b0282280454d824d01de037406f81e70422096406080b506420d9c1e182b10712169c2e64259840e27640d98258805f0c0c14c802f050d09661f9894c848b2b445828a4902ca0522066cb4502820514066824c84870bc4493417182da29e40b84235919e234415c88ca815b02b403b4213820200ec4de80df0426261c0f9408382ca020a0b8c16d161e16f4542803b030628ac11a8223038a2ac4157823902e108d601d810101ca01bc103801d170d060e2de816d00762c1c0c1818d13dd05860b08598845b04b4583818d00e5088e4f68076831f0c1455c40e581ca26bc06f40218042265c12640bd817a063c50c420d955a0882034c1c300d1061e1d6836682e305c405440b3830e0832034c0b50166265c03440858532021210ec1c3151e2b42106c95b06162c42103c3ab06ce0f041914205876204520ecc24b131d04fe57981d9028e0fa2060c0c103862b44582813f173a2ebc080816e8037070c00d8b048403040450e89d881a70b5406989e083ff0c1458b41fb84ce08020becbab00c200a41278acb09ca23744d381f082f705ec12781fb02fa0fc41ad8903034a297c137828083f705ec198817c83bf279c53d824c815300ec4de80a8834b241c518890282fb01841e48acb11ba093c4fb89a701e905ee014887482e700d4273417186ce0e3406e415f973e04b20aec03505390446122811881b7297c06d405d836a0c1c27081ff05c100a6030805d11ba00a40bf88e7049e269c4b989b90056227c16881d51642241456c835b121602ae1a9822280530184014805d02fe23742ca88e702fe02ac1f58a3712120d6c48082d10882241c0cf817d15de231c2d98b2501fa114a055c32501550326078809881570ad414688868053032401440a5806e0e241c68b0c80bb017458f817100c10216052826880bb05fc02e402980462b7c1388ab3046a2ccc579814714f202ac042802880bb0174030835b1595029618085d680bb0174030824f15b202940af88b6814b05cc482405d80ba029456f831f046a2acc56f82b703f6093c5188204814b0184052805c821f0fcc47640a591ce029459283550b5e241c0cf890902222402052c023021e0d5459280a515960fcc49e893f1272067c088c5b101fb0bbc0608afc814b03f4565405d80462ccc02e85af00c2231c1aa80a5022223e447a889d060e16ea088c90102fa2422052c8b902f6250202ec0a50046043c02e815f127a235449f817d127101760118931126a22c449788d312660fcc0ef81b50b32057402e410f91ee23cc0b9889c814b029407ecb4f057d0296565806191fe008e052806104da01844dd829700460a9407e831b13aa0bcc127894905ee03d415d40a5814a018418d802304c6098454a82ab07822ab41a58b870ab50296030831b04c6008c18a82a5052e2d4c07a80fd13aa0bcc26f8351014903f6116806186320182017c02f112103d6017888681c303d407140d987ea224a064cb53138902b646d806e80c3008c0568061055a107c06d406180c22412056c06100460cf448240a9838a041c072406180c2008c51088dc80c3231c48480a9019607e4030890a8153112406584130046093c1038b530b8608341808313062e09641e3826b011e28b417c8979057e02a2052c2f70439023e4cb80c8807b09dc0cc4025831a0162011c31901b200f452182070892170c1168313062e0f1c135825f059e008c012851b016e04fc056808f11ba227c2e18301118e03f4052850716422412047c2eb06ca279c04780e0815b0444056824100d1036601e822d048600f4224824f1656170c0d289790602231c05480b187e2240a054c901120e2bc4484406783ce253201ec319007a05fc01e824f0152001c18d8b2b04c22a54556834b14ba087406c80b0807b090c054831b04c600f42ca810f05cd00f618d8adf049e001c01e80670595090e121835d92fa21d2085c87f001221c2054c89f0152231a07bc35f10e902a648580a902fe0d7443d82430012225407b8a230216238c55581f503f203f4381435d848600040da835d10ea0da451188dc86d3090c1afc009110d02a605488c686bb03f40f4835c8153090c054835f036a24221afc001069a288c46e81f901fa298c06840a99212090c0548a23069902a60da88dd03ea042c0fc80fd144a1bf429b81e30a061c1c382846b01510d761ac80d086b70fd448542f387e60fd449342b5805e00cc43e4167849a059c0c8426f8066227a087c2b5076a0e4c08741a588860d2417c81a504dd0a8e570812684df06bc27483ca83bf04c409681b30266077a033c06704c6098413782a28487090c44f8965049e11244bc82f284d329940f485670a722b72121c23b115a0fd41e48bab09cd08ee11d890a840b09a41024135848604d207cc1e101f10d3616888e6858700d4161420384a2080a1a4c2511381) (q (ReplayFast.packedGroup 6 0xec042818b0092057a042c141020228044f3818a80cb0a641e485750ad207c413f802f06a201cc4de81e7129a06cc03240478202011c4de407391920a14440402f805e0b92038c027049a03bc07183510125019e080824480cb080410289d8807b05b401e405b820229ea029c95d121101260b280479492279a01ec10113d9008602380610092008402388dd06de07d4029805b150a06cc01a891b111607a4006803c80a707d4598836f00a6016e4a4891b03d20d643164053923600d4486888b1232003414c833e809323ac023c021008e036c46e82f31595011e029802111ce0dbc02d81f500920194209816d150a16f446e81b3026600d41ab81e90332255c06887a30a7614d41d2822b02c614642ba85250a62033c557852309ea0dfc19780ff05ea0c1408b8889008e139a032c02111ce01240fa805311ba00d4179836f00ca019c444800d09ce2c84488406788d207a4033888d010a254421f888e80cf07a41ab805b001a05cc58185290a7617140cb8199093a126c0ce81b3045204bc0db81330a8e150c08c85230b96027c4cc851480cb07a41ab82f300ca244448a84cf10710196032800d061a2242032c1e902e614ec0cb819b00ca0c34492406583d20d5c14c8b7912d204342b3851701cd014e01088e70092245c46f889306aa00d40068b0311a2090c55e82bd125901260fa836f006e001c0fc88e10c59008647f803b12e600ec0248073004201f418e80a501d601c2010c07306a201240328067168a00ec0038a2b079e0f34010890502da2a142de8a79032203bc02980a90666260410d824b06ce0e242078b230125014e077803b035a0484048809903420e1c062805280e700ec0328b45042e04240248067000e28ac1e783cd0042022c0b68a850b7a06440d980ef01c6079c1078211042a024404c80c7003a01cc110840f16462532045c0bb0366018c07780e303ce083c0cc80990a760bbc2ba8911153e232a033c10103862eba032c049004205c448240498042019c0248b4500ca269c076808f134e0f3c076810114922b440e1818b048a052c23c820f090202a2032c35100ca24140b68a850b7a09640d9813301f60354045819b11fa07c40c781591185022e0b68b0f12d5019601d81011492070c55e80b5048a2e9c18080ef05ca03742bb81e7041e085429e898511ce253c491404980ce0d440248207011601940c3816d038101964d380ed007628a403282228117040454d89d9031606cc0f381f3041e0664523830f0a750126010890502da0124080825880cf008401d8213011607c40338b45042e042404a88e9122205b454285bd161e06cc09981590336067c489843f01822c1c1168249054e07cc07180f1078e0bec241846281832d1401d8141130a093410a821f01c5025601d82130116019c5a2821701f600844738095120a05b4542822d03660a5c064409580762d1410b80fb0426022c0f88141028a093407780e303ce083c10a8985120a2a142de81b3026606640ac8537033e140c136408b81da167c4c381c680cf084c010804902da2412010c03b0116001c1e7802114562d141f9806706a20304013824d01de024e1e4859d012a15d417781b305ca024c04c8301018e06b40e6847a8183019c1a8808b004228ac5a283f3028a2bcc12681b301de0252054c099070e2b9a04aca4b15761672033c03b0116001c1e7802114562d141f980c1042e02ec0d9806700c5022e0108b450182239c0458095134e03b4047c1c704960d9c1e08387011e27a204ac413030e0d445a283f3007607c4054836707820f0c078838907160e1c0478095033626ac08a822d02ca2c9c21d8149082204bc0d98269121e047208ac1f106a20fcc0a0826911f9022e0108b450182022c2cf80ed038d022e0108b450076085c1f980c111ce07c4045813f022a098c4aa843f0a7202ec0dd8142822b239c060802100762d1410b808b027e0fcc4aa8539028606ec05d843f0229050e0b2803b02960524077812f147e038a09fc03b028a052c07780e3041e08544c288fd022b07c41f9827b04fe2332045c03b168a085c07d81310366022c0a0822d052e23f4064c2d7118d022e09881b316160fcc126806781de019c0714021882600ec0108115030e022c03e80a500e301c4062c10906cd022e01d81150182104c010818714520d441f988e7027e009c045810906ce0e1c064819b04ea000417488fc811700ec5148a2b011601c2013c9971356050c01380c506860b62045c1c5049a04bc077801d0116037209fc3f315e6071409f89ab04ca031417782e30ade15c42cd852b11fa00bc12b41878562061a08ac0210182239c01d8115134e03b40e0816900cb071c0c5824b00ca0d9c1c48056838f07cc1078232838304c458789eb156208e40c5411587e607c40548367078203c41c3808f012a066c13a40a9875a0452024c13113d608e412c402187e603044738413007608d400383cf145609ac0548169042e0194010824701de071407181e7165a07044a8809901220bbc0248461038e16741a9894480432e0c01041c78076001c51580a902d2085c07d826b079e16641e489550a0615d429c81c7036604bc33f8b8301de038c0f38b2d0382065c04c809105de01245748a9f08c22312054c131161e2ac4054426b80762bcc0a38a7902d2085c0e280651545) (ReplayFast.packedGroup 6 0xe45ad859e80cf06a40a98126809f0be40274065849a279c030c1070315017e480889f120e24240c288dc80ab2a24091404b8252111453f4049888a0284211899105660ec41054047954e0a8a020c14d1512279c081818a807b09541eb4021848e008201ac02315a500c61e280d2805b00ec5144029806a000200ec01d0001009e1dd8334801b10bc20d8a8a800702ac460400191ce227c00680010006288c46e802703f20d6c4a8890b120e0d6448e8a44804f112402f8b810161000e1a680028003000c006802711fe0a6c485800116f9009e013800d006200b401e88ff005223741aa82df043a231a01ec00d0062000c47f834d05362424024830306aa159446e82ef007203b405985ad118d00b601688ff001a00c4198829b04ba0a8403088c6805b23fc198803d0019009e006803100060d34016804711fe02c4129804111ba009c4d340418536175c0ff83010081011e47f80b1007b0bf4484402d91fe00c4006802d0536240c4828a0300c20b6a016c8ff12120afc17e402781da009c5798145044e012c0ec818a804f0fec2228027007a012c023802d095a02a2029c3f31119012602988fe8007000c44f404783da25ba014c4450051000e02a800300ca080c0ea804680070154018800d00ca23fc01984e70a5214ec576829b000615840ed890904a62bac0cd8907087e019c57c802702ce131423282ef021a0122033c14709020dc2032c33104e5018618081c880ab00cc05884e480930124485404b83da261c0b3403182b6227c018800d00aa012a02fc29b00660a8456a84de80b72bec56a82e880ab00cc14d84430a3e0c041768351047e0fac1a4404b801a08ec47f80498066139401984db0b36076c13e851f06022424020ca07118d00c644f8031019600cc0ea853b120e067c139894f13e2136408d83f5044a05e40fe81cb0aa207aa018c35d113e003446e804900962afc2b5804104a200c44d48904806300c4036404b8092003446e8abf0ad6012c020c0411215012e55f856b0ac200c414d88ff10ea2b940ed817715b62d8418082ef06222402024c8dd1472011e29d852915da241a020c29b14c9003647e800d12160fd40be403d804e2e8c0b3402d8882017a014caf900522e0c0fb816680530fe402a4017948e0d1c5aa400d91ce003447e824f00c200a444389a7000e2374015889f10ea0d7455f8281142a0fc40d2400d801a23f4127803d113e21d4016828109ba069427e8016807b00a447e4035806a007401bc02311f900d600e803512ca00d400e82511292288401e803711ba239c2d0888d001a2b8a01ec01d144209444a482c3058900de5c082be806b00f42de8133150a06cc473801d04a200d446e8041040600dc597819f1292056400680d8806f25344a481e9006d0106591894d03d225244908111112500f600e802311fa0bcc00e83c90ad2288446e890b16f2241201bc92b1126003413d403594420072017c10101b90076473817b003900861b089e701c1007600e88fe803f0a64142401d91fa0084473803507f2007c46e801d088a2d14042816d150a16f455e8b99036604cc21684310a42273458384c10096128c25282d101362d2c581815905060cb200ec02111ba0d541fc808b02da2a142de8b0f036601cc564802f007a0bbc07e89eb15fa09041188239003a06c40378099006e082406b84a6807b0b8c2bb853d13e2241a017cb070862107200fc021006a0fe400f8445168a00bc0b68a8500ca16f2017c0350042007c2228b450076239c0178041007a28ac024833100e100f60338331007a0d7413d404180820bbc0238a2b009212ac1a883310b3901260f689e700c619fa023c04105de019c19885a3060a231a017cb45028205144f3824d005e020a01ec923047a2332017c03b00b5007e01d8021006a0fe4473802f02da2a142de803d161e01dc03781b3054e0abc0c689e701ca03741a883610a7e2b240c1801f003a01f433789370506103c24584c1013a0d3c04782ef05c615dc29e89f105a2024c13e88cc805f00ec01a88e70042021c04a82ef00820cc42d0802f0a7a025c0038329079e28ac048802713ce18ac4a88303125100be0418021120a0f242ba8569020200ec0af804902ca011c01740958662024e5748908810f008404380838662020a048c1e70b4214f459f84c1012227c40d98131025e05a45c1409192820b1c49e408f94562a6c0ba4087828200ec0808a011536077a023c351008d01ce1fc8441169212f40748087081610b40a840659732148402ac4c100a900d6473802100ca05b454285bd07f62c3c01a8abd173225ec2118a7915b20f74157899b03ae064c19d80cd15f900d61fd816d00e6237401a8a7912f500d601a8355011e21dc1f8800b057a247a047c3550172057443c4073807a00ec0b68b0f0b7a01bc0c689e701ba0fec0398a79174603bc0b3407382da2c3c01d85bd00de06344f380dd01da0962032c02100ca01cc045c8dd010b0d5401a82e9120901ce15f83c90aea01cc041c905047a231a039c1c3020202d40c0830113e6011a032c06511ba0afc1aa803501720ba44924065857e239c010806500e6020c482823d0512233a041ca2b007604045928a9b01e501ce1e485750ad20b4413f890500760a64017807306a20404041804680cb0afc01089050532019416d80498202))) (q (ReplayFast.packedGroup 6 0x28c1a040179136016445a400d965600a2002c0f70015000e511801d01da00e4001800501be041c0068a890346024c5aa400d800a167c07680030072037c083800d0202071c0f68a230b4e277c4af804b049a068c01e40058006005c1d783ad031600940938a8d000a2522012c017075e062c1d683630006054c01681f2802f000c00680ed0062169c0a9801707820e1c4f48a4709fe077401789871511005e01885a70006009c03f802514460d9c1e380170346279c0308a888063000c013807f001a288c1c48ac306ce019c5468064804f00940768039133a00d402b40258006003451180ed00720f0c1e2808100ae00c416484ff004a0bfc5aa896d16310096076899d000600e40d18a89020e04d403a4003944603b401c80250006267402b815300da00ec1c48026807700e4076800300ae00944ce815300da00d61c48157051d000e01d8025006a0e2416a828f0852000c59e403b804a288c2d3803b02a601b400180890786009e1df8366804b000c0768039004e0f041e28a59051e055c21480250089009e013804d00a201040228047167a048a028c0c303462d52026ca2301da00e427f8b91070e0bfc0d78b1916aa07844b54027944603b401c83bb077a0d8c06f810509fe0bfc5a0802680970f041c784fe805f00ec0018a2301da00e40c5802f0206296412683c3078a030c0d38072808f011416a85a6807b291c5608b54807703b401c80570312169a01ac06700d90026004816080570024160402380120132010c009143500560048aca8023002427140038006269a006c949000709440414001800622a40008b41001a0044085800a8023000c454800116820ad2006c0031152251c0004003800205fc00680030002008c0ab8a73116e21c416688b2801b113400188a1002202f4006800102fe00545548a9700422ad4011c10b056a002a008c001027a0042010c4d300a21042008c011025d005603b829507620ef454a400d9756002c0048003089a0fe4127800112fe003405e817f12aa163400a815702150056226840b024e12bc0cd807080230004096823702de053c091400d800204f45408a1703c608dc02340038002000c4b88aa70041000e0b5812d000204f4001800d02fe055c0b589cd052e00ac450810b0aba016c438400d800204f4099801107ee049c4af8a711152109400a8043001a0d1200ac0090b32162c45983d511750036000801112be05ac54c844a8007000459583f7146e26840118011000600ec098800d089606fc5b8400d80022d04001c001165626841fb8a370046093c008817f001a04b4098842115160aa420e8015000601ec1068a77152a11d41938019089606ac59c401582fe2a2c0118155023e022c19b8063002a112c2338aad04f200d2001c00d07ee00440988001146e2cac0bf842115160aa4001826108ea0fdc2078a370046093c0298127064e2adc22c83c10991000e004801100022cac0bf800d04ca0fdc20e8425025a04cc08582b5007a00240118003117d00360008b2b02fe0fdc0258079001a103203cc07708360a4a03bcb2904bd012e0b5800112e22a9a01dc42902ae2ad41fb8a3702fe05ac0f781e5156e29c41458a6f15150046008803b114501260048598807700240248b4f115200045a88b2b117622cc2da803b112d012602488af00022cac0bf8079117501261fb800116562be44d0807713562a9c12681230356012c024407990e2002402d8a1a80df00242cb405f80120f2202ec05d04a221bc4d3800907920ad45bb887c80bb226402cc011117a000402c88a906b207a41f7405b84ce22ca02cc011009d011e0b7843507c9004601188a112ca22dc224826f00b5002e272800980160fcc004802316862594488400991fe004400488c68023004400580b111fa0d6c5a78906802301f405882dd003a002c008844d11fa0d6c198824f16a22cac023890904de06d402f89a701ee0172005c331001601bc03e801100b22be44ed80f680b3002c595800b00de0024058807d0022231c07b890112122ad4133808e801701f4037800b07ea043c02c88ee80df0d6c00480b1170223fc13e88c680b3259400e4047966e0cf2004c0b1001201644b880470661016600e8bb1000100260588009066200a4037804680a7006451e8155174100ee1c98019048e021200cc9a1072609340dc80188043021c0914019872607bc0974009805225c4058805300b200640ab8aa7037a040c05780b7153604bc0998008803300644b88021007604dc091403b93ce09340de8103015e0374046812680430064058807d00220fac1248021098207b4205840f05a600ea02cc01912e202c403e801107d60e4c4d08aa713ce093401084c10816103c217803b824e086401d829080a725c405882f3008f0e4c4d08046807700bc02c401992e202c454b8019037a021a00cca9712e202c400c80af0206021a00cc0b7152e04cc01c803b12e202c40438393001301f402988a7001201e400c84fb14d9024e0ee89768123074c5b7408f83360652025c0010272012a045c32b037a2a9a043c1ef010b2a9c4e4407d80fa21d2041c17f003901f60bf802880ef25c45538126805700ac15a82c30b7a041c056407385fe27a2038c8b31172114445d404f80e21b44522804f075608ba038c2510da226d4027406f834603e4092406d81da) (q (ReplayFast.packedGroup 4 0x5fc43a800511fa000c133806f0092008427c859b1212096c58083010036231a002c24f000e03d4016800511cd001e00a89a711b9000e0068900800300a40bf80030062000400c8067005100060068037005a239c4808001120624142138007113e0a7c0088009027616da003c90504a2252444380011206017c2b4801e800300dc014800700020034005400582fe0012005c17f10ea0a6c0118900800f000c01482511292001c07a8004800f001c09d812315060494045812b005e01ac048400380522cac48080030016111c01a8025068a00a4033897103de0152001c00f04a200dc0148035129205fc0018011920a21d40fd89028007000c00b400f806e094401a89490002003c0e7800b006e010c128844712f200d4463890b120a000c00888dc801f00dc014817f003a21d2005c251006e00d44a488c7001e002c18480130a3e0002009c029006a05fc1288949004e00dc007800b118e0c2428f400b806a003c1288949115600cc005400f806e00a401a803f0226231c4848309036a00ac024859b0a06096c053801303a20ce4007850d017d00c607b8030806b00c4014817f01ed00ae01588c680632904005402f82ca05a4126402d822600a2013c05d114900960148965009d006600c8028803b099c480401183d20d6414c85630022) (ReplayFast.packedGroup 1 0x88ff005a239c0bf8007000a23f401688e7000621d407b826700ce0124010859b1212096c580830100d2231a003c02d11ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14849 : (runProg 6 (evenMask 217) (s14849,get4 s14849 0) p14849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h37 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h98 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u25 := (R (R (R (R (R Z7633 u21 21) u34 34) u85 85) u89 89) u98 98)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s14849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5657,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 Z1523 32),Z2768,Z4172⟩,⟨⟨Z383,(R (R Z6920 u21 21) u85 85),Z383,Z383⟩,(R u37 Z1887 37),Z3080,Z4980⟩,⟨⟨Z761,(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),Z761,Z761⟩,Z2189,Z3395,Z5256⟩,⟨(R u96 Z1232 96),(R u48 Z2362 48),Z3716,Z5473⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5700,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1570,(R (R Z2838 u115 115) u127 127),Z4432⟩,⟨⟨Z522,(R (R Z7109 u21 21) u85 85),Z522,Z522⟩,Z2002,Z3138,Z5024⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7681 u21 21) u85 85),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2234,Z3460,(R Z5351 u127 127)⟩,⟨(R Z1333 u10 10),(R u48 Z2406 48),Z3774,Z5516⟩⟩,⟨⟨⟨Z261,Z5777,Z261,Z261⟩,(R u96 Z1643 96),(R u113 Z2924 113),Z4668⟩,⟨⟨(R u74 Z593 74),Z7162,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u48 Z2041 48),Z3193,(R Z5056 u127 127)⟩,⟨⟨(R u83 Z1022 83),(R (R Z7766 u34 34) u98 98),(R u83 Z1022 83),(R u83 Z1022 83)⟩,(R u112 Z2275 112),Z3566,Z5398⟩,⟨Z1405,(R u112 Z2477 112),Z3868,Z5599⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5845,(R Z326 u3 3),(R Z326 u3 3)⟩,(R (R Z1815 u67 67) u115 115),(R Z2994 u114 114),Z4871⟩,⟨⟨(R Z667 u73 73),(R (R Z7446 u34 34) u98 98),(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3323,Z5158⟩,⟨(R Z1173 u19 19),Z2331,Z3651,Z5443⟩,⟨(R u96 Z1456 96),Z2674,Z3886,Z5627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5667,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1533 32),(R Z2781 u114 114),Z4216⟩,⟨⟨(R Z404 u80 80),(R (R Z6973 u21 21) u85 85),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u37 Z1934 37),(R Z3099 u128 128),Z4989⟩,⟨⟨Z765,(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),Z765,Z765⟩,Z2209,Z3430,Z5292⟩,⟨(R u96 Z1241 96),(R u112 Z2376 112),Z3758,Z5482⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5717,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1579 32),(R Z2865 u64 64),Z4520⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7115 u21 21) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z2020,(R Z3155 u127 127),Z5030⟩,⟨⟨(R u83 Z967 83),(R (R Z7685 u21 21) u85 85),(R u83 Z967 83),(R u83 Z967 83)⟩,Z2239,Z3495,Z5363⟩,⟨(R u74 Z1350 74),(R u48 Z2411 48),Z3826,Z5570⟩⟩,⟨⟨⟨Z267,Z5800,Z267,Z267⟩,(R u96 Z1649 96),(R u113 Z2936 113),Z4716⟩,⟨⟨(R Z616 u80 80),(R (R Z7338 u21 21) u85 85),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u112 Z2058 112),(R Z3207 u128 128),Z5083⟩,⟨Z1041,(R u112 Z2285 112),Z3579,(R Z5411 u127 127)⟩,⟨(R u32 Z1414 32),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3873,(R Z5607 u127 127)⟩⟩,⟨⟨⟨Z336,(R Z5862 u127 127),Z336,Z336⟩,Z1850,Z2999,Z4892⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z7503 u21 21) u85 85),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R Z2133 u73 73),Z3327,(R Z5171 u127 127)⟩,⟨(R u83 Z1191 83),(R Z2343 u101 101),Z3668,Z5447⟩,⟨(R u25 Z1485 25),(R (R Z2678 u114 114) u115 115),Z4044,Z5633⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5679 u127 127),Z141,Z141⟩,(R u96 Z1547 96),(R Z2786 u114 114),Z4248⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6980 u21 21) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R (R Z1972 u98 98) u101 101),(R Z3104 u128 128),Z5000⟩,⟨⟨(R Z775 u80 80),(R (R Z7656 u21 21) u85 85),(R Z775 u80 80),(R Z775 u80 80)⟩,Z2214,Z3437,Z5318⟩,⟨(R u96 Z1247 96),(R u112 Z2386 112),Z3762,Z5489⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5736,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1599 96),Z2870,Z4568⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7130 u34 34) u98 98),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R Z2024 u101 101),Z3163,Z5037⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R Z7750 u34 34) u98 98),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R u48 Z2247 48),Z3542,Z5382⟩,⟨(R Z1355 u89 89),(R u112 Z2432 112),Z3848,Z5587⟩⟩,⟨⟨⟨Z289,(R Z5816 u127 127),Z289,Z289⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2968 u50 50) u57 57),Z4802⟩,⟨⟨(R Z644 u9 9),(R (R Z7342 u21 21) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u112 Z2067 112),(R Z3233 u64 64),(R Z5101 u127 127)⟩,⟨Z1137,Z2295,Z3615,Z5433⟩,⟨(R u32 Z1425 32),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3878,(R Z5616 u127 127)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z6738 u34 34) u98 98),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1854,Z3029,Z4930⟩,⟨⟨(R u74 Z704 74),(R (R Z7522 u34 34) u98 98),(R u74 Z704 74),(R u74 Z704 74)⟩,(R (R Z2158 u10 10) u34 34),Z3333,(R Z5186 u127 127)⟩,⟨Z1201,(R Z2347 u101 101),Z3701,Z5455⟩,⟨(R (R Z1513 u85 85) u89 89),(R u49 (R u37 Z2687 37) 49),Z4140,Z5641⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),(R Z5692 u127 127),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u96 Z1557 96),Z2816,Z4296⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z7070 u21 21) u85 85),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u37 Z1989 37),Z3121,Z5014⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7669 u21 21) u85 85),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2229,Z3447,Z5335⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2390 112),Z3767,Z5497⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5746 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1604 96),(R Z2890 u128 128),Z4604⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z7134 u34 34) u98 98),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,(R Z2029 u101 101),(R Z3182 u64 64),Z5045⟩,⟨⟨(R u83 Z1017 83),(R (R Z7755 u34 34) u98 98),(R u83 Z1017 83),(R u83 Z1017 83)⟩,(R u48 Z2260 48),Z3559,(R Z5389 u127 127)⟩,⟨(R u83 Z1394 83),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3855,Z5592⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5837 u127 127),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2979,Z4850⟩,⟨⟨Z659,Z7369,Z659,Z659⟩,(R u112 Z2074 112),Z3317,Z5139⟩,⟨Z1141,(R u37 Z2315 37),Z3619,Z5437⟩,⟨(R u96 Z1446 96),(R (R Z2652 u50 50) u51 51),Z3882,Z5620⟩⟩,⟨⟨⟨Z354,(R (R Z6827 u21 21) u85 85),Z354,Z354⟩,(R Z1870 u98 98),(R (R Z3047 u115 115) u127 127),Z4964⟩,⟨⟨(R Z721 u80 80),(R (R Z7529 u34 34) u98 98),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u74 Z2172 74),Z3351,Z5235⟩,⟨(R u32 Z1212 32),(R u48 Z2352 48),Z3708,Z5459⟩,⟨Z1519,(R u113 Z2712 113),Z4156,(R Z5652 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z5658,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,(R u32 Z1530 32),Z2774,Z4176⟩,⟨⟨Z385,(R (R Z6934 u21 21) u85 85),Z385,Z385⟩,(R u37 Z1891 37),Z3081,Z4981⟩,⟨⟨Z762,(R (R (R (R Z7647 u21 21) u34 34) u85 85) u98 98),Z762,Z762⟩,Z2203,Z3424,Z5263⟩,⟨(R u96 Z1235 96),(R u48 Z2363 48),Z3719,Z5475⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z5701 u127 127),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1572,(R (R Z2839 u115 115) u127 127),Z4452⟩,⟨⟨Z531,(R (R Z7111 u21 21) u85 85),Z531,Z531⟩,Z2009,(R Z3152 u127 127),Z5027⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7682 u21 21) u85 85),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2236,Z3465,Z5352⟩,⟨(R u74 Z1347 74),(R u48 Z2407 48),Z3794,Z5537⟩⟩,⟨⟨⟨Z262,(R Z5788 u127 127),Z262,Z262⟩,(R u96 Z1644 96),(R u113 Z2927 113),Z4688⟩,⟨⟨(R u74 Z594 74),(R (R Z7308 u21 21) u85 85),(R u74 Z594 74),(R u74 Z594 74)⟩,(R u48 Z2045 48),Z3201,Z5073⟩,⟨⟨(R u83 Z1023 83),Z7780,(R u83 Z1023 83),(R u83 Z1023 83)⟩,(R u112 Z2279 112),Z3574,(R Z5402 u127 127)⟩,⟨(R u83 Z1406 83),(R u112 Z2478 112),Z3870,Z5600⟩⟩,⟨⟨⟨Z330,(R Z5846 u127 127),Z330,Z330⟩,(R (R Z1817 u67 67) u115 115),(R Z2996 u114 114),(R Z4875 u127 127)⟩,⟨⟨(R Z669 u73 73),(R (R Z7451 u34 34) u98 98),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3324,Z5160⟩,⟨(R (R Z1174 u19 19) u21 21),Z2337,Z3663,Z5444⟩,⟨(R u96 Z1457 96),(R (R Z2675 u114 114) u115 115),Z4008,Z5630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5670,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1534 32),(R Z2782 u114 114),Z4228⟩,⟨⟨(R Z405 u80 80),(R (R Z6975 u21 21) u85 85),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1966,(R Z3100 u128 128),(R Z4990 u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2210,Z3432,(R Z5297 u127 127)⟩,⟨(R u96 Z1242 96),(R u112 Z2377 112),Z3759,Z5483⟩⟩,⟨⟨⟨Z194,Z5719,Z194,Z194⟩,(R u32 Z1580 32),(R Z2866 u64 64),Z4532⟩,⟨⟨Z548,(R (R Z7116 u21 21) u85 85),Z548,Z548⟩,Z2021,Z3156,Z5034⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R Z7686 u21 21) u85 85),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,Z2241,Z3496,Z5364⟩,⟨Z1351,(R u112 Z2428 112),Z3829,(R Z5571 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5801 u127 127),Z270,Z270⟩,(R u96 Z1652 96),(R Z2942 u89 89),(R Z4732 u127 127)⟩,⟨⟨Z618,(R (R Z7339 u21 21) u85 85),Z618,Z618⟩,(R u112 Z2061 112),(R Z3208 u128 128),Z5089⟩,⟨Z1114,(R u112 Z2286 112),Z3591,Z5420⟩,⟨(R u32 Z1418 32),(R u113 Z2515 113),Z3874,Z5611⟩⟩,⟨⟨⟨Z340,(R Z5868 u127 127),Z340,Z340⟩,Z1851,Z3005,Z4908⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z7505 u21 21) u85 85),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R Z2134 u73 73),Z3328,Z5172⟩,⟨(R u83 Z1192 83),Z2344,Z3670,Z5449⟩,⟨(R Z1490 u21 21),Z2681,(R Z4048 u127 127),Z5636⟩⟩⟩,⟨⟨⟨⟨Z156,Z5680,Z156,Z156⟩,(R u96 Z1548 96),Z2787,Z4276⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6981 u21 21) u85 85),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R (R Z1973 u98 98) u101 101),Z3105,Z5006⟩,⟨⟨Z883,(R (R Z7657 u21 21) u85 85),Z883,Z883⟩,Z2217,Z3439,Z5321⟩,⟨(R u25 Z1255 25),(R u112 Z2387 112),Z3763,Z5492⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5737 u127 127),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u96 Z1600 96),Z2878,Z4584⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7131 u34 34) u98 98),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R Z2025 u101 101),Z3164,Z5040⟩,⟨⟨Z989,(R (R Z7751 u34 34) u98 98),Z989,Z989⟩,(R u48 Z2249 48),Z3543,Z5383⟩,⟨Z1360,(R u112 Z2434 112),Z3849,Z5588⟩⟩,⟨⟨⟨Z293,Z5817,Z293,Z293⟩,Z1765,(R (R Z2970 u50 50) u57 57),Z4811⟩,⟨⟨Z647,(R (R Z7355 u34 34) u98 98),Z647,Z647⟩,(R u112 Z2070 112),(R Z3234 u64 64),Z5118⟩,⟨Z1138,(R u37 Z2312 37),Z3616,Z5434⟩,⟨(R u96 Z1440 96),Z2628,Z3879,Z5617⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6796 u34 34) u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1863,Z3035,Z4931⟩,⟨⟨Z705,(R (R Z7524 u34 34) u98 98),Z705,Z705⟩,(R Z2159 u10 10),Z3335,Z5220⟩,⟨(R u32 Z1203 32),(R u48 Z2349 48),Z3703,Z5456⟩,⟨(R (R Z1514 u85 85) u89 89),(R u49 (R u37 Z2693 37) 49),Z4144,(R Z5642 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z5693,(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1558 96),Z2823,Z4332⟩,⟨⟨Z512,(R (R Z7072 u34 34) u98 98),Z512,Z512⟩,(R u37 Z1990 37),(R Z3130 u57 57),Z5015⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7672 u21 21) u85 85),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2230,Z3452,Z5342⟩,⟨Z1307,Z2401,Z3769,Z5501⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5761,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1606 96),(R Z2891 u128 128),Z4616⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z7135 u34 34) u98 98),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R u48 Z2032 48),(R Z3184 u64 64),(R Z5046 u127 127)⟩,⟨⟨(R u83 Z1018 83),(R (R Z7761 u34 34) u98 98),(R u83 Z1018 83),(R u83 Z1018 83)⟩,(R u112 Z2269 112),Z3560,Z5392⟩,⟨(R u83 Z1395 83),(R u112 Z2472 112),Z3857,Z5596⟩⟩,⟨⟨⟨Z300,Z5838,Z300,Z300⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2984,Z4851⟩,⟨⟨Z660,Z7395,Z660,Z660⟩,(R u112 Z2076 112),Z3319,Z5140⟩,⟨(R Z1142 u85 85),Z2318,Z3620,Z5438⟩,⟨(R u96 Z1450 96),Z2671,Z3883,Z5623⟩⟩,⟨⟨⟨(R Z377 u16 16),(R (R Z6846 u34 34) u98 98),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u37 Z1873 37),(R Z3049 u115 115),Z4973⟩,⟨⟨Z724,Z7550,Z724,Z724⟩,(R u74 Z2178 74),Z3352,Z5241⟩,⟨(R u32 Z1215 32),(R u48 Z2359 48),Z3710,Z5462⟩,⟨(R u32 Z1520 32),(R u113 Z2718 113),Z4160,Z5653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5665,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1531 32),Z2775,Z4184⟩,⟨⟨Z392,(R (R Z6949 u34 34) u98 98),Z392,Z392⟩,(R u37 (R Z1894 u33 33) 37),Z3082,Z4982⟩,⟨⟨Z763,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),Z763,Z763⟩,Z2204,Z3427,Z5265⟩,⟨(R u96 Z1236 96),(R u48 Z2364 48),Z3735,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z5707 u127 127),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1573 32),Z2840,Z4496⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7113 u21 21) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z2010,(R Z3153 u127 127),(R Z5028 u127 127)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7683 u21 21) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2237,Z3488,Z5353⟩,⟨Z1348,(R u48 Z2408 48),Z3820,Z5566⟩⟩,⟨⟨⟨Z263,Z5796,Z263,Z263⟩,(R u96 Z1645 96),(R u113 Z2930 113),(R Z4692 u127 127)⟩,⟨⟨(R u74 Z605 74),Z7318,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u48 Z2048 48),Z3202,Z5079⟩,⟨⟨(R u83 Z1024 83),Z7795,(R u83 Z1024 83),(R u83 Z1024 83)⟩,(R u112 Z2280 112),Z3575,Z5403⟩,⟨(R Z1409 u89 89),(R u112 Z2481 112),Z3871,Z5602⟩⟩,⟨⟨⟨Z334,(R Z5852 u127 127),Z334,Z334⟩,Z1818,(R Z2997 u114 114),Z4878⟩,⟨⟨(R Z670 u73 73),(R (R Z7452 u34 34) u98 98),(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3325,(R Z5164 u127 127)⟩,⟨(R u83 Z1180 83),Z2340,Z3665,Z5445⟩,⟨(R u96 Z1458 96),(R (R Z2676 u114 114) u115 115),Z4012,(R Z5631 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5671 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1535 32),(R Z2783 u114 114),Z4232⟩,⟨⟨(R u74 Z497 74),(R (R Z6978 u21 21) u85 85),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1970,(R Z3101 u128 128),Z4995⟩,⟨⟨(R Z773 u80 80),(R (R Z7653 u21 21) u85 85),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2211,Z3433,Z5301⟩,⟨(R u96 Z1244 96),(R u112 Z2378 112),Z3760,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5732,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1581 32),Z2867,Z4536⟩,⟨⟨Z557,(R (R Z7117 u21 21) u85 85),Z557,Z557⟩,Z2022,(R Z3157 u127 127),(R Z5035 u127 127)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R Z7687 u21 21) u85 85),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,Z2242,Z3536,Z5365⟩,⟨(R u74 Z1352 74),(R u112 Z2429 112),Z3830,Z5575⟩⟩,⟨⟨⟨Z287,Z5805,Z287,Z287⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2946,(R Z4767 u127 127)⟩,⟨⟨Z628,(R (R Z7340 u21 21) u85 85),Z628,Z628⟩,(R u112 Z2064 112),(R Z3210 u128 128),Z5091⟩,⟨Z1133,(R u112 Z2287 112),Z3613,Z5422⟩,⟨(R u32 Z1419 32),(R u113 Z2516 113),Z3875,Z5612⟩⟩,⟨⟨⟨Z341,(R (R Z6721 u34 34) u98 98),Z341,Z341⟩,Z1852,Z3018,Z4916⟩,⟨⟨(R u74 Z702 74),(R (R Z7508 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z2135 u73 73),Z3330,Z5173⟩,⟨(R u83 Z1193 83),(R Z2345 u101 101),Z3680,(R Z5453 u127 127)⟩,⟨Z1502,(R u49 Z2682 49),Z4124,(R Z5637 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z159,Z5685,Z159,Z159⟩,(R u96 Z1549 96),Z2797,Z4280⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6999 u34 34) u98 98),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R (R Z1975 u98 98) u101 101),Z3108,Z5007⟩,⟨⟨Z894,(R (R Z7658 u21 21) u85 85),Z894,Z894⟩,Z2224,Z3445,Z5322⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u112 Z2388 112),Z3764,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5738,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u96 Z1601 96),Z2879,(R Z4588 u127 127)⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7132 u34 34) u98 98),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R Z2026 u101 101),(R Z3179 u64 64),(R Z5041 u127 127)⟩,⟨⟨Z1005,(R (R Z7752 u34 34) u98 98),Z1005,Z1005⟩,(R u48 Z2253 48),Z3553,Z5384⟩,⟨(R u25 Z1376 25),(R u112 Z2436 112),Z3852,Z5589⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z5822 u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1770,Z2973,(R Z4812 u127 127)⟩,⟨⟨Z648,(R (R Z7358 u34 34) u98 98),Z648,Z648⟩,(R u112 Z2071 112),(R Z3235 u64 64),Z5119⟩,⟨Z1139,(R u37 Z2313 37),Z3617,Z5435⟩,⟨(R u96 Z1444 96),(R (R Z2650 u50 50) u51 51),Z3880,Z5618⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R (R Z6819 u21 21) u34 34) u85 85) u98 98),(R Z351 u67 67),(R Z351 u67 67)⟩,(R Z1865 u98 98),Z3041,Z4935⟩,⟨⟨Z707,(R (R Z7525 u34 34) u98 98),Z707,Z707⟩,(R (R Z2162 u10 10) u34 34),Z3337,Z5228⟩,⟨(R u32 Z1206 32),(R u48 Z2350 48),Z3704,Z5457⟩,⟨(R (R Z1517 u85 85) u89 89),(R u49 (R u37 Z2698 37) 49),Z4148,Z5645⟩⟩⟩,⟨⟨⟨⟨Z184,Z5696,Z184,Z184⟩,(R u96 Z1559 96),(R (R Z2835 u115 115) u127 127),Z4352⟩,⟨⟨Z518,(R (R Z7085 u34 34) u98 98),Z518,Z518⟩,(R u37 Z1993 37),(R Z3131 u57 57),Z5019⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7678 u21 21) u85 85),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2231,Z3454,Z5343⟩,⟨(R u25 Z1309 25),(R u48 Z2402 48),Z3771,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5768,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u32 Z1632 32),(R Z2892 u128 128),Z4652⟩,⟨⟨(R Z590 u16 16),(R (R Z7136 u34 34) u98 98),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u48 Z2035 48),Z3189,Z5049⟩,⟨⟨(R u83 Z1019 83),(R (R Z7763 u34 34) u98 98),(R u83 Z1019 83),(R u83 Z1019 83)⟩,(R u112 Z2273 112),Z3561,(R Z5396 u127 127)⟩,⟨(R u83 Z1403 83),(R u112 Z2473 112),Z3861,(R Z5597 u127 127)⟩⟩,⟨⟨⟨Z310,Z5841,Z310,Z310⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2985,Z4854⟩,⟨⟨(R Z665 u73 73),(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98),(R Z665 u73 73),(R Z665 u73 73)⟩,Z2083,Z3321,Z5143⟩,⟨Z1148,Z2327,Z3644,Z5441⟩,⟨(R u96 Z1451 96),Z2672,Z3884,(R Z5624 u127 127)⟩⟩,⟨⟨⟨Z380,(R (R Z6889 u21 21) u85 85),Z380,Z380⟩,(R u37 Z1885 37),(R (R Z3051 u115 115) u127 127),Z4974⟩,⟨⟨Z735,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),Z735,Z735⟩,(R u74 Z2181 74),Z3375,Z5247⟩,⟨(R u32 Z1221 32),(R u48 Z2360 48),Z3713,(R Z5463 u127 127)⟩,⟨(R u32 Z1521 32),Z2734,Z4164,Z5654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5666,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,(R u32 Z1532 32),Z2776,(R Z4188 u127 127)⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u37 (R Z1897 u33 33) 37),Z3092,Z4985⟩,⟨⟨Z764,(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),Z764,Z764⟩,Z2205,Z3428,(R Z5267 u127 127)⟩,⟨(R u96 Z1238 96),(R u112 Z2375 112),Z3756,Z5481⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5711,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1576 32),Z2841,Z4516⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7114 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z2013,(R Z3154 u127 127),Z5029⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7684 u21 21) u85 85),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2238,Z3493,Z5357⟩,⟨(R u74 Z1349 74),(R u48 Z2409 48),Z3823,Z5567⟩⟩,⟨⟨⟨Z264,Z5797,Z264,Z264⟩,(R u96 Z1648 96),(R u113 Z2933 113),(R Z4708 u127 127)⟩,⟨⟨(R u74 Z606 74),(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98),(R u74 Z606 74),(R u74 Z606 74)⟩,(R u48 Z2050 48),(R Z3206 u128 128),Z5080⟩,⟨(R u83 Z1025 83),(R u112 Z2281 112),Z3578,(R Z5407 u127 127)⟩,⟨Z1413,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3872,Z5606⟩⟩,⟨⟨⟨Z335,Z5855,Z335,Z335⟩,Z1828,(R Z2998 u114 114),Z4883⟩,⟨⟨Z671,(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98),Z671,Z671⟩,(R Z2131 u73 73),Z3326,Z5167⟩,⟨(R u83 Z1181 83),(R Z2342 u101 101),Z3666,Z5446⟩,⟨Z1466,(R (R Z2677 u114 114) u115 115),Z4028,Z5632⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z5678,(R (R Z61 u10 10) u34 34),(R (R Z61 u10 10) u34 34)⟩,(R u96 Z1546 96),(R Z2785 u114 114),Z4236⟩,⟨⟨(R u74 Z498 74),(R (R Z6979 u21 21) u85 85),(R u74 Z498 74),(R u74 Z498 74)⟩,(R (R Z1971 u98 98) u101 101),(R Z3103 u128 128),Z4997⟩,⟨⟨(R Z774 u80 80),(R (R Z7655 u21 21) u85 85),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2212,Z3434,(R Z5312 u127 127)⟩,⟨(R u96 Z1245 96),(R u112 Z2385 112),Z3761,Z5488⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5733,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u32 Z1582 32),Z2869,Z4556⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7128 u34 34) u98 98),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z2023,Z3158,Z5036⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R Z7748 u34 34) u98 98),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R u48 Z2243 48),Z3540,(R Z5381 u127 127)⟩,⟨(R u74 Z1353 74),(R u112 Z2431 112),Z3847,Z5579⟩⟩,⟨⟨⟨Z288,Z5809,Z288,Z288⟩,(R u113 (R u65 Z1701 65) 113),Z2965,Z4794⟩,⟨⟨(R Z643 u9 9),(R (R Z7341 u21 21) u85 85),(R Z643 u9 9),(R Z643 u9 9)⟩,(R u112 Z2065 112),Z3222,Z5093⟩,⟨Z1134,Z2292,Z3614,Z5432⟩,⟨(R u32 Z1424 32),(R u113 Z2518 113),Z3876,Z5615⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6736 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1853,(R (R Z3023 u51 51) u57 57),Z4924⟩,⟨⟨(R u74 Z703 74),(R (R Z7511 u21 21) u85 85),(R u74 Z703 74),(R u74 Z703 74)⟩,Z2136,Z3331,Z5181⟩,⟨(R Z1198 u85 85),(R Z2346 u101 101),Z3699,Z5454⟩,⟨Z1508,(R u49 Z2686 49),Z4136,Z5638⟩⟩⟩,⟨⟨⟨⟨Z161,Z5687,Z161,Z161⟩,(R u96 Z1556 96),(R Z2810 u51 51),Z4288⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z7058 u34 34) u98 98),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,Z1977,Z3109,Z5010⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z7659 u21 21) u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2226,Z3446,Z5331⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u112 Z2389 112),Z3765,Z5494⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5742 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1603 96),(R Z2887 u128 128),Z4600⟩,⟨⟨Z565,(R (R Z7133 u34 34) u98 98),Z565,Z565⟩,(R Z2027 u101 101),(R Z3181 u64 64),Z5042⟩,⟨⟨(R u83 Z1016 83),(R (R Z7753 u34 34) u98 98),(R u83 Z1016 83),(R u83 Z1016 83)⟩,(R u48 Z2255 48),Z3555,Z5385⟩,⟨(R Z1385 u19 19),(R u48 Z2458 48),Z3854,Z5590⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5826,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1787 u3 3) u33 33),Z2975,Z4833⟩,⟨⟨Z653,Z7367,Z653,Z653⟩,(R u112 Z2073 112),(R Z3236 u64 64),Z5122⟩,⟨Z1140,Z2314,Z3618,Z5436⟩,⟨(R u96 Z1445 96),(R (R Z2651 u50 50) u51 51),Z3881,Z5619⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6824 u21 21) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,(R Z1866 u98 98),(R (R Z3046 u115 115) u127 127),Z4960⟩,⟨⟨(R u74 Z715 74),(R (R Z7527 u34 34) u98 98),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u74 Z2169 74),Z3339,Z5233⟩,⟨(R u32 Z1210 32),(R u48 Z2351 48),Z3706,Z5458⟩,⟨(R (R Z1518 u85 85) u89 89),(R u113 Z2708 113),Z4152,(R Z5646 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z5697 u127 127),Z186,Z186⟩,(R u96 Z1561 96),(R Z2836 u115 115),Z4404⟩,⟨⟨Z519,(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98),Z519,Z519⟩,Z1996,Z3137,(R Z5020 u127 127)⟩,⟨⟨Z920,(R (R Z7680 u21 21) u85 85),Z920,Z920⟩,Z2233,Z3456,Z5347⟩,⟨(R u25 Z1316 25),(R u48 Z2404 48),Z3773,Z5515⟩⟩,⟨⟨⟨Z247,(R Z5773 u127 127),Z247,Z247⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u113 Z2921 113),Z4656⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z7152,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R u48 Z2038 48),Z3191,(R Z5050 u127 127)⟩,⟨⟨(R u83 Z1021 83),(R (R Z7764 u34 34) u98 98),(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R u112 Z2274 112),Z3564,Z5397⟩,⟨(R u83 Z1404 83),(R u112 Z2474 112),Z3866,Z5598⟩⟩,⟨⟨⟨Z320,(R Z5842 u127 127),Z320,Z320⟩,(R (R Z1814 u67 67) u115 115),(R Z2993 u114 114),Z4861⟩,⟨⟨(R Z666 u73 73),(R (R Z7433 u21 21) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,Z2084,Z3322,Z5157⟩,⟨(R (R Z1170 u19 19) u21 21),Z2328,Z3649,(R Z5442 u127 127)⟩,⟨(R u96 Z1452 96),Z2673,Z3885,Z5626⟩⟩,⟨⟨⟨Z382,(R (R Z6891 u34 34) u98 98),Z382,Z382⟩,(R u37 Z1886 37),Z3054,Z4979⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z2183 u98 98),Z3384,Z5251⟩,⟨(R u96 Z1229 96),(R u48 Z2361 48),Z3715,Z5471⟩,⟨(R u32 Z1522 32),Z2762,Z4168,Z5656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14849 ok14849)
