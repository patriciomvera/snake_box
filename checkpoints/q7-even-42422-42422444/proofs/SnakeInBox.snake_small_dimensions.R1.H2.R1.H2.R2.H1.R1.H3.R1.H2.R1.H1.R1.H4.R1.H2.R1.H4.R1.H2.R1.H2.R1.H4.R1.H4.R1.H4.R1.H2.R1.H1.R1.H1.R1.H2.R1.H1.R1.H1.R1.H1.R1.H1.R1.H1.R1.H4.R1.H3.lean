import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954870334661230632) (lf 90117) (lf 90117)) (node (lf 1360121175547961358) (lf 130855172317254) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12544308438262509879364) (lf 115459727441956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3408153)) (node (node (lf 918828892453707914) (lf 900827140072210486) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135252682399894) (lf 1126008767621152776) (lf 135252682399894) (lf 135252682399894)) (node (lf 1144034166482518174) (lf 13153894450) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3260741)) (node (node (lf 117658348617879) (lf 1135023667417153620) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819325111) (lf 15973072910) (lf 12819325111) (lf 12819325111)) (node (lf 66528305913909) (lf 1062958376864497732) (lf 66528305913909) (lf 66528305913909)) (lf 3424633)) (node (node (lf 270353) (lf 7896017198347805163550) (lf 270353) (lf 270353)) (node (lf 128106595131529) (lf 137449020211222) (lf 128106595131529) (lf 128106595131529)) (lf 139105067245805) (lf 1144003925751349272))) (node (node (node (lf 9740061028098951421956) (lf 918841537910636588) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583703057) (lf 7305586267904576503816) (lf 7583703057) (lf 7583703057)) (node (lf 16577650899) (lf 1071964474460110884) (lf 16577650899) (lf 16577650899)) (lf 3440927)) (node (node (lf 96217938927759) (lf 927843788759089210) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622745) (lf 9395552268) (lf 12416622745) (lf 12416622745)) (node (lf 1621361844068098088) (lf 16778821700) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457357)) (node (node (lf 50029859676187) (lf 1144052854756982908) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 1062977064938569742) (lf 1564861) (lf 1564861)) (node (lf 69827109511255) (lf 1108016363505369158) (lf 69827109511255) (lf 69827109511255)) (lf 3473791)) (node (node (lf 161631296618535) (lf 9298113888429124780108) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 1108016360284143638) (lf 1679437) (lf 1679437)) (lf 140204578824383) (lf 963859940924637212))) (node (node (node (lf 1006739467) (lf 900815593925050414) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 8560027915313891016712) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 409638) (lf 5973385241) (lf 5973385241)) (lf 3424553)) (node (node (lf 97316511015053) (lf 981894680869027912) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 1107962482066341900) (lf 1548349) (lf 1548349)) (node (lf 138554573168812) (lf 134155988795496) (lf 138554573168812) (lf 138554573168812)) (lf 3440987)) (node (node (lf 981871590655615114) (lf 9150341744470226436112) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1459208065542299652) (lf 738672804811276310) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1117028513516011702) (lf 900827137522073616)) (node (node (lf 89464347826477860678565896) (lf 11006148641) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532684431) (lf 107762474844186) (lf 131405532684431) (lf 131405532684431)) (lf 3260675) (lf 878304192522305566))) (node (node (node (lf 81000834017446539126980612) (lf 900827139937992756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 115457848393736) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 945864778902454310) (lf 6241820749) (lf 6241820749)) (lf 3424565)) (node (node (lf 14228553884) (lf 1144026466477916236) (lf 14228553884) (lf 14228553884)) (node (lf 12685058205) (lf 84671925010446) (lf 12685058205) (lf 12685058205)) (node (lf 132507192074417) (lf 130855037599794) (lf 132507192074417) (lf 132507192074417)) (lf 3441009)) (node (node (lf 10551681742394114621454) (lf 7896026202248525037592) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 117661570228418) (lf 107762206408726) (lf 117661570228418) (lf 117661570228418)) (lf 136905574121656) (lf 878294296514854936)) (node (node (lf 11068316686594672459788) (lf 15570313320) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 185823237144659) (lf 1126007669317468186) (lf 185823237144659) (lf 185823237144659)) (lf 3244301) (lf 1144003926154002462)))) (node (node (node (node (lf 13020446858) (lf 1080956280485314600) (lf 13020446858) (lf 13020446858)) (node (lf 130854635831471) (lf 1125976881783472136) (lf 130854635831471) (lf 130854635831471)) (node (lf 16443416787) (lf 134151425392676) (lf 16443416787) (lf 16443416787)) (lf 3522841)) (node (node (lf 43432789811215) (lf 927848737836482614) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 130857722511368) (lf 3825655833) (lf 3825655833)) (node (lf 663585) (lf 1933362) (lf 663585) (lf 663585)) (lf 3211591)) (node (node (lf 1253401) (lf 1117010366271782998) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 882783596854001678) (lf 12819292335) (lf 12819292335)) (node (lf 1675407238955171892) (lf 9003056050843736145988) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3219847)) (node (node (lf 24741763391493) (lf 7822338313941447966760) (lf 24741763391493) (lf 24741763391493)) (node (lf 127556839325832) (lf 1071965573032230934) (lf 127556839325832) (lf 127556839325832)) (lf 139105000128700) (lf 783715955829489692))) (node (node (node (lf 9740205152083657228297) (lf 954870334929666092) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 16174686383) (lf 9076473698983914684424) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164759) (lf 1071965573971755044) (lf 135804116164759) (lf 135804116164759)) (lf 3178789)) (node (node (lf 783713206245908618) (lf 981891933633462330) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622809) (lf 1107962482066243596) (lf 16711622809) (lf 16711622809)) (node (lf 136905372803241) (lf 15973531718) (lf 136905372803241) (lf 136905372803241)) (lf 3195219)) (node (node (lf 50031738740763) (lf 6420151563962208682000) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 1126027459721756686) (lf 1548465) (lf 1548465)) (node (lf 1684415537923154006) (lf 1099009165055918162) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 878285499884830736)) (node (node (lf 26940786663461) (lf 1044909887320236040) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1126035156840136726) (lf 44535388872717) (lf 44535388872717)) (lf 17114783935) (lf 1080971123422527516))) (node (node (node (lf 122891) (lf 927837191689322542) (lf 122891) (lf 122891)) (node (lf 64325524299827) (lf 9127116808) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869851) (lf 15570108454) (lf 6241869851) (lf 6241869851)) (lf 3375405)) (node (node (lf 79724123619464) (lf 1135017070347386952) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107771) (lf 9076689873965052117004) (lf 8389107771) (lf 8389107771)) (node (lf 132507191861423) (lf 16376496244) (lf 132507191861423) (lf 132507191861423)) (lf 3408225)) (node (node (lf 1286173) (lf 6198817661073102192664) (lf 1286173) (lf 1286173)) (node (lf 954875284611965122) (lf 1071946881334280214) (lf 954875284611965122) (lf 954875284611965122)) (lf 66528440393833) (lf 954852740864573456)) (node (node (lf 128105521160357) (lf 137449960382500) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465225) (lf 15838953498) (lf 5436465225) (lf 5436465225)) (lf 3350935) (lf 918841536971112478))) (node (node (node (lf 95117487743115) (lf 954862087988478004) (lf 95117487743115) (lf 95117487743115)) (node (lf 30239992635415) (lf 134149546344456) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 137452241600550) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 47832447000599) (lf 1080977171206242382) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 1071946880797409294) (lf 16980091037) (lf 16980091037)) (node (lf 132507124957360) (lf 1098987168514752562) (lf 132507124957360) (lf 132507124957360)) (lf 3539313)) (node (node (lf 87421577519247) (lf 9150566928849641881624) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259987013) (lf 15838920726) (lf 57729259987013) (lf 57729259987013)) (lf 139105067032763) (lf 819744752580083736)) (node (node (lf 103915460010125) (lf 16375619700) (lf 103915460010125) (lf 103915460010125)) (node (lf 133605092925651) (lf 1099009161297821722) (lf 133605092925651) (lf 133605092925651)) (lf 3260687) (lf 810740302842593320)))) (node (node (node (node (lf 2483134469) (lf 1144021519011135528) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 78074452492296) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587207) (lf 891802890870865956) (lf 48934106587207) (lf 48934106587207)) (lf 3293467)) (node (node (lf 43433863536651) (lf 981884785264377910) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825541145) (lf 1071934786035105804) (lf 3825541145) (lf 3825541145)) (node (lf 1597603) (lf 2048050) (lf 1597603) (lf 1597603)) (lf 3342663)) (node (node (lf 10330573028833030774792) (lf 1144034163059310682) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325167) (lf 137448483340302) (lf 17114325167) (lf 17114325167)) (node (lf 136905641074869) (lf 1099009164116394052) (lf 136905641074869) (lf 136905641074869)) (lf 3441021)) (node (node (lf 1315079681447600132) (lf 7896026217641687826484) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5302231051) (lf 9076743922658138800150) (lf 5302231051) (lf 5302231051)) (lf 210015311880310) (lf 878301993364799516))) (node (node (node (lf 110512261243017) (lf 981891932693938220) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 7748326140072920563720) (lf 11879653521) (lf 11879653521)) (node (lf 135804116066455) (lf 1071984265669705764) (lf 135804116066455) (lf 135804116066455)) (lf 3326245)) (node (node (lf 927837191354310794) (lf 1144016570873266234) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34638576115739) (lf 108861046964236) (lf 34638576115739) (lf 34638576115739)) (node (lf 136355549880488) (lf 127557442535506) (lf 136355549880488) (lf 136355549880488)) (lf 3342675)) (node (node (lf 10404369013426501148682) (lf 7895891089861657165840) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1630403) (lf 1108016359747272718) (lf 1630403) (lf 1630403)) (node (lf 140204444672243) (lf 137454927282280) (lf 140204444672243) (lf 140204444672243)) (lf 878288798419763216)) (node (node (lf 57727649128487) (lf 9529729038) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758922892) (lf 10335076378) (lf 13758922892) (lf 13758922892)) (lf 1056893) (lf 756694358199435294))) (node (node (node (lf 10403045515) (lf 981891932828155950) (lf 10403045515) (lf 10403045515)) (node (lf 11363716799950966136882) (lf 1044909887320277000) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 16509747238) (lf 14698569883) (lf 14698569883)) (lf 3457327)) (node (node (lf 12147990681) (lf 954875282128011340) (lf 12147990681) (lf 12147990681)) (node (lf 4094009373) (lf 130857722544140) (lf 4094009373) (lf 4094009373)) (node (lf 139654017433774) (lf 16510730358) (lf 139654017433774) (lf 139654017433774)) (lf 3514795)) (node (node (lf 10478164998020239958028) (lf 7600770210677578252312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1630279) (lf 82466727837718) (lf 1630279) (lf 1630279)) (lf 136905775554793) (lf 1134996725959720976)) (node (node (lf 828759099802157192) (lf 1056818) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7583965261) (lf 16778477594) (lf 7583965261) (lf 7583965261)) (lf 3514795) (lf 963859941058854942))) (node (node (node (lf 112711552835723) (lf 981891933230809140) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633159703) (lf 891787497708077064) (lf 65424633159703) (lf 65424633159703)) (node (lf 2089179) (lf 1099005860212703270) (lf 2089179) (lf 2089179)) (lf 3408193)) (node (node (lf 1252047979033067543) (lf 1144027565989544014) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341791) (lf 882783596853903374) (lf 4228341791) (lf 4228341791)) (node (lf 16443662547) (lf 130857453813810) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 10671579279) (lf 6862999529118679597084) (lf 10671579279) (lf 10671579279)) (node (lf 57729259986953) (lf 16778444822) (lf 57729259986953) (lf 57729259986953)) (lf 1144052860663316666) (lf 918823944382414872)) (node (node (lf 846773498580074636) (lf 108860308766770) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1089990970954113218) (lf 891802890870767652) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3490065) (lf 837761900606865448)))) (node (node (node (node (lf 22541666230281) (lf 837764099630121004) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 6051207670890045292552) (lf 3288702993) (lf 3288702993)) (node (lf 65426780905495) (lf 1098968476816916516) (lf 65426780905495) (lf 65426780905495)) (lf 3473693)) (node (node (lf 9961593105863934074890) (lf 1135007172595253302) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639145) (lf 9002704739286475030540) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642281) (lf 15839297604) (lf 66528037642281) (lf 66528037642281)) (lf 3195211)) (node (node (lf 12416393353) (lf 1135039060579942512) (lf 12416393353) (lf 12416393353)) (node (lf 499769) (lf 9002893891570336563214) (lf 499769) (lf 499769)) (node (lf 1117027414004367540) (lf 1126027463479853126) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3359103)) (node (node (lf 98967322140834) (lf 8043708256622689763380) (lf 98967322140834) (lf 98967322140834)) (node (lf 745551) (lf 1126027460258627606) (lf 745551) (lf 745551)) (lf 140204578889967) (lf 918841536836894748))) (node (node (node (lf 109962438312073) (lf 1144021519279570988) (lf 109962438312073) (lf 109962438312073)) (node (lf 32439284441139) (lf 90169080578056) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 1108016361223667748) (lf 8120901719) (lf 8120901719)) (lf 3260711)) (node (node (lf 82209907429036952849072140) (lf 954873083104755784) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 104466222637210) (lf 15973056524) (lf 104466222637210) (lf 104466222637210)) (node (lf 139104396091565) (lf 135254024044626) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)) (node (node (lf 120407060603019) (lf 7379400270195359711248) (lf 120407060603019) (lf 120407060603019)) (node (lf 42336097181701) (lf 84672461881366) (lf 42336097181701) (lf 42336097181701)) (node (lf 135805995245751) (lf 137455329984628) (lf 135805995245751) (lf 135805995245751)) (lf 810737552788455440)) (node (node (lf 57727112224777) (lf 10066599958) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181903) (lf 130852218781722) (lf 5302181903) (lf 5302181903)) (lf 3187075) (lf 810737553727979550))) (node (node (node (lf 42333143965709) (lf 1144009973803499566) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058213) (lf 137448080588808) (lf 12685058213) (lf 12685058213)) (node (lf 6241869909) (lf 127550328553510) (lf 6241869909) (lf 6241869909)) (lf 3277107)) (node (node (lf 12080873624) (lf 981896882039767116) (lf 12080873624) (lf 12080873624)) (node (lf 12685107373) (lf 1071939184215900174) (lf 12685107373) (lf 12685107373)) (node (lf 13577380161131920359472) (lf 16779231350) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3309929)) (node (node (lf 12684861581) (lf 7895981166252251250712) (lf 12684861581) (lf 12684861581)) (node (lf 179226167279687) (lf 130851950346262) (lf 179226167279687) (lf 179226167279687)) (lf 136905708437736) (lf 878287699444989976)) (node (node (lf 1044936280432255112) (lf 13288611910) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7583965201) (lf 130852218880026) (lf 7583965201) (lf 7583965201)) (lf 3260681) (lf 1080953531370700830))) (node (node (node (lf 112711552966797) (lf 1144013272338382900) (lf 112711552966797) (lf 112711552966797)) (node (lf 104465954168982) (lf 8560172030501967134728) (lf 104465954168982) (lf 104465954168982)) (node (lf 1761439) (lf 16779165734) (lf 1761439) (lf 1761439)) (lf 3522881)) (node (node (lf 118208171548823) (lf 981901280086278228) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 108861181181966) (lf 8523341879) (lf 8523341879)) (node (lf 1126035163149394130) (lf 16779165746) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3277175)) (node (node (lf 855771350710796430) (lf 9298077833243826683932) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99135754527527676485877768) (lf 1044917583901769750) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1711438235534524508) (lf 981874339165716504)) (node (node (lf 1062952877763625100) (lf 1107993268392067105) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132995625029) (lf 137449959637028) (lf 51132995625029) (lf 51132995625029)) (lf 3277079) (lf 918826693899681832))))) (node (node (node (node (node (lf 17314168836) (lf 963862690173468712) (lf 17314168836) (lf 17314168836)) (node (lf 131403519221903) (lf 630578717172793352) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262711230532) (lf 127554355527716) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3424537)) (node (node (lf 918828892453732493) (lf 918834390481076278) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 1071984263790657544) (lf 1515577) (lf 1515577)) (node (lf 761945) (lf 13288128562) (lf 761945) (lf 761945)) (lf 3293509)) (node (node (lf 117659959230615) (lf 1144030864524427348) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819325103) (lf 134149948997646) (lf 12819325103) (lf 12819325103)) (node (lf 68727329169461) (lf 1126015368717549636) (lf 68727329169461) (lf 68727329169461)) (lf 3449251)) (node (node (lf 1351843) (lf 8043591150937750011934) (lf 1351843) (lf 1351843)) (node (lf 127556839325892) (lf 7305793441184017317910) (lf 127556839325892) (lf 127556839325892)) (lf 139105067245757) (lf 734173611149213724))) (node (node (node (lf 9740205143287027277828) (lf 927836092177694764) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879702701) (lf 8559964864919107715080) (lf 11879702701) (lf 11879702701)) (node (lf 14430134423) (lf 9076680879959936892964) (lf 14430134423) (lf 14430134423)) (lf 3473695)) (node (node (lf 113810124972175) (lf 954865386523361338) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622837) (lf 882782497342275596) (lf 16711622837) (lf 16711622837)) (node (lf 1621357445551554600) (lf 115462009143366) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359055)) (node (node (lf 50031738724379) (lf 1144052856904466556) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 1071984264193310734) (lf 1564857) (lf 1564857)) (node (lf 69827109511223) (lf 9076897071433748742214) (lf 69827109511223) (lf 69827109511223)) (lf 3506559)) (node (node (lf 161631833489447) (lf 738665108095639560) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436448837) (lf 137454926610454) (lf 5436448837) (lf 5436448837)) (lf 17114816703) (lf 963877533110681628))) (node (node (node (lf 1812045835) (lf 900827139535339566) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579237) (lf 1071946880394756104) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 13153894438) (lf 5973286937) (lf 5973286937)) (lf 3457321)) (node (node (lf 97316511015049) (lf 1080973872671359048) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124085) (lf 1126007668377944076) (lf 4094124085) (lf 4094124085)) (node (lf 131957301805228) (lf 135255500439656) (lf 131957301805228) (lf 131957301805228)) (lf 3539291)) (node (node (lf 981886983952629915) (lf 5829873772398985314328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463588810756) (lf 90170020102166) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1144050661371592886) (lf 918823943845543952)) (node (node (lf 97318121808009) (lf 11006910500) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714383) (lf 108861986488346) (lf 16040714383) (lf 16040714383)) (lf 3293443) (lf 900809546275553310))) (node (node (node (lf 81000834017453136196747268) (lf 918833290969448500) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339772796967) (lf 127552476479496) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 129755660206118) (lf 8389369941) (lf 8389369941)) (lf 3359031)) (node (node (lf 1237015) (lf 954876383787122766) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 90169483231246) (lf 16980091061) (lf 16980091061)) (node (lf 132507057856689) (lf 945864778902454322) (lf 132507057856689) (lf 132507057856689)) (lf 3457393)) (node (node (lf 10551816850933027127318) (lf 9150404799263056248856) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1646665) (lf 108861718052886) (lf 1646665) (lf 1646665)) (lf 140204713140467) (lf 774708756306296856)) (node (node (lf 97318390243469) (lf 1933345) (lf 97318390243469) (lf 97318390243469)) (node (lf 185823505580115) (lf 9002902905366661087258) (lf 185823505580115) (lf 185823505580115)) (lf 3293453) (lf 774711505823563816)))) (node (node (node (node (lf 872488965) (lf 1116985077504344104) (lf 872488965) (lf 872488965)) (node (lf 130853696299150) (lf 5534662808028219293704) (lf 130853696299150) (lf 130853696299150)) (node (lf 16443416773) (lf 135250937036836) (lf 16443416773) (lf 16443416773)) (lf 3195163)) (node (node (lf 43433863553039) (lf 954863187500105782) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 1099009160089862152) (lf 3825639465) (lf 3825639465)) (node (lf 12987084339227268874272) (lf 1949746) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3227975)) (node (node (lf 10330428900450345598984) (lf 1135024764781297750) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819292319) (lf 1044913185855258638) (lf 12819292319) (lf 12819292319)) (node (lf 139104933028083) (lf 130857723002948) (lf 139104933028083) (lf 139104933028083)) (lf 3375485)) (node (node (lf 29139809902597) (lf 8043699242826365239336) (lf 29139809902597) (lf 29139809902597)) (node (lf 127556839309448) (lf 9076689879462610255894) (lf 127556839309448) (lf 127556839309448)) (lf 139105000063164) (lf 878297595318222876))) (node (node (node (lf 92919001391241) (lf 963864889196724268) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686313) (lf 1125982379341692936) (lf 11879686313) (lf 11879686313)) (node (lf 16577650887) (lf 1126008769500200996) (lf 16577650887) (lf 16577650887)) (lf 3195173)) (node (node (lf 927828394321764490) (lf 1080966176089964602) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9150418326558640242840) (lf 137448349024268) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 132506789159081) (lf 134153707094086) (lf 132506789159081) (lf 132506789159081)) (lf 3227987)) (node (node (lf 50031738707979) (lf 6641512492847125954576) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515697) (lf 130857722560526) (lf 1515697) (lf 1515697)) (node (lf 1684415537923153974) (lf 1108015266275442792) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 734172510832263184)) (node (node (lf 22542605918217) (lf 675616918576742412) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493409292) (lf 90170288537626) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 17114718399) (lf 1116982328255512604))) (node (node (node (lf 221195) (lf 954858789453594670) (lf 221195) (lf 221195)) (node (lf 64324987412517) (lf 74770146443272) (lf 64324987412517) (lf 64324987412517)) (node (lf 6107586587) (lf 1933350) (lf 6107586587) (lf 6107586587)) (lf 3391789)) (node (node (lf 96766755192972) (lf 1144024267454660680) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094074925) (lf 1126008767889588236) (lf 4094074925) (lf 4094074925)) (node (lf 139654084813006) (lf 16510713974) (lf 139654084813006) (lf 139654084813006)) (lf 3440993)) (node (node (lf 10478020867438799962124) (lf 6346391613663047041048) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 112163609419970) (lf 9076536757075279380502) (lf 112163609419970) (lf 112163609419970)) (lf 113643749955258445950812216) (lf 963859940119330832)) (node (node (lf 128104447385737) (lf 311329) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965263) (lf 15973171226) (lf 7583965263) (lf 7583965263)) (lf 3416479) (lf 927831144039825438))) (node (node (node (lf 112709673787531) (lf 954870335466537012) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258023) (lf 135249057988616) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 1108000964973576230) (lf 8389369885) (lf 8389369885)) (lf 3522875)) (node (node (lf 47832447049751) (lf 1117005968225271886) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1125990076325855246) (lf 1564735) (lf 1564735)) (node (lf 132506990739632) (lf 1107994367903711282) (lf 132506990739632) (lf 132506990739632)) (lf 3178869)) (node (node (lf 105014032031895) (lf 6641539521041959993372) (lf 105014032031895) (lf 105014032031895)) (node (lf 40136939708425) (lf 15973138454) (lf 40136939708425) (lf 40136939708425)) (lf 140204578660539) (lf 837759151089598488)) (node (node (lf 130304812884133) (lf 16509747233) (lf 130304812884133) (lf 130304812884133)) (node (lf 981902380739748034) (lf 11006165028) (lf 981902380739748034) (lf 981902380739748034)) (lf 3375377) (lf 878300894658461736)))) (node (node (node (node (lf 4630618117) (lf 783720904101576748) (lf 4630618117) (lf 4630618117)) (node (lf 3288719401) (lf 639585917232857096) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003847) (lf 945846087204618276) (lf 65426781003847) (lf 65426781003847)) (lf 3375389)) (node (node (lf 43433863667727) (lf 981891933365026870) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 82472767504396) (lf 8120639529) (lf 8120639529)) (node (lf 16241934498) (lf 108864805060676) (lf 16241934498) (lf 16241934498)) (lf 3424585)) (node (node (lf 10268893321) (lf 1144034165206794330) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 8560172033800502018062) (lf 17114325151) (lf 17114325151)) (node (lf 139104664330421) (lf 9076897070334237114436) (lf 139104664330421) (lf 139104664330421)) (lf 3473789)) (node (node (lf 99517413531813) (lf 8043618184630142189620) (lf 99517413531813) (lf 99517413531813)) (node (lf 745549) (lf 1126015365630541846) (lf 745549) (lf 745549)) (lf 1720445434923499582) (lf 837759151358033948))) (node (node (node (lf 92369178460297) (lf 1080958479508570156) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686377) (lf 1071941382836535304) (lf 16174686377) (lf 16174686377)) (node (lf 1108003719927611542) (lf 9076843009546522525732) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162407)) (node (node (lf 1187857) (lf 918844286085726280) (lf 1187857) (lf 1187857)) (node (lf 1414164371881811994) (lf 115458116829196) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 131957033337000) (lf 15839412306) (lf 131957033337000) (lf 131957033337000)) (lf 3391829)) (node (node (lf 87421711769739) (lf 8043465042451602014224) (lf 87421711769739) (lf 87421711769739)) (node (lf 1728707) (lf 1126034056791621646) (lf 1728707) (lf 1728707)) (node (lf 140204444672215) (lf 1126034062831419496) (lf 140204444672215) (lf 140204444672215)) (lf 756694357259911184)) (node (node (lf 31338833174537) (lf 9530515470) (lf 31338833174537) (lf 31338833174537)) (node (lf 15839371404) (lf 84665751093274) (lf 15839371404) (lf 15839371404)) (lf 1056889) (lf 774708756708950046))) (node (node (node (lf 84671925944459) (lf 1080959579020197934) (lf 84671925944459) (lf 84671925944459)) (node (lf 11363716799950966136868) (lf 130851010822152) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16846119067) (lf 2048038) (lf 16846119067) (lf 16846119067)) (lf 3162419)) (node (node (lf 14295474329) (lf 963882481382768716) (lf 14295474329) (lf 14295474329)) (node (lf 8389107757) (lf 9076897039547911536652) (lf 8389107757) (lf 8389107757)) (node (lf 1974385) (lf 2048238) (lf 1974385) (lf 1974385)) (lf 3539297)) (node (node (lf 10537361549) (lf 7895918115857467949080) (lf 10537361549) (lf 10537361549)) (node (lf 47834058006599) (lf 891795194289373206) (lf 47834058006599) (lf 47834058006599)) (lf 136905775554745) (lf 1135014318145765392)) (node (node (lf 1044936280432255140) (lf 13153894433) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436448785) (lf 882790193923768346) (lf 5436448785) (lf 5436448785)) (lf 3547567) (lf 963877533244899358))) (node (node (node (lf 95118293082253) (lf 1080962877555081268) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407757334) (lf 1044909887320375304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794207) (lf 16779149350) (lf 1794207) (lf 1794207)) (lf 3440961)) (node (node (lf 10256777044239291973655) (lf 963886879429279828) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8523341883) (lf 130851413475342) (lf 8523341883) (lf 8523341883)) (node (lf 16846348531) (lf 137454523580466) (lf 16846348531) (lf 16846348531)) (lf 3342709)) (node (node (lf 12819095707) (lf 8043591149838238384156) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 882787994900512790) (lf 57729796874309) (lf 57729796874309)) (lf 1135045111048782010) (lf 927831143637172248)) (node (node (lf 1062952877965025444) (lf 891820483057057825) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1744981) (lf 945846087204519972) (lf 1744981) (lf 1744981)) (lf 3162391) (lf 878304193193394216)))) (node (node (node (node (lf 40133852274697) (lf 900814494413422636) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 675614713446580232) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788950) (lf 137449959735332) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3490077)) (node (node (lf 9961593105864873598986) (lf 1144014371850010678) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639129) (lf 90169349013516) (lf 12416639129) (lf 12416639129)) (node (lf 62129453998121) (lf 15973515332) (lf 62129453998121) (lf 62129453998121)) (lf 3244363)) (node (node (lf 101165338640520) (lf 1144046257687216240) (lf 101165338640520) (lf 101165338640520)) (node (lf 466993) (lf 7748524301755060109326) (lf 466993) (lf 466993)) (node (lf 1135041812513849524) (lf 1108015263993741382) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3383707)) (node (node (lf 98967590576290) (lf 7896107283534492270646) (lf 98967590576290) (lf 98967590576290)) (node (lf 647179) (lf 130857722626070) (lf 647179) (lf 647179)) (lf 17114816759) (lf 927831143905607708))) (node (node (node (lf 900812294652559497) (lf 810743601377476654) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168228903354419) (lf 738665109035188232) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973401625) (lf 137454926725156) (lf 5973401625) (lf 5973401625)) (lf 3309863)) (node (node (lf 82209907429036952849072136) (lf 954873085252239432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705696443) (lf 134149814779916) (lf 137451705696443) (lf 137451705696443)) (node (lf 132507057627309) (lf 16778936402) (lf 132507057627309) (lf 132507057627309)) (lf 3473751)) (node (node (lf 120409073885339) (lf 7600761199080276983824) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734143692805) (lf 693636809342795798) (lf 46734143692805) (lf 46734143692805)) (node (lf 140204310192311) (lf 137455464202358) (lf 140204310192311) (lf 140204310192311)) (lf 819744752043212816)) (node (node (lf 57727649128457) (lf 1107967980363235350) (lf 57727649128457) (lf 57727649128457)) (node (lf 1504246261309030414) (lf 1107970178647638042) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 3195139) (lf 878300893987373086))) (node (node (node (lf 42334217707533) (lf 819754099167117364) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443220149) (lf 9127215112) (lf 16443220149) (lf 16443220149)) (node (lf 6241869901) (lf 15972319270) (lf 6241869901) (lf 6241869901)) (lf 3309875)) (node (node (lf 14228357272) (lf 1080976071694614604) (lf 14228357272) (lf 14228357272)) (node (lf 12685107357) (lf 9076473702282449567758) (lf 12685107357) (lf 12685107357)) (node (lf 13577380161131920359472) (lf 891820483057057842) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342697)) (node (node (lf 103364630364300) (lf 7600842268271616311320) (lf 103364630364300) (lf 103364630364300)) (node (lf 179226167328839) (lf 1098960780235423766) (lf 179226167328839) (lf 179226167328839)) (lf 1121531563521933496) (lf 734173610880778264)) (node (node (lf 1417261) (lf 14093533217) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1098962979258777626) (lf 1728595) (lf 1728595)) (lf 3293449) (lf 1116982328389730334))) (node (node (node (lf 774704907479523466) (lf 1144021519816441908) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135252682408119) (lf 1126007668109508616) (lf 135252682408119) (lf 135252682408119)) (node (lf 2089167) (lf 1108019656671526950) (lf 2089167) (lf 2089167)) (lf 3547567)) (node (node (lf 118209782161559) (lf 1080980469741125716) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 115458251046926) (lf 4228243487) (lf 4228243487)) (node (lf 2007157) (lf 1108019656671526962) (lf 2007157) (lf 2007157)) (lf 3309943)) (node (node (lf 270367) (lf 9298113862040845713436) (lf 270367) (lf 270367)) (node (lf 128106595147973) (lf 130851950444566) (lf 128106595147973) (lf 128106595147973)) (lf 14020102025498824769596) (lf 1080953530968047640)) (node (node (lf 1433647) (lf 1044943973859000390) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 11006263332) (lf 64327672045651) (lf 64327672045651)) (lf 3293463) (lf 918841537642201128))))) (node (node (node (node (node (lf 1335435) (lf 981877088682983464) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 76974940848136) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470319301) (lf 15839035428) (lf 134704470319301) (lf 134704470319301)) (lf 3473689)) (node (node (lf 1171471) (lf 918841538581725238) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 9003056017858387312648) (lf 3825655861) (lf 3825655861)) (node (lf 761889) (lf 14093533234) (lf 761889) (lf 761889)) (lf 3342661)) (node (node (lf 963870386419859607) (lf 981902377450422358) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325087) (lf 135249460641806) (lf 12819325087) (lf 12819325087)) (node (lf 1675407239156768852) (lf 1062977068562448452) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506553)) (node (node (lf 1351717) (lf 7379517371482252951582) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 9076680872263355498518) (lf 110514207752328) (lf 110514207752328)) (lf 139105067180221) (lf 878288799225069596))) (node (node (node (lf 9740205152083120300036) (lf 927848737165393964) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879702697) (lf 1071939183813246984) (lf 11879702697) (lf 11879702697)) (node (lf 135804116164807) (lf 8560181053094384680996) (lf 135804116164807) (lf 135804116164807)) (lf 3490079)) (node (node (lf 113811198713999) (lf 963872585778118714) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416524441) (lf 891789696731234316) (lf 12416524441) (lf 12416524441)) (node (lf 1621361843598065704) (lf 127556637229126) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457359)) (node (node (lf 32437673615371) (lf 5756068777307456864272) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564849) (lf 9003056021156922195982) (lf 1564849) (lf 1564849)) (node (lf 66528440148023) (lf 1126034060549718086) (lf 66528440148023) (lf 66528440148023)) (lf 3539327)) (node (node (lf 161631833538599) (lf 74769341095944) (lf 161631833538599) (lf 161631833538599)) (node (lf 6241755205) (lf 9076897045045469675542) (lf 6241755205) (lf 6241755205)) (lf 17114783983) (lf 981874339434151964))) (node (node (node (lf 106507) (lf 918829992434565166) (lf 106507) (lf 106507)) (node (lf 64325255864371) (lf 9076536749378697986056) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901657) (lf 13288128550) (lf 8120901657) (lf 8120901657)) (lf 3506473)) (node (node (lf 97316510998665) (lf 1117002669690388552) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124077) (lf 1062958373106401292) (lf 4094124077) (lf 4094124077)) (node (lf 138554371571884) (lf 16779116648) (lf 138554371571884) (lf 138554371571884)) (lf 3318163)) (node (node (lf 981886983818403978) (lf 7379400274593406222360) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1459212463857246212) (lf 738672805616582678) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1144050111280234678) (lf 918841536031588368)) (node (node (lf 128104984289445) (lf 90163309215777) (lf 128104984289445) (lf 128104984289445)) (node (lf 130855776862350) (lf 115459056353306) (lf 130855776862350) (lf 130855776862350)) (lf 3318163) (lf 900827138461597726))) (node (node (node (lf 81000834017453136398098436) (lf 918841538447507508) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339772698647) (lf 15838806024) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 130855171833894) (lf 6241820701) (lf 6241820701)) (lf 3359035)) (node (node (lf 30238650343447) (lf 963883580894396494) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 7231862345302922264590) (lf 12684992669) (lf 12684992669)) (node (lf 132507124990184) (lf 1044943972181000242) (lf 132507124990184) (lf 132507124990184)) (lf 3482023)) (node (node (lf 10551816850933027127310) (lf 7896134288639582126104) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 44535120453701) (lf 115458787917846) (lf 44535120453701) (lf 44535120453701)) (lf 140204713140443) (lf 783715955561054232)) (node (node (lf 130304007577765) (lf 1949729) (lf 130304007577765) (lf 130304007577765)) (node (lf 185823505596499) (lf 1126008768829112346) (lf 185823505596499) (lf 185823505596499)) (lf 3211535) (lf 783718705078321192)))) (node (node (node (node (lf 2483101701) (lf 1134999476013858856) (lf 2483101701) (lf 2483101701)) (node (lf 130854635823246) (lf 6051171642093026263048) (lf 130854635823246) (lf 130854635823246)) (node (lf 134154714497220) (lf 16778559524) (lf 134154714497220) (lf 134154714497220)) (lf 3244315)) (node (node (lf 25840603750411) (lf 963870386754863158) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825639449) (lf 1126034056388968456) (lf 3825639449) (lf 3825639449)) (node (lf 1990851) (lf 16375513138) (lf 1990851) (lf 1990851)) (lf 3260743)) (node (node (lf 10330573028833030774806) (lf 1135024766928781398) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325175) (lf 130851413573646) (lf 17114325175) (lf 17114325175)) (node (lf 139104933028053) (lf 1108015263859523652) (lf 139104933028053) (lf 139104933028053)) (lf 3391869)) (node (node (lf 1315075283132653572) (lf 8043735271623384268840) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 6107553869) (lf 1126008768560676886) (lf 6107553869) (lf 6107553869)) (lf 139104597409980) (lf 810737553593761820))) (node (node (node (lf 110511187435657) (lf 963877534184423468) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 84671522357256) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 1071972171041620004) (lf 14430036119) (lf 14430036119)) (lf 3260709)) (node (node (lf 927837190414786698) (lf 1116994973108994106) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 9395650572) (lf 1531963) (lf 1531963)) (node (lf 136904835670185) (lf 135253218738246) (lf 136904835670185) (lf 136904835670185)) (lf 3277139)) (node (node (lf 10404368998033204142090) (lf 7600743184681767469072) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 104466222612656) (lf 1099008060980887566) (lf 104466222612656) (lf 104466222612656)) (node (lf 1684412239320891446) (lf 1099009166532313192) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 878287698908119056)) (node (node (lf 57727112241189) (lf 9395511308) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 7748371185964799000602) (lf 130305886822541) (lf 130305886822541)) (lf 1148555360443678910) (lf 1134996726765027356))) (node (node (node (lf 9597722763) (lf 963865988708352046) (lf 9597722763) (lf 9597722763)) (node (lf 11363464596172608782372) (lf 882780298319020040) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1558296054712647706) (lf 1949734) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3457325)) (node (node (lf 96766755192968) (lf 1144024269602144328) (lf 96766755192968) (lf 96766755192968)) (node (lf 4094074909) (lf 1062977064804352012) (lf 4094074909) (lf 4094074909)) (node (lf 139654084812974) (lf 2048236) (lf 139654084812974) (lf 139654084812974)) (lf 3473761)) (node (node (lf 10478164998020239958042) (lf 6420178589958019465240) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 116561655931074) (lf 1125990076862726166) (lf 116561655931074) (lf 116561655931074)) (lf 113643749955258445145505848) (lf 981874338628845584)) (node (node (lf 128104984289417) (lf 127550328455201) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465169) (lf 134150754304026) (lf 5436465169) (lf 5436465169)) (lf 3449251) (lf 954852741804097566))) (node (node (node (lf 95118293049483) (lf 963869287243235380) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633258007) (lf 16778330120) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794263) (lf 137453047005222) (lf 1794263) (lf 1794263)) (lf 3350935)) (node (node (lf 1252030385236410391) (lf 1135020366734786638) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341815) (lf 9529769998) (lf 4228341815) (lf 4228341815)) (node (lf 16577896691) (lf 137452241600562) (lf 16577896691) (lf 16577896691)) (lf 3195253)) (node (node (lf 10671579287) (lf 9150296715071022415900) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 134150485868566) (lf 44535120453641) (lf 44535120453641)) (lf 1144052860663513306) (lf 878304192119652376)) (node (node (lf 130303739076749) (lf 2048033) (lf 130303739076749) (lf 130303739076749)) (node (lf 1089988771796639938) (lf 90163309232164) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3440913) (lf 819747502097350696)))) (node (node (node (node (lf 4630814725) (lf 810742501865848876) (lf 4630814725) (lf 4630814725)) (node (lf 7583703087) (lf 1071934785766670344) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 1044925280483164196) (lf 47834326425623) (lf 47834326425623)) (lf 3391773)) (node (node (lf 9961448981879765196810) (lf 1080963977066709046) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639513) (lf 9076473701182937939980) (lf 8120639513) (lf 8120639513)) (node (lf 1908841) (lf 115461874925636) (lf 1908841) (lf 1908841)) (lf 3457353)) (node (node (lf 12416393367) (lf 1117024659922944112) (lf 12416393367) (lf 12416393367)) (node (lf 516145) (lf 1062957273728974862) (lf 516145) (lf 516145)) (node (lf 1135043461982863572) (lf 1126015368851767366) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3506557)) (node (node (lf 810742502202319010) (lf 7600959377255090946100) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6107537419) (lf 1071984264730181654) (lf 6107537419) (lf 6107537419)) (lf 210015311880254) (lf 900809546141335580))) (node (node (node (lf 109961364504713) (lf 1116987276527599660) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686353) (lf 9002704737087451774984) (lf 16174686353) (lf 16174686353)) (node (lf 5973401685) (lf 1126027461198151716) (lf 5973401685) (lf 5973401685)) (lf 3211559)) (node (node (lf 9346855575561) (lf 918844288233209928) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393243) (lf 127552744914956) (lf 138001394393243) (lf 138001394393243)) (node (lf 136355079848104) (lf 15973630034) (lf 136355079848104) (lf 136355079848104)) (lf 3424597)) (node (node (lf 102815008792731) (lf 9150269686876188377104) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 1126035156303265806) (lf 1613893) (lf 1613893)) (node (lf 140204444672183) (lf 1126035162343063656) (lf 140204444672183) (lf 140204444672183)) (lf 774708755769425936)) (node (node (lf 57728185999399) (lf 891790800202547214) (lf 57728185999399) (lf 57728185999399)) (node (lf 129756131000460) (lf 945840589646381082) (lf 129756131000460) (lf 129756131000460)) (lf 1056881) (lf 878296495940796446))) (node (node (node (lf 1155085) (lf 1116988376039227438) (lf 1155085) (lf 1155085)) (node (lf 12416622757) (lf 1098953083654029320) (lf 12416622757) (lf 12416622757)) (node (lf 138003407855771) (lf 107756703334438) (lf 138003407855771) (lf 138003407855771)) (lf 3195187)) (node (node (lf 14295670937) (lf 963882483530252364) (lf 14295670937) (lf 14295670937)) (node (lf 8389107741) (lf 675618011981463566) (lf 8389107741) (lf 8389107741)) (node (lf 1657395039200673840) (lf 135256305746036) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3178857)) (node (node (lf 12684861595) (lf 9150296712871999160344) (lf 12684861595) (lf 12684861595)) (node (lf 1468220762757857351) (lf 945838390623125526) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136905775456441) (lf 1144003925214478352)) (node (node (lf 1044931881915941000) (lf 13154394180) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965257) (lf 945840589646479386) (lf 7583965257) (lf 7583965257)) (lf 3178761) (lf 981874339568369694))) (node (node (node (lf 112710479126669) (lf 1116991674574110772) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669463) (lf 130851010920456) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761487) (lf 134156391448614) (lf 1761487) (lf 1761487)) (lf 3473729)) (node (node (lf 1252047979033116695) (lf 963886881576763476) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 9529868302) (lf 4228309039) (lf 4228309039)) (node (lf 16577880275) (lf 134156391448626) (lf 16577880275) (lf 16577880275)) (lf 3211639)) (node (node (lf 105014031999119) (lf 7896026204447548293148) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 891795194289471510) (lf 57729259970569) (lf 57729259970569)) (lf 1144052310303523002) (lf 954852741401444376)) (node (node (lf 1062946280693858444) (lf 891820487016497220) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369477) (lf 130852889870372) (lf 48933972369477) (lf 48933972369477)) (lf 3211543) (lf 900812295390167080)))) (node (node (node (node (lf 40134926016521) (lf 900827139401121836) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 82472499068936) (lf 3288670225) (lf 3288670225)) (node (lf 12618104419557713690646) (lf 7305793448880598712356) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3359007)) (node (node (lf 87420906365067) (lf 900822190994817082) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622839) (lf 1062939681408450572) (lf 16711622839) (lf 16711622839)) (node (lf 66527500509225) (lf 134153572876356) (lf 66527500509225) (lf 66527500509225)) (lf 3342667)) (node (node (lf 1269787) (lf 1135043456478969976) (lf 1269787) (lf 1269787)) (node (lf 401441) (lf 1071972169565224974) (lf 401441) (lf 401441)) (node (lf 1135043461982617780) (lf 137454792785990) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3408255)) (node (node (lf 30239724216359) (lf 9150548930943806783542) (lf 30239724216359) (lf 30239724216359)) (node (lf 745483) (lf 137454792392726) (lf 745483) (lf 745483)) (lf 140204578889919) (lf 927848736091652124))) (node (node (node (lf 900812294652559497) (lf 819750800632234030) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168229171789875) (lf 7231862342004387381256) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973385289) (lf 1126034058268016676) (lf 5973385289) (lf 5973385289)) (lf 3326247)) (node (node (lf 82209907429036952849055752) (lf 963880282359513160) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451571470490) (lf 135249326424076) (lf 137451571470490) (lf 137451571470490)) (node (lf 139104127393965) (lf 15839592552) (lf 139104127393965) (lf 139104127393965)) (lf 3359067)) (node (node (lf 120409073901723) (lf 6198817656675055681552) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412128261) (lf 7305604289999667413014) (lf 46734412128261) (lf 46734412128261)) (lf 1144050661371822294) (lf 837759150552727568)) (node (node (lf 89464347826477860678582308) (lf 10335035418) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16040714439) (lf 137449288548378) (lf 16040714439) (lf 16040714439)) (lf 3219847) (lf 819744752982736926))) (node (node (node (lf 42334217805837) (lf 837768497676632116) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443154597) (lf 107761266884616) (lf 16443154597) (lf 16443154597)) (node (lf 8389369947) (lf 134148203626534) (lf 8389369947) (lf 8389369947)) (lf 3326259)) (node (node (lf 116560313417880) (lf 1135019267223158860) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 1125982379744346126) (lf 16980091067) (lf 16980091067)) (node (lf 132507192107241) (lf 945863679390810162) (lf 132507192107241) (lf 132507192107241)) (lf 3285391)) (node (node (lf 1302559) (lf 6715425574329711493144) (lf 1302559) (lf 1302559)) (node (lf 113263121064130) (lf 1107967979624382486) (lf 113263121064130) (lf 113263121064130)) (lf 136905708437688) (lf 878288798956634136)) (node (node (lf 26941055082509) (lf 14093918290) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618231379) (lf 1107970178647736346) (lf 50033618231379) (lf 50033618231379)) (lf 3326217) (lf 1134996726899245086))) (node (node (node (lf 918820095555379338) (lf 837769597188259894) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974287310998) (lf 1062958372837965832) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1695903) (lf 137455328985126) (lf 1695903) (lf 1695903)) (lf 3178821)) (node (node (lf 118209782210711) (lf 1117009266760155220) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 127552879132686) (lf 8523341871) (lf 8523341871)) (node (lf 68727597867093) (lf 137455328985138) (lf 68727597867093) (lf 68727597867093)) (lf 3342711)) (node (node (lf 270365) (lf 6715425577628246376478) (lf 270365) (lf 270365)) (node (lf 110514274869385) (lf 1098960780235522070) (lf 110514274869385) (lf 110514274869385)) (lf 1711438235534327868) (lf 1116982327987077144)) (node (node (lf 26941189316623) (lf 129755660689478) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158341) (lf 107763145932836) (lf 64327135158341) (lf 64327135158341)) (lf 3326231) (lf 927833893154439208))))) (node (node (node (node (node (lf 1597579) (lf 981891932425502760) (lf 1597579) (lf 1597579)) (node (lf 104465417232526) (lf 1062926487000285192) (lf 104465417232526) (lf 104465417232526)) (node (lf 14295916741) (lf 15973253156) (lf 14295916741) (lf 14295916741)) (lf 3490073)) (node (node (lf 25840603766799) (lf 927841589735833654) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655849) (lf 9076842994153359736840) (lf 3825655849) (lf 3825655849)) (node (lf 729169) (lf 15570108466) (lf 729169) (lf 729169)) (lf 3162439)) (node (node (lf 117659959279767) (lf 1080981569252753494) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325179) (lf 16778379278) (lf 17114325179) (lf 17114325179)) (node (lf 1675405039931916340) (lf 1071984267817189444) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3187075)) (node (node (lf 29140078370853) (lf 7896107270340352737310) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044945627757707400) (lf 8560181045397803286550) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104664527037) (lf 774708756574732316))) (node (node (node (lf 9740205152083657170948) (lf 954857689941966892) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702673) (lf 9002686722688942260232) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 1062958374717014052) (lf 118211661586583) (lf 118211661586583)) (lf 3522847)) (node (node (lf 113811198828687) (lf 981886984287633466) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 129751767629836) (lf 16711622825) (lf 16711622825)) (node (lf 136905372803273) (lf 15839313990) (lf 136905372803273) (lf 136905372803273)) (lf 3162451)) (node (node (lf 50029859659787) (lf 5829855753602429288464) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 9076842997451894620174) (lf 1548473) (lf 1548473)) (node (lf 69826975031351) (lf 130857723117650) (lf 69826975031351) (lf 69826975031351)) (lf 734170311808974864)) (node (node (lf 1384489) (lf 9127075848) (lf 1384489) (lf 1384489)) (node (lf 5167947789) (lf 1126034057328492566) (lf 5167947789) (lf 5167947789)) (lf 140204310388927) (lf 1080953531236483100))) (node (node (node (lf 1812062219) (lf 918841538044854318) (lf 1812062219) (lf 1812062219)) (node (lf 33538661834789) (lf 1125990075923202056) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 14093533222) (lf 1794139) (lf 1794139)) (lf 3522857)) (node (node (lf 792713258540826760) (lf 1135017068199903304) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4094124061) (lf 9002902897670079692812) (lf 4094124061) (lf 4094124061)) (node (lf 140203907735727) (lf 1949932) (lf 140203907735727) (lf 140203907735727)) (lf 3375457)) (node (node (lf 981886983952621706) (lf 7600761203478323494936) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117111747322053) (lf 7305649325995941199894) (lf 117111747322053) (lf 117111747322053)) (lf 2039929) (lf 927831143100301328)) (node (node (lf 101716168319113) (lf 90168610930724) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465229) (lf 127553684439066) (lf 5436465229) (lf 5436465229)) (lf 3326211) (lf 918823944785068062))) (node (node (node (lf 86321394720907) (lf 927840490224205876) (lf 86321394720907) (lf 86321394720907)) (node (lf 34638307680295) (lf 15973023752) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369933) (lf 1107994367903711270) (lf 8389369933) (lf 8389369933)) (lf 3473723)) (node (node (lf 47830836387863) (lf 981897979403911246) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 7748371179367729233934) (lf 16980091053) (lf 16980091053)) (node (lf 132507124990128) (lf 130855171833906) (lf 132507124990128) (lf 132507124990128)) (lf 3506545)) (node (node (lf 10551816850933027094542) (lf 9150548914451132366872) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 48933166964805) (lf 127553416003606) (lf 48933166964805) (lf 48933166964805)) (lf 140204713140411) (lf 810737553325326360)) (node (node (lf 130304007577741) (lf 16375513121) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410953392339) (lf 9002956948562189631514) (lf 120410953392339) (lf 120410953392339)) (lf 3244303) (lf 878297596123529256)))) (node (node (node (node (lf 4630585349) (lf 1144006675268616232) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 639585916427550728) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 882795691481907236) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 43432789794827) (lf 963877534855512118) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639541) (lf 78074720927756) (lf 8120639541) (lf 8120639541)) (node (lf 1990819) (lf 16509747250) (lf 1990819) (lf 1990819)) (lf 3293511)) (node (node (lf 84628054252200188107210760) (lf 1144031964036055126) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 1107963581577969678) (lf 12819226783) (lf 12819226783)) (node (lf 139104933028021) (lf 137454792769604) (lf 139104933028021) (lf 139104933028021)) (lf 3416479)) (node (node (lf 1315079681179164676) (lf 7379508373079091216430) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 647245) (lf 1071972170102095894) (lf 647245) (lf 647245)) (lf 2089087) (lf 819744752848519196))) (node (node (node (lf 110512261177481) (lf 981879287706239020) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 693629112761401352) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 1126015366570065956) (lf 16577650839) (lf 16577650839)) (lf 3309861)) (node (node (lf 927837191354318991) (lf 1135009371618508858) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 33539064487963) (lf 107761535320076) (lf 33539064487963) (lf 33539064487963)) (node (lf 136355549880520) (lf 16778838086) (lf 136355549880520) (lf 136355549880520)) (lf 3293523)) (node (node (lf 10404369013426366930954) (lf 7822104113566684741648) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1614019) (lf 1099009160492515342) (lf 1614019) (lf 1614019)) (node (lf 1684415537855774774) (lf 1108016365787070568) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 734173610343907344)) (node (node (lf 26940786663433) (lf 9396297740) (lf 26940786663433) (lf 26940786663433)) (node (lf 15839371460) (lf 1125990077131161626) (lf 15839371460) (lf 15839371460)) (lf 1056895) (lf 1144003926019784732))) (node (node (node (lf 10403029131) (lf 981880387217866798) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337380) (lf 891787497707978760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119123) (lf 16375513126) (lf 16846119123) (lf 16846119123)) (lf 3359023)) (node (node (lf 96766755176584) (lf 927853684363739212) (lf 96766755176584) (lf 96766755176584)) (node (lf 8389107765) (lf 9076842996352382992396) (lf 8389107765) (lf 8389107765)) (node (lf 131957436039342) (lf 16376512628) (lf 131957436039342) (lf 131957436039342)) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 6641539518842936737816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924366530) (lf 10066640918) (lf 116561924366530) (lf 116561924366530)) (lf 113643749955257345633878072) (lf 1080953530431176720)) (node (node (lf 128105521160329) (lf 409633) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436448841) (lf 135250265948186) (lf 5436448841) (lf 5436448841)) (lf 3482023) (lf 954870333990141982))) (node (node (node (lf 112710479093899) (lf 981883685752750132) (lf 112710479093899) (lf 112710479093899)) (node (lf 34638307581975) (lf 882780298319118344) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794255) (lf 130857453813798) (lf 1794255) (lf 1794255)) (lf 3375425)) (node (node (lf 1252047977422454807) (lf 1135020368882270286) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341807) (lf 78068681326606) (lf 4228341807) (lf 4228341807)) (node (lf 16846332147) (lf 1108000964973576242) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 105014032031887) (lf 9297870667660967264284) (lf 105014032031887) (lf 105014032031887)) (node (lf 57730333745223) (lf 135249997512726) (lf 57730333745223) (lf 57730333745223)) (lf 1144052860663513274) (lf 900809545872900120)) (node (node (lf 130304812884109) (lf 2048129) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089990970819895490) (lf 882795691481808932) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3457297) (lf 878301994170105896)))) (node (node (node (node (lf 1122313) (lf 819749701120606252) (lf 1122313) (lf 1122313)) (node (lf 3288703017) (lf 9002650693891923230728) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003799) (lf 130852889968676) (lf 65426781003799) (lf 65426781003799)) (lf 3440925)) (node (node (lf 9961593097067841052682) (lf 1116992774085738550) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416639157) (lf 84671790792716) (lf 12416639157) (lf 12416639157)) (node (lf 66528037642313) (lf 127556503011396) (lf 66528037642313) (lf 66528037642313)) (lf 3539273)) (node (node (lf 101715094462601) (lf 1135039058432458864) (lf 101715094462601) (lf 101715094462601)) (node (lf 516129) (lf 1071964472983715854) (lf 516129) (lf 516129)) (node (lf 1135043461982863540) (lf 1071984267951407174) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3539325)) (node (node (lf 94569275629730) (lf 7896107282434980642868) (lf 94569275629730) (lf 94569275629730)) (node (lf 630795) (lf 9076843001849941131286) (lf 630795) (lf 630795)) (lf 1720445434923499582) (lf 918823944650850332))) (node (node (node (lf 109962438246537) (lf 1144008874291871788) (lf 109962438246537) (lf 109962438246537)) (node (lf 8855234388183685070992) (lf 738665108229881864) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401673) (lf 1099009161968910372) (lf 5973401673) (lf 5973401673)) (lf 3227943)) (node (node (lf 82208726765350394861289480) (lf 927851485340483656) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 138001528610971) (lf 15838838796) (lf 138001528610971) (lf 138001528610971)) (node (lf 139104396091597) (lf 134154512400466) (lf 139104396091597) (lf 139104396091597)) (lf 3359063)) (node (node (lf 120407194837147) (lf 5829873768000938803216) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 693636808537489430) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905775308983) (lf 1108019664724607092) (lf 136905775308983) (lf 136905775308983)) (lf 783715955024183312)) (node (node (lf 57727112241161) (lf 1107963582316724238) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 129752707153946) (lf 1695823) (lf 1695823)) (lf 3162371) (lf 783715955963707422))) (node (node (node (lf 24740957921293) (lf 1135002774548742190) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443187381) (lf 1107960283042988040) (lf 16443187381) (lf 16443187381)) (node (lf 137453652033690) (lf 108856349179942) (lf 137453652033690) (lf 137453652033690)) (lf 3227955)) (node (node (lf 14295670941) (lf 981896879892283468) (lf 14295670941) (lf 14295670941)) (node (lf 12685107381) (lf 82472901722126) (lf 12685107381) (lf 12685107381)) (node (lf 1657395039200477232) (lf 16779214964) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3211625)) (node (node (lf 103914386186381) (lf 9297870665461944008728) (lf 103914386186381) (lf 103914386186381)) (node (lf 179225630408775) (lf 1044917583901671446) (lf 179225630408775) (lf 179225630408775)) (lf 136905641238713) (lf 734172511369134104)) (node (node (lf 1044936279962452104) (lf 13288128545) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436416017) (lf 1044919782925025306) (lf 5436416017) (lf 5436416017)) (lf 3211529) (lf 981891931754414110))) (node (node (node (lf 112711552868493) (lf 1135006073083625524) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322647) (lf 1107960283043086344) (lf 135802505322647) (lf 135802505322647)) (node (lf 2089175) (lf 135255903092774) (lf 2089175) (lf 2089175)) (lf 3506497)) (node (node (lf 100615985504407) (lf 981901277938794580) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 107761669537806) (lf 4228309023) (lf 4228309023)) (node (lf 16846315731) (lf 135255903092786) (lf 16846315731) (lf 16846315731)) (lf 3252619)) (node (node (lf 10671546511) (lf 7822338307344378200092) (lf 10671546511) (lf 10671546511)) (node (lf 99135164195684672269221896) (lf 945838390623223830) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2072701) (lf 963859940656201752)) (node (node (lf 1062952877965025420) (lf 129755525972001) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 64327403610195) (lf 1107975676205776932) (lf 64327403610195) (lf 64327403610195)) (lf 3227927) (lf 900827139132686376)))) (node (node (node (node (lf 40134926082057) (lf 918828892922937388) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 675614714251886600) (lf 7583703081) (lf 7583703081)) (node (lf 14430134471) (lf 8560172045895129923620) (lf 14430134471) (lf 14430134471)) (lf 3408159)) (node (node (lf 113809185431691) (lf 900827140340645946) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622761) (lf 9076536751577721241612) (lf 12416622761) (lf 12416622761)) (node (lf 1621361844068098120) (lf 135253084520516) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391821)) (node (node (lf 32437673631771) (lf 1144050655733727352) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 9076743918260092289038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2023543) (lf 1099009164250611782) (lf 2023543) (lf 2023543)) (lf 3441023)) (node (node (lf 1324087980348211239) (lf 9298122893429356281928) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486237360290627594) (lf 1099009161029386262) (lf 1486237360290627594) (lf 1486237360290627594)) (lf 17114816751) (lf 954852741669879836))) (node (node (node (lf 1138699) (lf 837765199141748782) (lf 1138699) (lf 1138699)) (node (lf 168229171806259) (lf 7305649318299359805448) (lf 168229171806259) (lf 168229171806259)) (node (lf 8120901717) (lf 1126035157779660836) (lf 8120901717) (lf 8120901717)) (lf 3408169)) (node (node (lf 79724190736521) (lf 963880284506996808) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451705688218) (lf 16778362892) (lf 137451705688218) (lf 137451705688218)) (node (lf 138554573168844) (lf 15973810280) (lf 138554573168844) (lf 138554573168844)) (lf 3391835)) (node (node (lf 837756402579759242) (lf 6715326490739862650896) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1459212463857270853) (lf 9076491721079005593622) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1144050661371822262) (lf 900809545336029200)) (node (node (lf 89464347826477860678582280) (lf 90162503909409) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893165199) (lf 10335174682) (lf 13893165199) (lf 13893165199)) (lf 3227907) (lf 837759151492251678))) (node (node (node (lf 81000833945388945089052676) (lf 900818892459933748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098981675520925860) (lf 108860778528776) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241869853) (lf 1044942872669356070) (lf 6241869853) (lf 6241869853)) (lf 3391797)) (node (node (lf 14228553880) (lf 1135019269370642508) (lf 14228553880) (lf 14228553880)) (node (lf 12685058221) (lf 693632410490978318) (lf 12685058221) (lf 12685058221)) (node (lf 132507192107185) (lf 1044942872669356082) (lf 132507192107185) (lf 132507192107185)) (lf 3375473)) (node (node (lf 17044242358287) (lf 7896017195049270280216) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661167575234) (lf 10066739222) (lf 117661167575234) (lf 117661167575234)) (lf 136905708339384) (lf 756694357796782104)) (node (node (lf 1351112876781576204) (lf 15570108449) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1522266157846528083) (lf 137449288646682) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3178765) (lf 1135014319085289502))) (node (node (node (lf 918828891648401546) (lf 900819991971561526) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135252279746710) (lf 9002902895471056437256) (lf 135252279746710) (lf 135252279746710)) (node (lf 2089119) (lf 137455463219238) (lf 2089119) (lf 2089119)) (lf 3195205)) (node (node (lf 100066162573463) (lf 1135023665269669972) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341855) (lf 15838855182) (lf 8523341855) (lf 8523341855)) (node (lf 68727597867061) (lf 137455463219250) (lf 68727597867061) (lf 68727597867061)) (lf 3408249)) (node (node (lf 270361) (lf 6862999530218191224862) (lf 270361) (lf 270361)) (node (lf 128106595147913) (lf 1107967979624480790) (lf 128106595147913) (lf 128106595147913)) (lf 14020102025498824769596) (lf 1134996726496591896)) (node (node (lf 34637770711055) (lf 130855171833889) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262711230546) (lf 108862657576996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3375385) (lf 954855490918711336))))))
set_option maxRecDepth 524288 in
private def p31932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c34946bf8e1e1afa34fc70f0d3d1b5636e86ee8c1f1b7430745e18dee1782369c7090dad175e38485d68d9b1c1c37546cb8e0e1b52245c6d309151b1e366848a8cef1b2c24546758d8e122a18fc677063d171e33a831e8007171c00145bb8b76000a71fc32f1a8505860bd816082c705ec0b1416582f6059205dc1810175059e0bd81669c670b3c71f4e13830238ca26dc5b509b536ae14f8daa86970cbc1a543ed86660fb21f5c33307d50d26197834886bf0cc41af435d86620d721f7c33307dd0fc619983f0832f060c0cb4195830606520cdc18303351c061978e128d9f0b943674673863e19cc320c7030c8119e618f848b0e0219e2730c153028919be337831e9cbf0c7c33d86789cbb05a40554dff87820d8238dc04d017e01fa2f3c1691bfd083602885e68417082c192820c8137011c04d464f8e36193a4ccc24b133114e607f85390201396e6a086549cb309842078e528d77152429646a58d4a1b9435d4e5786b63956296868d0df31b7437c4e539afa0692728cd810349393e2258d749c9b06942e1c0030b8618ea725c169020d38e61ad868980061a2438485ba9a9f00bc05545e782d202c204dc15f0136000c6a785e68c1304441bc8e390c11392611680ca9c8f08d40664e4585d2162a26cc5b509b1390e2898588890b12140738e4102c618742ff4bdf894e12a401b43ab866e0f3c1d545ef891617bc0b346c3825208e45ef4377887a0cdc1bb462782c611343618626869f12f41a74e418876039c086415182fa0b4402b81509c7f16c423185030afd38f6278833308120fba71dc63d03450a4e14981c09c7319ec34b4e37868e037a71ac6e70be31b442f84e3384420f6405c4e2188d63884717857e9c6311ac16a857f029a38be38a861b8da2186a2e9c4ed092517362e9862687ff1c442e686b507fd00f606a803c9c5b0b542358e2b82fa0542714c28f02fa111408646438dca190a301c7030c05389e339831e9c1705fc70545ed8c061c0c2f646638e36198a712c17d0242185630a814e8e0b0a542a581110e0a181e36886069c47060c0044e2185aa05422f7c61d0d8d173e2e785ee8d87174c36146df8dbe187638d861c9c0b381435a4e1f81f2036a70ec6550deb1c2437a45c18b82000a330c66104a1386e08981029c2b0cbc70a41998306066270cc5171c2f035c28a4e1588160d3a709c381069538461a28e0f9c0e063a371c5cf0dc5383603480088d2b1b9434a46478ba6191a705c0bd0bda1734301811080e301c40044e099a921a1a26dc22107b2136a386c70f0e19381e31786838d8a1a0a330c6611c0b1c0c3884e038062037a700c19303a537fe02881469bfb0aec0a34dfb87ca1ab600186ad0dba17026fcc0251af718cc2eac7070ba918f631e8d7b06b137de21383609beb014400441398272056a6f9c4a90ac137c618f854d0d9219ca1b0c33106c137be09c80088af716c416484630af51c6624585971b8a1b1a32fc3030659172e2e5865f04a5164e1848dd68af7164c2bd87190e361c2a6f6c2db1bd70c041964de98716379e20580de9bcb0cac6f1c323040d253604580891299378627784929b67088c6d94ddf868e0e126eec04f0011376e16b832c92b70d1c1d8495192a2021c4ad46718ce20c7a6ecc08500a5375e11282069bab09640e2832c83d307a41964dd385ae0aea1a6c32f0699371e6e3831e9ba304cc0044dcf830607426e6c32f069d372e027807a9ac313cc29e47018ba61b4a2facd610be91b262e687008c2b122c30a870f0d91192e387864a849b0bb412646cf80f2056a359c70f0d6517462e886cf091537261428527063e165c6e3c66f1b8b1c6c38c4dbd8e1217d2617c44b185d0936161828504720c7c6de824c9b871c3c32f4dc18306366a6dfc253063e36f632f870f0ce136ee20186b30b9636e6364848a9b6f002c550460d8dee18326dac4ad0ac1255e4ab84ff12a936ce16f832c9b6308ac16f819303e136be38186609b5b13cc2494dab832636a616f825e9b4f0a7c06c4da585be08ac1964da3868e0e2a6d0c3010571367e19880089b130cbc6c44d9d854a046a6cdc32f001135b619784928c6b35b431a4d999b2e1a2a6c8c2d51b2118de31b8d978dee179a6cac331084a0fc2332c71b0cc9364e2cc85448b2f16bc2cb4d918b6211ac18f81510ce2363e38786149b1b16d46c5c4d9063e1b8c37286749b13101c1f746bd89161af438d86c68d6f1c6c35b4d878dbe1a8e38d86a29b0b09740cd4d838c7217e636e85f89b0335dc1ab468f8d8a1a3a2dfc5bf000535fe20c899c8b8b000c2e1c5c50b8517262e4863c9afb18f41ad8d7b8b921a422dec5bd0d120d6a2f2c7090bc935e621381069aef1a3c362863a9aeb104c6b9c35b1ae30f946b7c6891adb1c24354469b8dee1a6a33ec3450b7319f42dc85b78b6e000a318c5c90c6135ae6a486a69a8b000c6a281908d5f1b143574d698dba1ab26b3c37b095d35961f2823f1ac71abc362865a9ac31c2432a4d5f835a068a6aecd3d0ca9356e11d8d598caa355e2de863503453556135823e8c531c1c3144d53849608f22efc7070bbd354620380e08cb31b7432c4d4f8dee16fa6a5c3331a95353605f804d0159352e203834e9a931c1c33e4d478006351631487070b6d350e02680089a831c243444d3f817e0eca69ec7090c69) (ReplayFast.packedGroup 6 0xd02804c3fd1fb115c62b8857509de1632803c4cb09a2401611484eaa00711b41b05001874e0d027ffc29b04f13ff62eb867f06853fee0cd829f032d3fe612a8ff69f4f0f8c7d38e909fef071c0cc4ff586ea0d027f9c0b500493fc6672836b19bd193632686669fdf158429f45dd8bba1a127f6c36b06813fae15180de9fd315247e8cfd109493f9e21083f09fcb11bc23a83f09fc70da41a14fe18762130a7efc2991fb53f7623e847f09a13f6e11582d906593f661a28d6b07c53f5e20a8d729c870b8c25b8e431b993f5626082e30b113f4e264822909d13f4634786d89f9f002c2dd4fcd880e3f2e1f68fc988da0fba7e3c0f506b617f43484fc58b3214f27e1c26102053d3e1348f4e9c0f132c05284cc8a6f14dc7034e2f885213d41f64db5854e36d20a7c46b00ba053c717857c9f830b9c25e858a9f7f08d40674fbd836e12947b281a282b3056406c4fbb88620d827dcc3ad06953ede26e8fb31f6b0c442654fb389ba133a7d8c08100fa08b40664faf8542046a15fc4dd09850af615e8321057d228e3cf88f70246228a7d6c0410b893eae34186f09f5314241f18fa78d5e1bc27d2c1a703313e8e17f87189f430bfc2ca4f9f85fe19e27cecdc50b293e6e22a81409f3304ec15c4f97817e00d27cac61b029918662e786189f2706dc0d04f91883209c471d4f8f84d208ea7c6c0511cb93e2e21383f09f13179404c4f87881a037a7c2c629031d3e0e22583e29f0300541a04f7f87fa0d0a7bec65904753dee0278e409ef309047bbc15301c13dd60a981409ee710241f64f7188160d3230ac17d05a2017430a4f6f8662124a7b6c01506893dae0d681a0850300541404f699ad60f827b3c3b71ca53d467a8823c9ecb172436d4f63882e1aea7b0c65d1aa53c2e0d38f0a9ebf3a2c1ad45298a9214a27aec0470b890f7e1fe83de9eb7060c2494f5989b638d47094eeb9dd612927abc11b01bd3d5600a818c80c301040304f5384763d466b183e29aaf355c3154f4f8b86068a7a6c5dd0d213d2e37187209e93180c0884ebd881e3af27a3c36906823d1670483569e870a742af4f4182b60b8406f41f785ca07da79fc4f708aa0fba344c68906ad3cf61b184b29e770c2479cc29b04f53cde05880ab1e6b089c0674f338a8e14b2798c6af07c93cbe1988e229e5b104c1ad4e5b9cb608ea795c41707c13ca625685189e4f09ac0d14f25860a0ae2791c27103453c861f983ec9e3f11547624f1d857215d278dc26d047d3c661998ddc9e2f0ccc6fa4f158b82183c0964f139db615ba788c54909492c265848205065936160c18d849e1f0ff42844f0d84d608ea785c24103313c261358f038346069c7814f0783960662782c6f90c713c0e75f81989e03134c2514eff834e3bf613081a29df7044c01a4eb5882e3ad277cc41306b13bde6e385949deb0a7c0ec4ef384aa0662778c3f3088e0f8a777c1cb06fe12ca776c3e11dd70d8c207835e9dd3103c1ad4ee7801e28da772c4271dc7113c7624ee18cb2170276fc5731dbb11c42b74edb85c61632703c29d0ab90a061a08e07031909fe140832304fd3b66202834c9daf113c20f8ec49dab06dc0d14ed386f60d2a768c4f7080e113c1f74ecf84d6287a766c40706993b2e25984af1d930a9c2ae4ec7839e1572762c4f707e139b60a98da501b6038415a82b71cd93b0e2dc83409d83055c09f4ebf848208ea75ec68f06b13aee2ae84b09d7309b47514eb787020d3275ac27101e93ace1be834c9d630dec1ae4e79835639e2757c00d0b893ab613881a49d5736f407a4ea98c4a0c7a712ce250df519a631286689d4f0dec1af4ea5802a00345264ea3849608ea750c27b1d3f0a6c0804e9d86c60fcc1a64e9b8a5a12740d14e9986d20d6274bc0bf006d3a5608980389d270dc41ac4e918a92141a747c34b1b9a0d8c1f98e8d86b23a2e6b783e09d1303c42fc85c09d0f003c2e24e858b8a196c11d4e8382d202a2740c2b51d01160e27785750ae616842c1832c9d030adc1964e7f8b3e132a37fc6ff0e1a15fa73ec36b06b139ee0dc8e79801a063273bc3b706c139d6357862e9ce70f84738cd63047539be0fd84d3099d018605a800b0b7e17840304e6d85420cb2735c04f1b3539a61978de09ccf1bd42964e6586623722731c3fd07c1398608980da9c83054c0404e318662060c6ee4e258d5e0f82710c3e11ad60d126e4c1831bc136960278e609b230cc46ee49518b1e14a24a6c44b07c91c3e1dc835a8e13135c383c6e30d8d1c1601680cc8e0714bc1f2858f088e15d237bc2f91b91182622186088c4f05ec31346ef82fa3882375c5b30e091b9622f8e248dbb05f471846d7929a2542368c17d1b210d3e197834e86ef0f3c1bb46c582fe39021d5c461075519ee14f8da48cdb0a6413c454f8b66153a2a6c5b30a99053e0be814e829b05f40a6414b82fa052a2cac5af0b2916462d78590816f060405b454b8b66152a05ec181017902e60c080b889ab16d426a411182fe0442086c17f0219042e0bf810a821f05fc087457f8b6215fa2bcc5b10af115f62d8857c89af16d426b466b8cf619aa312c6d10c49000e33680028cbb19b432e45fd8cda17f22eec66d0bb9184636286108bf71b142fd45e38d8a178a2edc6c50bb51a8637286a08ca31b94328464d8dca193235cc7030d711ad638186b48d27)) (q (ReplayFast.packedGroup 6 0x14f28b4c6a90d6234f432e81a31e163c328b3c3f907ea19e28b2cc4f18a2458e1fe8e24a2c3105c4c18f1aa2bf13b48ac515d895a157a8adc5970e4b059c2e6c5cd0e4945662a88518a2af154429e5155881e37fa8a9c3c1205d45467d281a2a29f012457d514d8a2a0a8c2af4bbb967e09a45dd4f339e6614628a5c2691c99452632986cd1d21451e2188dfea28b09a47425143818a0cb2770c2691dc13e160d38f84a2830e847c0513f88560efc1b050fda1fa08fa1cac0010d061abc1ca8344a27b0c940f9513b87fa332289cc42b226f0ef41b040dd8212037289ac63b034544ce173856ea2630ff4646512f817e01f2896c01517f544ae09880eb047d44a630781309c4b105c1368e250d75449e35786faa24b0c2410351238d621a1477651218d061abc776ceed0685447e09383e4a23b0a742b0511b96e22dac6c98b6e894316d42d984a0a2330e641f24eab9d5608fa88bc415129944562038c4681370ee404d50938d521a9c6a08d492125444e1b490d48cd719ac159511187fa3e0a72ace5521113ba61db8ee8a21f16642ba510d87fa4062885c043000535be86a8d6f2031442654d801317f93a2e20a83fd1d164352883c231019544160658032a20708bc27551018082000a7f1c3fd1fc535767c78d5d202143fe2f28096a1fb04c4308865aa1f7152420c826d1cad43e60d58d579aae063a7a2c36b1e8943d602390dd02be43e2808c1ad21e93aae7558654838f071c80850f99b32025a87bc1a71e4d43d613481a29ed33da47b64fed84d638ea6b8c4151ae243527a2cf451fd943ce0078a38a1e30da452050ef853e074a5f6cc15036e2fb2140c37503720a026b2c6a91aca36f409280f4a1db0ff45fe50eb882a42f2874c36b06ad439e1fe90e58896012c83550e386d23d1484750e186d642ba86fc2270659437620a835a8b7b10542de9018a1b715dc2b650d987423f6286bc6ad2031435620a8358a1a7012c57050d1884e0d7a867c15301b53eae7d58506a19b08bc11a807ea197033403d50c984be0b8406d412f829204ba863c5db0c5d430616b825e9f3f0054860499382f63e7a4c8cf0d1307358c1f0497f8d220d624b9c3af010125c64b8897312d6048c4c14973825225ca4b8c971132604844bf4981861a13424bec685068525764c8897d01ce25724afd0c7130203944af50c781d603a44a750c5961a092c59750c3844e03327bec18f1efa18b20f3c1ef03ce0cb2860c6291a921b340c78343093a141a85fc1ad1e0942f685e86b1129942f602580029e0b09c40d18f050d7542ee1258f0ca17311c426550b78212037a85ac5d521671a1c1ac50b18212009a857cf45068542b61a18e0906b142ae2a38fc4a137426c11d50a986fe0d7a853cdbd01e10e561ca83e29f1f092c7c750a58d1e428e3419050a14306b4125818ea13f0e4c1cb906aa13b103c6c9509b84c2150284cc40f04c2151c2a0508b8452081a835c6ad07c53e7e2d78f9ea06705fc835502d801e40ca37bc5af0ded1c1e2da87069b1706046c54619830218626f8c17f1be13e8e024902c8c2b05ec7d1460988d218522e3c17f0c110a1e17685c684e70a1c139448b8792122a377c2d50ddd1bae0bf86eaa1070884845502b853240aa82ac18320a93f3e0208fce829f0b4c0a746dd8b621b7281bc44521051c261ec870883af11ac81b41d583ae0cac0ea5025888a40926c9c4f31b253f162798fc49be70a9c6f9466d861219b284bc2a90ac1425677c84131d15424e1ab838f067d424626e84b0a11f0da47c0508d864a0cac13c508b87b202e471a8708a11310641ac50878446081a842c1ed032d198e10a84d88b8f0b0c14285c684e70bf421d80e90a4e067408782730cc617fa841c2950a994206218835ea0ff13dc2494d8b84420f646c5507d88ba15e2383c3d90e0e136a4b9c11f12e541ee25b84ca8cd719ac38b507989ba13326cac4f51b291c2611084d68c3308841ec8708817b186405e50778396065a83ac551095d41ce2a884b09e93104c7af4df1852a11146f846ff9e9219da2a7c6ff0a9d41c633b906f8d72106a836c5cf0b8d41ae07282891d52059a4e6c17d02f63c524d4c60d025926964e689a9035a26924e6c1ab03722732245c437091541a601c80cca0cf08b40675065808e000a831c15f01d94186173905f844607c282ec4f30ae9416e27785810ae5390e0f69031075a130c72184c4a0b30df41af4fed801e3fb282bc3f301c141560fa881ea0a70ff47484fdf8602066c7ef8198a0a30d041c78356a09f0dec25945bd8b7a1aa273ace75032141362cc84ca87bf0ff46b583dea097105c6b25049881e0402823c41504d23592822c3630069410e12080d8a083154428b503f829a058c30e8612a07b043481dc6031c4d40e617f8164a06f0b542bf50358aa212d2770cee1047d40ce1ba854906864084252503183da066a817c37f06b907e6724803283eb07d419481f8a05b0ee471c502b852e06622f6c295088a043c2f680baa053021c17d8166a04f0e8c1d28676a04b0a542a541e983d6079419641e383c607a2811c3e11ad735ac1a150218d061b6280fc5810add14761a7851ca03b01cc06c501b8baa009280cc41507c1405e0a9813ea02b0e2c1af4ce7961a0ee4673501387e6037a808c2550329403e27f8b7ca01b11f40a0500b86d2) (ReplayFast.packedGroup 6 0x416c2c084ef08e615bc24987bd0b3209fa322c0bf009a37fc1e0847901550dce0af800107c61aa435586b11b7a183432e9063025a08ec084814920850ac60cd9183032d0abe62281b1002a2ffc1468607194d0a360098ab083630dcc02581b1139206c4025812b14fa0a342dd8cc319b234f48088e65181506c655282ad066206c462984f321ca0ff46278c4d0b32407c62541b1954a0abc158844b009604ac8a290e50b76273412083f307fa34f456590111e9e06d40d8864504a613cc6e184930ce2060c4e14acb998a330465e84f322f103760a480dc95570b6415c49d98b0215b21b9c12b00962a9415882af188a32944ec89d7228a3d3c1b990e5051606c41d19166954b112c02590bd0b7e44ac2e04a5986c64502523c05b004927268be8c508c8b45147a78f0b181918fe08483f30482037a303c2692309091630381268257091424a812b001e181c31f8a490396004c5509085189518fe24a8607002a2faa303c00f002a105413491970c76196c0d281a3047e08ec10982af05160704322863f0c0e370c129910d1d161aa41b390a6825743ac1224127882a09a44e48d650256049c75549c984d210542e08dfb234a3b82339c241216d0a368738cd4848b09141468a47002a003c52c83310ce627246298dc917d527261368417001e005400989c909de2a944a649c9802a27244a64673801e0054009867294b3038c13f83db086632b420b826d111e22346f08c2a948f0a341228a4714b129f620b911f22fa196c78d8a7d02562a366de86a907c9296662890e500960fcc8a2824119b246bc665429383f60edc7d9428d848a125452c83fd151a2aac0098015001e19cc20b826d22c20f8415882af0d521ac46de8d3d0dea1974078919f04760a34120829317d63c1c52446739816060c5358abd06fe072c6cf819700d200da149c52f0a5a3ab40d185af042619cc1494aaba1ce2962546ca5907fa09145468015195a31148bb8bfe951b29641fe8245195a105c8b083e10d5231146de8a7d9d6a04948be4a59848a296466a8c4f082e30248b4894c94b3005466a8a47809645f2122c245148e00540078a5914fa2aac2258269151a16047328c0494fb29f41348bf1234e293a53ec44b151a160461391a714f92a368c6904107e609047a94a59948e00541228a59151a2aae19884f31eb62faa546c269001e005400984f3151a4444552c6a91b7a0cc47ad8a9b147242a41bf840f01ea03c40af81091f2e2b8a546c01506622a3252cca47001e00540098a59154a2fc452781cb210a318a52cc269002a004c65591110d62197411d82411562329c8188bfe948f09140718a470aa213cc85e90e5081e0fcc6b0854122b2167414b8278948f09145238a5921ce0cc42798a8d9eb6302252cd0e7217a103c8548a69189e012c6344a47a1ce32aa122cacb151a31f4007824519ae291c4e48bf9234e2962523c4ed089625341f1840f07e642a48ac825d148d272613486a90d6236f469e865d233e08fc11d82b1055e09040d1828b139109165658c7d001e004c54691110d521ac46de8d3d0cba09145fc8aab18e6462c52c424584d2467c11f823b05620abc12082451393003c24a81a3034a069c1098199038227243394c7d951a012c8738cd709da43941f991590482451412e8bf8951b012c00a91c9151a13b42a890e507e64564120914518fa2964743909b217931f6854837f081e12d47c2894c951b00540258c7d217a103c8548a8d18d306ac7a74acba39a472c0078acb185746646154acb802632ac88886b10cba31a411d8241238234748188aca98d309a463451cba396439c692509b881e196c84d51cd802a472469291cb89da012c87283f322b209048a28c68a393005487351c7807e388a84cc3fd0496141c1f09099047547162a88fc4a38711d42a251c198d230ac7c78d24a08313b482051bf8b0213128dec4dd095d46ee2c084c0a373042408251b786d242528dac68d0d221964784c5c91e11454620991509e7b350469e83571e7a06828d9c3fd1d1946c619282b8a047005481151af89de45e2853c111214d46b67048344a35710548d4839b073a3f5a8d4ce39073237ea8d3c25d1e0d46962fc812901e9359620a8d6507c9387670e852ca2a3260c1f086a90d6234f432e91511e19468e33282b29e0709a478151a18a1613028a8c241047245424c1c413130635528cfc17b02fe03b28cec4b50466139a8cdc41307c1466612e8f071501465e34786af21aa0cec80c5195866e0d4c1cf51939816332c8188abca32318740b3510b8026442a8c7c1770155463627685510a29412e136904aa317072c84251898b0212fa782c4171e09447e88f85c49f0b3e14353518789ba12ca7fbc5171fee157a79ec1a71e7946168189085230709040d38d5aa23f105c88f5181853209ea88fc5fb0d5e447a8bfc039006a08c40e9517d882e09b42e08dfb0bf2196407a81291e3545ee13684171ce50dce7a78ee10cfa3b0c0d881b505620abc1b99166a2f3160428d5177882e0f848b4c26922d144ae30686592255434e02490d2a2eb0ff48914eed87fa3bb235bc6b708391c6e0f6871a92fb41944be4d6b87fa35ac8885173969e09b4628517184762dc41348c52977709b45dd516f84d209b4635511fa23e3ad28b6ccd309de333a894c04702be44a42e0516b88f6))) (q (q (ReplayFast.packedGroup 6 0x194e316836303062fac6278c410496194c62180150ce6311c1fe902306861a14340865d1ad21b5445185068ce7060c3398beb0ca6310c00a862d06c6313c620824b091e0fb41f883f301aa113c1a184730d0a040432e91708ce7060c5f58653188600543168363189e3104125848f10da19cc1f983430d0a1a0432e8d690daa141c2a388a3188e0fc423888790a7a148462848a383062fac620824b091e426411d852518a119ce620818317d6092c24783ed10d20ff462346538ca619cc620848f07da311c316818317d6313c12588a310da037c237847106c2311420a8413169e3144089853d0712129c68ec4cb1899228e3298673091e0fb462381831146097c14b82a3054234740818541169e105c62848a3891e001417082e305ae11c4239856f027e115a339c48f07da311c620818317d6313c12588a31a7e21bc339825f05c60b5c6c5c57318a519ce620848f052e0a8c15081030ce6224269fc3dd1a7d228e620818317d6313c125848f10d2228c12f829705460a8408186731115228e00282e105ae05144518bb09a7f31040c18beb189e092c002886d1a3a097c17082d70f420514452812317613476620848f052e0a8c150888d020619ce2a091728ca718b41f9818317d6313c620824b091e34741c08c491a7e098433986530d9a141c748854718a214f46b2c59b18a534fe3168d1d06fa31141f983631c362d3c6b791149a3b18b41a38c4103062fac627824b091e292400681910ca619cc1308d1d22e615142cd91709a3b041c081847d08e60354615c86710de0e34431419187e6060c5f58c4f1882092c31486cd032214240ed85771855309e06b80808ce731040c18ea317d518b60c18beb189e3104125848f0c5a217c3398a49184e0d7c4368c4518c60dac621834d07e63472613c18317d63104627824b0c5a11d46b246738c5a309c6248c4103062fac627824b000a19cc621834b1b1611dc23a847906ba219c62283b9189a2bb426580ab09ba34fa6c5c67318860d341f9862d03062fac6278c410496123c1af886d188a318c68ecdab188e10542098b4f18a23474130823b0ca61b34283854722d519ce316818317d6313c620824b091e19cc1af8c4518c6362c6238dab88de0fc26c5c67306be31143168c4103062fac627824b10da005420a8b4f1c36044c1308039034e3df2339cc4103062fac627824b0c5a362c4348335081a31040c18beb189e092c3168d8b10d20f9c4378dab0072069c339838d08ea219a6d5cc4103062fac627824b0226108413f917310b5362e627848f07e60ff47e58c468c5b18b46228c7d86be31a623a835c8c5b060c6138c4918fa097c1948beb189e3104125862d1b9e12d42a38c6918860d341f980d5080e141c62386f10de61abc32e901907c208ec5a7840f1f8531a66138c4918fa18b40c1825f0652373c25a854717d6292400682e1189e3104125836b18d2036c1f98fab068531f614f82a3096931a60c18c271892313c15080d504be22e419483fd1b9e311c25a855d1c5e3eba316cc4f0c5a31f4621462d83062fac620824b069a0fcc06a84070072311c0d38d8b031e18bc31686af0cb20f842078c689b17060c5f5801115423ee46254c7d8306309c6248beb189e3104125848f002a31f4150811301aa36ac31486cd031e069c25a85470aba141c1fe8d8b188d36ae6208b4f03062fac627848f0ca61a9c8868eb9188e31446c5c42107d931f60c18beb002a309c6248c4f1882092c01c81a71b56073c0c7825f0c5e0b84171868301b60fcc1a283a1185713146254c27989e123c613835d188a31f41a68c4306d222e41fe8c4707da103c8598c4103062fac627824b184e0d746228c7d069a310c1b4885f002a31cc3148d49031e064484781a703b60e846154c7d984e0d746228c73092a31040c18beb189e092c63e8c631882060c5f5824b1acb219c236839910dd31ce24a818317d60754524837103721fd2631c85f10ce0d4c4364c2783062fac6278c410496123c23a8c6318860d341f98c270d9a141c748854722d63142613cc6318860d3423a8c27188a0edc24a8c4103062fac627824b0ca631cc1b88a4918fa31a44364d1d88fa041a634cc4103062fac1258407188e105411d8c69169d31f60c180d5006a00e411890ee98c711d46138c45076e313c1b48c6318e71a1c1ab4c6984c2386a631c18317d60054620824b091e35247cf8fe307e60fb46234c2b8072312c15084c505c6097a613c47506bd2fe6707834097e304fc2398144959709740cc4aa586d606ac71d4a7d85ee40ca383c1810e0d18662da8618939316d46c546158b5e1852377c5b10ddd19ce00a8e1083670f2c33141af836606bc6df46458542097a1b9c0f10ce608ea122c15301b106c60849012825706c40958369089635c2095c1b10256091462442af8662350a0d8c1b114fa19140c182af0662314c6e48dad22c906c64e486450c0e09a40c182af066206c4004804d15fe112c6668e6522760dca53ec12b189227243228183055e0cc4004804d04d20abc0d8812b15fa112c1b983fd1982399466249c98c8a06c4009812b156a0abc0c183310362004c55f8dc91576458c6d68abc8c8b06c40078015147206c400a8beb0362005415780131536112c198800101c609a46028c07181a1914571815f06e643f41fe82ad1812) (ReplayFast.packedGroup 6 0x276c0bf818104c209d413b89cf022606544e0877d018a24bc49a840b12dd0316062895704b60cb249ac17f03021c9c39480091bba00fc4e689bc9257044c0bf8181017e0134393872900111df60898195138205fc0be8181135a00443be824104b608ec196865b1f5a26c4061892f01ae24923bec113032a27044d68011139605fc0bd80df01b2102c4e981f7065a0ba482089df03a606b4019894902ee032a0fbc11301b226b40bf818102f60ca461781f704621c9c49387291ba107de01c803306c6030c1a189b122021a120cac25d1b0a066406c81e903c604e611581f681fb279c30889b9038e276c0ca83f307fa274c08980df01b60cbc14b82e11d6e277c07e89eb04ee097c19681c3006608b40cb40fd822605fc0c0817b0a3e156c2a48955126a1df407e800912ce019c09c83dd12d11aae4d486aa8eb3044c4dc419593ce18444dc817f030205ec4e781130eb2090412580d91382253c3ae89271c460654495805100ce032a4a7c6111372279c4e781130eb2090406c824b138240ac185896d0066070c4a7496d81b206544a7c94f0659065611682310329255e0ac91428eb318444dc8261139e071c4ed81130476196c35783e107c6103c0808261139e08ec32a85e502fe05f40c0817b12ae1d6449287570012027401f89b1012e0edc1b083b913ad255e2238261139e08ec32c895712da179c0a98133136226b402085c1002600444e98dc1138125b622589bc92af04d416d8da08caf26f409589ce8c2309844e5861113ce273c8cf8dbd0caa08ec7c782410cae2702308c9cf04c2071c4ed919f1b7a1aa43088261233e36f432a823f055a27b482d89e28c23111c1f2840f082a275c2fac46f06c1071e4e785f5038e27041258c6d13cd071e1308611038e26e432bc199034e272c8cf85f90c72068a0e3c5f50c22273c199811301be0364203840913a6279c12589c10306388c32b892b0616253c0ad806700da00cc0e381c30659253e172819a9257036406f817f030205ec493810100ce14dc61782e912ad195e0a98f17026626b44d881010026103c2138fa313ad17d613089cf0c220ccc0bf818102f617d44dc81130ece03644a7892b00120274033813300a5184612089cf02fe05f40bd82610c22195c4b680d7128617d44dc80fd1e3e27b24b6c6111e7e27b22fac17f02f617d232bc24102fe05ec08985f51371184612089cf066605f40c0817b04c226f430880d501a23d4c2238657025a010c0238f1b135a26c405f872a8caf183432b823a8c23273c4de8241066605fc0be817b04c225b43ab89431e3611e411d865b0c2204b42238ec513d925b619980d705c23d4c0ad847302fe06040bd875b12d93d4e1f784f713d925be00a89d292db249c4b5c0670011255e0be817b12ae034c4b5896f09fe25b24abc17f02f6255c4a74f1b8086011c4d68d431361273622589cc9dbb00541b490e3072e1a2275ac2fb02c93aae02880d91d370b946174deb852e37aa707c5811dba416a681c6f51a7a3504209826b1d363be20fcc11303f131b62048e0f09e211b41f645f5847617d40764c2f82b603624afc4131fd925764af895c97c32f842258d02975f30bc5d74bbd98da112c5de4c29969230e420c8c289d0f105c546ca8d01e939fe161828b0cdd39d608981009ce308d40654e0f89e20fba6dfc23b0caa35048444d6586123476114832c8dab0ef473f465389ba18b626184bf05ce16220f7c3710d11064636a81911b7e1b541f986530c5a111c0c18beb002a347462381ef07c6076c73a4d1d8c5a113c62941ef83062fac00a862d0daa0fcc2238c471fb207bc1d084571ef60e9c55046d58c5a11b436a4c739b9a0e0a36acc41091e0fb462386530c5a111c237847306c231146398c511c1e104c36a810698e718b42378361188a11c4620848f07da311c3298447032214f42a285470aa20984624823b0caa196c36986af07ca10545a78c7306c6127c2698d1c98e735940898c729acb310424783ed188e194c316844708de11c42398361020231145a78e0f082a151436ac3e504c239c2329cc530482064424781ef0ca6146a0f7c62d088e06440c18beb07e6102c2048c43188e00547ec83a11896160426283a7154207bc3168c41091e11b4238847308a615bc5d88da10256041c5a7462d891e1b541f88c471aca31447078e870daa123c1f88c471aca383c0838101053609ec18683010c593a1e23e817706c22bb462283b908262392717c30b04f535960c8848f1aca314c329856c9c2311fc0834e0f969e3104628827f22e6105c4464dbf8816310a451c2bd05760c140a046d588ee123c36a856d18a51b5662981910ca7160462543e7800a3dd20c8cc4103062fac2478c4f0ca6103c1f38c430daa311c0c88dcd08da228c6a9865b0d5e25346298bb11b1611d423b8575056a163425b8d1c9b1711dc2b64d3f88ee15d2451c2ad0ca611b424784770c5b15d462941918daa311c1f38c430ca6103c316836303062fac1f9834707c21aa43538d4103220034524837d06b2311236ac3e71886194c24784071f910f9e3168653081e0d8c627818317d6123c3398c4707ce0fcc7e443e783062fac6208c4f0c5a0d8c329840f0ce6311c00a824b06861a14340865d0daa14244518d530ca60f9c2bb848f055a362a451c653091e3f22339c3fd2045)) (q (ReplayFast.packedGroup 6 0xedc4678447199633640c18c0b077236248e0844f197246ac6fd8b6f081e26026c4cd89089e32e26c4c363088e35c45b7846d130311cc4c048cf9996334466c8d891972233c7628cad1eda0edc1c788d70b3e123c83d856c9d8b233c6658cd119b23b1446b838f077a239a762c48f0b3e3b1436a48cf9b1232e46658cd119b20e4c1cc8f6d195a123c1de859f0daa233c762c4b70ad9362666c81831816123c1f78ec5234a103c6c48399073a466471c8cac9b13362464f90db071e0e6c8e44d89891e36228e4c1831816123c1f791a51fc5436e66c8ec508ea239a7b6c1831816332c8578363238200148d58b6f1eda0e5c022804900960e7446b8abd160a2f3c6b98169081e3cec0a0807501513db60c18c0b199642bc1b191c10b8a000c71c86f10d621a743428f6d07c60e7c1f98337069a327a7b6c18318160d8c6688cd907260f747b68c9f191e060c605848f1ee233542cf824b21b614228e0c011002a2af47dc8c9ea15f332c0c18c0b06ae1a1c6a491c9215e32e48e6839308960e747c08bcf0d12327c0088abd075a0f9c23e88cea15f47241ab86911996060c605848f07de47041f991a5072e01141ce90af157a235c1d68c9ea3930d5c345869b19b2060c6058447239a32e422a8bcf00961a248d291c8a39b0d5c3468d690d161a6c3438d491996060c60583e307e647241cb80451f022af464f91cb875a37328e4c18318160e7c34483a1002a373464f51c18306302c24783ef0006469600a8407193d26060028101020e3cec14d80b104f626045984f3b82023cec0834fcb891e3f2a8ccc48f083e46166d58360a30706ac0068f4aa2fb060c00b801b0032217c3f49179895a07528bbc1830956075248ec91d11fe140443b5173800a229c090875ca2e3202440584970fe945ae1158dcea2d30b7415d5167800a060c0fa82d900fa08b40f951659912092c6645161830608ac8b051638306458616c81f0a2b30a94002808100fa08ac0158dcea2870b9c0c184b9045e07ca451c005114545061118208a277112c65d5135800a0b5c451437786a60dda2a7c1ad0a9d44ae40f8337104d447e3cf83370f2d44560188dce80b3015c02c881ea21f060c0fa84bf045e07c2880c2bb0ed529461d38c98937f2944543826b14e5268e24a8183018a26944df81b713453a6e11080ba80d3044c0fc8069006501b608980d900da3a6a87ec007000a124a877c14105b60aea870cdf708de3e2a6c1c269150b06946c180f494832a14520824b14e542de279910ea16710147e5507f866641fa706c331030641dc0e58e0d215b0dfc01b4c2f864e0a7c6174889910e222400450a781b2036c12083f31ce5426e1dc8f5e867f0da419f48b59afa0682459c8b3116a124a833c00f21c125a600989689c4f16bc17c8e26a0c701dc8335043832e0d2c25d84b29e6f01440b88f36815f0c240575041884a3c7a81dc32f1b5940ce39d819d0e6d25d608f8974a0470da4761501f874219f2809c4151c713fb6009867c9fc70fcc33e4fdb882e37ea7e4c3b71c713f0e0d381fb1e953ef61b18ec29f5f0fcc7af4fab80be17842df4f9f89e615027c2c5d50b6d37e60d58df903453dd616589929ecf103c4bf4f53881e37ea31ec63d03493d2e2e181a09e3700540c74637813218dc0d04eab801a06ac6e8cd47031d132626482089337002c2e2497f800625fa4c3c4f31eb526164c3899b01ce26124c3c0e901ca261a5f2c5491f7927360fd8f6693530ee41ab497d86d63b0a4b7c141057125b6153896b845607624b4c3692159259e0cc8fdb0335255611880ce9297064c28d49498646129c2af85d30ac1250e0bd80e5051240ec0854935850a08e4128476d9a2a112c5f2437986a60de2244c35307750c5e244831d062e13647a585948ed71dac3b6800892670c2486f492f845a07c2495c7c30f8a00223e0c7111b5e094a3dac7b30f6a00223aec7bf0f820022308c0731c91178e03a815a838f01d41d94195889604b207ec187175d031630889b9022603f40ca83f302fe05f40c0817b04c2037c120825d1382273c11d865b0bc603143ad875d124e002449a803f135a004402f83a11b9a0e9c4e940c584c2071c4ed80fd032a0fcc30889b901be273c120823b0cb61a0c12e89c1052e0c2c49589d3002a3df40d3803900660d8c0628341074e26b2495c0db1b9a05fc0c0816d1e8201d4393893283ef3eb489a419584c2071c4ed8195139e250c4e080fd0c2226e4089894901be102c4e989550cb608ec31d892b135a00444e5892f03ee252c13d8327053230bc01c83630196408c4abc1692091252e4e0817f02f60984190830b03e2252c0c381a292ab27040e389db032a27ac49589ad00221a0c357834307c20d8c2078413129f0d7c4eb494984c2273c0e389db032a27ac4a189c1125626b400882410476196c34186af07c2103c20989d706be41641b1834313a5250e07e825d038e276c4e78183032a27ac0cd89cb22a2275c19880091256065430889b902263aac724892e926705fc0c0817b124e1ca46ee89bd08e6112c499492b8c2226e408986111372065449780fd125626c449a830b04f6095c14c80df01b2066401c840b02a627041b189d3137a00544be493582fe05f40bd875b0eba25ac4a1492f82fe06040bd892700661df61859180832b03f430889b9038e) (ReplayFast.packedGroup 6 0x1fa4543875f0fda11e423b80ff0f62203c07282f700361fd425384cb17422dec5f6c26b16b1006e3d8801706c6006c25987331c8e02145c3c1670c4a1c8c7d04b4785520a74153824d05461fa454380170ebe1fb4193832b0646147c2aa8b47085614cc23c8389101e1ec43fa82f901ca006c39980cd010a456a5a3c7fd091e00141b0854510060e242cd847108fe1fd415d880507e20d4c0a3876c950f123c23d91c30ebe1fb40c1847b08fa11d440780ff1706200c51fc52704e72dfc5a5824b17490936153829d0552154c1268a3f04e61fb43af847d08ea03fc5c188030a4e2dba538c7331447006c3fa4273849a09cc2a98557054e0a74154832b1445295e136826914ad288e23e847501fe288c3b4875b0eee03ac3b84a2388ea11f45c18771137e00648e6873b07120efc06649bf830629c4511477183061dc44df8a71943206b450d477183061c5c3b88b4103722d5a3b8c1ab0ee128fe12682730aa6155c153829d055228fc247847b08de11f423a8781113603fc1f88b83121e29c41c48b531196007c129826b145129c623e87e106560c8c1de83bf0412033442c8755033a021c00c8a0e947f11ec4074771836e09ac619471797da06ac0dc8c58849b060c15182a9064e0cac538824d0e4e1dcc1e687170ee228fc3b181f100f20362522c01d0edd28fe154824d14e21dcc39383cd0e2e1dc4153875f05461d9c14e876904e6154c2ab848f0306061c51f851b1b460d743b7801d148a304251fc2a9054628fa38bc2a9054e1d7c1518767053a1da427d8717147f143406f47178e4e08740c0818305060c9c195877f0b620b3c2338a3f0ec607c402a857f0e261c5c2e78e5f01720bd40428de50ec928fe1d080050306076c0c3805b00fe131454e424d849a09cc2ab82a3055237a251dc89110de08e445342538306094a126cf71049926160d68a3a926b06b45268369149d180651f90f11479094e8eb8a3a849b0d740bf8a7104e6154c2ab84fb03060a9c151829d05520a0c193832b0646037c06c84090a1a18042e3893510fe217c45b88c70e7e16c41e6821d049a227415c8153026a07c407f843304a509368ec824c926b171c2478935130a15cc5364985891e11b4238847302062e0c2b78a2a926b03641ae81830572054c09a813b03e20ec407f8985185610cc5c18b868c0305fc3f687e90ffa1fd4406873308860f242d882cf0036044430086031b8619dc49a845d0fe23e644024a738ffa1fd41a988028b8f006400f873e84a70d74539825310be318c2e3425386ba060c129887f103622f439f818701d2006450c42538886007c08886011b86171c7f581870596094a2e3c01f030628fc52781ad0b8d29ce1ae8a8694e309cc2a98557054e0a8c14e82a9064e0cac19180df01b2102c286838b06ba29c45394a878fd21fd48d28b87168d29c61c5848f019e054c03982b91dbe29c2539c0d90ed21d9c3af800506ba1dbc5398239019e1dac0a982b894e7304466d91d694e30aec538885b0fd2217c00f91d523ae06440d6826b150d29c68ed87ed0fea1fc411c8a6f99b629bc538836914e5336e7f8837106ea336a608c183147630441b88c14a3b7060c8ed881910fa22740c3801f14762916522826b146d476e0c191db239a007c11c881b030e2fb28edd1d5030e205c8ecc23923af292c0d68a72a3ab060c51c51d3823e2cea8e8c7e5030e204a8e7c3530ed947363f6801f10fd46963f680e910053fae411835310552e1e0c18feb06a61ff45c388229fd7060c401882b170f007c0c38a18930b10cc5c18b4713092e0e5c3888d01ca1f423bac0ff06ba0d2c3b4876f0ee21dd43bb87730eb60cdc1a980eb17052e1e07380e90f792d1e5c18b8706ea28824c2c433030626143fa88bd16a62d1c0d58a2096ab1e543d083530f35250e163811f207d09ce2a98557054e0a8c14e82a900723fac2868b5504e6102c1c14611814a3792139c0390066005c193832b0646473406c814904e61f9441e876510ae16c4167861106c211f41df80cb0f6e469417b821712851846247800508ea11b423c8477085a15b405887b7019618440728075098a2e72139c1492332123c002827308ea11b423c84770ada02c415d80cb028e03f40c8819d239d03f60c180fc84e705248cc848f03060d84237847d08f60efc065856d0c2201d47bd82bb04e603f63f691c101fa2242139c48f0ada09cc8e7c8050f621b0c3f84273833a2ef4488877904e624125aac0390066005c141885b0ece1fa443b8b550706473441d819d239e0d84436847b04e621e28e7c48f08ea11b423b84d10ada31e28e6c183064e0cac1918de50412029405f8dff03e2256c23b84c5200d2d562d8876702fe216c00b834706fa101443190db08ce040c43680e90876043c3018b530cee06741e383d11076219c7e9887296a72d4c5ae841316a93fae1548feaa3931d7c0ce8764a383205c039878ea34b204c0398788a1b711e407f84328b9b058c2e68596a15f16d410f866ea0f71404147854aa0070c0479c4f6d800a0af418190ee9d8b422c2654d8982023cec08384d105360c3413d4981911a0d4c43f48cf99b23344467844713023624762835d195a113c2cf846d08e632e42688f3b1fae2dba762c46f119d36264c088cf06c642bc656846f2005260646783b71302400c65649818736)))) (q (q (q (ReplayFast.packedGroup 6 0x283c0c88641094e00e406788330ed2216c43f844301b204440a486052382190c0c38217038119060c882a9053a283c3b2855501fa006c12682a7054619043728833941a3b3c51446e586561d94154829d05460a9c126801b01fa15540c88641019a033c24a8283064e1da442d8887112a0b3405086e48c833b2c24a848f05060c9c195832307021904265847714251b8610f8217106519061048a37059a0674429821f079629540e086410dc2136252ac19d1076060c8e8901d03e10b360c1885b112a20f410f81b30dce1ba430d86470382061c40b81f100ee01548e08883059a11a47154a1388e2284a50bc09315e5284e1f88f86941f03fc23c81028ecb155407e801b049a00140c182a705460a7415480330eca292c2ff885b141e295c6f2918f14351d9615482a70066155407e848f000a0a7419383230eca02ac513847908fe05dc0b88473094e0d8415c83f10aea2874506888710fe22348e78890941b295c1388a768ecb006c14e8de520660a7400d8de5146e0aa415386f70066125407e824d03060a8c141832706560f343b284a714aa216c41e808b142e28341258a1294ab08740c18a0f033a210422181111c16181402a864303e247440e04765899e1d9251bc887033a21223b2c1830eca112442d47658306112450746f7a3921da207ec01b049a0a9c14e82a9002e03f437b87690ee61c9c00e876f0da2129c5138de523921d92513c00506560c8c05680ab041211fc26547659bca133c3b2808b15e51bde07e8a55002e006c126829d055200642e3873b0da2155425386f708ee11e451b84cb01fe1cbc6f280e514ea1d9237bc0190e76123c002818306c2040c3a580e904e6149c3aa847108fe0fc40558b531bca06743b246d18ab20bb61c481bd88560d8207ec32b002e033452a801b000a060c153829d05520a0c1938323037a134c07e87690ee60f2c36880b10eb608240bd84cb05da167c88042ed843e08e417682c30e2e12546c646d188fe316207ec32b002e03340de84d3146e006c10f80cf14aa09342478183054e0a741418327064605fc372847f02e211cc05082b907e215d42c488af01fa1b4448286f712211b465de81ab175d03f602a889b107a226407e82fd0da11b962698a370036087c2da808500aa09342478005054e0a74141832706560c8c05882090996167c23885a50b120aec1f88559028e12544578a27110e22343de889101fa0f2c21d86e4944f05fc2da800514fa1f2c3ae83cb05da3632457c2c3059e22ba0dec32b002e03340428a55003609340028183054e0a741548327064606f42ac8717144e147c543801f239a230c11c84e91866227426888cb0572028417c8597023a1dfc4954a87810a001419383230ed21dec11c8c330ed61e0462c82b905f2165c3ad811d0eff1c8c3129038837b0cac00b80cd010a295400d824d000a060c153829d05520a0c1938323092a2a1c3b4877b18661e042d782f918b202c43ad820902f613742c681f30efe1d8c1678187042e389c33786411b8a18740de859704e2059a62cc48f08f205c423980a105720fc43bc91c90aea2ef2543c5550656005c0668a5500360934153829d055205fc00f8a87094e473462c80e901ca22f423c87c298b330cc46582f90b5e0d74247800518b202c4420847902ee11cc0ce88bd07e22d4a62cc085000a060c141832706560c8c10480a109ba24ac2c681f302ce231c40d861d059e085c3374c33800a0cac191847f016230ae2638208950f123c0c18895146e0d84081890701d209cc293891b08e20fc45a981ab04d62d1252ac01700360934151829d05520cac3b3917d003e1ce442f80cd144e125452a84a710e52956433876710b6134c10f83cb146e040c43680e914aa20ec2678a75833a2d6252ac08501421ee426c82f70dbf1b7c0b34a37800a0cac191847708f2132c10480b0944f156489f8388941f1ce44338005107602b40ce808b141d1d963b280190e6d287e63781b917e919de33b8a408bff17fc52546c382d203fa33bc1ad1471042e301810a8bff29541258a368893290c6158a7480370a9c51387fd0d8609342ac801b05521d7c0bf82a30fd20a743f6818305060cac50f84a7101216d41e58a870206200c8d2843b04e6043c29385ff0c06203c30e867708e211fc40287b108920bdc0b14a878ebe1fb40c1847708f2132c07f87b101ca2dec5ac826b04e5287e3af87ed00721fd450f844308ee11e4088880f0f62282c2ff82f901ca41a430e808502cd289e15182a70fd2093414e82a9150d1b0e15182a70fd20aa4126829d150e0a8c15387e9053a1fb400283270646289c2cd847108fe0aec40287b10fe2051c3614a2785520a9c51380390ffa1554151829d091e1514215846d070620141c68e370ff1289e513855500360a8c15387e9049a0a74154832b143e037c06c80cf0856108403a838906961032615c24b1515289e153801b05461fa4126829d055200cc50f847914171ccc01987fd0ebe1fb400280ff0f6202ac07280891415287e3af81830206469450cca19143e092c5134b478e661ff40028183099608243f280ad01164314574401b85460a9c3f482a90ebe0a743f6824d091e060c5438b4700360d840818803234a09cc293880f08e20fc45a98c1184d62e865ba841316ed006e1268b470ab20a9c154829d0546) (ReplayFast.packedGroup 6 0x253c4e08e2313ae0dac7fecffd0045388e88989a7001e0cc4711803f22eb000c8ba494f801e05fc0c081ab0042175c33f834306c60dac4a750b5a226269c0078657137205fc0c0840f216a275c198843113d6272c78a89e707fa0f8435486b10bae000c010803f0356388c4e04f15934e003c0bf8181234e2b2c4e081ab1e29469e4d3817f0302069c78ac0210bb618ec78a81a2a16b444c4d3800f02fe06041b590b50045444e32b89b9018a443670d811308f203fa78ac26b139d1cb60628e1a8caf1cb44e081831e2a004c4d6910d13ae0cc46ee8656a21b3c5400789a70e5a27040bf817b082a03bc2fc8dbd0d1a1aa4889910d13be469c4f351c783060cc4004803f0b813c5639689c11e2a269c8eb89d7066247648e385baa3b305fc0bd8dbd23ab03b44e7826913953c5639689c1030605f40bd807123b2275c19891d5137a112c78a51d982fe05ec20a91c38b7636f4077472da3861cb44d351c3802a05fc0c0817b139606ac01085d90bf2470a8ebc17f030205ec20a836b01de008c2ea85f28e5b00540bf817b139601c42dd8dbd238501c60be8181007e01240258045136226f44d680bf02a601ec396872b00e201f28eac17d030237744d691cf874e3eaa8e4c17f02f6470e0768269139d47061dc818102f6463e0248096a30b03144d38261034606ac7ad89c09cb7104c72b835b1ebe140472d517da09a134411491249e9b05fc0c0800f00463d3487445fd84da057c35d80f50bfa1bf289fc00f002a28e2880c259065936fe1368dbe9cab152420c826d1ca943fe1b48ef8a1e308347748e4aa19307140cb4e8784da3a1a863c041016a3b0687f85ba818301340b480c1065a3a0476040c1809a080c06080a8a18710948c2507b842e0b2c18f5071851203a4086506182420532719c02d218537ae16b8dea8f83140c3e08e32a09f42a423a902ea0670dec212835e86e717e432c83728d5b1ab41f0501d875a1c027f8c3210652081a758cea708ea3ac27f5c0a52185378e1128de303a13f9e1128207064607627ccc29704f60c8412f4cf199e206827b9c26b1da9387e0998e1e9e4310b41b04ecf854a0762765d0c700493a6e35c871e9cbb006c13a85409c6b1b3c1978e23033601be0378e349c6f04240114e3585c2056a713c4731ce9382e0898dc69bd318bc78d4aa584d62a926e3c3830071370e86480de9b770dd45f2c26b17c9368e79083429b1b0ca4195825e97f30dac0d58bf89b0f101c79f4d6788123cfa696cf4101b533c6045802498b3054c03d4c3388f60d8260bc043001617025dec23305320cb20a8c2e901c102f60a8805701792ee67ad81f0976f16642664b5b805a046a244c3c909112d46049915a968b0a940e846df8366024c17d86de87770f2c0d98d8707752d0617b8166950f12fc83084c294fb359c764904e94ef0b741964a75881a038252ac4db1c6a1842527c47d08ea0402522c0071cb928fe00980450cf928a6153832c943313c47b944ab846612ac2744a13887a0cdc6dd4a0d894e157a4aec2e90bc51d9628685608ec70bc40b2414b80aa052a392c5210b2d1b96286855c887f10fc83d46d187ba41c2338c2a90235197e154855c8c97149c2cb43d187a2135a320c5b505e63bda308c3d91d350ffe1ff857e8b8f12b46da855f09da146a0f0c1870ce2192c0f0455589ea3f9a166c56103aa07641158d8484a70b5c32f424d976e41e45dc41c189ba132a07ec271083203c200dc2a705460a74154848f049a006c07e846f08fa11ec23a8a0f07e215142ac81c1059a1da48e684a704a50b362478545059a2e0c3ad80eb0eed0b360c182cd0aaa00643b38781147e1dda2aac1830eaa1d2c51f8738859b005c0c1832b0c2203341df82cd035606745a588590a4e2132166c18316a62d045a88b5b049621b2129c017091e15140c1832b0ed222345c180190e76033470383bf16a606ac5a441c1849a0a7407e847b091e11d42a2855908de0fc41548a0f08fa0a9c15181c100720e047c341c18306070441985ff12ba286a0e0c1830ed2216c5c18a188217171c522872681fb03f40e0801b0216094c166824d03060a8c14e82a9141e1b444df835d04d217fc527876718c6039423c87b882170b340e080fd003609340c182a705460a741548327065600cc2ac851f0c82134c27485a509a237940508085017e07c4372828302161c940bf80e50aa91c963c087630eb616bc17c85970596085c0bd8dc68217021450781830506042c3b18a87030e2d12085c17f021615563f087b30b5e0be42aa410b85ee059c08586208dcb1d9c43c87b905f2165c07287248c83283c19583230c8608243208767107606745ac80e501d21ee423c886c8c83190c0c186408cef06740c8464188862fd460b82691691110e22181ad1a5a092c6784443888631d2166c1c101fa006c1268183054e0a8c14e82a90ed2216c0bf82cd0bfe00cc2ac86410c8631d45fa84438496316a166c2a9053a1da40bf88870546216c0e080fd003609340c182a705060c9c1958323088600cc2ac86410c86082416681ad180d190e2d284ca8c83147c0c18283064e0cac27485a509a2226c6f280a10b5e02fc3de81f105fe205c2aac5970596085c6e34443853a0a8c42d81c101fa006c12681830ced070607e801b054e0a8c14e82a905060cac24a85550eca)) (q (ReplayFast.packedGroup 6 0x17ce151850f04bd17a617f85968bcb11dc2dc45e1a016382474c45d9835a355a2dcc4ef13b1109627a90c28723101c1f540f984ba3614565896d0a3103ce2a080ef88ee14fa05ec219017903b62788fcc805300a403889d700ca276c07685f507d503b60778363012e274c07689a7001e05fc0c083f31ff903b601480c51c3626e44e580f31362273c014807113ae05fc0c0817b04d203b42fb8d9706c20edc8c740f380e2275c0148dff13c903be03889d700520d7a04bc02900e2275c82c80f8805301c44eb806513b6025c4e980f3134e03bc2f985d500523b32077c07113ae01944ed84271372103c0bf817b01dd03ce04b89d300e2275c03289db084e26e421289eb081e05fc0bd837d209e277c4e5827101e617ec37d86bb1db2279a04bc07113ae01944ed84271372103c199817f02fa06040bd83910002005400980ef138226b42fb81831bba365c3068d43137a26c40968399012d0e4603889d700ca276c21389b9084a27ac207817f02f60e444d385b901de17e431c91c71396270413881a3034e06b44ef837f009226c474b8045135916e603889d700ca276c213872d13710e4603889d700ca276c21389b9081e1c9c03889d700ca276c21389b9081e05fc0c0817b01de17cc2ea802306c60e4402483bf13610e46038835d13ad01c62dc8071134e0e444e9836b07363d32038c0710b73272c0bd85e5135a17644d3806513b60ccc1c889d30b7200544e081831a8626c40c083b9012e17a42fc80c503c647242078e1b137116e649285b90bc226c22dcc5d9134e16e44e583630bca26b47cb80bf018a01944ed83330302350c39d89cf04d21d62492c5d9134e16e44e583630bca26b41db83b9136235347e18e968eaf069c7a545b98b7216ec6a083570b7635042f289ad0722274c1dc89b106b2103c03289db0666350c2478da28bb30e444e9817f0302003c2ec472d881e1c9a2ecc36b0bb11c9e0bf817b2385182e08980fe8bcb0e444e9801302fa06048e745e1830205ec76045d99f0a008a1c8c06513b605fc07c80c507223adc4ef834d06c63f3427a84f113d615644e789e71396152472a826b1372044c4b1439180ca101c4ed40f9934e01944ed840701f109d6228855481f337341d080f9135a0eb44f140f982fa060400580451f5501960bf8275137201940bd80f913ae03bc6de86a90bf21a3488c90dc84eb019407c89d70722274c0bf817d030209d40c189c11d1e17640068011134e26b408983ad0e4e071c3ab45d98722274c07c89d700ca272c13a848f065e05fc0c085d906c60d6434386910baa17240119185221a269a2ecc39113a601944e589cf04ea060c4e08f71069a279c1f9824b07c21a9c31486cd031e141c0d381ad0a8e12d44ef42758722274c197800900ca179401f806501f2275c1c889d3065e37d413a89b0832b05f40bd819484eb0ee40f1c18102f6025c6cc835a80cb0e444e9817f0302272c2ec80651382078c4d3800d035600842eb862b1ee2279c0c7824b139d078e07c89d7082a26e4207872c80cb03e44eb84151372103c39685d90722274c1a6834b074203e44eb89cb082a26e420789a700ca078c0cb819b01aa041406b817f02fa0604492894504620d4c06680a3128d078e4d3839113a60d2c07c89d7082a26e4207817d030205ec83181e3126e24e41a9847d1275078e0ed83a10d9e01e472589ad00c226c2032c39113a6060c07c89d7082627ac20a89b9065e05f40c0826104ee09d44e782b103b6078c4d6800b00c201944d885e11bea16fc02189bc8bb3272c0c083630bb2098406289a7139e2694305894f1382069c2f481990cb23afa4a7c0f913ae0e444e9817f030226944e081830c16069c0cc8241139e08ec32a85d70046002c8e0894e8c1705fc0c0860b034526960068df8929f26b471f89b08bb303e44eb841313d6176427989ec8bb3103c07c89d7082627ac2a280f913ae10544dc840f1c2103e61c889d302fe05ec07c89b918fa0df44d380290bb217e48ea465798d24162014c17f03020d8c1bd802913be06dc4e540f98722274c07c842d1d4e040c4ef8261018a269c1af8363139605fc0c081b71daa182e6bd80288bcb26f4025860a81f3195c4de839113a605ec08985e50306270475889a503aa1ec407c86ab88fa0d822f2c9a70722274c1978009007e1794207860b82fa05ec22586ab129917961c889d3065e002401f817d02f617944d6844b025a183c60b45e5807e05f40c0817b009a26c4225812d0c16179473b80968caf0e444e9832f02f6044c4d386571d4e277c49f80f7129e388c4d68e311bea26c473b90c69c6305ec0c189a303aa1ec2711c17d02f636440a98782929f002c00689ad1c62270249fc16d020d195e089839113a6273c197818102f610c407d80f913d6272c13587bd127e39ac6fa80c88723272c88989a7001e195c4dc817f0302388c4f38f2f138206ac01085d70baa19fc2dd8687129e275c1b590e907223e024a7d113134e195c4dc8e2313ce3cbc4e0817f001e06040d580210bae18ac78d8241216a253c1f983351e2a27ac840915f07153c5671189e722263c52797c00f02fe060456581a70042175c2dd803f234e3cbc4eb51a782fe003c0c080210baa1a1c2ed863b034243a40fd8091076e26c4106804b1379388e88989a7216a003c0bf818107fa) (ReplayFast.packedGroup 6 0xeac28784b903361c5c2b485870b02401427584e5200e3f74107832b046a11d42af80370a3e093c14e85f311750a7601b848d0b220a7440e88b30fee210c3a088cd117e0b2c145818107a610d44a7429d887a0aa414e83cf07ae1d122c8c46108b22362154c32f066220444dc8838853b16bc2c886150e461cc40c085d0849f2184435886510f61eec21e83cf08c2185204dc0c5065e0eac1998571053a325c2c38627018a0cc419783830b9600dc11a84eb0b020aa42af84e90b4a265c1998571049e0eac25c850f000e026c184830b09a211bc0a385ff10a221c440388d9106223e43eb891304260b2c14583cf08c210f44c945cb8b0e13ec062832f07560ccc2b8829d0c4e12e4127850f03360cc464b860d0b961802306c32f14ba0cbc19881b906e220043fd89f313ea251a154c0c5065e0ccc2b8850f0552037a2c3c0c5065e0ccc2b8850f212e037a2b8c50d08190a76313824f018a0cc419783830a1e12e40cd860d0d3e0a742b08587046a00dc4c6429d85520a742b8458789d616042c384e9018a143c127862709721a7c0cd8333000e157c4cb85a50d7e359418584d108de051c5d788d9066e23e235fc6270a1e12e40cd809b186912e611784b909d51a7e306869f030e21ac19b88648d3f20a419b88208c1b200419b87fa8b970cbc198837106ea30722b8c199065e0cc46e3898d0ae21faa04dc09b049e143c062848d000e1a7c39385cb0c1a051c23f84791fba1afa306c0c50136143c127848d08e211b430686be8b970ccc2ff84570b951c9e24687170aea11bc23684d10d7f151435f47178b36167c35fc55f065613a22ffc333065e0cc42ff469f8136093c062850f045213a4263860d8c1a25b44c480de8c1b0ccc197848d0662001c2a2847908da42dc0a385cb0bff2f841b4876c8b9721c445482391125026e062850f0332093c198832f0706123400385cb1b8e00dc154909712da02cc11a84e9132e13ac19085a70b02151423a847908da10bc268814703f6081404d85ff06660cbc1b48b0916e62f4c66e83b921e917fe1988cae81370cbc1988ce519be2c2c60a8b7917ae005404d45cb865e0cc4537424f818a0cc419783830a1e227c43085cb110208e412790971be6371c0cc87f70e2e29044c285fe849f0314198832f0706143c430889f0b96220411c82c30a1a22ec30684fb06620cbc1c1886111020a14199848d03321fdc38b869f09d612dc25c88b3103a061c60789c5049e304c4e383f51b5e409a34fc7f7045208d44218037033a292a2e5c0c506620cbc1c1850f10c2227c161829d1e86158429a88cd05e6189c0cc87f70b9608bc11a881d006e061c6018beb036e28e22e5c0c50a1e218431387f7051614d446684fb0a3e13ac25c881d0b2e061c2e5871c8c4f143c306c23309d612e44b14571865e0cc44c686010ae21d822f9c32f066220a44dc88008ae30cbc1988cdb003e1fcc11c87ee8a1f0a8c2878560878f24ec4c640c58e4e060c06281e185c617ca062c7270036123c2af876501be03844de80c508f2151407b830b04f1031600d855f0eca03844de82e901be158427d81e122720f1c1c180c510d221e442f87b90b5e05ec4a383ab10c50f1e89c8dcd069a12dc2758389200e162c192811308ea09e46c940c58036157c89c89bd05d21d947e5856107060f1c7e9847508de03141d5c4b7075d0316247854505d2147c0c1801b134e450c06284eb0b1615c41928235211a0ae401b80e3023a183435f869f104e189c41788d70e9a0eac4604827830622e44dc88268d7f1c7430f85910fc2216481487548c4f116434f86bf089a0f7441588d3117a1d2c1d5c05b0755183640787ff1006183440287b10fca0bf41ee8626818b13ec0c1801b134e450c002858109be265c6f68277028e19c406289e313a6203c3ff87f513be1fe24f1c91111ae23dc46089df8b5e251a1e3cfcb09f6147c0c189a72286123c002899509a212dc2c084df1aca265c2a2830308da051c1e389d31222235c47b87d5118227662d7817b128d274e0c18be1175e061c895881a878f203c3ff87f50ffa18343d887f9087a0f1c30a41e181c226f4174851f0306269c8a1848f000a13a42728325041e08a411a84b70b02373486682bb02b6051c237846d06c21514639827901c61cfc0f0880f0ffa1ec44e087e48e7f21e443387b9138220ea0f0c03706c2123c0c1828b1396263440d88cb11721cfc45988410b5e0bf40f049cba3a2061c3d988371046270617d8b50937b0ba4002859b0b4a11c423f85a91c8a0aec27484b7028e43340ad49b9830e26324d8c10914e2282a4d3c23303a5265e27585870659265680384e4931f0f242d786a0931b2634300837506d630924c6ca3d183e06dc5f7498b8b5e3bda4c4c50d0ab125b6154855e92c70a9c0cd81d2929f16bc17e8678928f0f3c2308a1283c3060423083d300b61a844a38435132e0b2c0f0494780b60f4c0c086c70ba2173c83d80b9131e021404583c513291a86230843d0d8e1a841d54945835606b4531493b9272287c5294939835606b45414937980243b46044925985a30841fe8c368e4f24946d68726924b1c9c24984ed0b120c9c2b0475985f2165a396ce9b08351c9e249850b0ab11c662d782f31f3a39fa306c60d08b611844c6460d931611644c445f78b5e0be429389f90e31))) (q (q (ReplayFast.packedGroup 6 0x6745794193830601dc497403b83261c4c371803b0e8e136c474403b83261c4c37187110c06179401d821f09b100ee3d389070e9e23ec0be83cd0075179636780d11d0204d410784d90ef6241c3ec82910d8913661e584d8832741f40c981d711ee17943cf467b892a160425f82a309de13ec33d84931b62015403b80790b4615bc30d87170dde1e24395879b0e0e1e9a38bc8ed122e1d4442b870781163d6236fc46f08f616e218ec25b04fa125400e84ef0b0213ec24987fd100620343ff8809079600ec0c9831d0e261b8c26c43bb86a60eea35fc17b030224f2314cedf0c4f0c0413d461b860636ca13ec58104fa46bc277914c8bcb04ec367427da35e13bc2c08515054609342f282df065a16742b785b908da09f22f2c24d064a13bc2c0859b0ade16e42298aaa807710d401d4579810e2c8a245c43d0c290cee0ae840f170603ac3b443138f5e1e244e0879a8327118c2bc403b8b62118c2f2401da35e093416f84ef0b021454198832f032600741c18edf0076103c13e8325155509f615184ef065a37ac183833a807709340c9803b060a2aaa01dc01d09de16048d78515049a064c16f84fb0572368418385b900761b3c06d825b0a8a25b200ec4ef0b0246bc28a82a3049a0b7c27d918d04fa12ec11784a9094e0cb418981f10a660c1c1828deb060616e400e803b88da122a00ec03b081e041c00e403b8f9e1f7c3e487c5087a0cdc314401d803a210c3fb88cd1102149c0ce80eb16b900760bd801d1202248c4ef88de803b10dc0bd80550dde183442387990ff622140688073003a0674075803b143518362d883cf08ce17966dc870d0af1122e3e988d5121a23d445f817b091514ce2778e0e891716c44a3431384ba46ba13ec4ef0b02093419784bf04fa252c84283b084fb160425f84ef0a2a0cbc12691af0546122c27785810a2a12fc8d782a3049a096c0c986cf092a0b7c27d832503e2015403b861b0b4611bc239856f1bd60c0c13e86ef120224644868753086a1194383427d8f0a1ea43c5879d0f461e4407586de832746bc12682df09de160428a82a304fa12fc29985e505be19ec0c983128bcb13bc2c08515235e0a8c12682df04fa12fc2998acb065e122c189c007064a0c1c18981f100f204fa299c32f0b0213bc2b782b70917079c1d843ff9cbe122a13ec58109de08bc740832d0b4615ba126c24d0c4e11cc2dc424d89de160428a825b235e0a8c1ff824d09c615bc186853504f9138e180827887ff1834083425b88da1792126d1af09de160428a82a304b6138c1ff824c89c7160427784e308e215bc2378007016202ac113825289c7001c2dc905b08f60b5c18380b121be02aa1ffc333066210cc23685330b7109362c084c109de14548d782a307fe138c30d845304990ffe38b833b8a8a157a126c25b06660cbc1988581098213bc28a91af054613ec8c684dd094e138c1e2861b088e11c42b782ad04a60ffc3938b4f0d7e0934894815f0f8a1f3c3ef87d3086e0cec314472788e215bc156844706622dac645904b208e348230dc5b920b6168c6ed425b8b0213042778515235e096c31385b90c36463426e84930c1a11cc236810703222dac46786d7882e09c444646bf95be2bbc56a812b15e11ad65c189b10216287234fc6d7125a249c04989288c53118c2018e050af1186e31385b9235e1604277856f05ae1304229861a8c4f16042778515235e11c42c084c10546189a12dc581098213bc28a91af0546096c2dc8627a0b60c1c16b862884b713bc249825b081e0fb42c091af08e215bc16b8453057211bc6d0830506c2151408388cf16ca1064651461b857211bc35f85e386061342243c453057111065c583b915b51006293872d049d096e2c084c109de14548d782a304b61a7c31391af04b646fc2c084c109de1454236840111e6124a200c46d08e6114c2378487090613bc27d843d08821c9c2bc87110e261c5435a85cf0c36100419a83b100aa38b439480d10bc625644a989651262022410c80b88e531e8424947278546267c4858dad1419189e8d7825b0c4d1afe8d884e88c4f160426084ef0a2a46bc15186270d3f16e42d186298e2e138c19646278b0213bc27d846d092623cc485862710550ffe31488bf105a243447a82d308c610f41ff46298c5210dc34f835319451a7e47788e30c4e2092314c8bb1192207421a862785a6118c1ff460d8b0213bc306845308e215bc16b8da08c1b0a8c2dc85ff861a17ce2cd827a8b97004c811403d87023adc78381cb0079164634186af1dd9161e27a83f081073ee41d6903103da4214639802f01ae020a287c25d01c113961128309041112e62a891571f3e167413c448d83960e04821426f82a6372a132c00d036e0dc420a90d51c761a1c13782650baa18a436580251cf6063c25182191c260b2c83642a9866613d424940638bbe352403183450292415a14ec71f0d721072127c5270eb10316062824f08c611944bc424f818a25dc23589a0818b1184233846912f5026e04d82dd018a0cbc287833306620e0c3138571049e0a7401b82a901bd007600e801f0e510aa64b68671085e038415e8135020e09dc15d429d81360b74127829d0abe0c8c15d429d846a13a404d82dd049e1624062848d0aa616944cb83010606151423a84d0849f031419783330ae2189c19883830136) (ReplayFast.packedGroup 6 0xa7407042d38a3e0bfc2f4811f0e46228431289c102ce20fc042917d04150a7600d850d0eca03546da84a70f721ec43ec821f1cfd09f628f80e303ce0d84002814f0eba0b1c17985970e3a363c73a814d08d211943e38ddf0f99052e28f80c50ad2123c2a28d61003609e407181e706c21f8445888f105e20b1c08f814b090640fa0a5c5691162047c17882c7091e15146b0801b04f2038c0b1861f0c461b8c3598d8f02962384234903e8297358400d848f02960cb4107827d09f6455c286838312060cd4232840284fb006c2b08495094e136448d414b8ad222c4163858502960eca0f3c1e7121e1f8445888f111960bc408f8353086e058c20e86b90c41079e14e81e7113a09f43e1429d8fa2229413ec11f029d079e002843703ce1d743e582f306a60a742cb41e7886e053c2f4811f0e3e228435c8353083903166b0801b091e151428f856f0ada0c0413c80e3018a11bc1b0827d05aa0b4c18e81e7118e242c3ee88ed086e0d4c14e85e8863b1e0c3d08b550f2a17a421b829c85ab04ec23341e79ac2123c2b7856d0a8a0c0400d8279018a11bc1b0814905a611ac16a817d04fa16bc071851f03ce17a438e870d0af9079e3e887cb03ce1f0a169c46f0036123c22982b915560ca416b82d30ac20e0c1a3851a85a70014253904d098208241d983af01620d1c75b90ca84fb123c2b68d610a8a006c2b7830104f20404062846f06c2038c28f890f0fc22484478817b0b62114c15c8aab06520b0416b82db106e21e43d7846b03ce232c88a844f101e0a2c0c387c112060d1c20691570705079e21b835307921adc33a414f85fe1732062c48f0ada113c6b0848f0ade1514180801b04f2038c2b681e7018a053c26282d304fa455c22982b9065213ac33d427d8036123c2b7856d03ce158418e836704fa19ec25388b91036231c42f846f05b61e5402e850309b50d9e0c190c0863b006c2b0840d0696129c237864285a7358400d848f0ade15b42a2830103ce131413c810101c6147c002818305a60d2c6e68e150ac236d418e870101a60354237845301020ae41948209019e1cfc5a382df9396301a169cd61091e15bc2a28301003609e4071856d03ce03140a782d322ae121c262800505b6020473a9015070e206c3ca805d15a10b4e6b0848f0ade1514180856d081a09f416b82db01c109f600d818304be18320a7c01b091e060c45987c7103e2374169862909f636d486085e4818b35842478545003615bc180827901c615b428f848b018a13ec8ab836f029e18a43e3414f89f6079c262827d0572047409d85f706ce18043d987dd029e1e0a13ec4fb06c60d7c1a584c503060ca416d81d30bee0d9c3008e75078e1ec2062c3630696123c2b680c5089e1032062cd61091e151400d856f060209e4080856109160d8c1a5856d03ce131428f831d096618546f68dcf018a00ac64d827d11b60f5416f461583060ca46c6860d857204ec070431d863a139a245c3630696358400d848f0ade15b42a2830103ce131428f86c509161544306832d1bda37ac33d82c11be60d9c2f2844f079e0cdc2fb840d0f9a185448146c586c60d2c6b0801b091e15bc2b6854506de15843068deb089e37b453a46b5887a10dc479467b88de4132306c4e1096611861128bb686df358400d848f0ade15b42a2830103ce09e408080e30a3e455c1b741e795560b6409d910f03ce459a1b7c4fb06c60d7c1a5848f0ade46fc306862908c234041b78d048c53238446e82ff1f421c74391870d0c4a075c0b18797023a119e16d82b888c3180423084670bee034c47f460d86c60d2c3ee87d10f8e10dc4fb860c891735842478545003615bc180856109f60d8c1af851f000a060c245832d03a637b46f582c105b246fc04085e50bee0d9c30087b30f06329c02e8369159918061e7817b0c2a1834490436786c60d7c1b38ca68bef119c23487ac8bcb1f1c47087f910c6207c0bd82ff051614ce10b898a8917123c2a2856f060215b418ec329090d0b7e46887c709162382091d1730246047c3ea427d866e1d243e688fb120617a4126c7210dc61c220c9c0a9078900ee0c1898d007606e40d58c5e8077060c13e8a78803b13bc2c091af0a2a0a8c12682df007608bc1968533060e16e4237803b235e093411784ef0b021454151801d05be0cb42998deb060a0c740c98f71060e16e412d84bb09f6124c2688bb909d20154039918d018a11b426d87950f3e1e6c3d7878f0f42447c1e4843d0bed136e0be86ef11fe231c47688dd131e248218ed1af049a0b7c27785810a2a0a8c01d822f065a14cc183825b094e1344274419389de16048d7824d05be1454151803b045e0cb40c984db003a14cc18384bb1c021afc249831d1771136e8d7824d05be13bc2c08515054600ec117832d003a14cc18384bb095237845dc86bf063b1fe43fe87ff0fea203c02a898e84b70c44181856e8327069c2c091af049a0b7c01d84bb03260014887835d006e01f4068810b01fe096c18e8fcb08650c7607f80050306093401d84bb069216048c689bf14c609f4495887f01ca1dba13ec9350c01096e07f81a7006e1ad43ba419389de0074249403b89de00742498581097e13bc28a827d003a463436f91af049a19ec18e849505be0a8c27d800504b63b7c30d8fb3032602b4314803b11da1d4444c88570116)) (q (ReplayFast.packedGroup 6 0x2bd404680b7018a0bf419c884d06a2123c04988e51c720f14237856d0aea0fc40d984cd121e09fc44685231212006c2af8a0d0dca41e418f834d075d0ce619c8085018a243c17f804b20720dde31287230b290ce619c800506ee3f24058437785fa02dc79d827f111a06441388b5e86730ce447283c319150dbe14f8366867302dc17e890f018a00141db80b10156120479d8227089e09fc44685231212006c2ae855f06720dbc5ad8a0d0eee381c0728b7a86df0c7c7b883ae8673123c2c081c104b6082218fc8bd0696234c19c8b7318aa1b5c66e431d81a61e3a0d9c1b3020d0c5e069814085fb02dc46742df8486091c4c5429d81d62dba086c3031fe20ae2062c0b70fc2031408687d104fe1ef42938b6f035f09a40c8410d8fa209fc3de8527191d031606287cd0fc21f4405b848f01c63cec08381010f6e098414d82fd0c4e15bc2ba86e5088e1f6c29084390e4a1c7c36486b90836323c0c183e30d62197411d828f0a96092c60540c58fc21f4405b848f07e60fb408680c50aea1f541ee81af04fe06ce74f8626835f1f4408387bd0a4e33bc6358269172104363f087d1016e123c2b787dd021a006c31381070f7a0be4293864b0e3a1c7c3868603035e13ec28183670f7106be31387bd0fba10d41f9848f035e146c0eb878301a241c43ad410d8fba0fcc3e8848f0a2a1f6c27e8521021a06bc8018106835f33ec63d827f174a09a43de410d82021d6c13f8b83174903163e884350fc216bc05b80050ad21d7417980c50fb61484392871d0e3e1c8c6c786b30d92180c21f87b9035e04043ad827f17060a5408641af85c6060c15080d104be1e0c27d858102fa0b1c23285d11c56100c02a83a9066a0ed43e340c58fc200142b4875d05e616bc3e880b70306006c0f087b90586031429387bd04fe09ec0808321064a197c27d858103e61ecc01481130322006c0c181d10f62061c0c9c1af147103160c181e10f7200142b4875d091e0fcc1f687d1016e031408387bd04722dfc6778b83082a1d6c675814f92da42a433840c58fc200142b4875d05e6165c39086e3030607843dc801b016e09fc13d80e31e76040419083250f6e197c2c0846f03e636243e581b305be1ec205bc48f0a3e15146b0801b018a02dc0a787d103261f342378435091e15d43ea82dd06020ae422c83dd04f2047422680e320de1b020c9c0b7018a358400d848f0a8a0014237857505ba0c0415c82790282034c080414f816e11bc28f848f0a8a358400d80c5016e064c184827902020c7414e80e3000a15d416e82b9023a05040a78316863b0c2413c80e3091e11bc2ba82dd057224cc6b2811d029e246c1ec8754853b123c2a28d610036064c184827901c605ec062851f053a15d416e82b91aca04740a7890f1222246c21a84590b6a1b4214ec46f016d064e05b80c5091e064c16e82fa832702dc0628d610036123c2a2851f000a0c7c14e836f06020ae413c832d023a038c18e814f101e08c40c9436f816e123c17d429d816e358400d848f0a8a0a74071827906020bee2378574853b02dc002831d1ac2031418f829d015202140c181e10036123c2a2851f06ee0dbc0bd830105720cb408e822d029e058443c8859123620dc312828b05f616d483d4377846a0cb4180836f88de417218fcbb70136154426e858c863b02dc6b0801b091e151428f800506a211bc2ba8301057209e408e81410202053c487885905f6058c31086b9083a10d418bc0d312050a761e280b684fb0d2c47088cb12060cdc01d40b7816e12020a5c1ab15e502de1b081831ac203140f0848f0a8a147c002856902960bac190832504ee0c2426880b1016e1d743f087cb0f721edc2cb87210dc606cc3d882130e3201c44ff41b38036060c0e98495095206cc3ec40b789a2006c0c180b71b9e074c00b8495095a12a413e85e90e3e1c8434986e3053a212445b88e907aa198a14ec2d3109a210421b83c906f109f648788f110b2232c48d8093077502de0bd84d10306078413e890f116223c443c880f10b20b0c1458213012626cc73f8e5f063e187434b85f10ec6059c08e811f01ce1ebc3c0815b0ce2034c02a8017120602dc3aa802d12ba232c1bb88e084fb05ec2d785e91b8a09f4169883b0fca0c7410f821710a6450c409427d9142219c3fe8849042639fa0a5c0c50ad2060c6b081e10036123c2a2851f04f2038c0a5827d02f60a7418b85af05fe17a43918dc50c4a059c042917d04160c4c39f82e9065a083c18e89c1114239fc3fe431d907e39fc3f243178a3e00140c188b111e221e43d7880f05e20b0c174828b062e450c6b288590162272c0498ae2862f23c40bd904d123642bc30e8167010a024c1058858853b09f40628d610036123c2a28005053a23c43d782e9065a2ef4112904d10b202c4169c09316010a762478545003609e4071851f03060bfc2f487210e461b8c3128167010a164c18982e9065a2ef473a820f0462075424a84d50e9e0224474427d8306358406281e10036123c2a2851f000a1d743f087830f961ee417982e90b2e0cb46e2827d0f622ef41128231209a02c43db872f01162c0213ec20f0b5e0bcc73f818113460c5c39782350fb1079e0c191788297123c2a28d61003609e408080e3018a15a40c181e10a3e00140a4817d03ce052c2d7827d05a61d7417985971b8a) (q (ReplayFast.packedGroup 6 0x12a44d342c7835a2ba213ec7ed01d61ec210fc227040d075e1b587f482432d4c0908c67082a31aa090c41708323182062c26b04e22e8205bc121020e031405b80051dc630cc23d859b0b46167c0c980b1043e1ef4443883d01262bcc0eb88cf0dae106458d421f843e03ac3e58ce704d209b48b7841518cd087e5a98c1116dd075e23d81d683fb09ac5c241d7910e1ef400285a30b3e064c41e80b101262b620c9c0050412082c11380aa8313060c8bf412586762e0c3ad4121816e048414d81010b3609fa090c5ff016d031605b80c5020e0404186829b0be5031605b859b018a02dc13f888d024a242409085650312064c0d9c19104d62dba0c9c0c5024a242405b81210aca2d7c0c4c8a512160b2413f888d0fa2123c07287770cbe13ec0c481d711e6146c23180d10afe1e8438a811f1f29062613f81af1119048613f888d114a1f440028905028e04840d981fc824b09fc4468189018a22943e880b7000a064c0928565120a051c09081b382522eea092c54704fe2234452848f121606cc4368517047213fc09241b392161f4413f888d01ca1ddc2a388a5091e001406a821f11e6145409f87a109fa047c5dd8bda8327151c0c480c5114a1f4405b800503fa15940d98193043e04fc8e987a08327242c2a3848f032621b20d9c27f111a22943e88005047221b410f813f0f42047c0d9421f891e060c1708e1704bd07f613f888d114a1f440028905028e048409481b3966e09ac59f41898fa2031445282f102f602dc247818306460cac1938283003624240c48777036621b414b829f111a2e0c2a08803043e07f416382c505921e84415890b03e201cc8a1803309621dc210fc213043e2134615890683fb11142d9903c836706243bb801b121216cc19583230fa2031445282f1016e0b0c0d9827f0532147c2cc8803041221341098df1092a12642748906836709040c487770036242406288a5016e123c4468b830a8208e409085651216064e28b900e8313006c48480c5114a02dc247829b054222342a0886d047204842b2890b0a2e13fc5be812598ba09c467d4121914a1f440028905028e04a45ee8b3b04e22eca062c0c50fa202dc183856b120a04842b3890b08ba123c0c18191024a06244848193111a423413c82991bd60a0c14d880310da145c3bb82cf181211142a741938322123c130826904e2150464741898322123c002801b04f222345c182690eee2efc646814102c70344069851a824b064406280b70ace242c092888d04d209c42cd8c8e824b09fc84685351bd6242427f886c818b1f4405b83070ad6241409085671216123c1f882ad000a060c5b28b5f16862ce40a0812509f60312092c48f16da0494446827f0a6a3862092cb5f03220984135911a8243047409082b905b61e82062c24b1aa621b432d83670d5e006c1f084fd121102de0628125121e0bfc17e81b302f602dc2478183032209ac446827f1e760404426829b0c4e09ec2b788a5064a058c4368e7503a20d3c40141638536189c452827f01c6060c7cc80d10a261e8447984651285049617e81b3018a02dc2478183032209ac1dd827f1e76040414d862704f615bc2ba82eb06420c942fa83d503fa197c0f084fb0b0207cc0c9827d024a20ec1c391d0824b038c0c182df10ba20541628163024a08ec32c8e7503a21fa40c485c085bf05ec16f8819069e1f8c1c3ce751b9d0d3e109871885bf05ec10882de84fb060c5ff84131801064e0c8817b030620dc43c82cb1cea074440781871386064a0fec1010bea038c0c8848f0306100c1f680d1063e0b0c0b1811d02b639d4069805503a214642c6841b03fa0f1c10881df0c92371430e8167205202140668fa10ea907f620d9143069e01e403984b1099a0e1c0fe86250e46165413e880e88372164290885483fb059c0bd8183205207f43aa874905be24920b1c1630cd20aca1f6c403000a04fc1f6811f0f5e14843d544039162148445643ed9786104c5e243d5943202dc1dd827f1e760bf4201852110b2040414d8627116216cc24783ed0ade1b9413d832505d603140bd81831f3239d418f81d101a60b0c40783d50f5d100e05b848f07da0eec13f81010536189c2b786e504f60c941758f3b05fa03140bd8183115a247c42a85af14323e6473a831f03a2034c161880b0f560f561098e7f023e468a1ddc1b305fa064413580c5016e123c08383af0752006c1ea855d0dca15b42fa840314320eea201c413082e2d8a1eac48f07da222c1dd8413082e0f745b185f511210eee5b2841906760ce60a78ca2863f21e42908874836702dc17e81b3063e0ce40838101053609ec31383250776060c0c88bfb1cea074452d81ab101e148440543c7906e148441a43bb891e15bc20986e507da321219cc413083209fc5bb83af0752006c50c855c863f06cc17e80c5016e0ce413f831f075e0ea40a7833b16bd0ebe290852511350ea648f8527112d0c7e13f8b75063e105c19d889b19c6148444b8c6d0cbd0ce605b848f075106ce17e80b7091e06cc19c83a9820e040414d86270aea17d46414339921e123c0c1827f111a148c18f89090bea006c2af856d0dca42a40f08f56863f2dd41388c5683af13ec286851101a6242c43687a1050a0b3c33081d6836706cc05b8f3b16be02dc0d98f3b04fe223417e8271032106ce19c80c5109a) (ReplayFast.packedGroup 6 0xc8c192836703ea08b47dc80ca845b092c6888d1f002a3e8a0fac83b10ce024c3dc4189973e2fa4688812b1a5101fe03f82dd049901fe02e800509b602c415c8323064a0c1c1b3807f03120934236858d068e12dc2068555233215746ef838309622c04017834e8313017400284db016201e4247818908da034c2b680ff0b1a130c27484a70a7e322c4678421160101fe00284db016201e407080df02b607d4382807e83eb0d8c00284db01620174207848f030601d4126846d0b1a0eb41a783ef0af1062600280b10102032c1a78059152101e626d805d091e00140c181f500f208b403b8073031211d42368477049a15d40a0914305ce459c15c918906460c0c6d480b1019a00b406c442183e60f46135826d16b107ce3de8887012620f20c4c1f500f201cc1e8846903e606246d3803883e707d403c807300ee0d2c1e88469084202fc02e915908ea09340f99143099e088c65f442180ba060c00d855f084209342b881e101c111a60fa807907a201cc0c18491096612bc015849b04990f461e8805d091e11a48a08303062211b42ba446987a201e47f581f308d212468a1824c88d301e402e84771c0d07ce0f9820a87a301e411683d10199106e26c87fd01261ec21e8c4db00ba0b1e0028475016108be1a78a10844711a48b841f3891e421c12d85a12286132a03cc4db00ba00140c1824d22860b9c03c822f08861244111908703e611d47db422f80ba11d426d8005015603be10580b9869e2c0203cc24d05ce450c26d805d091e00140c180790456074c14c81f30646006c152858108ea03fc0559087069e03bc267840f03062c8c5748af3165e2b6485f8b3080f309348a1805d030602e41e880790646106c2c085611b5211d426d805d000a060c055820b058e08ba03cc24d05ce07d426d805d091e0014290852300f211b40a08f1c8a4707d4290800500ba123c03e846d0aea054c555452188ee017224cc47500b90f46126914309b600141e88443210e1246267847b0999110e1e180aa87a309348a1805d0b4211d426542219f42165c3ed85230f7902e612682e7228607d402a84db03061afc3998809044202e411181f30b0212f43fc83d121061b8c04290871bca44941818da9050d02e640483d90442136c3d887e5010e02e42f58dc50c3a110c2b385650fe220140948eb488873e8440742d5891e15b416a856e845f12c423a844283eb060c0fa822f097a093602e848f08da362a117c24d228608bc8b1848f0ae611b402e424d830607d426d805d081e12442478005097e462454382e709322ee40548325065608ac23a846d08ee133c2ba851305720d8c0a0824d0a42034c7e58dcd0af20d3e1a787cb0e8e021c4244579965e2c5c57486731639148626780330a4214dc2b5c0ff000a02a40c1833b0ad6052c574456b869e1a7c3e580e5110d148601984b109b21192163c34f16460b1c57944438306219c24384431861052e0a58a14849b1ec4399880f101209347d044d983061362289c4b30ac212cc01b81830a2611a449d8c308a2712cc00280a90f621ccc3f291710af1136e23c805c8933060c173892e88cb11943fe42d785720b6c16b80d889070dc43fa42ab85560482233c1e101bd0eee002822d044602b2155c0c5016f2a541348ac080f709a41dd405d80f602dc247818308e611fc02e856d060a0b7415c813502da09e42a288cf075214842ae407b816e123c00d807b0536150423f82578752233a03dc327016e01ec12b410b82161ccc511875e80f701ec05b82ab0b0211fc28942ab88ce3c7c03d801b06560c8c05b848f000a060c15582970a82040c24180d7081a11fc0b883470752081c5b78fdd09323ec480e8d3719ee31dc61c8d5d1a5d12661958327030607c406580591579120e05b80db08fe1262155c4db003602dc2b582aa88cf119c0b680b688cf02dc23f801b09b612d401c807b06560c8c05b848f0a2614f424c858104fe0ea40b8820720d23f742c284830216119a2c2c183228612dc1378059152a2b3c54f8ac115a6357455444db816e0a7c26d847f016d01ee05b807b08fe0c9c05b849904af3c9402e407b84ae0a5c06c405d891e11cc23f857480af001403d88150f1a1fa439c805700b915ae247847f0ad305b42a7c53d04fd095e6d3801b064e02dc155847f0a26095c2c6454b90da216c292c0c5024114860f0850d01c1144e1938323091e15bc2b6813d057113ae0c1864489b7126406c44d99276119c5fa81b71861106e0c183212279016620d8059103d126e0f080d88933123c09b81350ae9122e17480d8890f23ac24c88e8875f0c2c79c43a9875e0ea44844483820612bc247853d10161d7c8b883af234a2e5a1d7c3af121e148c446446988d2245424d88c488d3126424e88c288cf060c521893914a511963fc838d1009118e00c85ec80b3106c02c87868837118c02b841a88c71cac02d8796887f1cec11c873c886b0f144748895115621cc11c8ce6850f20243f687f10fd216d4143441b80b21d0a02ec183154e2a740d58a0680b3016402e8734878f0f1c4764403830608c401581d086f310dc1bc43ed96aa329a1e3c90b078e231a1eac48f1cb90f1e1a98ca6877733ac20a8cee870f20f407587b6869f0d3c3db808b0e5d0d3e04980890e6d0cee0c18b59169206ac51242fd93621d7a16fc01b0306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159600685648b370df47b8458587e60dca294cf931cde0a5224fc6f50da61524294849f0b1e134c2654295836e128a087c295021d15f61158a28837711143648603206e06ec088457988261c3a0c4c18919e91276354849d1ccd15d60898f868ae70e8c31d457187fa105c356454d9cc6142689386ba874701242e2431980920ee434442cf86c6071a147c02b1b5905f62b883a3204e36e4364870d059e0a3c2a6412d82f605f4096428f86320a3c2be8508859f141c28282cf0af915c62d885b30a0915b62e481a08acf0f741cf45659a8e39e229dc30314ed14de3f387e5001114ce14f825280ef01dc724452d80a202c2245c299091502460279016811f0dd47f9408d811a2a1407a8fc70bf202442e0408d811a1a441ad8093011e3932046c5c9000602340d2452388fe11c40a345018a0214b2290d08d2249009e7c280268a07152420b826d1c3a3ae2276c26b09d913f60af8e86890f121c757862e89db356475144eb84d6126a273c255023512be8ce84ae89b7092c24344d780560cc46f044c98a923bac35d44ab88623eec23e8e748937003487c449989c212c224bc66b0af91246253809a891708940e84487837200340c7446987fa426a164c2c90c811196862807e88bf0bfc8ad4083a03a020a221c28b20f51086007897c881b002c86342cd854e0b3217bc3f305ed0f2e1be8656832b012c0ca43ab88be41821c6c2ff02cd0b9e276915685c708a426442b984ba3f7a126c0150685071e1e0835c82cb01944ed407180e2275a03ccfb9075a07b484284ab098501d623c854480bb0c3c18480fe805700ac03c8075237e059424c81c7010a136c02e82e706de0b5c1a7823509cd01d60b28499038e021403a802b09b601742368477049a0b9c2dc83ab132a0ad4723836f069d0ad675b83810a1a12d20b2c499038e02140b2807500f2136c02e847705aa082c3f287b71092214c42c86e107963e8439086e309ad086e06880d30a31071e02e847509b600140e382e7160202c41818192838f00ac26d805d000a086c171846d08ee0b9c15a82d70b720c0c0e382290886081a10dc05d05aa001426d838d0162081402e84c708da0b9c10d842105710e3602e82e705aa0b5c1b7c303211505960fd805d02ca0b5e23a847709a10596015816500b901d6015805d00ea059623684770b72331a03ac05d08ea148401584db00ba0014268822508da0b9c10d82b50b720e3418182b9065a401c0428443023a073c0b2895500ea1032063c17b02fe1d6a015c36f0a42031c16b802b09b60174173847508da093416a84d10b1a08cc1818207096e119415c40c78642031a17bc2f7123a13f443a438d8606375a15ac05d08ea086c2f182b486df0b5c173836f01b2148400284db0056017416b82a50806110c247818308da15b40a082dd057204342c6832520f2074a16bc38d0306363401584db00ba11d42368477049a0b9c10d82d509a23b6c2758303040e12dc16b8465810a108608e8165081b1f1c470877f1f410e36015807909b6017423a846d08ee0934173821b05aa13442c68303045212dc19682b9040e0a0c08e808502ca10344314165871a11940b286250e461654210438d8f960e343ea446585fe1086478838d122110363e3881f11c21fe40bd82cb05fe14ca17bc50312390b8e02e82d588ea11dc26542d1902e061c42d42b589b6017400282d0844316647f7421b849a0b7417340c785d20b52015c05d0056031c23b822106460a6c10d822106560c8c104832700ba01e426d8005056a0b8c23a80b105ce032c72082b885c7082426d805d000a11d405880cb00ea0b46236896f05cd0ad611083270b1a0cac191820900560a6c14c805d018e14dc26d8033056a12dc2588475000a02a40c1834f09b2322c5748b2f04961fa215ac4db04420cac1918209000a02a40158299053600cc02e8475069e11b42328a1100fe06ac0c8422180ba00ac23b8221064a4234217827a844300ac110832d06020b9a110c02b018e0174190827901f6122c015832100ba09e407d80c704370b5406c40c780ba123c0c18d8d052e3e646f5825f0a760b8c2b7402b80ba11d426d802b03260c0c173402b89b600ac00280b1160101fe0c18ae28057322c26d81f3069e01fc00280b1030600ac1568239027e07d46c682e109d6097c0a9829f220a031a015c4db03e60d3c03f8005016201e401587b7107e0bdc15a821b05a20884141828506ce07d2168c81305960b441b781f4843701e4409820f042e086c74087e510a6391c0e784e885a3204c1a780050162060c16882cb0f1207d46c684eb019a054c882422189b61edc0bd805d131611dc42c402b89b607cc03f807905ea103401587b30422088433b87b0844301e426d87b3069e01741188e810506006c152829f0fb61d6c0fa85b302fe0b2c3378dc5044211dc3f0402b89b607cc1a7807f000a02c403c80931046108447484691d02006c24380cd003623ac017802b039e22dc07f8773092e03945ca44878ffa12c40ce848718dd11a61a78183046236343fe81f5033a061c5fa442189b6391c11a84e91d02006c0e784b50ffa00b40ce80ff0ee603945ac440d881a1efa03fc07f05cd103604988a085cf0174247846d1a7d08b613588ce80ff01fc26d805d081e093400280b106ba322c580834f0306301c16e858d0572) (ReplayFast.packedGroup 6 0x3f740874019836600642d280a10032123c2a2847900560af445880a1003221f417c851f0112021430e80050eba165c3918625032209a45a040a18032147c0d98089010a00ac15e8005043a0c5418d81af115a0a5c23b847911621d74050883f0b2e081438f87230c4a0e3407182790cda0a6c3f881bb0ed506be00c802b057a14d40d788b0852f00640d9848f0a8e169429e422d86a61224352841c843b00ac15e8019043a22c42d281b2843b006428f81b30112021430e802b057a123c002858f0b5e028441f8205035e22b429e84790eba05ec17f85970e3e1c8c6e286c90c4a0e34071827905060a6c14b866f0ed621741249024835f06cc044802b057a028441f82050032147c0428005003609e4071817708be1d72050c58f036602240fd83c309a100660d980191fba00640d980890c3a00ac15e848f0142038c13f887d08f211cc13488a51bfe0fc409040a180560af400c8089014e2284050873d079a021400281af075e38bc3be876b00361fc4456821d08c506be01582bd10fa00ac15e801908fe22c423c88a50a4e233a00cc61d00560af42478019116206bc188847708e230cc45286491e760fc443e822d024106be00281b3021e022200cc0050366022400c810f878602c200cc00500560af43ae8089010a06bc163887d04fe038c1c686210c06189417f85af02f606cc0c183091e76080c13d918101f60c9c00d82970fe21dac456885d088a043c2218e29003220643c9873d00e607c2163c00500560af43ae82ff0112021430e826d170d06be002802b057a1d7417f8089010a18742cb87230c4a0e34071827f035e21f20d9c5a90b2a17d401582bd058e2294044866110fa16b44588527036605dc5d441b380560af416385950cc221f42d485f50c3a041c0d945ad8056001423f85ad062202c22d4c595058e022424780050cc2151423f85a9032602c2330c089088205dc22b464b8306302a2cac02b057a0b1c24785948c933a8413f45f580560af416380890c3a123c071819104d221f422b84410b2b11bc6d5867288af09fc247847f061614f400d827888830014058830903250b1e01582bd058e20fc23a847903260c2443e8477116200143ae82ff0112021430e859518f21c8c134862507190b1e0fd808908f20b1a1d5c48f21650b4e0158cba82f32e0c0928776824735f40d1408982460224527808908ea0224091825f08de123c6d5866b0ef22414073847d0fa9057e33588908247198430e810901120edc01582bd03220b4c0b2846f023e19a44f78b0721a611d423e81230faa1e940af80d104be05e412580d31cea23dc53681ab001a4194013869d128e0e7a169c0e9011105e642e87b9025221ba08fc02b03063032074c48f1fc9022601580e901120b4c1d5817908ae11cc7e587cb023e034c3cd43ab85a603a401583ab08ae19ac47343ab83062eac30e8fcb0756035443343ab849610245e642d380560b4c657802b07722c1a169d19906c211e4216866282f3239c04481290cd605e43e5421f800a20ac40b80eb0f69022601582bd1142123c00286490eba022423685f508e22294458821f080221f42a2810701d6149c220421f811200ac2388005057a192410f875c8113192c23b80e900560af445388a1000a19243ae848f11620b4c17f820b1fe2132c2ca871d0e46363c31280890cc60fbc71e80d501a6162442e8793115e0eaa044c0e31bca00ac15e838d01121cf47198e4708063a52325c02b057a123c1f886728c9300ac15e8473114e05e433540e9805603a4324864b09a2334a325c20b00ba3b12324c47f08ee0402200c20b1fe237946b284ca85a700ac15e821f914220fc26882d281d300ac15e800501d2087c200876a8a432b5c1dc8b628803001401582bd02f21d744508401107e024c5834401800a00ac15e81790eba148443e80e504bd087e07481790c3a00ac10f825f080214840c88269110e1ef40948ae107724664657440184be18740c88269088e05e40158b0717a207cc094827f0f9636541dc8cae84bf00ac5b8421f81d205e43248ad7080211b447387d501121d3410f8093109d087e105825f1f6a087a12fcde51fe2187401582bd0306359451d8e3d04bd100656b80e907b600ac24783f106c232bc238864b04163fc46f284cb1aca0ee400288e5111223c43b9843b0801192607481790c3a19d4238846d03221924846912509a219de0158cd28ceb03a40bc848f07e2239c3bc87d501ca22448468477224a1344169884e82f3123c239847907e103a601584570cc611e423f817906160c3c335877911222414074864a8ce7229c335c02b17a219a6015913a8cc700ac22b866119762dc4583844b02be1f52330c02b17a1195e1d48b6e8c9713445b54649970609a409289608c8b26044434641921e0d4c4654629908a212c19b88408c47048413f88cf018a224230fc4d1191518760158c908c2b0fcc872460d8482018a300c3711b023e4a2ffc24100d917e60f682be8bef14f488e85448be715dc25f45ed86be0d1c22883ea8bd3109c1b0842706be0d1c2f445eb880e17a623783ea8bcb101c75945e39eca0a52097c12f01c117461bd8ed88b9b00ac6f045b5805641fa067c0cf12aa3efc1958eba880b101400e444f89ee113c21183f080eb11fc03a45b389ea3f322d1cd9f0226182c7308e1f1e81)) (q (ReplayFast.packedGroup 6 0x20ea054c0a300b611d40c18b6f033a03ac10f8bf7030e1ee2043c05b00b200640158005017a11bc23e80e9022202dc44881411eda1ef40168149107a02a439d819f010e0f7458f40bd825202de23a847d018d028e02c8475016e1fb4051847b07522dbc23e811102f200bc018811a816f11f405b407b80f6048205bc05b00b211d400c802b000a11bc23d811102820b6c15d8325016e2dbc1d485270146203a05bc179043a09f202dc47500b611ec487405b80b211d4446802b091e163c2a2846f016e200c02d83a90036283423e81111eda2134266819d16b209b462d405b88ea016a05bc48f00b211d42c7854501460ea402d40a38036457202dc48f0b1e1514446802b19fe31fc1348ba880b311d4051847b023e059c08881bb22c2073c02c88bd121e20ac23782a508061d2c469805b0b5e0f4c0c0890508b61a844798d9d01a6005c05e87a080b345842478545054a100c1af8059113623844658755106e0f3c21b805b016e0fc415540b78032047409e813b0fc21ebc07589ab0c1101668b0848f0a8a0a94201835f0032086429382230276016405b8aa88447123c1f88222843316bc00c811d10fe1cec4418817086e0f3c0c0805b0c121a840cf41cf823e04440dd916108f6123c23a81670a8a028c152840306be00640158005030611bc23e80e902823db416d80d101a602a415d834d064a0ed40e99079039e0864111873b11221ef441e888b010e0f7458e42238242149c03d8b6e8433048444d87e1018a0a720e7c8bd0e96223448788f310da241441587d107ae1ad4142845904323dd20ddc01908de11f41f341b384d22dba0cfc31d1115047e0b3811f08f6123c23a854501460d7c00c80050cbe13ec50c8f7108de11f41f3814101a60ec446781910242031443f889b1116220c4ec87bc832322f448788f30fa22764469411f88f6123c23a854501460ea408f81298252046a08fc4b5014600640158005006e11bc23e811102820b6c15d80d302a60c941a680cb22c60f0c1d884e90986088c69540a388f604440448183014604a408f823103a211d4015848f0a8a11f40bc81911f2e458446783a905be15747b883b109862e720c8c111011211d423e8179005611bc7b6848f0a8a028c1af83c5099a0b7c32b411f8252028c0158035023e373a094c02f0221031e0bc8b6e814b05e432b40a382ce11d40948191014605e406380a5010a00e41af8019023a060c0d9819f014e03a400f81210dee0314144843b13762e2c5bf8b4b04ce06ac3fa87b106da12142f7401f90061ddc00f88bc8367123c0d7c47b0a89067e0bc8a1c8253059c01c8129032311d40c8847d02f1064608580391439059e044811082bf02242a241298056033408fc32506520aec088c019000a11bc23e814681f70a94201802b091e130c722851b212e12540e6832d05d62adc528888310c6415446d8743050a0b2c4e440a7a39a1da2050c833149620cc52b8a1a8113138c017c02b06460c9c15d4019805618740448191014207ec00c83b7005e097c13480a7081e394c07d40a7814e064430e802f04be09a40508019076e07ec015848f06be32bc72984151b560b4a053c1910c3a00bc12f82690142022400c83b703f600ac1b18110805f02840448019014e0edc0fd8191005600bc1b18475020e0984088ce5101f70efc657402f8056022400c83bf195e028405280a7076e07ec0c883c308ea041c18484e505c600dc25981b30c0206ba00cc0a1005600bc1ae8caf02220c240948019023e10bc07d918104f600e400d81b3096a0dc40d7411f800a0224094817701560444015802f06ba32bc08f819102020a6c2018a7303563a540d940198112044409481770882038c1308019005600bc1ae8caf014207ec0c880850f8622dc31e82f102ce103c3128f3b0e46147c2d285970c8104a60508111061200ac017835d195e047c0c882790cda006c14d8039096a06cc0d781ab090504460c88019005600bc1ae8caf014207ec04480850c3a044412f82690c8a103c23b846d1b06226c44882f102520ddc3b141118322022430e8177020e10bc211846d119e09ac0af402f823e0644044861d005600141b1802f035a06ac0d781b3070240bc6508caf02220984134825f02ee283c01680aa8223064408f80a103f60694728863b0d060e3c7c0402f814202240028183037600bc336848b02ee353a017c1bb0142089410e836303f6064404480850c3a283c12f8269033e1da431986cb052e0a0c00d8897088a0af40d98111039e00bc30281af0e76173c30884a2857b0a5c0c8861d03760284112821d141e097c13481fb033e18ec2ed8363023e022400b800d22ee00940598a26852f047c0dd80a1044a0874507825f0322187413481fb033e18e432c8f8f0ed20d8c01581831b9e074c00b902f095a32bc44b8f910c7a10e4375421d854a44520ddc19100320224042861d043a1ec417881bb04c209a41358b4104be1894083872308ee165c40741bb800a022410e80ab016606ec33b8363023e02840fd819100561fb414b825f1e4232bc31e89a5081e06cc0168100852f02840fd81910056123c071827f04f2067c89c85a5003618ec6578ebd0a7908760c880890c3a05dc23c825f08ae09a43f641bb814202241028676836700ac53641af80563312087c2690245028633b8089000a) (ReplayFast.packedGroup 6 0x39e02c8005018a064c05880a508da0064080801b04f205e409f803b091e11c42a2855d0abe052428d82e1219e039c75b80c9069e2b62073c03b0056039a0a5c0590a42221a0a4c019000a04fc01d802b0122055420580e78762443c07340c5803202942368005027e016400d848f018a02ac296807306120c442a2855d0abe052c205803b003200ac0488148829700ec02c80190056433c79b8eb702930ec4073c4c519990316238832508da040402c80c50612082c26580d7814a0b7c00d848f0a8a05e450690690072042c08f40c5864a001400c813f00b203141a781530195031602c80b989a22c0203fc0a50036016400c848f000a13ec062855d01ae091403a807f028e11b423881010a8a423413c8309017101fe27d802b01ce029400d80c50aba01d400c80d701b20554122805907e60014156813b05763db419283070162120430f80cb081e0d3c1f0807f1ec21ac2073c0a50036031427d855d00ea006406b80d902aa091409b8059005600140c180e70296051c7b682bb01620c9418381488297029406284fb0036157409b80d701ce01d400c824500b2123c002818308da11c40808545211a09e418480b10293187c065824b069e2b9a03ac019091e01d206bc0d706ce026a09bc2750031039e05284fb0036157400c80d902aa04dc24780e700eb05b40b9827900e9039e3b38019005600140a387b908da21b408080e7172504de02c80190056001409a813b05763db42aa8307016207d42688b1c818b13ec052801b0306370a05dc593006501ce0c182e500e624ba052c0190176031409b846d08e20292092c0590032032479a852c818b031400c8005028e11fc00c80c5000a051c2478149024a11e429e414980320314002812982da051a092c0c501d309fc00c8005028e11e412b40c5803202ec0a9815500b200ac002813502760aec7b68325060e02e205dc0190056036404d80a3226a0c1c0b9846d0149026e00c800517e100ee05d803b08fe11c4062403b807611e4074403b891e00ec04d80e90076006424784790ad103a60158005003202ec074813f05d21624062803b091e11b410d80a481d300ac8b440c5803200ac0028141028e0ba415d40bb8076016400c800506460c9405d80c501de03a4052846d028e14ec05cc0b109a2032c05c40a5891e040429e827f014903be00c800508e20c1c0a340e98032123c00280e90602051c23681010a9d03a600c80a5018f11b41f340a5891e03cc50780a4818b05cc00c40bb803205cc01d80c50032123c00280d3027e050418080ba818b00ac1908589064a006424780050a32034409f81411bd602ee183846d0137150412b405b80320014068813f028237ac062403b80b20064015818300360784063850d01d2162c04d855f00763ddc06f8f37019219c40b6805b1f6e03ba02dc01902da00ac0028124807700ec00d809b0abe060c0f080c70a1a03a4015858b00b6124415a80df0036157c1bf8017092a016c7e58059003200ac0168111025211e423f8e2f02da05cc26582bb065a082c21a820f1916135446786e70dd21b8c2a585f10c8e10fc0c083d901760a1c14581bf04d628dc045883c8253044424a801b00b200ac0c1814f076205245438325099e322c1a782bb04f610d452a843f0e71049615d827b028e031623681068137060c0f080c70a1a03a4015858b0076016c248801b00b200640de85510c860e2463984bd01be00b4088820b046e0cb40b980b880b7380c0f3403b805603a42c580c70a1a060c0f0801b00320d34092805b0aa2026c01d81d30456130c7bb83b080770164321834d06ba00640c1814f0762052454384c3077624bc01b8671007605b420d80b680b70494063850d1f960d3402c835d005603a42c584fb0306078400d801912da04a40a580370966461c11a9143096e0cb40b9805b029e39c422081130866064409081831852054406288ce82a30b443f6414f9eee006202dc019000a016a0a5c96d00320b7c0e68f770293060c0f88fe08253031c2868125005625b41a680e90b16060c0f0801b00b200643388f771e6e032409482df22d63f82094c05900323cdc0b6835d0056162c8c3820b19160d3c094840f15f2016400c8f370306233c5798a1515d22a9458b412980b20d7457c8a73029601fa092c0c70a1a060c233411f80b20d7405086451441044602c8019000a03ae0b880aa81d3031c286818303c20542063c019005600142c482e905ba2fc202cc4750222031c16d8059003200140b6846f0281031e02c8019005605b4088810706020aea05bcc9b09b202dc50a83750fe900ee1a68005108214dc314803a810f0bdc0438868817b43bc0a340b789b22a0c68381d71a2d02a619283290575028e0158dd2810f0bdc48e84ff11f901ee436885d10d220ec18f887910ee0bdc177857a80b3059c23a848f035e016202dc3070a45016603d805b08ea11ec1d4847d01d2016420c84170672049202cc05908f611d403d83a900362834088847d005611bc7b684cd0abe03a4051805b06762e3c8548413171101ee051805b08ea021c074846f08fa04445b7802b000a00640a082db05760c9409280d1029e192c1f3807b22c60b42043c47508fa031c088802b000a11f400c846f02820b6c15d83251eda021c02d848f030603441f380d30a32458c054838704e6))) (q (q (ReplayFast.packedGroup 6 0x64015848f000a060c1f980d501a601d409b809b0282041c1568039088e11c41809125168a0334268861f0a7a0aec1a782d9006a0e146ef840b098a119402b4035803e060c5a2802f00b200b41b0801b006a11942a88f71016d00d602c802d06c2006c6318f51163500be016801f003200d4017816d020e0a6c31380d3013500be069811b005e026a01ac01f006a046c247803b003e00d4338851504fe00b401782a1014200de04383a919a900d6016848f0036007c01d8059003200140b68f3b020e0a6c31380910136148c092803501a213441a7851508ca01ea01ac01f0076123c32f80d10a3500b600f803b00b20064015848f000a060c23c846d08ee051c0a0802f00723db426880d1005a00d403f851b006e2d1408d8513085e157425a84e8806f00b403f834d006a006400f8479000a11b40a3802f02820b6c06880391bda123c0c1803703a601cc0798bdf07ce458c1d880fa80ff007c23684790032001418b407380b200b41ae846d08f200640028147007200bc0a08ded091e0fbc3058432806b006c2368479003200140a3803907ce032a016c01f08da11e40158019000a051c7b68039003601640168705069d00b600d846d08f200ac00c8005028e3db402c84770171006e02c80190056001400d847908da14b47b681468037007c02c8019000a0d8400d8171022214b401682271e6e00d47258f3b07aa24cc02d809102a6038416c8ddf010100d600c811b005e024200dc01f007600642478005006a029c00d809b02e204440a3840308e201cc0b1865e80e7016400c852d00e60214247851f0a8a0c24499827905820b84071808b0b62028c052807f0f86117c46540a7806a007c00c848f014e150429e829b061a09e423885e6814f016400c8005014e02a40b780b08153029c184831104ad029e01a801f0142095c14d8e2f0c91028600c80050a4500d62478035014202242a0825700b20064015847f08e23db429640a1806a016400c802b091e05a41068f3b1eda11c429e4035807200bc042803b00b2006408e802b015605c416f852d06063db40c984c704a60aec09d82c105b200d4044862701c6147c04585b10146029403f885f0f86232c3fa80a11035029602c8019023a23c43e588670ffa028441140a3803204743e8890f10da20ac40180a182f6058417f828b042e3aa2045c05911da231c485807f886e08b201ac019003e114402c8361010a00ec08e848f1c9615144b6855d038213ec1e383ed08d6053430986170d4636bc03f88cf00b20d842a58285006a094203fc059110e21fc244888c806b09b41358b4e803f0294062801f05be02ac0c180a50036007c062803903a2074c2568035003201fc23680cb08f20f9a03fc01f014a006c0c180c50072074c256807f018a0c04072407f818a00e40c180a50036007c0e88035019600ac15d80a302b100e601580a8803f01fc01c8059018a029400d80c30c4e157c50784b3003e0dbc723810b0142221c39d883d0116284200fc0c5014a006c0618627141e01fc01c805906ba006401581710a5a3db4236845102f2047c467801f0a4a029a061c0c5014a006c02c80190056123c03a80c30a5a02ac1818f6d0326131c236810102bd030e052801b00ea01fc01c80c500b2030c1b78e47021608ba061c0a5003601d403f80c500b200ac259864301ce01fc01c80c500b20c9418080cd09b20bf203fc0c500fe029400d80590056030c06384a70156035c2a880750c86082c09482db05760c94066834f165d04a6052801b018a0d9c06c40ab80b20064015800502e202ac29683031eda064c2388e0681af035c05280c50036189c50780c3070a15741d5843300560394073c2bb01460b6c06c40e5818a0164183830506061344073848081af029406180c7094e031402c8019005600141b081bd085a11e423682d504fe3db40a080b105b60aec19280cd069e15ac56c87b10fda03943af40c780360164176855e81870294062801b0076016400c848f0066035c2af8561037a01d41c180c302520c9418383010196031c2a241298056123c00282bb01460ca416d82d90a36032c1a380808187029400d80d70abe01d42b080c50076016400c802b091e14b405f80c30606094c7b691630412146c238900712b6131206bc0a5018a016400c802b094e0e0406b81710a5a030c1818f6d2172082206bc0a5094e031402c80190056035c15d8325060e0c1418083030196132c1f380e79916283c02c848f08da2c042a2817903e62fb446740d78076001419482db05b2032c2608972818b029400d803b00320014062814701ce04a40b9817108fe01d413c855f028a00e425380d6828b029406280e700360064002814700ea157c0b88173028a12b40e68035065a055c065412980320014062812881cf006400280c5028e0164052801b01ce079c16f8dcf044a08c4056816d00b2133c002835d191600640a3802b091e423423c8075119e0fc41e8888d0c8a052c20b8d1481cf006400280c5028e0164052801b007600ac0b6817302e211fc23c807504f20d8406b8a0d1c8e042c05086451501035e02c84cb0416187c46783d10ed2226444d887d0fda225441e817f0522085416440c588e60294236801b00b200642478005027e0404062827901ce11c42a284d109960b7c1148a0d00720cb406b81571e6d) (ReplayFast.packedGroup 6 0x94e1388419024509462e6821a849f42ac2524237851e29aa097c3f307ba04ba082c15d020908d61358e84841b083455d4231802216ec2eb81ab06d61594523842080e71a3c3578072845f030c64f407380e6466a116ca6b217629a2114cc9f21763272113cfcd1965088e0088a8e843f00540d590e906d633c210ec0c31969086e6428cb9217632da10cc1ad0185085e57a9099160508562e2865b160a2bd485d8b0281e709ac079420f8c1a3512106c01d156d082e0218047151d08261258eaa83eb04ac5b141f3802a32520f8c01500222aba092c4131a0609ac09241e788263ebc00e41e187360e5c7a34145828a00720ebc1ab1e4d074e204801c83a3011454b41cf882637ea0e6c24b1ba106fe00186910b6e35241b49050837b00fc00441bb86d20054344838f1d8506ce1258192835f0edc1b1801e833f0ef4790419384da3a12061cd3d1a8216640d181a104c207ec6c98ee909a102de06180b702fe2f420c8c32f02ad02de5e880b71781053621884ab202902de05b814d1755001600285a2830700146cd4181800a0aa20bfc005207505ee002894882f300146f74173800a0aba0b7c0051a85059e0028f1882c7001478b4161800a39aa0afc0051be905660028d9082af00142e94155800a37720a8c0051c7d053e0028492829b2f24073814b87e60ff400e8bcc829310bc70d414786d2423c871867f076e1b4c780904c828b0fcc12640c381862ec209fc5d721610496092812280af015c886413d8ab202d44a04135a37a3b248c340c381862f4207bc5e91a95030e5e780c3175603dc09b8bc7035a2f342768bbe81ef2f3c0618bab026a03dc5e44137800a39a207bc32f0b9a3ac407b83811d6e40741f9813704d604f4276824b034e39cc8bd8e9508262cf209ecbe31532104c00880450d5904de1c08bd90253461c76391bc81ef04a451a8a2f217609ac32a8d3d0dea03da094ceb1035604a42768be3026e04ee20980a082532f6c5168129177d04de5ed8a35153206ac00680450b863c9a09aced1178904a612584ea824b1aa488c4121800a35b208fcfb308f641e2088c1db230e296415f410b86d2429207dc42706be386c1c54009800a002207bc0f31465027e0d3809e8187030c5e840f3834a068c077c1fb034e41e4848858f0a8e14aa074c3a7008a172a073c01501a903961fe80d48187030c5e740d5a13e19f41ce8fd88187030c5d880b717562f2406a8bc081af0e6479840d581aa2f0c2098bcd177e0ff4125899081ab2f0c5df84ef003a383c1f982ad1305033632e90ba8187030c5e78bb117822eac00a8331019a17345e640d1881e386a066cbbf178e0316135824b035a3df2061cbcf1782135c0618bab17622f341fe8015018a196c1ca85c4818f0e9c7f640c5979a42ec5df40c3979e135c2da8bb5175a2f9c5ea824b09d6413c51840b9807e00aa05bc5b5178902ae1f980aa81630fcc00e40ab86e61a32054c1e91faa066a053c25d1b0a102c28e40a58226028e86d8e1a81430eb4747409f86fe461a04ec3fd002a092c8908de88137104c73e409184ba3dc40188de68117169483c406f800a0cbc089800908163734730806f01bd022620a82691ce5021e7f48ef880ff0df401d406b80d63bea03ad1b500e901ee20983711fd23a4a03ad15100e73a7477c4067882e09c47918d570c7618e435786f90a023caa017c40f005d016e1358e850b8a090431d90f7033101660e5902f1c1a3bbc856809f1ce1015e77d80571d2900ee77d8e950076015e118829903a500ee2168e1a80733dfc8108f10806f00147b74035800a39d408980091c360c2c0198f9904f6027406c832b00ce4412017c6ab1ce900b62138e1b1cea0c2c7fc827a805700146cf401fa37a07042a38950803716642fb4019884e0faa002c019005a00d449f802f0036007c02c8119000a082c7f8802b08fe0c3c68e84ca8057006c0028ff10416007c01a802d0076016424780570a8a132c1b7809b01a2034c28d865f006d001601a8059005a0d8400d8019091e001401c802b028211c4228854509a2016c09088e5109a285c3e8405b806a123c016801f000a00e400c802b028211c42a2805900b6197c27d861f023a01ec36e80590f1e1e0c1358269062500ae017801f0072026c08c803500b200b41b08019023a00ac247813d08fe01d41f888a30c3e0b0402d865f09f601cc090807f00f6021c22e86dd0afe1e3c3858dc5049d021e02c802d06c2123c1f8862280f700d401d807b113101fe01a889b00f709ac0d94073805a00ec00c811d12161b743d0405b806a00b412b4039805e007c08c803b0032123c068815501a6146c01c813508fe01d4239865f01d100e601c8057803200ac00280ef08e237f201cc03b091e146c0168035003e151432f8256806b00bc016801b003e00ec02c8019091e001414d80350802134401c827f011209e48468321061604fc04880d101a6032c28d834f0bee3adc02b4039803e044c0174035803e0a6c00c8005061a09e407b8471028e050401c8dec805f00b400f848f005e00d4338853d0a820c347ff4035805e0164016801b003200141ea803500ea041c0488147024a11c4200834f0171015e00d803b0762443c2628b2a806b00e401a802d005e0f5400f8075020e016c6f680e0806b00b401783d500b20d8400d801f0076)) (q (ReplayFast.packedGroup 6 0x322c2da82c7190a137424a827d0a3e13cc2cc8121176e41341648af5139e32040fd83b7191a0ff479e84690cfe1bb42088345074a05f213ecaf509ba0b2c1dc8c8f191a104c2348c81026a0e0415e8a5b03f609f2165c01d0b0204dc1f984bf0742323c64091ad0af10b26173846d0b710b1e6458c8309ba1b52160c4ef0b02096a15ec59f20f1023620a808c8577128433742b5883242fa155c0cd00110a766478f2316bd098e199828e80d716d4035425387723b7211bc3631ecd086e7688c80819b13dc87e4093884e39d2035c06b15f601ac049800d019a2842092c413025a2532066c21b00d6024c066822d00222a3c11b8afd035a0cbc0928239851e2c1211bd01d15fd08b600a8af68317413c0bf818a843701ac57a41cda22e18d479140cd80d6024c00a811d15ee2be40e68afe80df15441738e590a7d01ae0358093001a2984049806b002a325403780111566086c066821684374074659406f812601ac0378015192a328c827837d0b3632c401d8cb71aba2d9210bc17f197103361dc8cb1035a094c5b2910d00ae09841b181a31aee26a2037cc8500d7024c066844b042e0ee46ba821b001a04740358d73081e05fc5358b6f221a01bc73a8f9919aa11cc23e899880d7024c066844b042e0ee46ba821b065e003408e822d00d608da116c17f16dd01ae1978009221a014c130806b00ae0d8c4d486910b92357c643406b8e020e04035421b801a00541dc844b1fae35cc6ba840f193629745b08c9f1cea386c2cc847d22f9085e1dc8fd68317112c0088eb707e60f8c0968ac9203a346a096c6b10cba1aa469e8f2703163c32079c59909e616342b740cd81e6024c00680cd025a0cc410b8137051e086c116813114d508b6098894509da29a210dc13114b5085e096821704330cc41474217802a085464f8c97035a13b426b8c9c825b0054649817f089600346418cad194a06b42768a5f19560474656806f09fa2d8a066c0f30126003409683310b9a0334090904f09e629f426e8a64819b0cc42e6828f001a005410a8a5d089642a420783e5193a327c06686b0842b0054640412d801a00546498121026e13cc09683f31d6e297a096c44b07c6358c09640f381260034008801501e6331a0e6c32f06fa00247dc805282630df41de835c81e732a455c8c9b14ce0df47dc409382622bec07980930262012c0e685bb1962086465a41cd80963e8c20785c10cb2321465a85991b260b9c1308ea3196d06561b189a881e704c402585bb1a7a03cc0a6ccb1190a0a5c65c40f38096171465a8c85197203cc6594111834e0442098c093042a012c2dd821702620534595821916410536279804b00061ac42dd90e507e600740ca80c3024206b40a68b12832b2c8c58681cd165d04c602585c10c1e06542e2863b0c5e112c0e78b27136e06b46af8f6b1ba20634587826304ce0844123823921d619bc8c88130842f012c00186b10436085c279894d02422cac2078b150b3244441738b2c842f13cc090804b0b8a196c00186f30d6243941f9801d042e2bda10dc04b0896073c58242158126011c7ae90650b7618bc32d86910d3a086c7d183b90af20c64225840f06c60e7c1d0909f07e60cdc10a822d198e030c0d683491a0908b600e8349045a0a740618d93035a09847518d08853b341c8508d10845b338410c8cde8437024c02385c10c1e419434e8691077215e418c844b032a0e7c84f833707e60f3c1d08363042a13cc09089d51936326435084dd00aa2a1c5db42158692327a079c6fb0c7603ca097c4d7196d024e049804b19460cc42e6828f0435024e049812e829b4444592412f95f20cc42e6828f023a434c10a4093812604bc653814d008e32f40d68dd1026e45920a6c0470b8a18ec65e8c99191206b40958f2716d20534665412f808e17046b48ca7053a0cc4097414584963aac52e412f808e17046b48c9922221734664409381260aac0498145045a011c22585c11ad2183c2e2863b09ae0abc15a8dfb035a04bc87242b5992e4444660422d8556011c2e08d6921ca0fcc00e8cab2222324a0a2c0470b8235a40a2829d06620a3c2e680470b8235a42e2865b0c76253420790a9055e08b40d58f27193e444466a42af991a44446404145828a0aae1d686151b99051602385c11ad216dc6a485c50c5e324c6548145222213740d38cab1eaa076c8dd4145992632a4888918719560d8c0a2409381260cbc08e82a980a6002210dc5c50cb6086a097c1a31ba2090411c812e853b25342078ea6852f06b479341d799d2348c0eb8a7e825b320c65590bb1959024e049812d192507360d681cc800b001470d420f841e16da142c01d06620776147821a834309ac7938d551e1a14bc0d487188127024c096c11d00a600aa049c2971946082c2e08d69012644445638ac50c2a0072049c20b0b82183c09680030d3a35a42e2863b0c5e0e9c51f8ec3073e0fd41fc83c922320a746e88f5503420b2c0ee8093034626d417a828507fd024e09681f705ea0a140498679026208e44f8429d87920d8c0d381ad03560de434a86c713f628048c389fc852f112c6514295801607ba148c00b016a0dc40db8289a03616da143c69103f6069c2b640ab882a09a486e80ab0b790a0e1358e5a84fb06ac45a427984d21054729427586e20a5212fc3f3003a24da12bc1511929) (q (ReplayFast.packedGroup 6 0x73c13e405586f6071c645403b993e054455e4039a13e3f62000c06b016e00ec000803902c208b201cc001044600ea000c05500d602dc01d800102c200446c38ab2800300e401d805d00d602dc02a8161065e004400080970259017601c805500ba00ec03580b702c2003400880c902b32ac455a8a05157a0df42cd90811576357454940c98022003402fcab1156a28142cd81ad09da2aea02ac0550076004400a806b019202da02ac03900aa017401d800d002a000403580b700be025c1dc804f192e297464f81ad02a6326c2cc815903f61344229900c82b313cc0a98279116a2d8420781131cc23f1412285110035025e1dc84130af2078c34686910cb21be42e481a080bf07c401d405d807600e403580b700be017404b801102b200340d48ed114c106a680e8cb309ee089a0acced11565025e0b083b9012e0cbc008812d851e2af204bc4131e5a1a3c04b405d807601ac05b805d00220054064c0c9155d017601d800d002a297403580b70076005402f8039025a00445578c9f0772326c64c859920f20b240fd827916c2044c122805d1b1a081a096c3db06a2004400a851f025a09ac209919b07ca0fcc2238aaf02a639b47bb8e61211a3634219888f0b99017e02a803b001a004403580b700be3ac452f405f865e413c0aa8ab080ab00ec00a806b016e324c0ac81f08077017c01d8055007206a419782ab15f506a603581a901fa059e1ce839b1ae9017e01d8055035200e40b3803b00aa2bf40d684ed1606102c02f41678072015401d816703530cbc11c416795f2413c1bd8a111ee206ac2768b0281fb09ac2e282350c76196c1238f27034a35540d482ef056608043288666807703f402a803900d602dc0b3803b03bd07be7688cb083bf077c7d1840f1e3e085a01dc16701fa015401c806b0076077c02483b906320d8c0bf8b6f1986015c0f78a6a82cf01ac05b803900aa03f40b3832f043e3e8c2078f1f051e32e210fc32f0a3e0e8c7d1865b081e3c7c1284167865e059c18c8363051e334466585cd0269059e2098073012f09ac31d865b0df63c9c0d28f0d1aaa14bc0d481ff048e16bc159809702cd077e02483a30c76196c0ef40fd81fa015401c806b00920e8c31d865b03be05fc0248cc3035a3744125813719a9077e13582351e4e35540d28247035206b40ff82b3012e27840b3c6651cfd03f602a8039009201ac1d1863b0cb603f40b3904f065e0a3c53585cd041233520b3c32f027b0a3c65640fd865e09ac11a8f27217635540d28247035207fc15980970cca17344f48e7e81030a9c29f405580aa2bdc03580b7010203f40b38afa81fb2a3c57d8045074e3f8c79f408181aa0ff41f9805f9606007457f405580d602dc02f8055010203260b38c94810301241d180030b7618ec348815919260ee47d183190af2404c20783630279015603580b700be00e407e83a30c5e0154024804f0192090412581531eee0fcc33e83a10102076c7aa81ad1962359c66040fd80be00e403580b7009216ec6de85b70baa000c34883a30c76015406482410496077c387821f081e3c7c5308cb7048a044c08c84ef02122d9425c80fd1971077e12581591946359c65540c98092000c3488d4503b6077c4d4870f081e3c7c7bd83a1019219f20efc04f1ef60e8433e83f31e7e00ac651405580920e8c32d805503be09047bb83f301a9077e6a28dd11d0a08f40d48267058a077c32682b284a73ddc7788da4830f0dfc77d91071d29017e035805f030d08a61dc804901aa000c18c8fa30d3a0cdc2b34187955e061c2da8ab2830f01244d689af07b6061c558831901aa0d9435080c8830f000c34286b109ae3bb455d405f80d600e47d6863b008216ec02f8187192e06b47938dd1193e326c12580c3193a135c64941879f5a18ec02080030d0a02dc1d38f810cfa0d8c1f98f3f0192061c658814d194640448408b64830f01041d3867d07e60ff40c3817c83ab299400e8a68830f0e9c00186851f020d8c63e417d99560074653405f80d602dc01c8fad0cb618ec02085bb00be023464983b91f460c6420783631e3e32548098413027b2d8464f80dd14ba326c0d580c281bb3a5477f8e1a811b0cc42e6828f0451017e03580b7008216dc2ef85d51f5a196c0018685074e3e0433e83f31e7e032404681ab016a3aac010805f04820372064c165087a000c34e83b91f460d941cf83dd08b211344ee86bc811b01ac05b83a70cfa0fcc79f808d14c2297c1fe83310b9a29a2046c06b016e0e9c33e83f31e7e00e4107808d19460a14659408d8cfa0fcc00186851f020d8c1fe808d228a061c7a7408d80ce374412080df02262d8c5b583bd205d019e0d381871d2a08d45b7903516d900ee134808c807301ac05b8039042a0cbc0aa8011155900e66448af502fa01ac05b8039190e00ec2798121190a4104033403b990a323c27b84551e3e3cfc207803b191a42fc5af8f8b080e019a01dc4d7080a019a01cc039007613cc09080c9191a039464040c989ae019e6408253190500ee0be8c86807301ac05b817d190e06b464782c7191a019c5af80391906021c03d836300ae296a01ccc8f191a15241988155155a00e464083cb03aa296c064813c80730ff401c902d06c600ec52d42c789ae007464183f307723d2215ec4f30b3244cc079427d991e05fc640417d9912) (ReplayFast.packedGroup 6 0x25e0d68dd10b8a090c123862f0c761b640c68f6b0346084413382010c9e0aea03fc039065e00ec000807f0022038a03fc001007600e40c18051016e42f42078ca51bfe32fa01cc039001a0054033803b0002037403f81ad03e2297404b8b61082a4044064c10f01ae18ea04bc35102260e0c7cb40398072025c064806700022abc07e8c9302e2012c0a080b682e306b40b885ba81fb05cc0004039812e06b406480fd00720da406a80b707e60ff41068f7704823c6c315862f02d3350485140fd819200040be817301aa0fcc1fe820c812f00ec64b803b01aa0fcc1fe809719810326033803b01fa01142dd8d3d202245141258c9719820e9c064867c81fb011403381690b7603f40d681bb02e3340c1178c9a81fb05a4022803b00022d9c64b8039046202dc07e8a6282d300040b48b611926326c2168dfe82d3000402283a702d2088c19881c71bfe0d8c20783410d0235a44a6818882d30e9c0008ca90662057c05b844b198e02c67ec80b103bd03261f98097803a32f2033c001012e0cd4064806681c705bc55a4067812e019c01d8001190e06b40718151155a01142e2863b02fe0a7209ec03f0305025e10a812700ce0004042806513a2320404b841502e200e42f08265155a02dc1d0813d14b5025e641818b066206b407180450b8a18ec147829c80cf049c0338097065e00040a88aad002201140b4818982be02da0b4c1ad0896073c0b485ba812f32040338039016e049c0b8800116be2ab404b823914b500e600a844b007105c6640801103e504fe2098c8e824f00ec643409782de02fc52283b71db901fe00a8c968073012c01c81891bf5019e01d800100ce00440068127027e05cc197809700fe281209fc127065e019c008800102de2ac2093c12700cf019c641800102a22ab4022832f02be02dc2258dfb22aa322a033cc810002075c0008067043e02da04ec02b1905019e1d3844b20123f641f98170807700040338163007502361478cd480cf019c000803b00fb01440c1406780ce000401d814103e1019e000803b00ce089c0ea807d011a324c0f181ab008a266c00191831e9e18ec34881fb16c2068c13090f0811b05cc55780450b8a196c046407d8076000404e81ab00a20824651836b046e2acc03e83a117f23e04120867f027e0912104c173156601141048250813b00ec0008051013a05f41b580d507e60ff411b820d00fa3ddc1d0824117f102760d58173013a094426b8aba84a30cc402283a71d860d8c0a781c722d905f60be80d483ab297453080d507e60ff40ea42279902019c01d8a5b0472089a03ec1ab02a63dec03e81db01663b2c73c4239800205045568237808a08c2116c39b072e3d12113c03b0002087e641821d8662057a0b4cc8f0186322a033c0010076019c64a8c8102d201140f1c141155d05a6028802b192603f42e08b61082a09a42c290d6827b01440a9912e81fb171431d816903c63bfc3054067800200ec10f806700a200ac651811d010a03f408cc141156503f6022813d01fa16ec0d3821d1971019e10f803b0002089c06a83f307fa019c08c801d23562da455b820f82a6398208ccabb017e3ddc867826f023236a2033c0d507fa04740428045074e000c07e85c51d86083c8d586910c760d8c0338f4b034607ec13090f122360b5c5b54227800200ec028802b044e05045584227808a0e9c111c67d02fb0fcc1fe817c843f000401d821f155a05060a98140843f32140f9c3a7008a19f41f983fd02e3322400e8c8c8283014422981710281078e0b48e95046e39d20eec3f31ef1075e641818b82e62ab209ec3a7008a3b0c1b18cb5230e32ca02acab302e6328a01dc0550076000409e84f71f9a000402a803b027a0ccc0b781f0827b00440f9832f02de2aca02ac0551da2015401d80b70096171432d832f0b9a077202ac5b500a904462078e7c80ab00ec64a80b7007632cc0258c85196a017426e824b00aa32da02ec0030d0a35140888dd080ab00742c083f3203e12fa01dc0b70002015402e8015002204f40c5812502fe00ea0c5ceb1001a062c52f413d816e017402a813d0002049400a8c9f1936166464c81a98786070209ec05d024f000406ec015192605cc0f8405d80aa02dc02e80dd0896012c1978127039e43941f98eb7051e33541048a6a824f012c19790e5217a17141f9840f0c76196c75b8ea7027a147c85d81d681bb04dc02ec055016e012c225805d024e439485e85c5039e103c32d80dd03120fcc0d48c9d04963a8c755826114ba386c5b041a9803a471468641898096000c342869d0d22112c8ca9050828b0cdc1cf40dda1ca0fcc0a2801d1936012c00185c50c7642f420786850d2243941ed83fd20a206241b1836b01ba2a2a0a2c04b0006171431d90bd081e1a1434881271a162e6c828836306d60374544405d80aa02dc00081a9009601740f18c93193a454c0a241e38896078c10bcdff081e42f20f1ccab194e092c1fe900909ba3ea41d085f280bb112c27780371926329c26e801d0b0201720d4c1a91936112c0efcca9199e05cc80483a7157106a6277803719510686001912280ab000402a80150193004464081511559025e0b78a9280ab02dc02a800080d70e9c80440558896012c02a8335000600e435883f3055e0074644405d87e6436425f40558896012c64080551906))))) (q (q (q (ReplayFast.packedGroup 6 0x310c1988c9f023a09ac15881ed0551073e32e8f08805f00bc10c8ccc805f062407b8c99189604ac6668e651996016465e826b19922da4017854c831303dc0c483310032261c65d4189823a03dc1988019001206240e7818b056207b402941cf831609ac65c41cda062014a0c7c2410ae9062600c8cb281ef03dc0c48c90831b00646424189831203dc0c6818f025606ce2558b70831f062407b8c0d160e063400a844b0096063c7a990a8831f005462983a30c76331414b8cd8831b006465d4189994203de10c80f682e3006465a40f7831203dc21690a881ef06340c7817102ca0cc42e680f7183244b487340f798162fac6048c0304d603dc2a64171831a00040b2844b09ae31046288c4902e2313a0c7c18f180d01ae009806a831f0004626418d80323004000818b8032311a0c4d04f09ae06240c5818d225a2d7c225804b21ce3f6c67d418d8256112c5a1800116da0ff41258b571f4e2d720c5c18909ae0064642801916ca00640258c01003200540008c6b036632da0c4c4d7190205f45b0844b0312062c6118c1f15ca105c2fe418b992e140c64f4189963213f46894183834e13220bec019192905c61fe824b1f4d02be057827a82cb01946214159808a2a82061c045155d006600c80c31dae334a0a1c49f0cfd05062c484c0826b010454b412f8016027a07bc40f226d031637e86ba812743cc09a40199dae0062016c00f025d006621280c5012603dc0168ca10032003c53640d381a604ba07dc0fb149a002c5514093818a050421383310126386c50c877d0069050606280f7003244fc09aca5d001a2ff2077cea501dd03160628b70826309ac15840c5992203146298131026a181c66641358bca00646508013157d04c662980c5003204c409a81399c86333209aca6d001e181c687413184d204c415884071a96050c3678d5109ce036a098c13114f6004c50441318016003c561412f940a004c52e40fb801e004c50140d380162aba062c0c51876006406280d3079600640068a6c81a7034c61d40ef9dce2fba069c015194103166068019018a00340988a6c818b328400c8015181900662da8019160d027e7a78f0b228902760cc896b033500662da80190281025e26e8a7c8033109400c4085833204e40cd4019992204d400c8cd90092451412083a30c763e94791405d80022fea00cc5b5025e0062013c26b16950066212802716220064013813500ba03dc60d8cf321a20d8c0d68cff19fa3c4436d85c91dfa03ea02ecc1b19e606b45c08cff0ae63c8a013c019026a009c07b805d15d604d48688363165206b4599824b031e18ac3698f1116690176606804919ae092c02e85d904c203ea02ec2351a69009e09a802715ba2ca45998d5d15d5009e0138ba9169a2e640628ba6804f012413491451dc20e8c2dd82c30c761bec6de919f1e9e452c145821303fe009c61a8c3f187a15244c5852a804f40441258d328033109402e84272152025c04280b7026a37dc213847d1af23e6423780190202034c08a827b060225c408490d106c6012c2248027035630ea02ec05d1746017467c805d026a2c040249145180e092c69c405d81de2d7c0778add199a03bc09a804900ba09ac5a68ba7049613ac6ab809f1455017626e809d169609cc02e8b8481df05645888ccd02b204d467f83a30c761bec1388ead01de3c8a0accccd160e04d41d1863b04d206940fd83bd1f65054e0228049151d05360248af6828f44040cd41439a96107c2f6414196e2025c66941359dae314a097c4f1006d01661988059001104b62da8c52811f004c047412788ba125a092c59922f904660208290803713cc00d410f9ee204d2085c2a5185d03f60f8910881eb012c0e8409181222b2a06ec00f1fe9035e11285328003061400040638026018a066c2a70b8d030e20f8dfe813b40cc2e88a7c812f109c89b4085a1c213d42138df708de00640b68d7902020a6c069827b0602050a03fc2d71bfd019e0db8f0480cb00045fe403b8896105413881cd129a12746b840299802000601c802900020ccc00880151da2037201cc0290022005401c80cd000100a6000802902c6019a014c02900ca00ec05b804b00ce021411a807e810b019c03280290076092c66081d3197901fe1318cc280cf01fc014c0650002021403383330052035a033c00100ce019401c803b010a059404e8097016e01440c18c9501860534085863a818732d41b481ad0186051c315867f074e063c1a181dd1565025e0258096813b328c04e826b0bb2092c097409d994632e48a38cb480cf019c01c8b6480cf0194808863b0bf609a40d68f4f007e357401c80010096011405b81191e3e103c07a815d1f36054c6b38aba80cb03f40328333013a019c01d8c87035a0da47c8828f191d03f610d8064819b095c559409d80ca033404e406780ce0194093800101fa0ccc0b78aac81fb0ccc000818909ee3f346408043074e172a06ec16f155d01fe01c803b1961019e0328b5f1dca320a032c0391909017e31d86d90a5100e60008065002200e4033805f065e05bc0af80b7024a04b2032c06700fe00e41978001010a019406bc0970096062203fc0390306017c01c832f0076000401f8051016e112c0e7828f1985017e01c832f00ce00ec000807f002200340b7805f02b101fe032807f0072019c0008085027a) (ReplayFast.packedGroup 6 0x8ac76740778c76196c781403d8e0241dc03b803c824f049c0ea4171801606aa09ac0bb12cd00160c28004824f011c09a412584ba379a05dc1c91de5006e57181ff17d6006c5ff80bb09ae303205dc01b17fe02ec0ef8bfd126e00bc51c8105801e035205dcc07181a041405d8a9b180600bc5fd817f1472302c7e78d3d1ee504166068c05181200bc5fd817f1f7228e404b8c0b06c62f9460140bb9da60dec198828f021e0eca00dc1df1802006c60680bb077230140f38c0a8177301c00d8c0d032216641dc8c0517fa00742dc8229001e0fcc2398a391ebe16f42078e75168501be27785990aa201bc29f83b7024902561358d0321fe1954354868d031e3552012d1a12121006e0ef8c0d02e22fac5fd83b9004a0ee46068095180e077c2cc8c050036302426e907917fa24dc0fd8229001e11a42de81951472103c5a180b31b26044c05d401b980e2ff46048469081e006a04acc0d03be05c45f58bfb181a0ee40bf802598120a0c6054023881e09842db85d50b7e365c05a812706a60094011819d0212041404a412784c2010400585b70baa02d4093840d033a05748dc8020840316ec26e868906c63cf48de81fb0a6241e20ffc1df180107ce23881c083e30dc45f241e380920ee42038d4b069a0e841b189a91ca21a2c0fd869b073e111c16b8390832b01241dc80990c6e365c0d3868b032a12ca0efc5b5181907760b38fdb0732404a0d7c6910dfa06ba0ebc3b91c9d063e37c82ad031d07561058ae083a70cbc15441d1875a194a0e6d1311909071e0438c8e835f104c79681af1df106ce1c786888357010405a828880d7112c035419388261ab474e897e831f104c381418d875a3852019c0bf006506261b59088830f1054546418383d2130a013c269004d05f671b80fe82e300a45f941278082049a0b2c385095d04f621485868257101c0898d2c824f002c05a8f890b7501a6005806880f706dc03d40ef83f618f2058c5e31da901a61b8897e800b001400080f719b20004077800d035613ac79382410c7618e435785c50cb2012c0228d5517a20ab41298abe800b314c034813d016201a4758824b000a121c62440b189ae313a002c005149102361f98fa680d3023400080b119b20054000833101de06ac793863b0b8a012c0228069016d03be000800514d902c60468001194102366298c43000a03bc07b84d701ca313a034c155157d015e1d882be805f0f2c0028057031a0cc4640802f02aa2ab40098c911cca0394646402f800a00bc5df4057800a015c032cbfb00b300046484057988200161e5800480570cc44c34005805604ac198805900ca055402b8009007e014455f8b0700260e9c02a867d04c209a41f9800516e1015e015806500b204ac198815501fa2afc02283a700ae413c6624057981a12540d68f4f16e23ef402b406580b200bc5e84059805604ac017833100d202340aa80b100ca0164004803f156a004c00186b10d0a39947768cc0816300640588059196102c600c8028811b05945e34069805604ac017833100ca0024058815500a205c40348a8f002639941478b03160a0ff42c8854900d609ac32d86f10df6141c282852b047e0924179812680d30cc40048155007e01a406a83f307fa083402a826b1b920232034c331001201440aa80131cca0a3c55d8abd07fa389413581cf15260ac436d86fd030601a20b8c331003200240288155007e2bec5598013130e32e40a5c26b00a902c60158065025600bc058817102fa052c0c38ae082972a5c5e58bc9074e37fc0a5840f1c41061e1988dd9001105f60098a9682e30cc45e4898703da04c45e74065825600ac000802f17560cc40aa80190052000407e84d7126e0352015cca102e204ac015806500b2325a015c17d00ca0cc44c3802b193e09ac03280510562073c37e86db1cca327435d84c9082e069c0348b6082e300bc5e0412b82560cc41478c528257310c0b8818903160cc40aa802b02be00fc6288aa118920e9c02c818717d604ac5a7418983160cc40aa802b007e3144550801318a60cc400c85cd189e16442b886f1169e063c8294171805e2ec20b2c059016d04ae00a841704da064c7b4863f1d11038e00980d4816300645e2405583ee3c2c742403984c20342017c3cb005e0cc402a803900b202c41e081c71bfe0d8c207894d0d521a9c6a4812b02e6050c55f80e31cca0a3c55d849f1579050e00990008257253435480590662328464b8e65051e327424f8c9e81630154225802f06a2326c0b98cc719a62ae400983a7016100e602a844b005e00e40e38dff06c6103c4a686a71a9204740b980fd07be0d041a183a707e6083455f411d82ca328201cc01919a6301c01c8c4c80ab00bc00c833106a203dc02c81710782071c6ff8363081e05f465d80551962261c26b8013074e32e465b8143068103de00c8cbb0052311a017c11d066203dc017812b031206cc00481cd03a2261c64841d18482016412e8c8d07fa444435386cd191e3a4464341b3805e32020c4c02f191104ae0c6802f81ee06240e8812b005e0cc44c381b2805f047407b802f0662074400481cd031201640ea81d3023a0cc4004805303da04ac158826b033e2dba0e9c241089609746688ccf03a632fa0eac2410896016412e8c4f18a231240e9c3fd1f4d074607b802f03a20cc44c38ca083a3)) (q (ReplayFast.packedGroup 6 0x17602e803080eb00c4014802500f201d465440798062123402ec0cd00520172039c0cf00f101766568af914be09ac02482b103da077c5584031994e00a6018802900770174012403180620cbc0b78029190a00c403980cd005201ec04c807d190e323c5af803b177d01ee01880cd004a020c0148351065e057c051806d048209640ad8c8d190e323c03d8bbf1cc2112c046409981320092051c03100e60094014809980ea322a039c029191101a68e583ad03da309c818402980620544012832f0b9a00a202fcabd16de04bc5354029865e00c40af80250002017c6038031019a01a403a80291812302c135841300e61bec35d8c0280eb167c0d440698002301202fc05f019a00c41a88025014e01a465c8cb704d60ac40f5815b00ea02f42a481f114c23fe42ad8087086609fc6bf8b64810f01b4730824107e6452411d4075817606ac10281e880d30334053805f01ea00c40128075179e2af466a844b010e02f40348a6b01320984134803d16dd02667fc8bcf06a20ac40f581e902b60264219827f16de10548238975030d026608981752092429a043c0bb091a06ac26e8a6b03f615740ff84b080bf0334054403d82ee182a018c03102c20094000801b0106017c57a80250002006c041805f019a0d4401e83b9190e32146478c8d00f6104c2a48e5704e22d7c08980ab034e070c04380cb208900f601280010036020c02f8049019a00f41dc8c85155a296c64780b50af21a2c6cb809903f6322c08f8c88810713bc06d808280bf0094000801b019a028c02f40ab83f2065a051c03101de033407680250002006c05e83b901623fe40518cb9196e09ac2a490fb1cae2d9420781130202386c0b5827a81470094000801b00ea028c0558b6e814700c4012800100360d4408980f904c2028a07cc1131ff20ac40f481f902d6069c080840f024503b601280010036033402f80ed019a0094000801b017603bc08784dd06c6157408f89a9050e12c2077c0cd004a0004054801a81db03340128001014e006a041c40b012203e2018c0250002006c0e983510062020c64481d3004a000400d803102fe0d4404180a8806300c457a80cd006232145df81d7191d00c601280010036074c018817f015203861d681ed210a3fec261823303b1036e2058f71159609747944031804a074c000801b019a00c405480cf875a17e2018c079006103360bf8024817b330c03a81ee80f701ec6434069836e01a4005899b06e2104487282890db20fec30c8274816302c403a8cb114c2046455940b194d62af408c8cc2815f069c0b840a9996601d466540a7996a01d4668405f95f601d458240378642096409a40319a4e332c03a8c88804b00dc09c8025080e0d3400c803100be0e22045cc910152336202fc0250b66022c02f8031804a00dc0458407069a352c0b18ff9014e38d406d8031032e12ec0f481e719a5022e0128407069a0d8c2d9801903a611441f58c9119b232bc669826b011500de01b8151015d017e076832f00bd02be0588025080e00640578389069902be0588025006e03b419785b300bf033c0af84071a5a017c08d81770846041c2f580ae816330340128407069a0cbc01b816f02c600647e684f506c604ac0768cd719223364657824b015336fc5b8405f864e34b40ad82a101c100de6668037004a101c1a680190712009402f8cd2806f00942038ccd2396074c22883eb084600947e684f5080e3adc01b801a814f0ecc6a54037804a03b400c8037014e2e0467e8cf3056a33fa053c02501da029c13580a903c62b7459482b5166502a66988ba3056a34e2053c025166a2ea469d826903c5022e20780ef05ad017e26e82d5072211bc0f9403799da34646928d5d171900966698cbb199a00940ea805f192232bc5b88075082a09a466c8e8f056212ec2d284cb139a1332012c025181a333401b8cbb19a606447b88363031a32446628abf19b206b4008826b12be07dc6578b07005e37fc53682d509a602c201bccbb19a60094606832f006e335c6628c91157e092c0d68011037a374201bcccd004a0cbc7dc91cb075a05441b183f30c5a137c01b8389195e35bc09d8e8d16e2336420781491cea44947ee403789be00dc1de84f90b4a10ac0534025999a02a4669840b1d6e06340c884dd004a06ac0f383c30406070423f8471011634b45a290910aae067433840a9999a334c197814f004a13e41e185a50381029e2689125040e05ec2a1408b80a202f2012c32f029e1374045840b031a3adc012847b20f23fc46f190910a16417c260402589ba3edc7d990871bc60092045c4dd065e053c0e884f901163fc482f814080bf390c19780a7037a32bc6698c911976331455f807519b2053c05480cd14da0dc414a899b076e017a066c11302ee14e2054c32f160e046453680090226014c0b6853880db066c197800902be01b40c740a7814e02ec657848d1c86334c5368abf0242137400584f901523edc2d383b720f208041028152814f102c6c28f711596385412e80a71f8203320ffc00b0ead079e10285ab099907560ea8eb1199a390c017812503ce334c6ff8037085613e20f3cabf19222dc40a9812f14d9077e005805483ab067c66941ab87863eca0cec17709ba0b541e181071f6e09ea0c7c1990216027203dcc85191e296c646807b190504966c28acb024a) (ReplayFast.packedGroup 6 0xc401384f300be01c46c28acb04ba160400e81ed03d6069c28b83f30afa0b342ce85b90ade111c1568fdf056e0c14305807b178a2acc5b2804300263d3a03dc3e3208e1ac4549910b167101c602f8031004e01c4120807f19620da403d8b6504d2181c11d8ab30caa196c009816880f732c4012807b034e06dc7058a6080f713cc03d407f8482020403f82690476196c8cb91aa80ff2db41fe807f034e42140718a928103095404081a7210a065c0f4827700ea333c65f8ab907fa06dc4b480d114cd020612a82411ab6098403a8ccf197e0ff41b48e8d081e386c0828a6680e3017c27980270332069c0388cb100f701bc65a40718332069c02f802700f601c403fc4f316ce01bc5b5407b833200942ba809d054a3e1a02fc4f30062009402f8d85159609742c081eb0a2e15f42ce85b90ade3f7c2368d93193501d6279822080e309a40d1863b0bf61abc20a80f10362406202fc031004e00940388c9513aa325c64e805f0482095403a8269082a022411d8d5b07f60fdc32a81b7036a35046de835906b603c41e486fe80eb009464b8b6100ea069c0db9085032e29740f4811303f209dc0ba80fe80eb356c130802509e6088464d405f804a32540cc81a700be09a420a80c90345017e8188199004a2d842ba809d00be40ac08582a50d8501b62778acb04ba160428b8ff7059900c66538025006213bc12e802719322b2c0d3807500da32cc2778095199501b6658806d198501d62778cbd198e01be1b4859900de09846c9853f081e151c7e88e9880df068c71d8633081e1b2c1274031994e009c0188069196632f466591b521fd01a60128c988063329c0138cc7197a01bc32a859909e601a4156803080df009464c859909e6350474c840f0bed017e64b8af7155e046452e4031847a08fc1208261033202047f740278176009c2778d85159609740e5805f006216040f4851704b612a42e69189000e418c36f80ac8063009c0128031194e2b2c0e581a704ba13bc0128cb300de327c036c26b22a2104c0e783f30dfa3cca02fc0271596361412e84ef004a017c2c081ed0a2e12a41d8918880bf017c6534031959607140e584ef017615440188fc50b3214fc15c846d0b05017e0138acb0396069c0128cc700be32cc036806f9996257c1b58a6480db2bdc64f83b904d6104c091405f8b3201bc17381fb05ad00c62a88164804f009c018805f00ba329a020caf9192632b4558826b0082015202fc02701760094036811f00ce3edc184805f08ea364a036c031194d017e2ae9091237a072c1c2403789e6166401b81c120f2017c17d406783d24324103403781761664034803700be2edc26884e11d0211d46d08d9280bb02ec02e85a103d2065c6ea819a807716842b181e9098100c6013803b00ce00c40368cb904d602ec1588cb300ba16840f4406d8b3201746594031804e00ec0338031197209ac57d804919660ac40f68055156500c62cc8cb320f2070402f803080cf019c036807519aa09ac20981cf0dfa14bc664858f00b901d62cc805d199101b61fe915100ea01b406a40758b3201d4034805d80ba41e203ac599017600dc02f8bb709a213841db8e811ebe368484e40698b3213cc78982bd03350156009805480cf01a458183b90092332426e806719aa073c0d74067976e07ec02f80671e7a42dc34c85bb088e0cf41cf406987fa45440348b05045201b60078013199629ac8c58abc80d302ec2cc806720f213441db90671fba11d42378a651b2642dc73a84e280cf16640fd8ff100be03cc85b84dd0382111c1db83e31e7a1aa202fc0bb060604d406b861b032d00ee0128c95193a00ec64c802509ba01747d98bb7076e0a0c64f405d8176081410181e9028d00ee0128af7193a01241dc8283193e166464c84dd20f207ec79e81950b7602cc01d827916c100ee2cc81c120f20a3c003803b00ba07b462c405d81a641dc0e581f880770434018c46f216d009e65a8cc70062333c1fe802701a900c60128c9a804f003c009802714cd00a61fe9150804f462c55c4025804a3b4401380310075009e01280310052000400d832f02be2eac07b817f180e37fc0cf807f081e07ec4a686a91a7a009c0d24029806200a4012800117fd00c6018802501060174017805f0056322c642819f191a296c6438c8f00ce2d7a02fceb100bb00c40148c82806300c4012802f1d62033403d803100d23ac4197815f005e03d402f805d00fe0814101818f04aa440202ecab9197e0174533405f806201a4197815f01ea00bc066807500bd01a601280cd006201a4017806d00f70384665826b0562331c88186d480db054c0188025005e01a4066808300f6017c135806d010e2acc57d81df14c1021e13581cf0dfa021c5348f631439021e7b981b70c7617140058a931e0a2aea03ec15315fe29940ef8ab680f70334018807504d6054c017819f15722c040ef8a6680eb067c668406d95fa298c0ef8ab480d33ac4018c031005201b40268069194d01b603a803100f603340128083005232b41358ff90ab6328c6558ca50a9201b4219827f16c6105c4ce406d865e057c036808704b2056a03dc075019a00a46568ca51562297c022805d9ee6002c2e1403180ba00c40668075004a020c0148cad194601e61358ff9195632940e782b10dfa07a435d840f082e2d8c70d830b1ce9))) (q (q (ReplayFast.packedGroup 6 0xd433f86811a8235a47c18bb11d063e3410283b701820d5408b8956806b0da419f824d07421c6c5f5403386d226a4343868d1a9235a41f18393067d00460088c471da2314a008c3cb188a314c1ed8137189e0d44625812109e6314462084130066312401a8aed1f46011c00d80a1002100d66288413065e00d44a6815f176100d662886a90dea1aec130826d007a2d3a019c381025100761f983fd003a313a018c25f0209007e00480350002007c02180f709ae00bc604802517fa024c072401f803e00d400080090b6a300200fc01f006a0004020401f806a00dc1ed80010012301c00d833504be035407e8093003e302c2cc81a918060da40188d6f034e00cc5a1401f8012301c00f91b7180500de0008009180900d66668067198a017c0048c0d002a018c6578cd3006a32ec07280d52356335c1f98b7100d2336401b822d009601145368bd1041e2afa034c167082646a201ac06319a6019c66284dd00be00246068015195e0ccc0c08c6d029e336466b826b0496126c6ab8a6d034e461c8488ebb06c6197c151808b01be0fa401a406780be0024606801500c632bc0f081ba80c70cc400480f7004a01a4002802f00c632840ab806680d30024606406781ca335a031c001002a00340128a7a802300445504047882615e434686f9008e313c35d826104da02945a74055804636dc029c19318a1011e0488124808700245ff8001195d00ce0898032808300240128bfc803f104c8cd90951ebe1aa41b183b70dea007a01bc0030d22137483a907306c6069c1ab82931e9500a61f98028805b013c05f83c301d500a61dc9066804f07142ae8498804701cc07040139f663edc033832b040d00260128027194200dc01680290032009c657802300520ccc0138009007e2afc5b88013013d008e0148333037a008c013804102c6010c55f8cd9002609ac014833300120ac42ff8234808704f42148e268083008c01483330012009c02980ab00d2069c0e58cc519ae0da40c0807119b1008e01b8027004a328401180290032009c657802900ea009c5b880770d1e29b40c48cd88047008c01480190666009c0b7815f199a29b46578cd30302010466c8cd703e23314014833302be05bc01c8181033901066c2805500c607ac0ad4023804e017c0118037804e3242011c0290032009c6578027004601b45e88b07008e3314536800f037d008e0148c6d004600b60148027199a01d401b8cd8804701b40148019004a008c03a80408047049c0138b07004a00b40138a6d157e00a403a80bb06d601bc01180af0085008e0ef897f04d2008c5b54075866613d47ad406f80520ccc0ef814f04d613d4665406d80520ccc0aa80290032009c6578027160e29b41dc8abf074e3d12034c3331c7a05e402a406384ba021402a403984aa042c0cc4029804e00e46c2802903da3332014c0391b0a076c12e8027004a32840148abe807301a403180271976335c1fe8ccd210a069c818824103da009c648860716e20414536802f20ee32bc66283691ab600e4746406980c6009c66b80271976009c03d8abe80c7009c02fc0251941016e1ba808f0bba050a020c04119050156204850e806f07b40984027804e00ae27b83331eb5009e0158027190900ae01b802b004e135c0e6802f020a296a01bc027190601540158027006e321c645805b01d22ab202dc3692062421412e81a7191a00c40e34037806e0174645403781762bd4645811f00ce0b046468037027e11a202ac0271911010e2ae90908057009c0128c80804f009c017802b00be010c02a8173229e32cc818824114c232e4007823480ab009c02f802b0086015465984d7005e298465c8cb71b7632c402e8cb480ab009c02180b900be00ac5598afb00aa32e2015c0270086016c0b9802f0056018c0f684d702622c145358cd5001e0ff402481a080c700bc532800f01aa0ff47328cc880b7009c021805b0662057c05c802f004a00b403180030d0a03541f983fd003a083466782cf0285018e66382171791016e02f802700860094017802d00b602e406a83f307fa00741068cd500aa2c0a02dc02f199609ac03e4043804e0cc4021816f004e00bc01280c300be0094069805b193d017e01580268087009c012805f0086086403481ed0c0e07f41584043804a0534017802b0085017e0138025033e326a021caaf01a6327c0a58af680530e9c014403189e601ba014c0450026018c2db40278052328c0138031008601b40148025194a324c6568cab1b7601e452f404389e600a40188027004a328c64980431b0a2b2c12e858103ca07ac28b85530afa0b342ce856f1fbe0c14740860b03ea2f0a021c0250052324c651803119560ff40218b630c0e0a3406a40438052328c0138031195632a40218ab12062421412a825900ea09dc5de84610659010e012807b192500a60188027008601b40128029197232546588cb706d2017c84281a700e33c9c7b28f1080bf325455980e9196100a6036802500be01c41b4807f048202040148dbf1d163352014cb6f00522db2040c02500be01c41b4808103da0ac4130826b19aa0ff48d9840f1c3603540078a6a8103009402f807101d2020202ac26b00a9020655e8029157501fe1b481850332069c4af8cd5232601ee1fe80e280e333040148cc280bf327c64b8c9d04d6104c0e780c48087) (ReplayFast.packedGroup 5 0x67c2da8aed188a00546234013809600440078009189a006c00b849506ea3bd46b5832509be311c0c18019074210846224005804e008c012801b000a008400983ad065e000c14780f500a63112013c0250042113c62340238022002c012801b000a0eb45504013804a067c62640059b9a008401283f3000600447688013016e2fac0028c4680273b4401283f30036004400b802302b2000c5d88c471542112c005906a800b012c225800d20d5000e0098003003e314a001c0110006004c013800d000a007c621803315da00bc07b8c47188a00a479f40338026007c0088003004e00340028c43005e058c623402f803e00ae00d801d01a900160098003000a009e00f8bea800b004c010801f00220034197828f000a314462280691b0e311a010c33500be314a009c00319222fec0008c40800f01845764003800637040048c53003600ac6238011188600740824003805e006c0048011002e001c01f8051009e314c009802b130e311c0018021033e01546224021802200245768c53188200ac6238017013a0904550800b1d0a0984668819318ca008401381968043069c01081091e4211d408140038012006c629802b188e001c0a78011002e00bc009809d04ba0904028804f007e03ec00186850de600cc0cb81d904663f9c26084c3006a15dc1d08c9b1e1e03746384035803600ec2664033807e0044004805115da310400b802f00260274120804f01f63a14130802783b600ca009c00918a6001c2e6800918a6001c147801100a2013c01f802f00262ae4668803500163b447588c4703263192009c01b0012314c147801309ba053c013803b099a081c892830f08ea041a01ac011002e03ec64d8cd10022314c0018691006a311c00c8f1f0222319201ac0030d22004404d8c6522ea31d2010c01115722c0400580b50042175c7e7402f806a00ba019c033154100d68158255022a036409980fe8067004405a800b0b7601842eb83a1074e0e3c621840d069605741b1817c805f002400d80111de6069c14f829903920a9481886c315da2a84624805b1b82310a00dc01b189500b61b581b30841006e01b8ccc802b0ee4024844b20ca439418c869d028900460088015001200045fd801f00210056008801f192100466268a490022310c6298c4b025a311c00e801502b2031c5504015949200540178c44802b312c6268a490022310c0968c47006631240168aed045200548c5801a805b3134524812d188e00cc6248c5318960044621801d005a0d8c8c381cb01ce2faa016cc5318960044621801d005a2ec48498f828067314c6258011188600741b48d6f169e00cc576804d017e)) (q (ReplayFast.packedGroup 4 0x135c627801102fe025c6288c491882105c712826d07e61aec8e5821d0dea2a847e78aec80070044002800f0005001600b8c53188600147688c46800b005c0008b4f18a60cbc00d828f18a2106400881dd001602845504003800608b40084003805a0042000c00319a631340008009180d000e0018005002a0032002c00703b6004c00280570035000e629800703b6004c00280030036310c5d88aa1003a13742da91bb188e01ac627401d80262a840028c43074e314c00381db003600440068c4903720dd406e867f0d0a1b4c31884a309a646ec62784db1881001e00980050022001c006801d1892310c55083a7050100760018007001a004400980f50ac9003600680178012007a006c013000603d40028011002e2fac07d8039013a09746248c4317622a8462783a706ea10846b5818b1889001e0068007181a00246294007801a006c00280110b6a001c0048bfd00623002003c01b001a004c002801117d6310c550805d074e001a006c01b0026000c0028011030a003405b8021000216d46218c4715420e9c225801d1fb1008600a8c528027004c002811d0042314c01185b5188d008e008800f00550086009801f803e019200ac01f00b1004e004801b206207b46c28ffb189a314c8428005000600446218c4f1762003c0098c4900ba) (q (ReplayFast.packedGroup 1 0x135c6238c4f000e310c0bf8097000a31446248bb11882105c225826d0a120f92003c011001e0392002c01700022d3c0018c450032311c00d8c53189a) (ReplayFast.packedGroup 0 0x6005c000801b18a631345a78c450032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31932 : (runProg 6 (evenMask 217) (s31932,get4 s31932 0) p31932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h73 h74 h83 h85 h89 h101 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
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
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have good : Claims4 f s31932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4288,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1172 u21 21) u55 55),(R Z6587 u55 55),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2161 u10 10),(R (R Z7505 u21 21) u85 85),(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3433⟩,⟨⟨(R Z298 u66 66),Z4476,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6855 u61 61),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u111 Z2453 111),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3637⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4668,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),(R (R (R Z7114 u21 21) u55 55) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2962,(R Z7736 u54 54),Z2962,Z2962⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5241,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1860,(R (R Z7352 u61 61) u89 89),Z1860,Z1860⟩,Z3189,Z4118⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4336,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1221 32),Z6770,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u111 Z2227 111),(R Z7527 u55 55),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3463⟩,⟨⟨Z334,Z4522,Z334,Z334⟩,⟨(R u96 Z1451 96),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7651 u21 21) u61 61) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3675⟩,⟨⟨Z622,Z4730,Z622,Z622⟩,⟨(R u96 Z1643 96),(R Z7158 u54 54),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3005,(R Z7792 u55 55),Z3005,Z3005⟩,Z3884⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5800,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z7393 u55 55),Z1924,Z1924⟩,Z3252,Z4166⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4382,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z6800,Z1307,Z1307⟩,⟨(R u48 Z2255 48),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3510⟩,⟨⟨Z382,Z4570,Z382,Z382⟩,⟨Z1519,(R Z6990 u89 89),Z1519,Z1519⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7675 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3737⟩,⟨⟨(R Z666 u73 73),Z4796,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7307 u83 83),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R Z3049 u115 115),Z4012⟩,⟨⟨Z1015,(R (R Z6353 u21 21) u85 85),Z1015,Z1015⟩,⟨Z2022,(R (R Z7424 u21 21) u85 85),Z2022,Z2022⟩,Z3323,Z4212⟩⟩,⟨⟨⟨Z270,Z4432,Z270,Z270⟩,⟨Z1360,(R (R Z6822 u21 21) u85 85),Z1360,Z1360⟩,⟨(R u48 Z2359 48),(R Z7598 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3566⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4618,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2873,(R (R Z7693 u55 55) u89 89),Z2873,Z2873⟩,Z3828⟩,⟨⟨(R Z746 u47 47),Z4996,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7333 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z3104 u108 108) u128 128),Z4060⟩,⟨⟨(R Z1121 u54 54),(R (R Z6471 u21 21) u85 85),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7452 u61 61),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3375,Z4250⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4298,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R Z1196 u83 83) u85 85),(R Z6730 u61 61),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u74 Z2172 74),(R (R Z7509 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3439⟩,⟨⟨Z309,Z4484,Z309,Z309⟩,⟨(R u32 Z1419 32),(R (R Z6874 u54 54) u55 55),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2469 48),(R (R (R (R Z7638 u21 21) u54 54) u85 85) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3644⟩,⟨⟨Z565,Z4682,Z565,Z565⟩,⟨(R u96 Z1603 96),(R Z7118 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7756,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3868⟩,⟨⟨Z895,Z5383,Z895,Z895⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7366 u55 55),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R Z3207 u110 110) u128 128),Z4134⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4344,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u96 Z1236 96),Z6777,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2231,(R Z7535 u55 55),Z2231,Z2231⟩,Z3488⟩,⟨⟨(R Z347 u67 67),Z4536,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1458 96),(R Z6969 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2672,(R (R (R Z7656 u21 21) u55 55) u85 85),Z2672,Z2672⟩,Z3699⟩,⟨⟨Z634,Z4737,Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z7162 u61 61),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7827 u55 55),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3976⟩,⟨⟨Z990,Z6005,Z990,Z990⟩,⟨Z1937,(R Z7397 u61 61),Z1937,Z1937⟩,(R u111 Z3256 111),Z4176⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4390,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1314,(R (R (R Z6806 u21 21) u83 83) u85 85),Z1314,Z1314⟩,⟨(R u37 Z2304 37),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u37 Z2304 37),(R u37 Z2304 37)⟩,Z3527⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4584,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1523 32),Z7007,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2823,(R (R (R Z7679 u21 21) u54 54) u85 85),Z2823,Z2823⟩,Z3759⟩,⟨⟨Z671,Z4921,Z671,Z671⟩,⟨(R Z1759 u114 114),(R Z7316 u55 55),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3054,Z4022⟩,⟨⟨Z1030,(R Z6399 u61 61),Z1030,Z1030⟩,⟨(R u48 Z2035 48),(R (R (R Z7429 u21 21) u54 54) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3328,Z4220⟩⟩,⟨⟨⟨Z276,Z4442,Z276,Z276⟩,⟨Z1374,(R (R Z6826 u21 21) u85 85),Z1374,Z1374⟩,⟨(R u48 Z2363 48),(R (R Z7604 u61 61) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3595⟩,⟨⟨Z522,Z4634,Z522,Z522⟩,⟨(R u96 Z1561 96),(R Z7091 u55 55),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7702 u89 89),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z3832⟩,⟨⟨Z761,Z5048,Z761,Z761⟩,⟨Z1821,(R (R (R Z7338 u21 21) u54 54) u85 85),Z1821,Z1821⟩,Z3141,Z4074⟩,⟨⟨Z1138,(R (R Z6483 u21 21) u85 85),Z1138,Z1138⟩,⟨Z2112,(R Z7483 u55 55),Z2112,Z2112⟩,Z3386,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4312,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1203 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2191,(R Z7513 u89 89),Z2191,Z2191⟩,Z3447⟩,⟨⟨Z316,Z4494,Z316,Z316⟩,⟨(R u32 Z1430 32),(R Z6897 u55 55),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2520 113),(R (R (R (R Z7642 u21 21) u61 61) u85 85) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3651⟩,⟨⟨(R Z591 u10 10),Z4706,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1607 96),(R (R Z7127 u61 61) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2988,(R Z7763 u55 55),Z2988,Z2988⟩,Z3876⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5592,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u37 Z1875 37),Z7381,(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R (R (R Z3232 u47 47) u55 55) u61 61),Z4144⟩⟩,⟨⟨⟨Z187,Z4352,Z187,Z187⟩,⟨(R u96 Z1244 96),Z6786,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2235,(R Z7553 u55 55),Z2235,Z2235⟩,Z3496⟩,⟨⟨(R Z352 u67 67),Z4550,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1478,(R (R Z6973 u21 21) u85 85),Z1478,Z1478⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7667 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3706⟩,⟨⟨(R Z644 u9 9),Z4745,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7168 u55 55),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3026,(R (R Z7839 u55 55) u61 61),Z3026,Z3026⟩,Z3984⟩,⟨⟨Z996,(R (R Z6121 u21 21) u85 85),Z996,Z996⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z7411 u21 21) u83 83) u85 85),(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4190⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4404,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1330 u10 10),(R Z6812 u83 83),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u111 Z2334 111),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3540⟩,⟨⟨(R u74 Z497 74),Z4594,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1533 32),(R (R Z7027 u54 54) u55 55),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7683 u21 21) u55 55) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3763⟩,⟨⟨(R Z697 u10 10),Z4929,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1765,(R (R Z7321 u83 83) u89 89),Z1765,Z1765⟩,Z3080,Z4042⟩,⟨⟨(R Z1036 u83 83),(R (R (R Z6451 u21 21) u85 85) u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2044 48),(R (R (R Z7433 u21 21) u61 61) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3337,Z4230⟩⟩,⟨⟨⟨Z283,Z4452,Z283,Z283⟩,⟨Z1380,(R Z6830 u89 89),Z1380,Z1380⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7620 u83 83),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3615⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4646,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z7097 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2927 113),(R (R Z7719 u55 55) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3848⟩,⟨⟨(R u111 Z765 111),Z5116,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1828,(R (R (R Z7342 u21 21) u61 61) u85 85),Z1828,Z1828⟩,(R Z3155 u117 117),Z4086⟩,⟨⟨(R Z1142 u85 85),(R Z6499 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2135 u73 73),(R Z7492 u83 83),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3397,Z4270⟩⟩⟩,⟨⟨⟨⟨Z158,Z4326,Z158,Z158⟩,⟨(R u32 Z1215 32),Z6765,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2209,(R Z7519 u89 89),Z2209,Z2209⟩,Z3455⟩,⟨⟨(R Z323 u3 3),Z4506,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1444 96),Z6943,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2646,(R (R (R Z7647 u21 21) u54 54) u85 85),Z2646,Z2646⟩,Z3663⟩,⟨⟨(R u74 Z605 74),Z4716,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1632 32),Z7134,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2996 u114 114),(R Z7786 u61 61),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3880⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5627,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u53 (R u37 Z1885 37) 53),(R Z7387 u61 61),(R u53 (R u37 Z1885 37) 53),(R u53 (R u37 Z1885 37) 53)⟩,Z3248,Z4156⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4368,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1255,(R (R Z6794 u21 21) u85 85),Z1255,Z1255⟩,⟨(R u48 Z2248 48),(R Z7562 u55 55),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3503⟩,⟨⟨Z377,Z4562,Z377,Z377⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z6978 u21 21) u55 55) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2775,(R (R Z7671 u21 21) u85 85),Z2775,Z2775⟩,Z3719⟩,⟨⟨Z653,Z4758,Z653,Z653⟩,⟨Z1725,(R (R Z7295 u21 21) u85 85),Z1725,Z1725⟩,⟨Z3041,(R (R Z7850 u55 55) u61 61),Z3041,Z3041⟩,Z3998⟩,⟨⟨Z1005,(R (R Z6245 u21 21) u85 85),Z1005,Z1005⟩,⟨(R u37 Z1990 37),(R (R Z7419 u55 55) u83 83),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3318,Z4202⟩⟩,⟨⟨⟨Z262,Z4418,Z262,Z262⟩,⟨(R u74 Z1350 74),(R (R Z6817 u61 61) u83 83),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2349 48),(R (R Z7582 u83 83) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3559⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4604,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z7064 u55 55),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2865 u55 55),(R (R (R Z7687 u21 21) u61 61) u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3799⟩,⟨⟨(R u74 Z714 74),Z4960,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7328 u55 55) u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z3099 u108 108) u128 128),Z4052⟩,⟨⟨(R Z1040 u83 83),(R (R Z6459 u21 21) u85 85),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u48 Z2050 48),(R (R Z7440 u55 55) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3355,Z4238⟩⟩,⟨⟨⟨Z293,Z4466,Z293,Z293⟩,⟨(R (R Z1407 u83 83) u89 89),Z6842,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R (R Z7629 u55 55) u61 61) u83 83),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3619⟩,⟨⟨Z545,Z4656,Z545,Z545⟩,⟨(R u32 Z1579 32),(R (R Z7109 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2942 u89 89),(R (R (R Z7729 u55 55) u61 61) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3855⟩,⟨⟨(R Z771 u80 80),Z5163,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1843,(R Z7347 u89 89),Z1843,Z1843⟩,(R (R Z3179 u54 54) u61 61),Z4102⟩,⟨⟨(R Z1146 u85 85),Z6561,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2141,(R (R Z7500 u61 61) u83 83),Z2141,Z2141⟩,Z3427,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4290,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1184,(R Z6718 u83 83),Z1184,Z1184⟩,⟨(R Z2162 u10 10),(R (R Z7506 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3434⟩,⟨⟨(R Z299 u66 66),Z4478,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1413,(R Z6870 u55 55),Z1413,Z1413⟩,⟨(R u48 Z2461 48),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3639⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4670,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1600 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2965,(R Z7753 u61 61),Z2965,Z2965⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5242,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7353,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3191,Z4122⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4338,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1229 96),Z6773,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2228 111),Z7529,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3464⟩,⟨⟨Z335,Z4526,Z335,Z335⟩,⟨(R u96 Z1452 96),(R Z6961 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7653 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3680⟩,⟨⟨Z628,Z4732,Z628,Z628⟩,⟨(R u96 Z1644 96),(R Z7159 u55 55),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3006,Z7794,Z3006,Z3006⟩,Z3885⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5973,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u37 Z1925 37),(R (R Z7394 u55 55) u61 61),(R u37 Z1925 37),(R u37 Z1925 37)⟩,(R u111 Z3253 111),Z4168⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4384,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1309,(R Z6802 u55 55),Z1309,Z1309⟩,⟨(R u48 Z2260 48),(R (R (R Z7568 u21 21) u83 83) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3512⟩,⟨⟨Z385,Z4574,Z385,Z385⟩,⟨(R u32 Z1520 32),(R Z7000 u61 61),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7676 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3741⟩,⟨⟨(R Z667 u73 73),Z4904,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7308 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R Z3050 u115 115),Z4014⟩,⟨⟨Z1027,(R (R Z6355 u21 21) u85 85),Z1027,Z1027⟩,⟨(R u111 Z2023 111),(R (R Z7425 u21 21) u85 85),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3325,Z4214⟩⟩,⟨⟨⟨Z272,Z4434,Z272,Z272⟩,⟨Z1362,(R (R Z6823 u21 21) u85 85),Z1362,Z1362⟩,⟨(R u48 Z2360 48),(R (R Z7600 u54 54) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3572⟩,⟨⟨Z512,Z4624,Z512,Z512⟩,⟨(R u96 Z1558 96),(R (R Z7083 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2879,(R Z7698 u89 89),Z2879,Z2879⟩,Z3829⟩,⟨⟨(R Z747 u47 47),Z4999,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1818,(R (R Z7334 u21 21) u85 85),Z1818,Z1818⟩,Z3132,Z4062⟩,⟨⟨Z1133,(R (R (R Z6473 u21 21) u54 54) u85 85),Z1133,Z1133⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7458,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3378,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4302,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z6732,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u74 Z2182 74),(R (R Z7510 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3443⟩,⟨⟨Z310,Z4486,Z310,Z310⟩,⟨(R u32 Z1424 32),(R Z6878 u55 55),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R (R (R Z7639 u21 21) u55 55) u85 85) u89 89),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3645⟩,⟨⟨(R Z586 u10 10),Z4686,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1604 96),(R Z7122 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2973,(R (R Z7759 u54 54) u55 55),Z2973,Z2973⟩,Z3873⟩,⟨⟨Z897,Z5385,Z897,Z897⟩,⟨(R (R Z1870 u104 104) u108 108),Z7368,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z3208 u110 110) u128 128),Z4136⟩⟩,⟨⟨⟨Z184,Z4346,Z184,Z184⟩,⟨(R u96 Z1238 96),(R Z6778 u61 61),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2232 111),(R Z7538 u61 61),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3489⟩,⟨⟨(R Z348 u67 67),Z4538,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1463,(R (R Z6970 u61 61) u83 83),Z1463,Z1463⟩,⟨Z2673,(R (R Z7657 u21 21) u85 85),Z2673,Z2673⟩,Z3701⟩,⟨⟨Z638,Z4738,Z638,Z638⟩,⟨(R u96 Z1652 96),(R (R Z7163 u54 54) u55 55),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7835 u54 54),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3978⟩,⟨⟨Z992,Z6039,Z992,Z992⟩,⟨(R Z1950 u54 54),(R (R Z7399 u21 21) u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u111 Z3257 111),Z4178⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4394,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1316,(R (R Z6807 u83 83) u89 89),Z1316,Z1316⟩,⟨(R u37 Z2313 37),(R (R (R (R Z7573 u21 21) u54 54) u83 83) u85 85),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3528⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4586,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1530 32),(R Z7008 u61 61),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7680 u21 21) u54 54) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3760⟩,⟨⟨(R Z692 u10 10),Z4922,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7318,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3075,Z4026⟩,⟨⟨Z1031,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1031,Z1031⟩,⟨(R u48 Z2038 48),(R (R (R Z7430 u21 21) u55 55) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3331,Z4222⟩⟩,⟨⟨⟨Z277,Z4444,Z277,Z277⟩,⟨Z1375,(R (R Z6827 u21 21) u85 85),Z1375,Z1375⟩,⟨(R u48 Z2364 48),(R Z7616 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3596⟩,⟨⟨Z531,Z4638,Z531,Z531⟩,⟨Z1572,(R Z7094 u61 61),Z1572,Z1572⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7703 u89 89),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z3842⟩,⟨⟨Z762,Z5060,Z762,Z762⟩,⟨Z1822,(R (R (R Z7339 u21 21) u55 55) u85 85),Z1822,Z1822⟩,Z3147,Z4078⟩,⟨⟨Z1139,(R (R Z6485 u21 21) u85 85),Z1139,Z1139⟩,⟨(R Z2131 u73 73),(R (R (R Z7489 u21 21) u83 83) u85 85),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3392,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4314,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1206 32),(R Z6737 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2203,(R Z7515 u89 89),Z2203,Z2203⟩,Z3451⟩,⟨⟨Z320,Z4496,Z320,Z320⟩,⟨(R u32 Z1431 32),(R (R Z6920 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R Z7643 u21 21) u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3654⟩,⟨⟨(R u74 Z593 74),Z4708,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1608 96),Z7131,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2991,Z7766,Z2991,Z2991⟩,Z3877⟩,⟨⟨Z920,Z5603,Z920,Z920⟩,⟨(R u53 (R u37 Z1879 37) 53),(R Z7382 u61 61),(R u53 (R u37 Z1879 37) 53),(R u53 (R u37 Z1879 37) 53)⟩,(R (R Z3234 u47 47) u61 61),Z4146⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4354,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),(R Z6789 u55 55),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2239 u108 108),Z7555,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3498⟩,⟨⟨Z353,Z4554,Z353,Z353⟩,⟨(R (R Z1490 u21 21) u61 61),(R (R Z6975 u21 21) u85 85),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z7668 u21 21) u54 54) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3708⟩,⟨⟨Z646,Z4746,Z646,Z646⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7171 u61 61),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3031,(R Z7841 u61 61),Z3031,Z3031⟩,Z3986⟩,⟨⟨Z997,(R (R Z6123 u21 21) u85 85),Z997,Z997⟩,⟨(R (R (R Z1974 u101 101) u104 104) u110 110),(R (R Z7412 u83 83) u89 89),(R (R (R Z1974 u101 101) u104 104) u110 110),(R (R (R Z1974 u101 101) u104 104) u110 110)⟩,(R u48 (R u32 Z3283 32) 48),Z4194⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4406,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R Z1333 u10 10),(R (R Z6814 u55 55) u83 83),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u111 Z2337 111),(R (R (R (R Z7577 u21 21) u61 61) u83 83) u85 85),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3553⟩,⟨⟨(R u74 Z498 74),Z4598,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1534 32),Z7034,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2840,(R (R (R (R Z7684 u21 21) u55 55) u61 61) u85 85),Z2840,Z2840⟩,Z3764⟩,⟨⟨(R u74 Z702 74),Z4931,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1770,(R Z7323 u83 83),Z1770,Z1770⟩,Z3082,Z4044⟩,⟨⟨(R Z1037 u83 83),(R (R Z6453 u21 21) u85 85),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2045 48),(R Z7434 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3339,Z4232⟩⟩,⟨⟨⟨Z287,Z4454,Z287,Z287⟩,⟨Z1385,(R Z6833 u89 89),Z1385,Z1385⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R (R Z7626 u54 54) u61 61) u83 83),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3616⟩,⟨⟨(R Z537 u3 3),Z4650,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1576 32),(R (R Z7103 u55 55) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2930 113),(R (R Z7722 u61 61) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3849⟩,⟨⟨(R u111 Z766 111),Z5122,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1830,(R Z7343 u89 89),Z1830,Z1830⟩,(R Z3156 u117 117),Z4090⟩,⟨⟨(R Z1143 u85 85),Z6533,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2136,(R Z7494 u83 83),Z2136,Z2136⟩,Z3422,Z4272⟩⟩⟩,⟨⟨⟨⟨Z159,Z4330,Z159,Z159⟩,⟨(R u32 Z1216 32),(R Z6766 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2212 u47 47),(R (R Z7521 u61 61) u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3456⟩,⟨⟨(R Z326 u3 3),Z4510,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1445 96),(R (R Z6947 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2647,(R (R (R Z7648 u21 21) u55 55) u85 85),Z2647,Z2647⟩,Z3665⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4718,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1636 32),Z7138,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2997 u114 114),(R Z7789 u54 54),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3881⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5666,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u53 (R u37 Z1887 37) 53),(R (R Z7388 u54 54) u55 55),(R u53 (R u37 Z1887 37) 53),(R u53 (R u37 Z1887 37) 53)⟩,(R u111 Z3249 111),Z4158⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4370,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6795 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R (R Z7563 u55 55) u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3505⟩,⟨⟨Z378,Z4564,Z378,Z378⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6979 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2776,(R (R (R Z7672 u21 21) u61 61) u85 85),Z2776,Z2776⟩,Z3721⟩,⟨⟨Z654,Z4760,Z654,Z654⟩,⟨Z1727,(R Z7296 u89 89),Z1727,Z1727⟩,⟨Z3044,(R (R Z7851 u55 55) u61 61),Z3044,Z3044⟩,Z4002⟩,⟨⟨Z1008,Z6287,Z1008,Z1008⟩,⟨(R (R Z2002 u47 47) u55 55),(R Z7421 u83 83),(R (R Z2002 u47 47) u55 55),(R (R Z2002 u47 47) u55 55)⟩,Z3319,Z4204⟩⟩,⟨⟨⟨Z263,Z4422,Z263,Z263⟩,⟨(R u74 Z1352 74),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2350 48),(R (R (R Z7584 u55 55) u83 83) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3560⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4606,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),Z7066,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2866 u54 54),(R Z7688 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3800⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4971,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7329 u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z3100 u128 128),Z4054⟩,⟨⟨Z1095,(R (R Z6465 u21 21) u85 85),Z1095,Z1095⟩,⟨Z2083,(R Z7441 u89 89),Z2083,Z2083⟩,Z3357,Z4242⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4468,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6847 u61 61),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7630 u83 83),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3620⟩,⟨⟨Z548,Z4658,Z548,Z548⟩,⟨(R u32 Z1580 32),(R (R Z7111 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2946,(R Z7730 u89 89),Z2946,Z2946⟩,Z3856⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5176,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1847,(R (R Z7349 u55 55) u89 89),Z1847,Z1847⟩,(R Z3181 u61 61),Z4106⟩,⟨⟨Z1148,Z6579,Z1148,Z1148⟩,⟨Z2142,(R (R (R Z7501 u21 21) u85 85) u89 89),Z2142,Z2142⟩,Z3428,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4294,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,(R (R Z6719 u21 21) u85 85),Z1194,Z1194⟩,⟨Z2170,(R (R (R Z7507 u21 21) u54 54) u85 85),Z2170,Z2170⟩,Z3436⟩,⟨⟨Z300,Z4480,Z300,Z300⟩,⟨(R u32 Z1414 32),Z6871,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2464 48),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3641⟩,⟨⟨(R Z563 u67 67),Z4674,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7754 u54 54),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3863⟩,⟨⟨Z883,Z5248,Z883,Z883⟩,⟨(R (R Z1866 u104 104) u108 108),Z7360,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3193,Z4124⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4340,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1232 96),(R Z6775 u55 55),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2229,Z7533,Z2229,Z2229⟩,Z3465⟩,⟨⟨Z336,Z4530,Z336,Z336⟩,⟨(R u96 Z1456 96),(R Z6962 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7654 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3684⟩,⟨⟨Z632,Z4733,Z632,Z632⟩,⟨(R u96 Z1645 96),Z7160,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z3009,(R Z7795 u61 61),Z3009,Z3009⟩,Z3886⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5977 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u37 Z1929 37),Z7395,(R u37 Z1929 37),(R u37 Z1929 37)⟩,(R u111 Z3254 111),Z4170⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4386,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1311,Z6804,Z1311,Z1311⟩,⟨(R u48 Z2261 48),(R (R (R Z7569 u21 21) u83 83) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3514⟩,⟨⟨Z391,Z4578,Z391,Z391⟩,⟨(R u32 Z1521 32),(R Z7004 u54 54),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z7677 u21 21) u61 61) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3756⟩,⟨⟨(R Z669 u73 73),Z4911,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7309 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z3051 u115 115),Z4016⟩,⟨⟨Z1028,(R Z6357 u89 89),Z1028,Z1028⟩,⟨(R (R Z2026 u101 101) u104 104),(R (R Z7427 u21 21) u85 85),(R (R Z2026 u101 101) u104 104),(R (R Z2026 u101 101) u104 104)⟩,Z3326,Z4216⟩⟩,⟨⟨⟨Z273,Z4436,Z273,Z273⟩,⟨Z1368,(R (R (R Z6824 u21 21) u54 54) u85 85),Z1368,Z1368⟩,⟨(R u48 Z2361 48),(R (R Z7601 u55 55) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3589⟩,⟨⟨Z518,Z4626,Z518,Z518⟩,⟨(R u96 Z1559 96),Z7085,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7699 u89 89),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z3830⟩,⟨⟨(R Z748 u47 47),Z5030,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1819,(R (R Z7336 u21 21) u85 85),Z1819,Z1819⟩,Z3134,Z4066⟩,⟨⟨Z1134,(R (R (R Z6477 u21 21) u55 55) u85 85),Z1134,Z1134⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7460 u61 61),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3384,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z6734,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R (R Z7511 u21 21) u61 61) u85 85),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3445⟩,⟨⟨Z314,Z4490,Z314,Z314⟩,⟨(R u32 Z1425 32),(R Z6882 u61 61),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2518 113),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3647⟩,⟨⟨(R Z588 u10 10),Z4688,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1605 96),(R (R Z7124 u55 55) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2984,(R Z7761 u54 54),Z2984,Z2984⟩,Z3874⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5398,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u37 Z1873 37),(R Z7369 u61 61),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R (R Z3210 u110 110) u128 128),Z4138⟩⟩,⟨⟨⟨Z185,Z4348,Z185,Z185⟩,⟨(R u96 Z1241 96),(R (R Z6781 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u111 Z2233 111),(R Z7548 u55 55),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3493⟩,⟨⟨(R Z349 u67 67),Z4542,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1466,Z1466⟩,⟨Z2674,(R (R Z7658 u21 21) u85 85),Z2674,Z2674⟩,Z3703⟩,⟨⟨(R Z640 u9 9),Z4743,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7164 u54 54),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7837 u55 55),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3980⟩,⟨⟨Z993,(R (R Z6053 u21 21) u85 85),Z993,Z993⟩,⟨Z1969,Z7404,Z1969,Z1969⟩,(R Z3259 u128 128),Z4182⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4398,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1328 u10 10),(R Z6808 u83 83),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R (R (R Z7574 u21 21) u55 55) u83 83) u85 85),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3531⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4588,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1531 32),(R Z7022 u54 54),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R (R Z7681 u21 21) u54 54) u61 61) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3761⟩,⟨⟨(R Z694 u10 10),Z4923,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7319 u61 61),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3077,Z4030⟩,⟨⟨Z1034,(R Z6425 u83 83),Z1034,Z1034⟩,⟨(R u48 Z2039 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3333,Z4226⟩⟩,⟨⟨⟨Z281,Z4446,Z281,Z281⟩,⟨Z1376,(R (R (R Z6828 u21 21) u61 61) u85 85),Z1376,Z1376⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7617 u61 61) u83 83),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3613⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4642,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2921 113),(R (R Z7704 u61 61) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3843⟩,⟨⟨(R u111 Z763 111),Z5070,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1825,(R (R Z7340 u21 21) u85 85),Z1825,Z1825⟩,(R Z3152 u117 117),Z4080⟩,⟨⟨Z1140,(R (R (R Z6489 u21 21) u61 61) u85 85),Z1140,Z1140⟩,⟨(R Z2133 u73 73),(R (R Z7490 u83 83) u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3394,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1210 32),(R Z6744 u55 55),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2204,(R Z7516 u89 89),Z2204,Z2204⟩,Z3452⟩,⟨⟨(R Z321 u3 3),Z4498,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1432 32),Z6930,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2628,(R (R Z7645 u21 21) u85 85),Z2628,Z2628⟩,Z3656⟩,⟨⟨(R u74 Z594 74),Z4710,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1629 32),(R Z7132 u54 54),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2993 u114 114),(R Z7781 u61 61),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3878⟩,⟨⟨(R Z931 u114 114),Z5609,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u37 Z1880 37),(R Z7384 u55 55),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R (R Z3235 u47 47) u55 55) u61 61),Z4150⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4358,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z6790,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2243 48),(R Z7556 u61 61),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3500⟩,⟨⟨Z354,Z4556,Z354,Z354⟩,⟨Z1502,(R (R Z6976 u21 21) u85 85),Z1502,Z1502⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R (R Z7669 u21 21) u55 55) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3710⟩,⟨⟨Z647,Z4748,Z647,Z647⟩,⟨Z1712,(R Z7172 u61 61),Z1712,Z1712⟩,⟨Z3032,(R Z7842 u61 61),Z3032,Z3032⟩,Z3990⟩,⟨⟨Z998,Z6135,Z998,Z998⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7416 u83 83),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u48 (R u32 Z3284 32) 48),Z4196⟩⟩,⟨⟨⟨Z247,Z4410,Z247,Z247⟩,⟨(R u74 Z1347 74),(R Z6815 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2340,(R (R Z7578 u83 83) u89 89),Z2340,Z2340⟩,Z3555⟩,⟨⟨(R u74 Z501 74),Z4600,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1535 32),(R Z7055 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2862 u54 54) u55 55),(R (R Z7685 u21 21) u85 85),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,Z3793⟩,⟨⟨(R u74 Z703 74),Z4934,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7325 u83 83),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3087,Z4046⟩,⟨⟨(R Z1038 u83 83),(R (R Z6455 u21 21) u85 85),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u48 Z2047 48),(R Z7437 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3351,Z4234⟩⟩,⟨⟨⟨Z288,Z4458,Z288,Z288⟩,⟨Z1396,(R (R Z6835 u55 55) u89 89),Z1396,Z1396⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7627 u55 55) u83 83),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3617⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4652,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2933 113),(R (R Z7727 u55 55) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3852⟩,⟨⟨Z767,Z5132,Z767,Z767⟩,⟨Z1834,(R Z7344 u89 89),Z1834,Z1834⟩,(R Z3157 u117 117),Z4094⟩,⟨⟨(R Z1144 u85 85),Z6535,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2138,(R (R Z7497 u55 55) u83 83),Z2138,Z2138⟩,Z3424,Z4274⟩⟩⟩,⟨⟨⟨⟨Z160,Z4332,Z160,Z160⟩,⟨(R u32 Z1218 32),(R (R Z6767 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2214 u47 47),Z7522,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3460⟩,⟨⟨Z328,Z4514,Z328,Z328⟩,⟨(R u96 Z1446 96),(R Z6954 u54 54),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2648,(R (R Z7649 u21 21) u85 85),Z2648,Z2648⟩,Z3670⟩,⟨⟨Z618,Z4722,Z618,Z618⟩,⟨(R u32 Z1639 32),(R Z7154 u55 55),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2998 u114 114),(R (R Z7790 u54 54) u61 61),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3882⟩,⟨⟨Z941,Z5695,Z941,Z941⟩,⟨(R u53 (R u37 Z1891 37) 53),(R (R Z7391 u54 54) u61 61),(R u53 (R u37 Z1891 37) 53),(R u53 (R u37 Z1891 37) 53)⟩,Z3250,Z4160⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4374,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6796,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2253 48),(R Z7565 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3506⟩,⟨⟨Z379,Z4566,Z379,Z379⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6980 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2780,(R (R (R Z7673 u21 21) u54 54) u85 85),Z2780,Z2780⟩,Z3733⟩,⟨⟨Z660,Z4768,Z660,Z660⟩,⟨Z1730,Z7298,Z1730,Z1730⟩,(R Z3046 u115 115),Z4006⟩,⟨⟨Z1011,(R (R Z6301 u21 21) u85 85),Z1011,Z1011⟩,⟨(R u111 Z2020 111),(R (R Z7422 u61 61) u83 83),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3320,Z4206⟩⟩,⟨⟨⟨Z267,Z4426,Z267,Z267⟩,⟨(R u74 Z1353 74),(R (R Z6819 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2351 48),(R (R Z7585 u83 83) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3561⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4614,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1549 96),(R Z7067 u61 61),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2867,(R Z7690 u89 89),Z2867,Z2867⟩,Z3823⟩,⟨⟨Z724,Z4979,Z724,Z724⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7330 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z3101 u108 108) u128 128),Z4056⟩,⟨⟨Z1107,(R (R Z6467 u21 21) u85 85),Z1107,Z1107⟩,⟨Z2084,(R Z7442 u89 89),Z2084,Z2084⟩,Z3359,Z4246⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4470,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1409 u89 89),(R Z6851 u54 54),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7631 u61 61) u83 83),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3632⟩,⟨⟨Z557,Z4662,Z557,Z557⟩,⟨(R u32 Z1581 32),(R (R Z7112 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2958,(R (R Z7731 u61 61) u89 89),Z2958,Z2958⟩,Z3857⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5235,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1848,(R Z7350 u89 89),Z1848,Z1848⟩,(R (R Z3182 u54 54) u61 61),Z4110⟩,⟨⟨Z1154,(R Z6583 u54 54),Z1154,Z1154⟩,⟨Z2144,(R (R Z7502 u21 21) u85 85),Z2144,Z2144⟩,Z3430,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4296,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z6726 u54 54),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u74 Z2171 74),(R (R (R Z7508 u21 21) u55 55) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3437⟩,⟨⟨Z308,Z4482,Z308,Z308⟩,⟨(R u32 Z1418 32),Z6872,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2465 48),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3642⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4678,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1602 96),(R (R (R Z7117 u21 21) u61 61) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7755 u55 55),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3866⟩,⟨⟨Z894,Z5271,Z894,Z894⟩,⟨(R Z1867 u104 104),Z7364,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3202,Z4130⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4342,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1235 96),Z6776,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2230,(R Z7534 u54 54),Z2230,Z2230⟩,Z3467⟩,⟨⟨Z346,Z4534,Z346,Z346⟩,⟨(R u96 Z1457 96),(R (R Z6966 u54 54) u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2671,(R (R (R Z7655 u21 21) u54 54) u85 85),Z2671,Z2671⟩,Z3697⟩,⟨⟨Z633,Z4734,Z633,Z633⟩,⟨(R u96 Z1648 96),Z7161,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3018,(R (R Z7823 u54 54) u55 55),Z3018,Z3018⟩,Z3974⟩,⟨⟨Z989,(R (R Z5981 u21 21) u85 85),Z989,Z989⟩,⟨(R u37 Z1931 37),(R Z7396 u61 61),(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z3255,Z4174⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4388,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1312,(R Z6805 u61 61),Z1312,Z1312⟩,⟨Z2295,(R (R (R Z7571 u21 21) u83 83) u85 85),Z2295,Z2295⟩,Z3515⟩,⟨⟨(R Z400 u80 80),Z4582,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1522 32),Z7006,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2822,(R (R (R (R Z7678 u21 21) u54 54) u55 55) u85 85),Z2822,Z2822⟩,Z3758⟩,⟨⟨(R Z670 u73 73),Z4913,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1749,Z7311,Z1749,Z1749⟩,Z3052,Z4018⟩,⟨⟨Z1029,(R Z6359 u89 89),Z1029,Z1029⟩,⟨(R u48 Z2032 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3327,Z4218⟩⟩,⟨⟨⟨Z275,Z4438,Z275,Z275⟩,⟨Z1371,(R (R (R Z6825 u21 21) u55 55) u85 85),Z1371,Z1371⟩,⟨(R u48 Z2362 48),(R Z7603 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3594⟩,⟨⟨Z519,Z4630,Z519,Z519⟩,⟨(R u96 Z1560 96),Z7088,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7701 u55 55) u89 89),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z3831⟩,⟨⟨(R Z749 u47 47),Z5044,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1820,(R (R Z7337 u21 21) u85 85),Z1820,Z1820⟩,Z3135,Z4070⟩,⟨⟨Z1137,(R (R Z6481 u21 21) u85 85),Z1137,Z1137⟩,⟨Z2110,Z7471,Z2110,Z2110⟩,Z3385,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,(R Z6735 u83 83),Z1201,Z1201⟩,⟨Z2189,(R Z7512 u89 89),Z2189,Z2189⟩,Z3446⟩,⟨⟨Z315,Z4492,Z315,Z315⟩,⟨(R u32 Z1426 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2519 113),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3649⟩,⟨⟨Z590,Z4690,Z590,Z590⟩,⟨(R u96 Z1606 96),(R Z7126 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2985,(R (R Z7762 u54 54) u61 61),Z2985,Z2985⟩,Z3875⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5511,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u53 (R u37 Z1874 37) 53),(R Z7379 u55 55),(R u53 (R u37 Z1874 37) 53),(R u53 (R u37 Z1874 37) 53)⟩,Z3211,Z4142⟩⟩,⟨⟨⟨Z186,Z4350,Z186,Z186⟩,⟨(R u96 Z1242 96),(R Z6782 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u111 Z2234 111),(R Z7551 u61 61),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3495⟩,⟨⟨(R Z351 u67 67),Z4546,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1472,(R (R Z6972 u21 21) u85 85),Z1472,Z1472⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z7659 u21 21) u61 61) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3704⟩,⟨⟨(R Z643 u9 9),Z4744,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7167 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7838 u55 55),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3982⟩,⟨⟨Z995,(R (R Z6055 u21 21) u85 85),Z995,Z995⟩,⟨(R (R (R Z1971 u101 101) u104 104) u110 110),(R Z7410 u61 61),(R (R (R Z1971 u101 101) u104 104) u110 110),(R (R (R Z1971 u101 101) u104 104) u110 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4186⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4402,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1329,(R Z6809 u83 83),Z1329,Z1329⟩,⟨(R u111 Z2333 111),(R (R (R Z7575 u21 21) u83 83) u85 85),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3536⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4590,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1532 32),Z7025,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7682 u21 21) u55 55) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3762⟩,⟨⟨Z695,Z4924,Z695,Z695⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R (R Z7320 u21 21) u83 83) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3078,Z4034⟩,⟨⟨Z1035,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1035,Z1035⟩,⟨(R u48 Z2041 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3335,Z4228⟩⟩,⟨⟨⟨Z282,Z4450,Z282,Z282⟩,⟨Z1377,(R Z6829 u89 89),Z1377,Z1377⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7619 u55 55) u83 83),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3614⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4644,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2924 113),(R Z7716 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3847⟩,⟨⟨Z764,Z5071,Z764,Z764⟩,⟨Z1826,(R (R Z7341 u21 21) u85 85),Z1826,Z1826⟩,(R Z3153 u117 117),Z4082⟩,⟨⟨Z1141,(R (R (R Z6491 u21 21) u61 61) u85 85),Z1141,Z1141⟩,⟨(R Z2134 u73 73),(R Z7491 u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3395,Z4268⟩⟩⟩,⟨⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨(R u32 Z1212 32),Z6745,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2205,(R (R Z7518 u55 55) u89 89),Z2205,Z2205⟩,Z3454⟩,⟨⟨(R Z322 u3 3),Z4502,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1440 96),(R (R Z6934 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2645,(R (R Z7646 u21 21) u85 85),Z2645,Z2645⟩,Z3660⟩,⟨⟨Z599,Z4714,Z599,Z599⟩,⟨(R u32 Z1630 32),(R Z7133 u55 55),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2994 u114 114),(R Z7783 u55 55),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3879⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5611,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u53 (R u37 Z1881 37) 53),Z7386,(R u53 (R u37 Z1881 37) 53),(R u53 (R u37 Z1881 37) 53)⟩,(R (R Z3236 u47 47) u55 55),Z4154⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4366,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1250,(R Z6793 u83 83),Z1250,Z1250⟩,⟨(R u48 Z2247 48),(R Z7561 u55 55),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3501⟩,⟨⟨Z374,Z4558,Z374,Z374⟩,⟨Z1508,(R (R (R Z6977 u21 21) u54 54) u85 85),Z1508,Z1508⟩,⟨Z2774,(R (R Z7670 u21 21) u85 85),Z2774,Z2774⟩,Z3716⟩,⟨⟨Z648,Z4751,Z648,Z648⟩,⟨Z1723,(R Z7294 u83 83),Z1723,Z1723⟩,⟨Z3035,(R Z7849 u55 55),Z3035,Z3035⟩,Z3994⟩,⟨⟨Z999,Z6163,Z999,Z999⟩,⟨Z1977,(R (R Z7418 u54 54) u83 83),Z1977,Z1977⟩,Z3317,Z4198⟩⟩,⟨⟨⟨Z261,Z4414,Z261,Z261⟩,⟨(R u74 Z1349 74),(R Z6816 u83 83),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2346 u101 101) u110 110),(R (R Z7579 u83 83) u89 89),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,Z3557⟩,⟨⟨(R u74 Z504 74),Z4602,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1546 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R (R Z7686 u21 21) u61 61) u85 85),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3794⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7326 u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3093,Z4050⟩,⟨⟨(R Z1039 u83 83),(R (R Z6457 u21 21) u85 85),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u48 Z2048 48),(R Z7438 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3352,Z4236⟩⟩,⟨⟨⟨Z289,Z4462,Z289,Z289⟩,⟨Z1405,(R Z6837 u89 89),Z1405,Z1405⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7628 u55 55) u83 83),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3618⟩,⟨⟨Z544,Z4654,Z544,Z544⟩,⟨(R u32 Z1578 32),(R (R Z7108 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2936 113),(R (R Z7728 u55 55) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3854⟩,⟨⟨(R u111 Z768 111),Z5158,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1840,(R Z7346 u89 89),Z1840,Z1840⟩,Z3158,Z4098⟩,⟨⟨(R Z1145 u85 85),(R Z6549 u54 54),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2139,(R Z7499 u83 83),Z2139,Z2139⟩,Z3425,Z4276⟩⟩⟩,⟨⟨⟨⟨Z161,Z4334,Z161,Z161⟩,⟨(R u32 Z1219 32),(R Z6768 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2226 111),Z7525,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3462⟩,⟨⟨Z330,Z4516,Z330,Z330⟩,⟨(R u96 Z1450 96),Z6957,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7650 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3672⟩,⟨⟨Z621,Z4726,Z621,Z621⟩,⟨(R u32 Z1642 32),Z7156,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2999,(R Z7791 u55 55),Z2999,Z2999⟩,Z3883⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5777,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z7392 u55 55),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,(R u111 Z3251 111),Z4162⟩⟩,⟨⟨⟨Z194,Z4378,Z194,Z194⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6797,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2254 48),(R Z7566 u61 61),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3509⟩,⟨⟨Z380,Z4568,Z380,Z380⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z6981 u21 21) u61 61) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7674 u21 21) u55 55) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3735⟩,⟨⟨(R Z665 u73 73),Z4772,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7305,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R Z3047 u115 115),Z4010⟩,⟨⟨Z1014,(R Z6349 u83 83),Z1014,Z1014⟩,⟨(R u111 Z2021 111),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3321,Z4210⟩⟩,⟨⟨⟨Z269,Z4430,Z269,Z269⟩,⟨(R Z1355 u89 89),(R (R Z6820 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2352 48),(R Z7591 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3564⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4616,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z7069 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2870,(R Z7691 u89 89),Z2870,Z2870⟩,Z3826⟩,⟨⟨Z735,Z4985,Z735,Z735⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z3103 u108 108) u128 128),Z4058⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R Z6469 u21 21) u85 85),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7443 u61 61) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3372,Z4248⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4474,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6853,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7632 u61 61) u83 83),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3633⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4666,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),(R (R (R Z7113 u21 21) u54 54) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2959,(R (R Z7732 u61 61) u89 89),Z2959,Z2959⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5236,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1854,(R Z7351 u89 89),Z1854,Z1854⟩,(R Z3184 u54 54),Z4114⟩,⟨⟨Z1165,(R Z6585 u55 55),Z1165,Z1165⟩,⟨(R Z2159 u10 10),(R (R Z7503 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3432,Z4286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31932 ok31932)
