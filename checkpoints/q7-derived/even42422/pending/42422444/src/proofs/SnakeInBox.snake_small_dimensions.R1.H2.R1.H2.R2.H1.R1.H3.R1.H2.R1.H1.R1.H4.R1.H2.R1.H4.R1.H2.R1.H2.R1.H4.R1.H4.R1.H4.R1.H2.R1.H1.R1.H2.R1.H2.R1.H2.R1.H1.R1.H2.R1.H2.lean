import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s40175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 945853783786012714) (lf 57349)) (node (lf 4094009387) (lf 9371765730346996776988) (lf 4094009387) (lf 4094009387)) (node (lf 12175256455500821782538) (lf 141297177133076) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1827037) (lf 9002686725987477143566) (lf 1827037) (lf 1827037))) (node (node (lf 1946296331) (lf 3375433) (lf 9076743938051301589042) (lf 1946296331)) (node (lf 134702322573461) (lf 9371765739143089799212) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 141303619682346) (lf 5436416017) (lf 5436416017)) (node (lf 17114734827) (lf 9224480000436622770190) (lf 17114734827) (lf 17114734827))) (node (node (lf 117108525703317) (lf 3244411) (lf 9076861044835752968266) (lf 117108525703317)) (node (lf 4094074925) (lf 9371909859828724056118) (lf 4094074925) (lf 4094074925)) (node (lf 52232641470535) (lf 1098993765584617505) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800631) (lf 1098959680724336660) (lf 8523800631) (lf 8523800631))) (node (node (lf 119859250970762) (lf 8855211853688846254096) (lf 119859250970762) (lf 119859250970762)) (node (lf 46734412161093) (lf 141301337702433) (lf 46734412161093) (lf 46734412161093)) (node (lf 12765696388745191374922) (lf 945830694041763848) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139104664527037) (lf 1125982378402840598) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 108858631045162) (lf 4630683653)) (node (lf 11879702671) (lf 7527046288075924013086) (lf 11879702671) (lf 11879702671)) (node (lf 44535388921925) (lf 88520753217558) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990885) (lf 909805195020812302) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204103) (lf 3277139) (lf 7748542345840383574084) (lf 17043571204103)) (node (lf 16577388723) (lf 8855355984270085161004) (lf 16577388723) (lf 16577388723)) (node (lf 185823505580115) (lf 1157559256599134258) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161132188794928) (lf 945837291111481364) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47830836387863) (lf 878296495001272336) (lf 1126029657402867816) (lf 47830836387863)) (node (lf 4228341815) (lf 9150566947541339553850) (lf 4228341815) (lf 4228341815)) (node (lf 135804250415303) (lf 1157562559563251828) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371592886) (lf 1107967979624366102) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550765582) (lf 8043744265628499492880) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7822338331541218279556) (lf 909815644542287880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224371956933029675210) (lf 7453367386077380771848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114816735) (lf 882803388063301668) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 40133852274697) (lf 3309867) (lf 129749620686890) (lf 40133852274697)) (node (lf 11879702673) (lf 9297933724652820332584) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815690) (lf 141300532297764) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8121032777) (lf 7453367389375915655182) (lf 8121032777) (lf 8121032777))) (node (node (lf 113811198713999) (lf 3473761) (lf 9076897070334237114436) (lf 113811198713999)) (node (lf 12416639157) (lf 9298276000423524368428) (lf 12416639157) (lf 12416639157)) (node (lf 64327672045637) (lf 1157562556342026308) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 7231925398996240449556) (lf 16309182643) (lf 16309182643))) (node (node (lf 117659959279767) (lf 6346364587667236257808) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325175) (lf 8855419052257054507084) (lf 17114325175) (lf 17114325175)) (node (lf 9076798002144061472918) (lf 666607514460258312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 801723204023762966) (lf 2056315) (lf 2056315))) (node (node (lf 1315079681447624741) (lf 6346436649659320827928) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 882794047180668942) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832803997) (lf 9002920909869565952008) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 1126007667169984548) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 7453376416366379712562) (lf 110512261243017)) (node (lf 133603213631667) (lf 9372062974519473537064) (lf 133603213631667) (lf 133603213631667)) (node (lf 14966972619) (lf 97867339808810) (lf 14966972619) (lf 14966972619)) (node (lf 62129722466349) (lf 8707773007988211138574) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015049) (lf 3178869) (lf 1126008766681907270) (lf 97316511015049)) (node (lf 67623924949035) (lf 9150539922645040398388) (lf 67623924949035) (lf 67623924949035)) (node (lf 134704738771093) (lf 1157562556476244038) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 891794097059708948) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969822190145161576584) (lf 9150287701274697891856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 9372062999808240975958) (lf 1548473) (lf 1548473)) (node (lf 14564384921) (lf 9224047651573859532808) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034554964132026) (lf 8707754997987748134934) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 89464347826477860678565896) (lf 7526983236581629083676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614661) (lf 1157560353694859278) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070927) (lf 9224470989938833129480) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 1098993765584617508) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 1107983372787269674) (lf 1597573)) (node (lf 7315234853) (lf 7822338307344378200092) (lf 7315234853) (lf 7315234853)) (node (lf 120410416455883) (lf 1107974028952256532) (lf 120410416455883) (lf 120410416455883)) (node (lf 1826977) (lf 882783596853886990) (lf 1826977) (lf 1826977))) (node (node (lf 3020136465) (lf 3490121) (lf 1107983372787712050) (lf 3020136465)) (node (lf 1098981675520925874) (lf 8855274919476792344620) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16174948559) (lf 141304022384682) (lf 16174948559) (lf 16174948559)) (node (lf 17114685647) (lf 7231799298206673846292) (lf 17114685647) (lf 17114685647))) (node (node (lf 99516339626117) (lf 3375485) (lf 9224480033421971603530) (lf 99516339626117)) (node (lf 8389107757) (lf 9372026953419035902006) (lf 8389107757) (lf 8389107757)) (node (lf 47834326425623) (lf 1157560358258262098) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672243) (lf 9076861015148939018260) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12684861589) (lf 7527082309176361648144) (lf 12684861589) (lf 12684861589)) (node (lf 1459212463588810756) (lf 725160912994074632) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 138003542139083) (lf 1107960283043020808) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 9224470997635414523926) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 1126008766681628714) (lf 13221666949)) (node (lf 1433743) (lf 7822230222052832739358) (lf 1433743) (lf 1433743)) (node (lf 7315497035) (lf 1098966829831716886) (lf 7315497035) (lf 7315497035)) (node (lf 1990851) (lf 1098956382188945422) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3424597) (lf 9076707919149887209540) (lf 43432789811215)) (node (lf 9076653869361651925142) (lf 8855364991469339918380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929206034056162730178) (lf 1157533969039278148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175177905) (lf 1107966880112738324) (lf 16175177905) (lf 16175177905))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 9076897092324469669996) (lf 47832447049751)) (node (lf 4228309039) (lf 9372026955618059157562) (lf 4228309039) (lf 4228309039)) (node (lf 135804653068499) (lf 639585916695986184) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393785) (lf 891795194289405974) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14966579343) (lf 9372080975723843518480) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 88519813693448) (lf 1630279) (lf 1630279)) (node (lf 6241869853) (lf 9076680864566774104072) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 97863514603556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79791760533807327459983364) (lf 3162419) (lf 1099008059235991594) (lf 79791760533807327459983364)) (node (lf 16174686381) (lf 8043618178033072422952) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139599) (lf 10805379108) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528037642281) (lf 9002893891570336563214) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783713206245908618) (lf 3178861) (lf 909835983359918150) (lf 783713206245908618)) (node (lf 12416622761) (lf 7896044228741662457902) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400632852) (lf 1157540566243360838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 801722104512135188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48929945346069) (lf 9371630615761105649680) (lf 48929945346069) (lf 48929945346069)) (node (lf 516153) (lf 9298239989218691383372) (lf 516153) (lf 516153)) (node (lf 5973401673) (lf 7748299118475156291592) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 9224173760060007530518) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12282355881) (lf 8043555118842196099096) (lf 12282355881) (lf 12282355881)) (node (lf 117661570228418) (lf 909815644944941070) (lf 117661570228418) (lf 117661570228418)) (node (lf 1826911) (lf 8707809033486695284744) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1062958370958917668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502148) (lf 3473729) (lf 9002902918560800620594) (lf 900812294652502148)) (node (lf 133053390700723) (lf 7600842279266732589100) (lf 133053390700723) (lf 133053390700723)) (node (lf 13893165199) (lf 108862456250410) (lf 13893165199) (lf 13893165199)) (node (lf 1639378441399271468) (lf 945833994053369870) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252850312) (lf 3211639) (lf 9076897071433748742214) (lf 7674638256168252850312)) (node (lf 12685107379) (lf 9371927873127721943092) (lf 12685107379) (lf 12685107379)) (node (lf 134704470204565) (lf 1062960573539254346) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 9224263830953043476500) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14698143901) (lf 8043492064049366286352) (lf 14698143901) (lf 14698143901)) (node (lf 1515697) (lf 9372026973210245202010) (lf 1515697) (lf 1515697)) (node (lf 16711885001) (lf 891787497707962376) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084845) (lf 7748542320551616135190) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32438747504683) (lf 6641602571436743295004) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 88520618442772) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587351) (lf 666610812995141646) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 134148204068900) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 73733) (lf 3391773) (lf 945863679390810154) (lf 73733)) (node (lf 129754989985965) (lf 9371900838335818137628) (lf 129754989985965) (lf 129754989985965)) (node (lf 120410282221707) (lf 88520752660502) (lf 120410282221707) (lf 120410282221707)) (node (lf 1810593) (lf 78072305188878) (lf 1810593) (lf 1810593))) (node (node (lf 5167620101) (lf 3244363) (lf 9224480020227832070194) (lf 5167620101)) (node (lf 65424633258007) (lf 8043681230626878980140) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 909824992068845618) (lf 14027432081) (lf 14027432081)) (node (lf 139654084772046) (lf 675621314945531924) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 810733705035423876) (lf 3506557) (lf 1126015363751673938) (lf 810733705035423876)) (node (lf 12685107357) (lf 8855337977568157040698) (lf 12685107357) (lf 12685107357)) (node (lf 65427317907479) (lf 141303619682408) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672183) (lf 801723200399769622) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990895282853224596) (lf 9371765723749927010320) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 112713432342661) (lf 88519813185544) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003676356819) (lf 7453286321284087955464) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243728991) (lf 108856349114404) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1098989367538040874) (lf 4764803079)) (node (lf 7583703087) (lf 9371900839435329765406) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082885) (lf 1125988427595989014) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 7305712371992677990414) (lf 16443547845) (lf 16443547845))) (node (node (lf 81604190059559036492267526) (lf 3359067) (lf 9002956971651933814852) (lf 81604190059559036492267526)) (node (lf 3825655833) (lf 8855401020266358947884) (lf 3825655833) (lf 3825655833)) (node (lf 1089990970954113218) (lf 141300398358596) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 891794094777778196) (lf 16846332147) (lf 16846332147))) (node (node (lf 10256777044239291965446) (lf 954870335063883822) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341871) (lf 9298140907827865796680) (lf 8523341871) (lf 8523341871)) (node (lf 135804116164759) (lf 7748272096877392019464) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955257345633878072) (lf 1062931982679621654) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270365) (lf 6862891440528599253016) (lf 270365) (lf 270365)) (node (lf 5839069255) (lf 1098966828892192776) (lf 5839069255) (lf 5839069255)) (node (lf 6241755165) (lf 891787499989942280) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 1125997771565187108) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92918464454789) (lf 3309875) (lf 1126034055449444394) (lf 92918464454789)) (node (lf 1466419) (lf 9371783751342576058408) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623686) (lf 141303082745892) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16846266603) (lf 7748524301755060109326) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837191354310794) (lf 3285391) (lf 9224281872839343685702) (lf 927837191354310794)) (node (lf 16711622825) (lf 9298276001523035996206) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785989) (lf 1062958374515998790) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407238955171892) (lf 7748515297854340235284) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107194376) (lf 6420169578360718196752) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1056825) (lf 9372026966613175435342) (lf 1056825) (lf 1056825)) (node (lf 8120901717) (lf 675614713312362504) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 882787997316579350) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1491118) (lf 7822338305145354944536) (lf 1491118) (lf 1491118)) (node (lf 40136939708425) (lf 78072305164302) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376087583) (lf 1062924286098735112) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 945866977925742628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352267) (lf 3178821) (lf 909824988243640370) (lf 352267)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 141300800765994) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590605) (lf 9224317870850037137422) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004497941) (lf 3408249) (lf 8707809069770579001418) (lf 29139004497941)) (node (lf 138001528610995) (lf 9372080995515052818484) (lf 138001528610995) (lf 138001528610995)) (node (lf 9002984002601856041108) (lf 1107996569813041226) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040562678857908) (lf 9002920916466635718676) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12550660235) (lf 6641602564839673528336) (lf 12550660235) (lf 12550660235)) (node (lf 2105521) (lf 9298276037806919712880) (lf 2105521) (lf 2105521)) (node (lf 1794139) (lf 1062924286098178056) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 9224281846451064619030) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1342104577746755594) (lf 8043555121041219354652) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 7969930299079227113608) (lf 1157522970701611028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114587295) (lf 9224038647673139658766) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 1108015258624950308) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 172037) (lf 3522845) (lf 1107993268392067114) (lf 172037)) (node (lf 26941189349391) (lf 9372062967922403770396) (lf 26941189349391) (lf 26941189349391)) (node (lf 8634004080183119200394) (lf 882794047717539862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105553) (lf 1125977980355772430) (lf 2105553) (lf 2105553))) (node (node (lf 9887797112474236436484) (lf 3457359) (lf 8707755023276515573828) (lf 9887797112474236436484)) (node (lf 16577405111) (lf 7600977387255553949740) (lf 16577405111) (lf 16577405111)) (node (lf 1728595) (lf 97867340251186) (lf 1728595) (lf 1728595)) (node (lf 139653681889454) (lf 801722100888141844) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 954862087519248516) (lf 3441023) (lf 9076897078030818508882) (lf 954862087519248516)) (node (lf 16980091061) (lf 8043699252721969889338) (lf 16980091061) (lf 16980091061)) (node (lf 103367511432038939215052822) (lf 1157559260491448428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 945838390623109142) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551816850933027094542) (lf 7600977371862391160848) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 125908377247941) (lf 1157532865501102088) (lf 125908377247941) (lf 125908377247941)) (node (lf 138003407855819) (lf 9002812823478508863496) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889002893577273406) (lf 129749620178980) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1062964968028782634) (lf 1122313)) (node (lf 7583703081) (lf 9372080983420424912926) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629963) (lf 97867339808804) (lf 130306960629963) (lf 130306960629963)) (node (lf 974919) (lf 8707664921597154050062) (lf 974919) (lf 974919))) (node (node (lf 96216999387275) (lf 3318163) (lf 1098986069003403332) (lf 96216999387275)) (node (lf 8120639541) (lf 9298140892434703007788) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 1157559257807093828) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1062930883167993876) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 1144050657881211000) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325087) (lf 9372081006510169096264) (lf 12819325087) (lf 12819325087)) (node (lf 9076798002144061571270) (lf 9076437670186895654920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284664) (lf 7231925400095752077334) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319069) (lf 9150287705672744402968) (lf 1319069) (lf 1319069)) (node (lf 47834057990151) (lf 725162012908371982) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980353243) (lf 9224263824355973709832) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 107759119400996) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261111941) (lf 3522871) (lf 7748515314347014651954) (lf 110512261111941)) (node (lf 168229171789875) (lf 9298140890235679752232) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448463) (lf 135250735710244) (lf 14027448463) (lf 14027448463)) (node (lf 16846250187) (lf 9076689875064563744782) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957263) (lf 3457393) (lf 9076743949046417866822) (lf 5435957263)) (node (lf 67624059232299) (lf 8855337974269622157364) (lf 67624059232299) (lf 67624059232299)) (node (lf 117112149942421) (lf 1157559257941311558) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028053) (lf 9076680871163843870740) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715094446217) (lf 7526974222785304559632) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 9372026969911710318676) (lf 1564857) (lf 1564857)) (node (lf 8120901657) (lf 7453160220494521352200) (lf 8120901657) (lf 8120901657)) (node (lf 138005018534075) (lf 9224254824853300346902) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 57727112224777) (lf 9372026936926361485336) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 1062938032275816462) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523604047) (lf 9003074032256896827400) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 1107996566926999588) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5033517067) (lf 3293509) (lf 9224281861844227407922) (lf 5033517067)) (node (lf 64324987297813) (lf 8043591158634331406380) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 17247830058) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 1125977980356329486) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645284720644) (lf 3506553) (lf 1062960569982451786) (lf 10182981059645284720644)) (node (lf 1548349) (lf 7822338321638029361206) (lf 1548349) (lf 1548349)) (node (lf 48934106587207) (lf 115459526295634) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827109511223) (lf 8707809040083765051412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102265185861770) (lf 7527046280379342618640) (lf 102265185861770) (lf 102265185861770)) (node (lf 1630403) (lf 88519813898248) (lf 1630403) (lf 1630403)) (node (lf 67626072694859) (lf 801715503818424328) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 9224317875248083648534) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3288703019) (lf 7600842270470639566876) (lf 3288703019) (lf 3288703019)) (node (lf 972891882211803272) (lf 909815645347594260) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 761945) (lf 7231799294908138962958) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 1126035154961088548) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 97863514603562) (lf 90117)) (node (lf 7315234859) (lf 7527109337371195686940) (lf 7315234859) (lf 7315234859)) (node (lf 1486230763086635018) (lf 1062938032678469652) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1827033) (lf 9076473702282449567758) (lf 1827033) (lf 1827033))) (node (node (lf 1946296325) (lf 3408201) (lf 9224317890641246437426) (lf 1946296325)) (node (lf 134702591025301) (lf 7379535393577343860780) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965201) (lf 135250735710250) (lf 7583965201) (lf 7583965201)) (node (lf 17114734799) (lf 675621310382129172) (lf 17114734799) (lf 17114734799))) (node (node (lf 99516071190661) (lf 3277179) (lf 9224434997425697816650) (lf 99516071190661)) (node (lf 4094074909) (lf 9150566945342316298294) (lf 4094074909) (lf 4094074909)) (node (lf 65427317907539) (lf 1098993766457311314) (lf 65427317907539) (lf 65427317907539)) (node (lf 69826975031351) (lf 1107966880113295380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 9150359758868735950864) (lf 1286173) (lf 1286173)) (node (lf 1459212463857270853) (lf 17247830049) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 121510733439179) (lf 74773770354696) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 9076861016248450646038) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 1062958370958917674) (lf 4630814725)) (node (lf 1450159) (lf 7600833264370896437278) (lf 1450159) (lf 1450159)) (node (lf 59928820162635) (lf 141297311350806) (lf 59928820162635) (lf 59928820162635)) (node (lf 1876163) (lf 945833992576647182) (lf 1876163) (lf 1876163))) (node (node (lf 25839664226311) (lf 3293523) (lf 909834883848290372) (lf 25839664226311)) (node (lf 12819292311) (lf 9150503889449974857772) (lf 12819292311) (lf 12819292311)) (node (lf 185823505596499) (lf 1107983375673507890) (lf 185823505596499) (lf 185823505596499)) (node (lf 13577380161131920359472) (lf 81370840072212) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47830433718279) (lf 878296495806578716) (lf 1108019656671527016) (lf 47830433718279)) (node (lf 4228341807) (lf 9298140900131284402234) (lf 4228341807) (lf 4228341807)) (node (lf 119311441649815) (lf 1157562559697469558) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 1125982378402283542) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10671546511) (lf 9150666003643397701648) (lf 10671546511) (lf 10671546511)) (node (lf 8412634141899923931268) (lf 909801900177178632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810525) (lf 7748515291257270468616) (lf 1810525) (lf 1810525)) (node (lf 17114816703) (lf 891810587452260388) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 40134926016521) (lf 3326251) (lf 134148204068906) (lf 40134926016521)) (node (lf 16174686383) (lf 7379508369780556333096) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472097464516) (lf 111061479538724) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121032745) (lf 7748515294555805351950) (lf 8121032745) (lf 8121032745))) (node (node (lf 113810124955787) (lf 3490145) (lf 9224471022924181962820) (lf 113810124955787)) (node (lf 12416639145) (lf 9372062976718496792620) (lf 12416639145) (lf 12416639145)) (node (lf 64327672045589) (lf 909835987185123398) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 7305712375291212873748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 7526956208386795044880) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 9150566957436944203852) (lf 12819226783) (lf 12819226783)) (node (lf 9076798001593970114710) (lf 7231790284410349322248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979483) (lf 8707664925995200561174) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315075283132653572) (lf 6641602569237720039448) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 963883583378350274) (lf 882783600947789838) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16980353229) (lf 9076707886164538376200) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 909835981346619428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 756688309946753156) (lf 3375425) (lf 7748524321546269409330) (lf 756688309946753156)) (node (lf 102266796671155) (lf 9372080988917983051816) (lf 102266796671155) (lf 102266796671155)) (node (lf 13893197967) (lf 141299189956650) (lf 13893197967) (lf 13893197967)) (node (lf 68726792233005) (lf 9002920913168100835342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 792721505079378056) (lf 3277173) (lf 9003074066341757288518) (lf 792721505079378056)) (node (lf 11584834534455804051498) (lf 8855401024664405458996) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 134705007206597) (lf 945866983227408458) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 8707754996888236507156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822190145161560200) (lf 9371648630159615164432) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548465) (lf 9372081014206750490710) (lf 1548465) (lf 1548465)) (node (lf 14564368585) (lf 74769609555976) (lf 14564368585) (lf 14564368585)) (node (lf 9298289549712696230074) (lf 9002902903167637831702) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11879653513) (lf 7600770212876601507868) (lf 11879653513) (lf 11879653513)) (node (lf 119310502125765) (lf 1125988427059118094) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587355) (lf 9224479997138087886856) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 1108000964973576228) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 1125997771565187114) (lf 1597579)) (node (lf 12617908397) (lf 8855355975473992138780) (lf 12617908397) (lf 12617908397)) (node (lf 129206509478091) (lf 1157560354097512468) (lf 129206509478091) (lf 129206509478091)) (node (lf 1810649) (lf 891790796242845710) (lf 1810649) (lf 1810649))) (node (node (lf 5167620113) (lf 3539273) (lf 1125997771565629490) (lf 5167620113)) (node (lf 9002857885867424759956) (lf 9371783753541599313964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448465) (lf 882803394304573490) (lf 14027448465) (lf 14027448465)) (node (lf 17114685615) (lf 7305586274501646270484) (lf 17114685615) (lf 17114685615))) (node (node (lf 117108525670533) (lf 3391869) (lf 1062964968028962898) (lf 117108525670533)) (node (lf 8389107741) (lf 9372062982216054931510) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003799) (lf 1157562557281550418) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538391) (lf 9224434967738883866644) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14832345237) (lf 7822230214356251344912) (lf 14832345237) (lf 14832345237)) (node (lf 1459212463857246212) (lf 1157506477221642248) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853195) (lf 1125974681820938248) (lf 14832853195) (lf 14832853195)) (node (lf 9445872513899808129212) (lf 9224480004834669281302) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 107762072748165) (lf 3227941) (lf 945866977925742634) (lf 107762072748165)) (node (lf 3288719405) (lf 7896044219945569435678) (lf 3288719405) (lf 3288719405)) (node (lf 5436448837) (lf 1157559254720086038) (lf 5436448837) (lf 5436448837)) (node (lf 133056612303042) (lf 1107963581577904142) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 43433863553039) (lf 3539285) (lf 9224281871739832057924) (lf 43433863553039)) (node (lf 1515577) (lf 9298086849239174463532) (lf 1515577) (lf 1515577)) (node (lf 981902380739748034) (lf 909834887673495620) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16174948529) (lf 1125981278890655764) (lf 16174948529) (lf 16174948529))) (node (node (lf 47832446984199) (lf 954870334929666092) (lf 9224471044914414518380) (lf 47832446984199)) (node (lf 4228309023) (lf 9298276008120105762874) (lf 4228309023) (lf 4228309023)) (node (lf 122609976631447) (lf 6567680476157833232392) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950943320) (lf 909809593067323414) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8191210140627843072142) (lf 5829873772398985314328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 47834058006599) (lf 141296371826696) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820749) (lf 9224254817156718952456) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 1062947375842476068) (lf 1056895) (lf 1056895)))) (node (node (node (lf 79791760605864921497911300) (lf 3195187) (lf 1108015258624950314) (lf 79791760605864921497911300)) (node (lf 11879653521) (lf 8855274917277769089064) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 8657895460) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129453998121) (lf 9076680867865308987406) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764490) (lf 3244397) (lf 8707773038774536716358) (lf 927828394321764490)) (node (lf 12416622745) (lf 7896161322331974303790) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400518164) (lf 108862456528966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305913909) (lf 8707664924895688933396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 48932092846101) (lf 5829873768000938803216) (lf 48932092846101) (lf 48932092846101)) (node (lf 516145) (lf 9372026965513663807564) (lf 516145) (lf 516145)) (node (lf 8120901719) (lf 666607518621007880) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104218) (lf 7305793441184017317910) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12215238824) (lf 9371720692151699734552) (lf 12215238824) (lf 12215238824)) (node (lf 1646665) (lf 1157536164438687758) (lf 1646665) (lf 1646665)) (node (lf 6376087639) (lf 9002956938666584981512) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 1098987168514752548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294652559497) (lf 3506497) (lf 9076689894855773044786) (lf 900812294652559497)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 108860308766762) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091621) (lf 8707809036785230168078) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936845490254913672) (lf 3252619) (lf 9224471024023693590598) (lf 936845490254913672)) (node (lf 138001394393267) (lf 9150666023434607001652) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002018649834406084) (lf 1157554860163170378) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 7748542319452104507412) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12550643851) (lf 9371657637358869921808) (lf 12550643851) (lf 12550643851)) (node (lf 1515681) (lf 9298276025712291807322) (lf 1515681) (lf 1515681)) (node (lf 14564270233) (lf 909801896485879816) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084797) (lf 909809595080851478) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 32438613270539) (lf 7379472334386467536924) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912455598217) (lf 141297176576020) (lf 114912455598217) (lf 114912455598217)) (node (lf 14967038111) (lf 7305577264003856629774) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 135247849914404) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1409359877) (lf 3440925) (lf 107759119401002) (lf 1409359877)) (node (lf 15839232173) (lf 8043744272225569259548) (lf 15839232173) (lf 15839232173)) (node (lf 129207314800843) (lf 88520752709654) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777873) (lf 1062927584633061390) (lf 1777873) (lf 1777873))) (node (node (lf 5167751173) (lf 3260747) (lf 7453376426261984362564) (lf 5167751173)) (node (lf 11437512784544570728470) (lf 8855337969871575646252) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948553) (lf 1157536166854606898) (lf 16174948553) (lf 16174948553)) (node (lf 139654084772014) (lf 9076473705580984451092) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 954848893111279748) (lf 3359103) (lf 9003074072938827055186) (lf 954848893111279748)) (node (lf 16980091067) (lf 9150485882748046737466) (lf 16980091067) (lf 16980091067)) (node (lf 65426780905495) (lf 135250735710312) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 882787994900398102) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302559) (lf 7527109330774125920272) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 74775448076296) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070931) (lf 7748434226463977652232) (lf 14967070931) (lf 14967070931)) (node (lf 14093889002893577470046) (lf 111055640805412) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 1543626759) (lf 3424553) (lf 1107996566926999594) (lf 1543626759)) (node (lf 3288703017) (lf 9150666011339979096094) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323595) (lf 1157562553255018518) (lf 130306155323595) (lf 130306155323595)) (node (lf 134156258156740) (lf 7453286324582622838798) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 81605370651179753903570950) (lf 3391835) (lf 9076743947946906239044) (lf 81605370651179753903570950)) (node (lf 8120639543) (lf 9298122878036193493036) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 1062957275004371012) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 909808493555695636) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985504407) (lf 1144021519950659638) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341855) (lf 9371927884122838220872) (lf 8523341855) (lf 8523341855)) (node (lf 135804653068487) (lf 639585920856735752) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554777) (lf 1098960780235456534) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270361) (lf 7526974227183351070744) (lf 270361) (lf 270361)) (node (lf 47833655336967) (lf 1157559253780561928) (lf 47833655336967) (lf 47833655336967)) (node (lf 8389369885) (lf 8707754990291166740488) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 891820483057057828) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110510650499205) (lf 3326259) (lf 1126035154961088554) (lf 110510650499205)) (node (lf 32439284441139) (lf 9371846801737359360040) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300615) (lf 134151224066084) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726091) (lf 891790798524825614) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3375473) (lf 945864780378947654) (lf 1187857)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206611) (lf 1157554859894734918) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 882786897804951572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84122774184073) (lf 6641530507245635469328) (lf 84122774184073) (lf 84122774184073)) (node (lf 1056817) (lf 9372062995410194464846) (lf 1056817) (lf 1056817)) (node (lf 5973385241) (lf 675614713715015688) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 8707745990788493377558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1384489) (lf 8855355973274968883224) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 88520216346638) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376054863) (lf 1098953083654569992) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 111057654333476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 3195205) (lf 8707773027779420438578) (lf 614411)) (node (lf 64324987412517) (lf 7600869300864496861228) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 115459526115370) (lf 5436465225) (lf 5436465225)) (node (lf 130307497500845) (lf 1062927584633618446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 3424633) (lf 9002956974950468698186) (lf 46731190542357)) (node (lf 16845889723) (lf 8043618185729653817398) (lf 16845889723) (lf 16845889723)) (node (lf 9003002017000365523092) (lf 1157560357721391178) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 9076707892761608142868) (lf 2023543) (lf 2023543))) (node (node (lf 14698143883) (lf 6715389541134645952528) (lf 14698143883) (lf 14698143883)) (node (lf 2105505) (lf 9372063014101892137072) (lf 2105505) (lf 2105505)) (node (lf 51133398278219) (lf 1098953083654012936) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 945838392099880982) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1342104577880973322) (lf 8855211860285916020764) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 936859236700815496) (lf 882794047583322132) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 778333) (lf 675618011847245838) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 1126029657402867748) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 303109) (lf 3359007) (lf 1126007667169984554) (lf 303109)) (node (lf 34637770743823) (lf 9372080982320913285148) (lf 34637770743823) (lf 34637770743823)) (node (lf 8634058123378647646346) (lf 891801246972297238) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1712289) (lf 801718802353307662) (lf 1712289) (lf 1712289))) (node (node (lf 9887797121270329458692) (lf 3162451) (lf 9002902928456405270596) (lf 9887797121270329458692)) (node (lf 135802102669463) (lf 7822338316140471222316) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033618231379) (lf 141299190399026) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 882786895388770324) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3473791) (lf 9224471030620763357266) (lf 1237015)) (node (lf 12684992669) (lf 9298077849736501100602) (lf 12684992669) (lf 12684992669)) (node (lf 119311441748167) (lf 1157560360003092588) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371822294) (lf 82470351699990) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10551960966121102950414) (lf 7896125277042280857616) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 117111747289221) (lf 891801246032773128) (lf 117111747289221) (lf 117111747289221)) (node (lf 14698569931) (lf 9076599799773481287688) (lf 14698569931) (lf 14698569931)) (node (lf 14093889002893308837950) (lf 134148203560996) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13745036271623) (lf 3195179) (lf 1098993765584617514) (lf 13745036271623)) (node (lf 7583703057) (lf 6641602578033813061672) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 107762944606244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121098345) (lf 9076599803072016171022) (lf 8121098345) (lf 8121098345))) (node (node (lf 113809185431691) (lf 3375457) (lf 1107993268392362052) (lf 113809185431691)) (node (lf 3825541145) (lf 9150666019036560490540) (lf 3825541145) (lf 3825541145)) (node (lf 46734814781461) (lf 1107993271278157892) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 1098959680723828756) (lf 16577880243) (lf 16577880243))) (node (node (lf 100066162573463) (lf 1144052856904466556) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325179) (lf 7896161338824648720460) (lf 17114325179) (lf 17114325179)) (node (lf 8191327264458147414166) (lf 9224011622776840503304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 7305712376390724501526) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319065) (lf 9371648634557661675544) (lf 1319065) (lf 1319065)) (node (lf 5302181895) (lf 88520215789582) (lf 5302181895) (lf 5302181895)) (node (lf 14832853149) (lf 7748542312855034740744) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 1062957271447273508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001391241) (lf 3359035) (lf 882803390479368242) (lf 92919001391241)) (node (lf 168229171806259) (lf 9371927866530652176424) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609439695047) (lf 141303753916452) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 9224263827654508593166) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 3482023) (lf 9224317901636362715206) (lf 3288473609)) (node (lf 34638576115755) (lf 9150485879449511854132) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470319253) (lf 1107994370789785670) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 9224254823753788719124) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 119307280490633) (lf 7600761199080276983824) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564849) (lf 9372062998708729348180) (lf 1564849) (lf 1564849)) (node (lf 14564384981) (lf 7748308125674411048968) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 7453376400973216923670) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 57727649128457) (lf 9372062965723380514840) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 1098966829294845966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6375989279) (lf 9076861008551869251592) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 1126010965704917028) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171595) (lf 3342661) (lf 945853785262669874) (lf 1171595)) (node (lf 134702591025331) (lf 8855247897879028072492) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965261) (lf 129753177489450) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 9076861011850404134926) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645553156100) (lf 3539321) (lf 1098989367538286666) (lf 10182981059645553156100)) (node (lf 4094124077) (lf 7896125297933001785398) (lf 4094124077) (lf 4094124077)) (node (lf 65426915254355) (lf 141301337882706) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147479) (lf 9076743921558627172372) (lf 8121147479) (lf 8121147479))) (node (node (lf 119857371906186) (lf 7600833256674315042832) (lf 119857371906186) (lf 119857371906186)) (node (lf 1663171) (lf 88520216551438) (lf 1663171) (lf 1663171)) (node (lf 12765570287955625001034) (lf 882780298319052808) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 139105067180253) (lf 1062931982680129558) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33538124898341) (lf 7527082315773431414812) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 945844442366623764) (lf 1663051) (lf 1663051)) (node (lf 761937) (lf 7453160223793056235534) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 882803388063301674) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 141837671120900) (lf 3408153) (lf 1062947375842476074) (lf 141837671120900)) (node (lf 3288703013) (lf 7527172387765978988572) (lf 3288703013) (lf 3288703013)) (node (lf 1486237360156401674) (lf 1157554856539291668) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1827025) (lf 78068144439310) (lf 1827025) (lf 1827025))) (node (node (lf 3020038149) (lf 3424585) (lf 1062947375842918450) (lf 3020038149)) (node (lf 134702859460757) (lf 7527109346167288709164) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027448525) (lf 141303753916458) (lf 14027448525) (lf 14027448525)) (node (lf 17114734767) (lf 675621310784782356) (lf 17114734767) (lf 17114734767))) (node (node (lf 117108257235077) (lf 3309947) (lf 9076897073632771997770) (lf 117108257235077)) (node (lf 8389107765) (lf 9298140897932261146678) (lf 8389107765) (lf 8389107765)) (node (lf 52232641470487) (lf 1157559258746617938) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986667575) (lf 1125981278891212820) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241361941) (lf 9371720687753653223440) (lf 6241361941) (lf 6241361941)) (node (lf 11953868503918762827780) (lf 141303619682337) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 138003542139091) (lf 1062924286098227208) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 9224434968838395494422) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 1098987168514752554) (lf 10000343173)) (node (lf 12819226767) (lf 8043555122140730982430) (lf 12819226767) (lf 12819226767)) (node (lf 59928551710789) (lf 1062938032812687382) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990891) (lf 78072305238030) (lf 1990891) (lf 1990891))) (node (node (lf 43431850270727) (lf 3342675) (lf 8707773037675025088580) (lf 43431850270727)) (node (lf 16577454263) (lf 9298077842039919706156) (lf 16577454263) (lf 16577454263)) (node (lf 120410953392339) (lf 1157562555134066738) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279994892218925104) (lf 1062930883167944724) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447000599) (lf 878300894926897196) (lf 1126034055449444456) (lf 47832447000599)) (node (lf 4228341791) (lf 9150666026733141884986) (lf 4228341791) (lf 4228341791)) (node (lf 135804250415255) (lf 5460875831733246869512) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 801723200399818774) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14966579351) (lf 9372026932528314974224) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 945844441561317384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241869909) (lf 882780300735184904) (lf 6241869909) (lf 6241869909)) (node (lf 17114783935) (lf 909824986230177828) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 135247849914410) (lf 40134926082057)) (node (lf 11879686313) (lf 9371765736944066543656) (lf 11879686313) (lf 11879686313)) (node (lf 1062970472298815684) (lf 115459526115364) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7047028777) (lf 882783599270068238) (lf 7047028777) (lf 7047028777))) (node (node (lf 113811198697611) (lf 3514795) (lf 9224480030123436720196) (lf 113811198697611)) (node (lf 12416639129) (lf 9372080991117006307372) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 1157536168196784198) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7453286327881157722132) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 7822104113566684741648) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 9298140910026889052236) (lf 17114325167) (lf 17114325167)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 9002812831175090257942) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315079681179164676) (lf 7527046284777389129752) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 113263121064130) (lf 1157532865903755278) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832738461) (lf 9224281838754483224584) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 945864778902454308) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900803498022609028) (lf 3408193) (lf 891810589734125618) (lf 900803498022609028)) (node (lf 133053122248883) (lf 6641611587432091074604) (lf 133053122248883) (lf 133053122248883)) (node (lf 14966972615) (lf 107762944606250) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441600868396) (lf 9076707889463073259534) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 936836693155233928) (lf 3309941) (lf 9076861042636729712710) (lf 936836693155233928)) (node (lf 11585104751533025091634) (lf 9150566944242804670516) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510330671253) (lf 1157540566511796298) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 9002902902068126203924) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671595659) (lf 6346391609265000529936) (lf 10671595659) (lf 10671595659)) (node (lf 1548449) (lf 9150666044325327929434) (lf 1548449) (lf 1548449)) (node (lf 16711885013) (lf 801715503818375176) (lf 16711885013) (lf 16711885013)) (node (lf 9372076526007534436538) (lf 9076689879462610255894) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12416524425) (lf 9371657643955939688476) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 1157562552718147598) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967070879) (lf 5534689832924518449166) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 1126015363751493668) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 13020250244) (lf 3522841) (lf 891820483057057834) (lf 13020250244)) (node (lf 129754989985965) (lf 9150503880653881835548) (lf 129754989985965) (lf 129754989985965)) (node (lf 113813212455051) (lf 1125988427461771284) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810641) (lf 909805195020763150) (lf 1810641) (lf 1810641))) (node (node (lf 5167751185) (lf 3162443) (lf 9076861031641613434930) (lf 5167751185)) (node (lf 1098981675520925844) (lf 7527172396562072010796) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027432137) (lf 891810593559330866) (lf 14027432137) (lf 14027432137)) (node (lf 15772278959) (lf 7453160227091591118868) (lf 15772278959) (lf 15772278959))) (node (node (lf 117110136348821) (lf 3416479) (lf 1098993765584797778) (lf 117110136348821)) (node (lf 12685107381) (lf 9372080996614564446262) (lf 12685107381) (lf 12685107381)) (node (lf 65427317907527) (lf 141303082745960) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775538359) (lf 9076897043945958047764) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14832607389) (lf 9371756716550672252944) (lf 14832607389) (lf 14832607389)) (node (lf 117111747322053) (lf 725162012505718792) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846135515) (lf 7231925392399170682888) (lf 16846135515) (lf 16846135515)) (node (lf 9445872510601273245884) (lf 97859890659364) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 111057654333482) (lf 1006706695)) (node (lf 3288719401) (lf 7600977379558972555294) (lf 3288719401) (lf 3288719401)) (node (lf 6241755205) (lf 1107974029086474262) (lf 6241755205) (lf 6241755205)) (node (lf 16443613413) (lf 1125977980355821582) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863536647) (lf 3359063) (lf 945863680867319876) (lf 43433863536647)) (node (lf 3825655861) (lf 9371900847131911159852) (lf 3825655861) (lf 3825655861)) (node (lf 1089988771796639938) (lf 945863684692525124) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1153054011597390000) (lf 801722100888190996) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10256777031044749778950) (lf 1080971124496269356) (lf 9224480052113669275756) (lf 10256777031044749778950)) (node (lf 8523341879) (lf 9372062984415078187066) (lf 8523341879) (lf 8523341879)) (node (lf 135804116164807) (lf 7231763262812585050120) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 945838390623158294) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1318945) (lf 6198808653873847435288) (lf 1318945) (lf 1318945)) (node (lf 5302198343) (lf 1062938031873163272) (lf 5302198343) (lf 5302198343)) (node (lf 8389369941) (lf 7453376393276635529224) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 1098976173398310948) (lf 1056893) (lf 1056893)))) (node (node (node (lf 79791760605869319544422404) (lf 3227955) (lf 1126029657402867754) (lf 79791760605869319544422404)) (node (lf 16174686377) (lf 9150422822457658785832) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 17247830052) (lf 52232104534031) (lf 52232104534031)) (node (lf 66527500509225) (lf 9224254820455253835790) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837190414786698) (lf 3309933) (lf 9002920943954426413126) (lf 927837190414786698)) (node (lf 16711622837) (lf 9150666020136072118318) (lf 16711622837) (lf 16711622837)) (node (lf 119311307530437) (lf 141300532576326) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 7305793440084505690132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210772) (lf 6198808649475800924176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499769) (lf 9298276018015710412876) (lf 499769) (lf 499769)) (node (lf 5973401625) (lf 8707529810309797806088) (lf 5973401625) (lf 5973401625)) (node (lf 1702428837122097210) (lf 7453367393773962166294) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1425576) (lf 7822230218754297856024) (lf 1425576) (lf 1425576)) (node (lf 44535120453701) (lf 945844441963970574) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376087631) (lf 9076743914961557405704) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 1107994367903711268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3522881) (lf 9224263847445717893170) (lf 1138699)) (node (lf 31339638579237) (lf 6862999537914772619308) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 141300532297770) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 9002956941965119864846) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 3277175) (lf 9224480031222948347974) (lf 1220629)) (node (lf 16845873339) (lf 9372026952319524274228) (lf 16845873339) (lf 16845873339)) (node (lf 8117540287063797563540) (lf 1098989370558283850) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9150688575524852891828) (lf 909808495569223700) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14698127499) (lf 7527028265980833103888) (lf 14698127499) (lf 14698127499)) (node (lf 2105529) (lf 9372063002007264231514) (lf 2105529) (lf 2105529)) (node (lf 16711884953) (lf 945830694041714696) (lf 16711884953) (lf 16711884953)) (node (lf 68727329235005) (lf 9002920917566147346454) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1342104577880981547) (lf 7527046286976412385308) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119310502109321) (lf 88520618491924) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114587343) (lf 7453151216593801478158) (lf 17114587343) (lf 17114587343)) (node (lf 3375377) (lf 137447141605412) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 2483101701) (lf 3473693) (lf 1062957271447273514) (lf 2483101701)) (node (lf 129754989985965) (lf 9371909845535072895004) (lf 129754989985965) (lf 129754989985965)) (node (lf 8634058124478226456770) (lf 801723200399745046) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105561) (lf 1098956382188896270) (lf 2105561) (lf 2105561))) (node (node (lf 5167751197) (lf 3293515) (lf 7748524331441874059332) (lf 5167751197)) (node (lf 12416639155) (lf 9150485875051465343020) (lf 12416639155) (lf 12416639155)) (node (lf 14027399313) (lf 945853786940391474) (lf 14027399313) (lf 14027399313)) (node (lf 131957100495022) (lf 9224047658170929299476) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 954862087519273109) (lf 3383707) (lf 9076861049233799479378) (lf 954862087519273109)) (node (lf 12685058221) (lf 9298059835337991585850) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215151174) (lf 141303753916520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421719) (lf 891795194289356822) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 34636696838159) (lf 7896044212248988041232) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111478853765) (lf 801729253485199368) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003676356811) (lf 801715507442368520) (lf 138003676356811) (lf 138003676356811)) (node (lf 14093889002893577470014) (lf 115454224187428) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 1126010965704917034) (lf 4764852231)) (node (lf 3288702993) (lf 9372026940224896368670) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849541) (lf 10804871204) (lf 121509793849541) (lf 121509793849541)) (node (lf 974953) (lf 7748434229762512535566) (lf 974953) (lf 974953))) (node (node (lf 81605370723237347941498886) (lf 3490139) (lf 9224317900536851087428) (lf 81605370723237347941498886)) (node (lf 3825639465) (lf 9371909854331165917228) (lf 3825639465) (lf 3825639465)) (node (lf 48933972369429) (lf 1157554859760517188) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 945837291111530516) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171548823) (lf 1144031966183538774) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 9372026963314640552008) (lf 12819325111) (lf 12819325111)) (node (lf 122609976533143) (lf 8707502788712033533960) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775554745) (lf 1107967979624415254) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270353) (lf 8043483061248158040088) (lf 270353) (lf 270353)) (node (lf 4899528711) (lf 1157562552315494408) (lf 4899528711) (lf 4899528711)) (node (lf 14832853205) (lf 9002902895471056437256) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 909834881834975268) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001325701) (lf 3359031) (lf 7305793456577180106802) (lf 92919001325701)) (node (lf 1378133375436881971) (lf 9298077839840896450600) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448523) (lf 141303619682340) (lf 14027448523) (lf 14027448523)) (node (lf 2056427) (lf 8707754993589701623822) (lf 2056427) (lf 2056427))) (node (node (lf 1140973577) (lf 3408241) (lf 8707809067571555745862) (lf 1140973577)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 121510330785941) (lf 1098987171535028294) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576181) (lf 8707745989688981749780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462613) (lf 6715317483540607893520) (lf 101715094462613) (lf 101715094462613)) (node (lf 96718788214909369626001440) (lf 9372081009808703979598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8120901705) (lf 6567716504954852261896) (lf 8120901705) (lf 8120901705)) (node (lf 140204578857179) (lf 9002893895968383074326) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 57727649128485) (lf 9371909843336049639448) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 78073983467534) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523604055) (lf 1107960283043528712) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 1062960569982205988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885804043) (lf 3227973) (lf 9002920932959310135346) (lf 2885804043)) (node (lf 64324987412501) (lf 7822230229749414133804) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965263) (lf 141301337702442) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 1098956382189453326) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801155093) (lf 3449251) (lf 9076743951245441122378) (lf 46732801155093)) (node (lf 16845856947) (lf 9297996782744185028662) (lf 16845856947) (lf 16845856947)) (node (lf 9003002018649834291348) (lf 1126010968322555978) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523817079) (lf 9224281845351552991252) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698373279) (lf 6862963493724590800912) (lf 14698373279) (lf 14698373279)) (node (lf 9445588753034933305504) (lf 9372081028500401651824) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 52232909905995) (lf 1107960283042971656) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067245805) (lf 9002956946363166375958) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 891801246838079508) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 778329) (lf 675618012249899022) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 1108019656671526948) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 565253) (lf 3408159) (lf 909835981346619434) (lf 565253)) (node (lf 1360121175547961358) (lf 6420241643651337650206) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8634058124478159274122) (lf 909815645481811990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445732885817342951584) (lf 882783596853936142) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9887797121271134765060) (lf 3195219) (lf 9076689904751377694788) (lf 9887797121271134765060)) (node (lf 12819292339) (lf 7896125292435443646508) (lf 12819292339) (lf 12819292339)) (node (lf 1522266157846528083) (lf 1062947379399721010) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 62129722695761) (lf 891794094777729044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 17044108140551) (lf 3506559) (lf 1099008059235991656) (lf 17044108140551)) (node (lf 16980091053) (lf 7896161328929044070458) (lf 16980091053) (lf 16980091053)) (node (lf 135804250415315) (lf 1157562559026380908) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371822262) (lf 1062931982679572502) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10551960982613844549654) (lf 9150503874056812068880) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 125908377182341) (lf 1157533965012746248) (lf 125908377182341) (lf 125908377182341)) (node (lf 16846119123) (lf 9224173752363426136072) (lf 16846119123) (lf 16846119123)) (node (lf 17114816759) (lf 135247849406500) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 22541129293831) (lf 3244331) (lf 1108000964973576234) (lf 22541129293831)) (node (lf 11879702701) (lf 7527046293573482151976) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 108856349065249) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584161865) (lf 9224173755661961019406) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938927759) (lf 3408225) (lf 1126007667170279492) (lf 96217938927759)) (node (lf 8120639529) (lf 9298239971626505338924) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158293) (lf 1157560357318737988) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 1107966880112787476) (lf 16846315731) (lf 16846315731))) (node (node (lf 117658348617879) (lf 5756068777307456864272) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819292335) (lf 8855392030659290234956) (lf 12819292335) (lf 12819292335)) (node (lf 9076798002144061571222) (lf 5534689829625983565832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 7453286328980669349910) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1319057) (lf 6346391613663047041048) (lf 1319057) (lf 1319057)) (node (lf 5839052807) (lf 88520215838734) (lf 5839052807) (lf 5839052807)) (node (lf 14832804045) (lf 909801898499457032) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 1098986069003108388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 3473723) (lf 9076680887656518287410) (lf 110511187435657)) (node (lf 102816619602099) (lf 9150666016837537234984) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893198023) (lf 137449758998564) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930637) (lf 7748542316153569624078) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435957257) (lf 3506545) (lf 1062958370959196230) (lf 5435957257)) (node (lf 67624193450035) (lf 7822338320538517733428) (lf 67624193450035) (lf 67624193450035)) (node (lf 134704738771141) (lf 1157560357452955718) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641205941) (lf 7453376399873705295892) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6789122479188201341064) (lf 7822122127965194256400) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564833) (lf 9372081013107238862932) (lf 1564833) (lf 1564833)) (node (lf 14564384969) (lf 675614717875765256) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134042) (lf 7748524306153106620438) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 57728185999369) (lf 9372080980121890029592) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 1157559254183215118) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523603999) (lf 9224434961141814099976) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 115455700910116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624270987) (lf 3162439) (lf 8707809056576439468082) (lf 13624270987)) (node (lf 103915996995733) (lf 9150395803058917769260) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436448785) (lf 141303082745898) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 9076897040647423164430) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321931657349) (lf 3187075) (lf 1107996566927245386) (lf 86321931657349)) (node (lf 4094124061) (lf 9371864823832450269238) (lf 4094124061) (lf 4094124061)) (node (lf 48934106587159) (lf 1062964971585765458) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440148023) (lf 9224317874148572020756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119859250970780) (lf 7895981161854204739600) (lf 119859250970780) (lf 119859250970780)) (node (lf 1728707) (lf 108862456733766) (lf 1728707) (lf 1728707)) (node (lf 12765696389844770185298) (lf 891787497708011528) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067180221) (lf 1098960780235964438) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3020251173) (lf 7822230220953321111580) (lf 3020251173) (lf 3020251173)) (node (lf 50033081294923) (lf 1157540562887917588) (lf 50033081294923) (lf 50033081294923)) (node (lf 729169) (lf 675618016410648590) (lf 729169) (lf 729169)) (node (lf 3162391) (lf 891810587452260394) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 1138821) (lf 3424537) (lf 1098976173398310954) (lf 1138821)) (node (lf 4094009381) (lf 7600977378459460927516) (lf 4094009381) (lf 4094009381)) (node (lf 1486237360290619402) (lf 1157559254585868308) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2105567) (lf 801718802353258510) (lf 2105567) (lf 2105567))) (node (node (lf 5167521797) (lf 3457353) (lf 1098976173398753330) (lf 5167521797)) (node (lf 846777897163571348) (lf 8043618180232095678508) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027448521) (lf 137449758998570) (lf 14027448521) (lf 14027448521)) (node (lf 16174932143) (lf 6567716511551922028564) (lf 16174932143) (lf 16174932143))) (node (node (lf 117110136316053) (lf 3342715) (lf 9224471026222716846154) (lf 117110136316053)) (node (lf 4094009373) (lf 9150666024534118629430) (lf 4094009373) (lf 4094009373)) (node (lf 65426781003847) (lf 1108000967859552338) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086666477617206) (lf 9003074038853966594068) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 10478164998020239958036) (lf 7527055287578597376016) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1459208065542299652) (lf 725157614459142152) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853203) (lf 1098953083654062088) (lf 14832853203) (lf 14832853203)) (node (lf 9445872513900345131196) (lf 9076897045045469675542) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 1107994367903711274) (lf 13221568645)) (node (lf 1564847) (lf 9371729702649489375262) (lf 1564847) (lf 1564847)) (node (lf 5167996997) (lf 1157554856673509398) (lf 5167996997) (lf 5167996997)) (node (lf 1925315) (lf 1062927584633110542) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3391829) (lf 9002920942854914785348) (lf 25840603766799)) (node (lf 16577388695) (lf 9371864818334892130348) (lf 16577388695) (lf 16577388695)) (node (lf 133605361377491) (lf 891820489163980868) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177937) (lf 1098959680723779604) (lf 16175177937) (lf 16175177937))) (node (node (lf 47830836371463) (lf 900827139401121836) (lf 1126035154961088616) (lf 47830836371463)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 122609976631495) (lf 639585916293333000) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393817) (lf 882787994900447254) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12819095695) (lf 9372062961325334003728) (lf 12819095695) (lf 12819095695)) (node (lf 8412670172895966150788) (lf 1157540562082611208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241869901) (lf 9002893888271801679880) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 945853783786012708) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79790579942186610048679940) (lf 3522863) (lf 137447141605418) (lf 79790579942186610048679940)) (node (lf 11879686289) (lf 7379535391378320605224) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 6979616801) (lf 1695823) (lf 1695823)) (node (lf 66528037642313) (lf 8707745986390446866446) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198828687) (lf 3539297) (lf 7748542346939895201862) (lf 113811198828687)) (node (lf 16711622839) (lf 9371756733043346669614) (lf 16711622839) (lf 16711622839)) (node (lf 102762089264516544363790356) (lf 945864784204152902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 7748434233061047418900) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759301653) (lf 8043465042451602014224) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325151) (lf 9150666036628746534988) (lf 17114325151) (lf 17114325151)) (node (lf 5973401685) (lf 7453151213295266594824) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 9076599807470062682134) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681447600132) (lf 7822194189957278826520) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117661167575234) (lf 891801246435426318) (lf 117661167575234) (lf 117661167575234)) (node (lf 16980353181) (lf 945830695518486536) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 108858631045156) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812294115631236) (lf 3440961) (lf 8707755013380910923826) (lf 900812294115631236)) (node (lf 133053390684339) (lf 7527055302971760164908) (lf 133053390684339) (lf 133053390684339)) (node (lf 122609439662223) (lf 108856349114401) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639371844329504812) (lf 9224281842053018107918) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 936845490254913678) (lf 3342709) (lf 9224434995226674561094) (lf 936845490254913678)) (node (lf 11585104751533025091626) (lf 9298140896832749518900) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 134705007206549) (lf 141300801011786) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 9076689878363098628116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550660253) (lf 7526983229984559317008) (lf 12550660253) (lf 12550660253)) (node (lf 2105533) (lf 9298239996915272777818) (lf 2105533) (lf 2105533)) (node (lf 14564368537) (lf 882780298319003656) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9224263832052555104278) (lf 2072701) (lf 2072701))) (node (node (lf 101166882300040) (lf 6346436651858344083484) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912455614601) (lf 725162013311025172) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967038159) (lf 666610812592488462) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 129749620686884) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1089541) (lf 3375389) (lf 909834881834975274) (lf 1089541)) (node (lf 15839133869) (lf 9298077833243826683932) (lf 15839133869) (lf 15839133869)) (node (lf 129207314784459) (lf 1157562553120800788) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105565) (lf 945833992576598030) (lf 2105565) (lf 2105565))) (node (node (lf 3020136453) (lf 3195211) (lf 9076897060438632464434) (lf 3020136453)) (node (lf 1499191) (lf 7896107278036934131756) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 1157533967831318578) (lf 16174948557) (lf 16174948557)) (node (lf 17114456239) (lf 7748308132271480815636) (lf 17114456239) (lf 17114456239))) (node (node (lf 117110136283269) (lf 3441021) (lf 1108000964973756498) (lf 117110136283269)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 52232641372183) (lf 134151224066152) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204444672215) (lf 82466190950422) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121508719730837) (lf 7527091316375616405520) (lf 121508719730837) (lf 121508719730837)) (node (lf 125907840344261) (lf 88519813136392) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245066955) (lf 7305712368694143107080) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 107756703268900) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1062960569982205994) (lf 1543577607)) (node (lf 3288719377) (lf 7822338308443889827870) (lf 3288719377) (lf 3288719377)) (node (lf 7315497029) (lf 1157560354231730198) (lf 7315497029) (lf 7315497029)) (node (lf 15906676933) (lf 7231925395697705566222) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 3424599) (lf 8707809066472044118084) (lf 43433863667727)) (node (lf 3825655849) (lf 8043744281021662281772) (lf 3825655849) (lf 3825655849)) (node (lf 1089990970819895490) (lf 107762944901188) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16577896691) (lf 882786895388819476) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238889312262) (lf 1116999921515298860) (lf 9224480056511715786868) (lf 10256777044238889312262)) (node (lf 4228243487) (lf 9371909869724328706120) (lf 4228243487) (lf 4228243487)) (node (lf 118211661586583) (lf 7453124191697502322696) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 82470351749142) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270367) (lf 6346382606463792283672) (lf 270367) (lf 270367)) (node (lf 43435608825863) (lf 1157554855733985288) (lf 43435608825863) (lf 43435608825863)) (node (lf 6241820701) (lf 7748524298456525225992) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 1107983372787269668) (lf 1056889) (lf 1056889)))) (node (node (node (lf 84122371432581) (lf 3277107) (lf 1108019656671526954) (lf 84122371432581)) (node (lf 16174686353) (lf 9297996775047603634216) (lf 16174686353) (lf 16174686353)) (node (lf 52232104501263) (lf 129753177489444) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941739) (lf 7453376396575170412558) (lf 1941739) (lf 1941739))) (node (node (lf 927837191354318991) (lf 3342701) (lf 9076707920249398837318) (lf 927837191354318991)) (node (lf 12416524441) (lf 9372026949020989390894) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771155) (lf 1062958370958917665) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675405039931916340) (lf 7453367392674450538516) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 84628054252200188107210760) (lf 6346382602065745772560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466993) (lf 9372081008709192351820) (lf 466993) (lf 466993)) (node (lf 5973385289) (lf 9224038644374604775432) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936633724986) (lf 7748515298953851863062) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1491112) (lf 9371765728147973521432) (lf 1491112) (lf 1491112)) (node (lf 57729259987013) (lf 1157540562485264398) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604059) (lf 9224317867551502254088) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 1126008766681628708) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122891) (lf 3547567) (lf 7748542335944778924082) (lf 122891)) (node (lf 33538661834789) (lf 7379508371979579588652) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 111061479538730) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 9076743918260092289038) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 15944596496389) (lf 3375481) (lf 945866979402203210) (lf 15944596496389)) (node (lf 12819325107) (lf 9372062981116543303732) (lf 12819325107) (lf 12819325107)) (node (lf 9003002018649834406036) (lf 1157559258209747018) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 8707773011286746021908) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14698373277) (lf 6420241635954756255760) (lf 14698373277) (lf 14698373277)) (node (lf 1450145) (lf 9372081016405773746266) (lf 1450145) (lf 1450145)) (node (lf 9150562459341049888920) (lf 74773770305544) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658288700) (lf 9076707893861119770646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1342097980676988938) (lf 7600833263271384809500) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 972891882211819716) (lf 801729254290505748) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14966972575) (lf 666610817155891214) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 1099008059235991588) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 4630585349) (lf 3490077) (lf 1098986069003108394) (lf 4630585349)) (node (lf 1433647) (lf 9372026939125384740892) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 801729254424723478) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1777825) (lf 1107963581577854990) (lf 1777825) (lf 1777825))) (node (node (lf 9887652997286160580612) (lf 3342667) (lf 891820485338775620) (lf 9887652997286160580612)) (node (lf 12416639127) (lf 9371846803936382615596) (lf 12416639127) (lf 12416639127)) (node (lf 16174948497) (lf 1157540564901183538) (lf 16174948497) (lf 16174948497)) (node (lf 139654084542638) (lf 81366679322644) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 954862087250813060) (lf 3408255) (lf 9224435001823744327762) (lf 954862087250813060)) (node (lf 12685058205) (lf 9371846811632964010042) (lf 12685058205) (lf 12685058205)) (node (lf 103366625961301253300994070) (lf 141304022384744) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 909809593067274262) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 52228882882575) (lf 7527172381168909221904) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907571875973) (lf 882794046778015752) (lf 125907571875973) (lf 125907571875973)) (node (lf 16846151899) (lf 8707664918298619166728) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 6979665956) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764917767) (lf 3522857) (lf 115455700910122) (lf 4764917767)) (node (lf 3288670225) (lf 9372062969021915398174) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871749) (lf 17247322148) (lf 130305886871749) (lf 130305886871749)) (node (lf 860231) (lf 801718805977251854) (lf 860231) (lf 860231))) (node (node (lf 81605370723245044522893318) (lf 3539291) (lf 1062957271447568452) (lf 81605370723245044522893318)) (node (lf 3825639449) (lf 8855419034664868462636) (lf 3825639449) (lf 3825639449)) (node (lf 51132995624981) (lf 1098986072023400516) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846348531) (lf 81370840121364) (lf 16846348531) (lf 16846348531))) (node (node (lf 118209782161559) (lf 1144046259834699888) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325103) (lf 9372062992111659581512) (lf 12819325103) (lf 12819325103)) (node (lf 135804116066455) (lf 9002650693891923230728) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 1125982378402332694) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1319071) (lf 8855139800492854706200) (lf 1319071) (lf 1319071)) (node (lf 5839118407) (lf 725160913396727822) (lf 5839118407) (lf 5839118407)) (node (lf 14832853197) (lf 9076689871766028861448) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 945863679390810148) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110511187370117) (lf 3424567) (lf 7453367409167124955186) (lf 110511187370117)) (node (lf 168228903354419) (lf 9371909852132142661672) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448519) (lf 135247849357345) (lf 14027448519) (lf 14027448519)) (node (lf 1925323) (lf 9002902898769591320590) (lf 1925323) (lf 1925323))) (node (node (lf 3288473615) (lf 3441009) (lf 9002956972751445442630) (lf 3288473615)) (node (lf 33539064487979) (lf 9371765743541136310324) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470319301) (lf 1098987169387544646) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 9002893894868871446548) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119307280507017) (lf 7379400270195359711248) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 9371909876321398472788) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 7231799291609604079624) (lf 5973286937) (lf 5973286937)) (node (lf 140204578857147) (lf 9076680872263355498518) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 31338833158153) (lf 9150666008041444212760) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 141296774479886) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376054815) (lf 1125974681821446152) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 1098989367538040868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033287691) (lf 3260741) (lf 9076707909254282559538) (lf 5033287691)) (node (lf 64325524299813) (lf 7896017206044386557996) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465169) (lf 6979665953) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 1107963581578412046) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 3473785) (lf 9224317903835385970762) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 9371846809433940754486) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1761367) (lf 1157562556744679498) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 945837292588253204) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14698373259) (lf 7379472327789397770256) (lf 14698373259) (lf 14698373259)) (node (lf 1614019) (lf 9372081032898448162936) (lf 1614019) (lf 1614019)) (node (lf 67626341195859) (lf 1125974681820889096) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067245789) (lf 9076743922658138800150) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26941055131685) (lf 7527055294175667142684) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819656) (lf 1157533965818052628) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 778321) (lf 6567716508253387145230) (lf 778321) (lf 778321)) (node (lf 3277077) (lf 1126034055449444388) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 2483200005) (lf 3440927) (lf 945864778902454314) (lf 2483200005)) (node (lf 1360121175480811534) (lf 6641602572536254922782) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 1679437) (lf 945844442500841494) (lf 1679437) (lf 1679437)) (node (lf 1925349) (lf 891790796242894862) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3227987) (lf 9224263857341322543172) (lf 1171471)) (node (lf 12282388631) (lf 8043699245025388494892) (lf 12282388631) (lf 12282388631)) (node (lf 185823237144659) (lf 1157554858552557618) (lf 185823237144659) (lf 185823237144659)) (node (lf 13577380161132188991568) (lf 909808493555646484) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 30238650343447) (lf 3539327) (lf 1108015258624950376) (lf 30238650343447)) (node (lf 16980091037) (lf 8855419042361449857082) (lf 16980091037) (lf 16980091037)) (node (lf 119311441748119) (lf 1157560360539963508) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117028513516011702) (lf 1098960780235407382) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10551960982613844549646) (lf 9371864802941729341456) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412670172896167502018) (lf 909801896485855240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846119115) (lf 7305793433487435923464) (lf 16846119115) (lf 16846119115)) (node (lf 140204578889919) (lf 137447141097508) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 22541666230281) (lf 3260715) (lf 1126015363751493674) (lf 22541666230281)) (node (lf 11879702697) (lf 8855211866882985787432) (lf 11879702697) (lf 11879702697)) (node (lf 1062963875027697860) (lf 108862456250404) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584161833) (lf 7305793436785970806798) (lf 7584161833) (lf 7584161833))) (node (node (lf 113810124972175) (lf 3440993) (lf 9076861041537218084932) (lf 113810124972175)) (node (lf 8120639513) (lf 9372026947921477763116) (lf 8120639513) (lf 8120639513)) (node (lf 48933972254741) (lf 1126007669787672644) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 1125981278890704916) (lf 16846315699) (lf 16846315699))) (node (node (lf 117659959230615) (lf 5829855753602429288464) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819292319) (lf 9298113888429124780108) (lf 12819292319) (lf 12819292319)) (node (lf 9076770979996205891734) (lf 666607514057605128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410180837560) (lf 7748434234160559046678) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10773132750418941878276) (lf 6715326495137909162008) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12027664488512367419398) (lf 801729253887852558) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980353237) (lf 8707773004689676255240) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 1107993268392067108) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261177481) (lf 3522875) (lf 9224254840246463135794) (lf 110512261177481)) (node (lf 133603213615283) (lf 9372026945722454507560) (lf 133603213615283) (lf 133603213615283)) (node (lf 113813078204559) (lf 141304022384676) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 909805197034340366) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 1098987168515031110) (lf 82209907429036952849072136)) (node (lf 67624193450027) (lf 8855355988668131672116) (lf 67624193450027) (lf 67624193450027)) (node (lf 119311307415701) (lf 1126008769299300422) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 7748524305053594992660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969822190145161576596) (lf 7895909104260166680592) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2105535) (lf 9372026971011221946454) (lf 2105535) (lf 2105535)) (node (lf 16711885015) (lf 9076473698983914684424) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501134010) (lf 891795196571336726) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10920940896786848227336) (lf 6346391615862070296604) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 99135754527527676485861384) (lf 1107974028549603342) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967070935) (lf 9076897037348888281096) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 1062964968028782628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1663115) (lf 3342663) (lf 9002956961756329164850) (lf 1663115)) (node (lf 134702859460787) (lf 9371756731943835041836) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965257) (lf 134151224066090) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 9224470993237368012814) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516339658901) (lf 3219847) (lf 1126010965705162826) (lf 99516339658901)) (node (lf 8389107771) (lf 9371900852629469298742) (lf 8389107771) (lf 8389107771)) (node (lf 65426915254295) (lf 1157554860700041298) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800663) (lf 1062930883168501780) (lf 8523800663) (lf 8523800663))) (node (node (lf 119859250954378) (lf 8043555114444149587984) (lf 119859250954378) (lf 119859250954378)) (node (lf 1613893) (lf 111061479989322) (lf 1613893) (lf 1613893)) (node (lf 12765696389844770185290) (lf 909801896485928968) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 139105067049149) (lf 1107967979624923158) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 59926403964965) (lf 8855247889082935050268) (lf 59926403964965) (lf 59926403964965)) (node (lf 1486237360290627659) (lf 88520618999828) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 106390194915959185433296928) (lf 8707538820807587446798) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 909824986230177834) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p40175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17f668683d98f661edc58587b5161a1854307924307b21884317862d0e3a2e0c68a8d110e521b1c364872715fe2b5c27a810d01da041c50089cf0b660c2c2fe8b0182a2497440245fd8f661ed458687b716160f64921862d1a221b1c57f86c915ae18bc30a860f09ea041c4e7861906e20db401c924087b3490c327865b0f661edc58587b916121ed458687a90c2a183c3038675246e0f642fc85fd0a9615442aa855916022bfc57b89cf071a13ac27686c50202041c50086e906161abc3b9853d1216054c3e7924f11aa264411d86a487b348dc3dc87b50c9e19d492187b30f6e2c2c58686150c1e495c07692590d8a1b1c3648aff15ae13ac083810d06fe0e344e78a0115ee06cc2d9830b07b249763e78811030d0f663d987b9161211fc3db8b0b057e06cc3d486150c0e201444188f1029a0f64397811b0a261bcc29e8b00a4b3490c32d87b30f6e2c2c3dc8b090f6a2c343d4861906e60dc492c8a010b660c2c92a8773069e0af415f890b148a273c3e788d50d4a11fc2418af7132201840755259a4ae03b43dc92430cb61ecc3db8b0b16121ea492c873111e223cc47c87cf0fa21f5448588d7101649744e781b302a200e492789910476120c352525d8f6a1ecc58687a9020203fc57f8ad70b5a496e1828772a4b30afc15c89cf01fe2b5a92bd2370f66183c1b9836724ae49640c88a00a4b3490c32d87b30f6e2c2c3dc8b090f6a2c343d4861506e60db42d9830b0ee64954485834f057a0afc3e78a45139e23540b186a500c211fc57b52578f661edc58587b5161a185430786c50d8e13bc57f5255861616cc398877324a723c4928c90d1215493e30c837306e203aa926c0230716492e43d8831038d49264179247917221e291bc7b90f6a193c33b87b30f6e2c2c586893306da491c31586c123962b5c3649236a48f1acc31552458fae2032921c7b30f6e2c2c3dc863b1611302e6058725180149061fc81e715ee0114522523f9a4232041708ca0a47b31f40fe8c50a477085454052398caa1d8291bc7b306e20d9c62a8c81041607f454052358d7e0bd4134523380ee100a918c2e122d148be03d8180a45b1ee43da864f0ce948ae25188a1800a228446887c4a33f1ee43d9919ea4530bd40bc5227884e07f406a89788fb723f43ed52258c6a3432911c52f0791488603d800ca27f09e489f521f8af2128290ec7b30bda187290dc7af0a96172c2ff52198a961ebc15983290dfa0d5439791ed10cd47c624391f0a42f05ac00651e98bfe47a426552138f5616943a485ff24261e5a90ac5ff233a484e8ee88baa42305b4006520b837216ec90549138fb2244c8ce520fa3be1e6a906c1b906220cd41ba520b8bc21872904c56309dd480e1bb84870bc2480c8f9861d0812158c1d351d78f72475a903c38d0b7a10f2902cc090c6a2ffa356c7b90d59480e2da85b7074d480635b91a497d32fac5f48374a3ff102423651f3890e47cc30e51fd881211028fdc00b00fe0f1c23651f9847e079a8fbc3770749477e8ef8354a3eb1abc38e51f387c611b28f8c00d06f20fda8f7c2e104b5478e3eb88c6a2c70cb48f147ffa2c61ffa8f6c7d111e547ae2d285cb0a8e126c2ff84c723d322f48f3c90d114d230e3ea88c30bfd4796301846ca3c70ab438191e186aa46748efc86323bb245448951db91fe1ffa8ecc5690e79475e24986aca3ab194433e51d385e20a7435f8268a3a3091418a820a98bb317462f8374a39f06ec8d7861506e9473635b862aa3970c54144415d837605728e4cc6318c20dd28e3c37900194716314800ca32f0ddc8cb51c3894645f68be87fea383234441f51bf8c6a3f628decfd9237718d47e951b98ace46ba8dbc403229b45340f851b58c5e18aa8d9c6bf0c5546c60dd856b02c146be0dd81608fd31fa447f888ea35b128420291ab9122227a3f5c8eb0fd546a628284fd0bfd469e35f91a490b7245442d51a58caa18aa8d1c79d0e450f0e1bc83c2a3431e748cfc6550d211e6e3d585d90f3546763d5879aa337243440851998f621a8c434c35511b2236c434518fa31e22328cbc4d9095d465644f890191d624028c9c6bb0c5522b648a88ac87930de41e451919072232647e88c8a31f1ef4464866890032344400518d8c32183c0068027088929361b883670429292e30c837306e2039a523c7b90f6e293452386471495462e8aa84068f831f04002518980f2461e2039185a29a07ca3e6c7cd1085460e42087c7800a1f243e3518191fe1fa28bfc027001945f647f889c912323ac448483d8046071a3e1c83d03861f0c41548318f9a20c28b5c7b90f6a45aa8bdd15f107145e68a4889aa28300148a081c68feb23f43fa5177821e00328bac6c90d8e45ce12c9167094145c645c88a2a2df2344450516d8f721edc3da87b316e61b245ba516b886e19d28b4c4a304b6459e45188b910a1459668f84b91979458e47f884aa2c321248afc8fd104d457613982588fc323f43f0515b8f6e1ed426d86e6a2b323444275157880a4556002889111d61f028a9c0790809454601181c2a29f452c1c3514d9082225645c8894a29722348a4c8fd10e1451e3db87b30a5a1c6a8a2c1c5228700148a0c82711fa1eea89fc01f038d44f6475883ca27714bc25851398cc2198c5b3513785421c7289ac2d504a944ce23f82390c961a8a898c3c107dd) (ReplayFast.packedGroup 6 0x23a647f88e8904f0ecc3da87b70f721b9c31286af0cea2bf43dc87b507661edc37386250cea19863308ac68ed71edc3da86230c521b9a1d9cac70f721ed43d986150c0e12cc26d83b306f2188c31389371276497433a865d19a633fc64f91670a72346c283893487671bc456383b30ed6198426d84b319fe327c4138d0d244a459e3db87b50f661abc38d871d0dd213dc147826b18a3127c8b38256904f136c259861f0c42343467f8c51104e489631a8d1a904f1edc3d9882698a3327c3db87b50f662d2c38d871d09ee0a3c24f88a30f92214412d82d50ebe34741708c7c9697309c64f836d06be0aa468d829107b11dae56386b5050209943b58a4d05422bfc57ed2251a35209e29b871a87672bf430c861507de2b1c57e924f0de20ecc26d87b70f66185430388270c42314457f8cb519a634341e78b4b24c71c6c38e82a70a7531463788a4c904f2bf456387b70f6a1ba43578b4b0cc2209a43cc0250019209e65a8cd3079e34321d9c4db09660094083806903a609ac526800d15fe01b465a8cd319fe314401181c5104e20bc3de87c90f76226c43c8005093e0ecc1c44afd86ee2bf2585ca8107ae2c2a5a5c6070c2a14e43d98b4b165e49866698cff0a0e346a529c1e714a52d2e3dc87b50f662ce432e8b3495ff1ee43da87b315fe2d2c5ba525f8af233ac03f841aa4bb1edc3da86b505021ba292cc5792461495e07589a4a49f2b1c3788933249e19863da87b324ae19743308a4d1589495e3dc87b50f662dd45268afea49f186430a83f90f721edc3d9924f1a1a2dcc59a92558c9a297a584ca630c8e2c22927c6190c2a0fe43db87b31a1a32d45d783d724862cda924ccbd084a33ca921c64914a549063db87b5020203fc375523b93b61bf44ea52378a761c6a8b6c6fd16bd2e763db87b50f662ddc37e8b62969719845624aff8f721ecc57f4b0b87a23332584c04517552bfe32e8663157d2bf627489ce95ef0e2c56bd24903892b1e4b5837106ce08545634ad3807e2eaa563c96b0f661ed45a787b916962a9c32f923c94c31edc3da86150c1e1ba437586b309d9291630c837306e2017c07549e58c9234424b5c7b50f7219ec46cc37106ce082a3b6c3872492070a3b5c7b90f6e1ed431686e90c4a19d2378c62d245919fe3e988d88cf719fc30f867a8daf156492a432987b2047c07682b10f721edc3da87b30f52183c1b9836706521b1436b8a39146a28dc32392550322279236bc3290d8a046c1ec811f12d60f2c092876d01da0ac430a86070de21dac36b8a6104d205d45638a4509622b4c2a04ad583ce073a569c60702360d7c1b981ab078a031c0e84ac78f6e1ecc38e4a81973a2e641e78baa94c30db41b38286948b1ee43db87b30f521854307860709da14f41bf8b5f16c2191c518c73107be23dc513c8db110d1dae08d83d90f721edc3da87b30c2a181c3b586e90d5e1acc35a853d16be2d843238c9b052234523b5c7b70f661884316871d1a360a441328c9e8de31b141ec80ed05621edc3da8a270ed61bae37886210dd5289e3dc87b70f6a1ecc3d480f316b22d745ad864724a91dae3dc87b70f6a1ecc1b68367050e1ad437382690c5a059c6868a170c8e2862194c11b07b2047c4b5812501da181c1b9835f0652289c3b581aa944f1ee43db87b50f6628e451a8a371462191c3638d108ed703b41b68367051a1daa4c6c6bb0e391db63d986150c0e0de41be853b12691dae1ec80ed0236047c092896b06521db415887b70f661dac5ad80f515dd1dae08d80ed0f661ea430a86070c8e34443b586a511ae1f4444288f307be0f7439784c507521bcc2a08b568edb03b43dc87b306da0d9c5ac80f50ed925ae3dc87b30c0e0dcc1af847f090211cc51a89a516a202fc0d543298c2a183c27a84ef05621ee43d986190c0e0dcc1b8835f065226340d58a350476039c4b5498d8c2a183c27a83770f721ecc30c837306e2263451a82310476289c4b580b9001a009c075498d8c2a183c27a837f0f721edc3d9807b148a0f7c44387d311ee26345b9823104762b4c05e89a6931b1ee43d987a906da0d9c398876b22da1db61468aec8ed71ed43d9823104761dac36489a9017a2b523b5c7b306da0d9c3b580bd051a26323b5c7b306da0d9c1468ac686530dfc303837306be1dac19481aa8ed71ee43db87b30f5228d451b864707be1a9444288f511ad0ca604f849906fe0ac40d987b90f6e1ed43d987a900f629141ef8881110a221c3ec87d10fa622c43f788d711ee037c35289a516ea2dcc5af8329017e1cc4252876b0eda2d445b485cd0af929161bb87b90f660dc41b68a610c8e19345228a5e94c30ddc3dc87b70f660dc41b68b730c962984522c00d106f009c0f34329813e0ac40d987b90f661ea43f7886701be0d544d28329017a2b3a2fec7d7106d0f663d987b916121edc58585fd15ee191c1ec87b5161a2934540865f1a19273e3db87b506da0d9c31886f10dce0e9c35a8029050d264600b838692670dc41b681e68bfb1ecc3db8b0b0f722c241b8836d0bfa192452281e70f661ee458487b7161617f43248a4500be264449989cf15f928063ea88dd0d41273e3d983d906e20d9c046923a92671ecc3dc8b090f6e2c2c2fe8649148a01641ec89330c32183c220872980fe00322fec7b30f6a2c343dc8b090bfa197c54083d91499)) (q (ReplayFast.packedGroup 6 0x23c43db8b730a9608d41aa88bd0c2a0dcc1b6836702c60cac0b8924f051a1b14398417186e60db430a816301a61ecc3dc893700ce00343d987b70f722dcc2a587b516ea16cc0d887a90c32181c0b88a350bae0cbc2ff8acf08fa11dc5638b51098e031420683e508d905c63dc87b302660f64190817116510cae1b9836d0c2a058c3d987b70f722dcc2a588bd0f6a2dd42d981b1126e1ea40308055166a12042ff921b0bae2da40b98a34846f1ecc3dc88650f6a2dd418581b10f6e2dcc3d48135026e28d41ec82b3065608dc1aa48839266297a11bc7b30f720d2c576881d036218641b98371046a2694073809f033108d63dc87b3046e08d452f91d1157d0d2e432881d100a1ed43d987b916ea0c2c0d887b716e61ea430c837306e21b2415c922513b2220c2fa854b0aa215545af8b59166a2cdc09a8137146a0f6419583550342027c073834b13492cde3dc87b3126e18541b9836d02be30ac082924286971ee43d9861506da0d2c11b80d714be06840308a35026a46ba51bc05b00ba28da441c37306da1ecc3dc87b716e6201491289d90c2a220c076815f05721ed45ba86c90f5223c43968865103a0c2c0d8861906e249545af8135026e28d41ec832b03320d5404f80d7166d495645e881d0f6a1ecc3dc8b750b6606c43db8b730f5218641b983710dfa0f640998a350bae17fc0cd809f01b22cde07389a491071ecc3db87b916e60ae43da8b750d921ea4478872d0e62201491289d904d618541b9836d166e058c6038883249f015c02a8a3691071ed43db86eb06e60db430a816300721bcc45e88830f661ee45ba85b3036224dc5b987a90c0e0034927837f0c62135c5fe9255071a2cd451b805b134a12042ff83db0a060ea429c8b5ea4ab1ecc3dc8937158e0e8c045805d1349493e53084c70c5a2b1c5268aff18092cde3da87b30f722dd43db8b730d9209ac49b837106da0d9c1af8b37239e30ac01286eb24870ecc3b8c4e90ee12cde3d987b70f722dcc13581830c320dcc1b8836d02a603ac4d2808b158e2cdc30c861507f200a41c68118a44b0ae40d8855901e20532605cc0b180d26363db87b3054226328fac7b70f6647d28b6c7b30f6e1ee45b986150c0e30bc29e916c99b31edc3da84d70d661b9a650c8f5100d327e62a8c0704e232825c2cb59021a2bb247dc7b50f661ee45ba87b716e61b1c3648b59020e2bb242cc8fb05261f5c42c4855922a2152263c6190c1e131a5a9c64f0ced2cde0f38a36961701f40064aef8f721ecc114869295031ee43d98a538c9e1a424f2c137235d1dae20f922c8cc31b2492d434d96162a0465483d31961030e3db87b50f66186430a86070966030c1a686c70cc20fc43b5862d0dce1abc35989330a7228dc6668cb11756345467d83d10a0e2cba3b5c6150c320fc43dc87b306e20db45d98cb919b20f4459a89e514a519861a686c70186198425986190c2a0fbc3b58b4a949718dc66c476b8f6e1ed4375876b15a6474401286190c1e019c525800d00fa10f2569c7b90f6e1ed431686e70c4a19da51bc7b90f6628dc3239254946f1ee43d9924316691fc63248ad2869b030c1a687f092730bfc45d47f18cc21fc401287b30f6e24e43b8c6190c1e1dc2487c80711ea22fa3f8c7b30f6e276c30c861506e60dc41f88b3701d6269c0208a80869b1edc3d989390186198430c860f069a1b3457781030ee11f4e3e987f0869b1edc3d986610186243c50c830b069a16b407687a9126b1dcc48887d5102e061a487c7b70f6624e430c860f01fa1dc600684c780fe10f21a6c7b70f6606c40d98a1913b6490407f8b850d9a2bba061c4b30f6e1ecc30c837306e20ddc014862f074a0d3406181b3036a276c4d3805d01d5030e3db87b3069a00a41bb84b30c5e0e9433084370b5a03b430c86150c0e0db406185f50a8e154c5b089db098e150429d91af0d720174257800d134e05cc0b6817700f628dc50c8b2d08da0c94185818716a6203c05487d91036067a263c6190c2a054c1fb42ff922a206a061c7b70f660d343dc8b730cc210dc014837f06ee16b43d486190c0e0bfc26380c30ee217fa061c66106ee00a421b834d0f6e1ecc30c860701862db40b98a370bb62d4c910846c82e705cc00640c38f6e1ecc30c86070b9a17445a98a3708da030c006477188ea120c5a989a708da03042bbc64f0d25131e2d680ed0f6e1ecc3d486150c1e181c45d88bd117e1f643e787d110362044453890b100e132c26387710d9a12643a08aef0b422db43a3849b0aee2cb40c38b611432059c29d80ff146e046c4ed819d0692053217fc7b70f660c2c17f8a19242e2cb21a6c37f0b5a03b43d486c70aa2132c45388a90f9e1f44478890f0ee60d3439886350e591986259866111470ddc4514661926a0ecc56386610d8e2d2e66c86371a21198630c861507de1edc3d98661166e18f4658493587662b1c25987b90f6e1ecc30c8615126e2dcc36388a319720e041f78b34914718bc413c029074d19863db87b30c3218541bf838107de2cda1d9c8270c5a198468683b30f9318dc66943b38cc2209c316862107661dac3da87b70dd60a043e484ad228e14bc5a54661904e18b433047c9904e18b4310861f07661dac3da87b70dd60a0413587b319fe327c68692250e361c7427b828f04ae21443e488a3094615c43ae925f1a39) (q (ReplayFast.packedGroup 6 0x2dcc36386c9170905c63d987b90c320dcc1b8832b01d626940b8808b158d05c63d987b70f722dcc1b8835f06ce0db40b8811b0656473c4ec82bf0ab218641b980eb134a08dc3da8b75061616cc23e82350d8e1b245ac8aed240e2cd4020858101da0a3211ac47d0c321ecc3dc837106be0d9c1b6817102360cac8e789d906e603ac4d28235176511f630c82370c1e10f4220862f0cb61ecc3db87b916e60dc41af836706da05c408d832b239e276415f855906e603ac4d287b516ea0c2c2d981b10f52185430386c519b21dcc48587cf117a23c439686f30a7a2d7c2858511174e03742ff432b846e05c408d87b50f661ee45ba830b0b6624dc3db8b730f52186430a860f0c0e00e41958b5908fa27642ac82bf0f7a1b143e88ac7240e110421e865b09ae1dcc48587cf11e21cb4379853d16be142c28983c719911f463d987b906e20d9c04a8abf042a107c37887bd8f6a1ecc3dc8b750b660c2c01c847d13b21edc5b98559057e16040788aed01da0db41b3828c8b0306c4580447d846e05c408d87b50f661ee45ba830b0b6606c43d486190c2a183c1b9837106da0d9c0af88fb01da061c40b87d512221dcc32d847c86571ecc3db87b916e615443da8b750d8e08dc0b8811b061616cc0d887a90c321854307837306da17dc4ec815f01da061c40988170fa21f54454891109961dcc1bf843d085e2b1a11bc17102361ed43d987b916ea0c2c2d987b716e618541b9836d046e00e41958b590bee27642c0815e8bef15440d882bf01e62c022c0c7b30f7208dc03f893710f10cae11b87b90f6616045b4859b00fe1ed45ba830b0b6606c43d486190c2a183c19584ed09d603b436283b3030e111440b865b0faa24443b9432b8f721ecc49b917e846f1ee43d9832b046e2d62195c7b30f6e1ee45b9837106be0d9c1b681710236473c4ec82bf0ab218641b980eb134a1ed45ba830b0b6606c430a86c701e60cac0c387cf102620143e88151115201042658b3506fe0fe211bc7b30f7201fc49b800d09661ecc3dc837106be0d9c1b681710236473c4ec861906e603ac4d2858116d2166c00785f7166a01045d3808b09422b1c44d82370f7a2e64438838a8dcb185430383c50a7517de30c8615072a0fe22c0c17102361ecc3dc86150c0e0dcc1af86e50b9a17442e58b51146a2d7c0d5845f0a8226343dc87b30dca172c5af81710236185430385cd16a20d7c1b985d1146a06ac22f853b09321ed45ba85b307f617dc04f80bf134a031c567822f0fda1f6445885810e8215c403f818302fe0d9c17b47ed82e2046c3da87b30f722dd418585b303620dc41b6836706be1fb440780df030e00e40a291cf13b11b962b8807f030605fc2b8807f02e2046c0c187b90f6624dc3da86150c1e181c1b9837106da0d9c1af88a7146e05ec0d58b3702be20444ec80f101e62bb45ac825d04be0f640928b5f1856106c5c5843709ea1b948b6c20b0ced30ae3db87b30c32185430786070ca61c742a0845f082e0f14006839508892cde2b8807f07f61ed43d987b916ea0c2c2d981b1126e1864307837106ce03b40c3880f102e1f643ea88b1122215ec24c8b3704222afc0068029088a19825c5c07f0f721ecc49b86190c1e106c222823700192cde03f87b50f661ee45ba830b0b6624dc3db8b730f521854307865b0ca61dcc20d86c50d8e10dc2758b58946f0d9c1af82f6902305c408d87b90f6618541b9836d02be20444ec48a78ae20fec0b8811b0f6a1ecc3dc8b75061616cc0d886150c0e0dcc1b6835f0e820bd432c857f0eba22c435b86bd0fb20aa429e880f07b22d7c0c3812501da057c4ec48118f661edc3dc8b73057e15643da8b75061616cc0d887a90c320dcc1b8818710221f3c40288bd02a217fc01c80dd24ad219649b800c8697494c39642378f721ecc014802707220e6c59a8b59046e0d2a330c36706e2082c3dc87b5158e19ec57f923c82e31ed43d987b916ea0c2c2d981b10f6e2dcc3d4836d06ce05c43e788111216219432d86610ee62bb4362828d01da061a432c8650f661ee41b38371042a2afc441c203041230da432c7b30f720d9c1b88215247a2afa339c65b0c32183c1b8836700fe11f6108844115fe2b1a206c1b1030d0d2e3d987b90c320dc41b980eb134a18541b68163171601044ec432b8f661ee430c837106e603ac4d2890b114e1ed45ba830b0b661edc5b987a90c1e1b1c2a887730cb608dc265808b06fe111456342378f721ecc30a837306da03b4079816313b105c63d987b903621edc5b9861906e60dc4402817113b2156415f814f007203ac4d28235807e220a0b8c7b30f720d2c57688f1126e1edc5b987b50c2a0dcc1b8836d06ce0d7c0b8815f239e23ec012810718562d6414083b30aa208d415983d90552003435784c70c621b9a11ac37306da18540af88fb18560ecc1b8835f06ce473c3d987b70f722dcc3d487310e5a28dc37989a5055202241ec8abf22da0854359867322b505c647887b30f6e1ee45b987a90c320dcc1b8823716be152c0b889a501d628dc02d8a5f057a495439741718f661edc3dc8b73046e2d7c2a588bd103a1ed45ba85b303621ea40b8834905660f640998a350bae17fc06c81a082e323c43d987b906962bb43db8b73046e2d7c2a587a902e223ec92a872c82e321940d887b50f661ee45ba830b0f52) (ReplayFast.packedGroup 6 0x1a7459c847f0c8e155467d872d00721f3c1ef834905660afc4408889161a277448a88c502be206c47c811b026e04cc3958b631472140c0ce472d81861ed43d987b716ee191c1b986190c2a0dc41b681631756277402080eb13511a763d987b51436186430a869d00a60fda34ec7b50f661edc5bb869d057a0afc53186fd80c2277234ec3e500721b5c1a686c50f6a1ecc3db8b7701861ea434e89dd0ab21f543248a6300be26a43eb872d01162d3c1c68b5d01e62ff437e8bf68faf1ed43d987b716ee15640d888f9118a202c0a8808b01e62d3c1c68b5c8fab1ed43d987b716ee1a744ee855907ca00e436b81b1069a1b1406187a90c2a181c6008cfb0e6203cc47988f916ba23d4462838d117e202c5a7814f08f616c408d91a90a762d8a34ec3e50dae1a743da87b30f6e2ddc061805d00c226a4531864919f6333437e8d150d5e1b9c1c6808b169d1bf63da87b30c2a181c37985070a722d8a372c7b50f66286c34e834d0d8a1edc5bb80c30f520dcc30a836d04d60ae4530837f0dca27740b180390f9e1bf459c47cf88fe191c2aa8a308dfb1a741a68a6106e60db430a81630f6a1edc37587b314360e3402e8b4f011626a2372c7b70f6a0d343d98b77018603c431d8c008d3b18c41a687b50f660dcc30783670fae1bf40c88ac5169e025450d4411967227740f38b088767300465884bb19f50d363da87b312760ecc46c834d0c3e18843f6434d91b20ecc37e834d004a236402983b301da1ed43d9893b01861edc3d486150c1e181c1bf86d709d22d7456986e70d621abc208853916de2d8c24d9261170233ec34e91ea869b014c3da87b31276186430a83f716720d342748029074910462d0840b882200321cdc8c511ba1a8a1a5c0a9147103f60ff8c4c80a70de407e88d900a60ecc37e823580520032029c8d901fa0de43dc87b50f661864307837306e20d9c0c88053046a2b1c33d83f101ce03ac0d1800d0f660fc4013804f06960ca6297813c846b1bf43db87b506da0d9c3e7800d07360a1c37540538c1e186446c836706e60644194823506f2014c1ec836d06be03f437e87cf05521abc3f687b70f661c6c31887b50dce0e34372840b0c9e11023e7c6310f6e1ed435a88050dcd08d61b9836d0c2a057c1b3860f03221ee43da87b30c320dc4563867b15fe30146138235069618c43e780eb175e05144a447cf86f2009c1f283a286972bfc67f8c050f66185430784ed196a12ec508809515590ca646c80fd0f721ed4303837306be1b5c37e8ac70cf62bfc65a842719d6166c0bd87d50355014e1b9836d0c2a057c46c80fd06f21ecc147834b0dae1bf45638aff0cc2272c3da87b90dfa19ec56383670c1e0dcc0c887b30cc230146138145029208d4006802b065226140298a968dfb1864307843d088a194c3b846d78c6233621a5c28f23ea0dcc1b6861502be0d9c307819111b21b1406187b70f66181c29e834b0f9e209432f86d714321bf450a48258f6e1ecc5618ab50dfb1bf441246d7851e47d430a86070a7a1b1446c83670c1e0dcc0c8836d02be0d2c3e781b306f21ee43db87b50f661ea436b893316c203cc0928b5b184e13b4432867a8f9f1ed43d98b9d104a2d8a36bc559056206cc06187b30f52185430789330b660c2c36b80f30ee61924323890b0f9e23c439686fd156a2d5c52b8b2f011202542768a45071a267a1a5c0c30f6e1ed43d987a9139626ec4ed89dd13aa21a418485b30566197c2a5834b0ee524ce2d9830b126923ee4888817918a205a36bc2bf0dad229e357862a90e30f9403448698f6e1ecc91d4865871a0f1a412c125185d204635a862a900b0e6c00647ed8c32183c3b8862b0c6211123ecc6310c551f5e1b883670c5a08523eac3790f6e1ed430c860f08be105c20e861f0c4a194c1e286e7071a11123e8c3790d6644ea3dec7d710491dc63dc87b50de318b433b45118c920af443486a4898f0f94033447d81861edc3d98b2d0c9229420b8c7b90f661a4207ec6190c1e0dcc1b8836700fe01ec07380fd032205c456386f10f660dc41b3821107e308d44b18095130908d6045808d13e905c61b3860f00fe18641b887b90f6a1104316864f22d903f630c860f06e20d9c1d98441087a13a41f840c38f721ecc30c860f06e60dc41b3893702e2285c0c880fd004a08d492083b30186003403d84c701ce08de1f2806481870d9c30783730f661ee40b88a17032208d41d980fd004a1ed45ba89370c320034339807f098e110427480c316b108d61b3860f06e61ecc3dc8171142e064407e8025046a1ed45ba8937001a485c339816d165234645b487471a4219443b040fd81fa08dc3d987b902e2285c1b3860f06e606443da89370f6e0cac23e87710dd511f63d987b902e2285c1b3860f06e606441958237126e18641b8810d0e5211041f8c20b15a50cae3db87b50212042c37540fd846e1ecc3dc861906e20dcc07589a5046a183c1b38171142e064449b8615176603545ee807b01fa27640208b35065600a421e844507e2194c22f841d02d2032a195c7b30f7201ec43240fd8f661ee40b88a1706ce183c1b98191126e03f211bc7b30f7218641b8837301d6269411a860f06ce05c450b8191126e0ecc5d980d517ba24cc03d8a5f007e276407ec0fd001908d61b3860f06e61ecc3dc8171142e06443da8b750f6e)))) (q (q (ReplayFast.packedGroup 6 0x140e24685b70c39130e3d886a2898306ec09a81aa8823125407343cd84621a820c8c1b903210ece17f8802874b04dc16280f4873718bc1d143958c5e0e9a1c8c55d0bce121c30e42fd8c9e1a620d0c5ff127206820c3c1b105fa061a1b9c54d024205321a5c7ad0b5a1b343b9427784e609e476141858d660df426d84ae82c317fc487814c81eb15840af4053830a014c3da87b306e20d9c0b080f5004a082c2088ac518aa07f464040f58c1e18640c28277087a03d403e87b50f6624ec00642b98d6e1d7a13bc7b50f660dc41b3896b0422198456241e187420e943178440830b03d43da87b31276488401381618f6a1ecc3db8b7701860dc41b6836703ce298c3248c4d041631e40fe8ac481eb1ed43d987b716ee030c1b8836d069603d40b08bd70c8e192459c8a6307ca079a0b0c0f50696014c3da87b30f6e2ddc0b0844f0a05058607a8bc500a62f743da87b30c2a183c2618bce820f082c21e867a81eb041c1a580530f6a1ecc3db8b7701861854307837106da0d9c0b0828d079a2bc43248a6303ce0f9403084c109ea277407a8b5c82c3041c3da87b30f6e2ddc06181610c92298c061837106da079c02c87b30f6a017c4d480ed07660e5401c87b716ee01844ee8559057e0e443d481b502a22804405416181da041c3da87b306e618541b6818513ba078413b8160830b1ed43d987b716ee15640c2427784ee014c68887b50f661edc5bb837106da263414f8d15039e1c9c0f381850df909de0298d11189a1ed43d9836d06ce0a2464d827315e10786083834b0f6a1ee430c860f06e20d9c1f28025238e01fc339820b087a19ec686418583c200e41ca818483c31ed43d987b716ee030c1b9861906e20db407481e703c106163da87b30f6e2ddc15f8b8301861ea45d5815107660e6c405410786960ea43da87b30f6e2ddc0618b3908fe191c2aa818507ba221c46d880917060f34076810713ba0afc0a841078f661ed413b8af101861edc5bb8b390c8e06141e68b83175611fc2aa834b07520f7444288f5117e1ea41b9860706be054c08380ff0356308c5ae8a1b1472065c2d785fe84ef061406187b50f661edc5bb8b390c8e2eac1e680ed1706014c6888c4d08fe15541a583a907ba221c46d88091112231443587a906e61864303837106be0ae413b815113ba054c0d58c23147206540738355047626a21e6c0531a2231343da87b306da0d9c1e641858f6a1ecc59c83730c320dc41b6803901d226a402181848a072f745eb872517c1130e27584b916b90e463da87b312760e42227c6b9228d0d2e30c834b0c2a0fdc3d987b50c320dc41b9834b01d226a43db8b7701862ce43238bd701aa2eaa1c8c67300190d2e06187b30f6a1edc5bb83910c8e2ce43248a6300be26a4241806113ba156415f81b300b2186430a83ef076600e449d8607089e054440388f50fde037c26084c3001a044c394846d02ca0d2c5aa44c38f6a1ecc1b88367071a2d3c046820b1589130602987b50f661edc5bb836d06ce302c603828d17d62634578827317e1113e02987b50f660dcc307836d06ce03b40c8828d143603c457843958f6a1ecc06183730c320dc424180e713510e4630c8615072a0fbc0138390879b3004146827915e10ece06187b50f6608e411d8a6300be26a21cac03900a61ed43d987b716ee030c3d48b3908fe15541d983cd13ba054c6888c01072a0f7c44488c511ba1a8c899823b14c6016c4d4439580a61ed43d986150c1e0dfc26283948823014c3da87b30f6e2ddc30a860f06da0d9c14684f515e21b2c5ae43cd8f6a1ecc3db8b770f520afc59c855500720ecc08d81b3029e202c46288f90e5e1bcc061847f101a21bc44583dd118e237449d86190c2a181c5eb83cd0bfe113c2868b5516c611b429c807f0b36195c20d869f0cb646321e6c0c30f6a1ecc59c847f00721edc5bb8555023606cc15f814f101a21bc44583df06fe1ea440588c511f21cc40a1805306e6186430a860f06e213045ae84f5004a039c03243b38f6a1ecc59c803900a60dcc303835f035628e41e689dd1a222f5c611819707650f361b9861506da057c01283918f6a1ecc303893b0c322f5c666800d00fe0e421d9c1af0f6a1ecc3db8b770aaa030c323847f00a61ea430a860f0c0e0afc0908b630a821bcc39788f311ee23e447a88db118a22fc443880b0bfe0f7c0a884c306fe03b41cac4f516b90e46673846d08962d521a6c8dd118a1fca1a4c391072a273a029c34d06e6183c1b3819100a507864d487f114c5014e3d987b5069a1edc5bb80c306e6186430a837106da0d24029816307f210420c2c1e714c5014e1a487b30f6a1edc5bb80c30c32185402986470a062ce2029c7b50f661edc5bb81e10ab20afc01c8a1b03621b143d4873111f22314405814f023623cc47a88bf069a0d241d986b3196230043728af10c321854303836d06ce014c1f78ccd030a2ce41e685ff0a1e2d8c2a09137050d07861a486190c2a0784281c05307dd07863d987b500721b9450d86c50f6e2ddc06187a9167211fc32385550a06298c11c82bd0e6223cc47b88f511b6235c41a86a503c2196c52682091589140e3d987b513ba2bc402d89a90f6a1ecc8e8808915890ece3da87b30c2a183c27683b316b90d263d987b5143606c41a686c50f6e2ddc06187a906e618541b6837f0dae) (q (ReplayFast.packedGroup 6 0x24dc16a801b139e28441398a1b0caa01e41e583c10aba05c44868caf1ea242e429a842922a615c44458a191c8a187447483e71b49286635887770ec5243603c8425130e21d489e88bf03de199c10b869b0d29238e32a8079122a238c78d8fe9040610a449b890d05aa148c29a88ed078a111c201888d112623248ac916f11d6095c366849e91db312462683e107ca18746b7858d0022222c70888e9805a035447648e38caa245450b801b00f207fc49b82d5139e285450c48d191fa18d44748a17146a3ee421282031015223e25d88d09017195403c893710160b541e2888f11c528d631a88e9142e23f432a807903fe24dc16a888f1436202e1e0855d0e0e124c35683f90446078c0e647078d2a1a4410b878f03de1c1c405883e91d323f431a807911d23c6c1018429126e0b54447840322a6111c2b883c511160f947088d6f146300b406a801111db1f043f1809a91d3195448a88fd0c6a01e40ff893705aa285c4478a1904e6095c4258851109221344749171119244f44764a1983fe01e47be85230a6a286450dc3c5088e24d250ccd111a1e0f841f2861d1ba6163400a888b1cea00b43e3882f1082272a447c88f111a224c44b88e9119245bc3e688ed8e0e128c0f7878f0ae2085c4764a178852243250ac2731423095c4eed161038d23f631a86390e0a142c37d88fd13b9280614f81d093bb277483289db1ebd27764fa84f713ba0f224facf1b13b63ea24eec44713ab01e40ff8429003627524edc29f246927660ff8079084a008c4eac9cf080523f627b865500f210a44868fc703fe24dc16a89d521be09cc12b88511092225445e88fc93ab07fc03c86b1122a425c01189cf22a615c424d876307161d9c43a88bf0cd1273e446889722be1f344e5c1c3135307bc4d2c1d3042e0732486c07907f60de41e483c7088e119423483cb08062234449889722be45248ac87cd04ae09ac4c3890d04e609d46268c491f723a8c8f980290316139408c4987803a0e1a486c655040607bc10b81cd03a626147dc890d1fd1261600d81c2922b0ddc486c6b10fb123fe461891c91fb1b3c24d915291eb00841c548eb840610a433448e3888e100a470c6bf05ea099a46dd171093d234601088cb893e45e41c548c78ae2111c20348c58036071a45cc26b04cd22d644a840690e313a431888268a2308e4288486f864e484a0f0c37703c117de2d785f6901b01ec8fd45ad80fe20322a9c5530b590f363d883cc82b300940ac47ad804e21c2263c027098d0dce0d983728e631ebc398472f8f5e1cba395c7af0e551e5e3d587968f331eac3cc47938f561e4a3cac7ab0f291a7e3d8869e8d4b1ec43524151836605420a6c1b30299053e0d9814e8edf1eb43b7485f90de217a423c86f108d206643788189113231445a4861918a2222411c8c510451efe43087be90a7218442947fb90c21fea3f3c8610fcd1f7e43087de8ff322e43fc47e591721f9244cc8db1131211646d8844915f23d445748a991ea22a2442c8f51109215e47a88569167243445948b1922a22c2460c8d111c51fde46887f6917f23ac46547e391d61f8a3eec8ff0fb922f647e88e08bff231c2ff48bb918217fa435c8bf0bfd1f2e45e85fe8f7722ec2ff435590d60d52002c7bb00091efe3e58004836b1efc002419b835e066a0cec1af0339067e0d7819e833306bc0cc40df836a037a412c659104913062f584c08a1b1784286496b8f6e4762208c1bd082103d60dd80f487370ddc1cd434986ee0d221a5c30506950e561bb8394830f16a40c3482786ee209a4b1c48d240d252616491ca81d706f407540e5837a0392071c1bd01c503a60de80e887470ddc1d140e7837a039a20cc37b083106ae0db81aa87430ddc1d043a786ee0e9a256c37d095912ae1be84aa89530df4254493b8f6244ca1cfc377073d0f1e1bc83c6878b0de41e244af86fa12ba258c37d096110561bd8414883b0dec20e41638376058a0afc1bb02bd24e6359915a882f0dec20b441b86f6106a433c65322d51e363da878c8e7f1edc39f473d8f6e1cf239dc7b70e751ce63db87388e6f1edc39b47a78f661e9a3c5c7b50f151e263da87888f0f1ed43c347858f6a1e121d2c1bb074920ce0ef835510ce23d4419493784b6213c0f849358852100a499c7670ec5243e34d84470d2921b61aa85ff23c621b2431c86306a9242e1aa886f10d9240e12d81f3109f470442748f388d20f22476c6550ec21d9c332869b0d25222e0d1922e8ee701ec3b94887851e096a440c2a7246d21a631c8d2290cb009c1fb484380a203223e2c7c500090ae63da87b3057120d606a80b4904b1ed43d9859f0d6e1d7240dc57105aa45a2406c59b0839202e46888ec900f234448147ef8f6e1fbc5234805999a34542838cfa8e4f1edc3d980c316da192452d43d98e4e1bf43da83d90e4e1d1458247f38f721ed40618b670e8a2c7a3f7c64916251fb627686e68faf1d3c8ca84a28fab068c0a047cf90861d3c43089068f531d143a191868ee7068c068472d9a3e342436b8cbc8e4f1ed41ec8af30e862bd237ec7490e8e014a372c7b5158e2c6c3a18b188d4701e48db46a18852347234ec019013519ce4c38999015e259a330cb451682197c54f45ad836203cc15d81508a1f1b4c36f862a87eb17a429c415982b2045a1f9c3f30c260fd2286c48523fd) (ReplayFast.packedGroup 6 0x111c22b84650a3627642038cb1195e15c465e4a1b8d7a0df432a862b0cb623a431983cb143605c41e4851b0a4e2d746578da507ce164465ec61d09a612ba5aec1ff16b9286e03c81ff1dee111c22b8465078227642038cb1195e36942b883e9197a12a2474c6bd06fa195431581ff00f23bdc50d86bd072612bc2b8842922a51d863b088e90ec22ce631a8fdc8383099c13581c091d318e459c86550c6a07fc86988e921592ce631c8b38952f09cc54b825696732ce435f8d0f0caa18d468f907a973b0f145ce83c69673343c59c91330c6a15c40ff80791b8e0f941e28447080e3bde00d89ce9673343c59c8ef7226718d48694ef78caa07fc03c863519f233ec6e383e522660f141e3855b08ae119430e84e50b7e3bdc3b1913f05aa37e6415913d03e1371e6e3865503fe347c6fc907aa2670f941e284470806009c20f83a09bf301e400a8a39053e3dcc0178a569a3f09cc52f4d1983e2213e4278258967319540ff8079111a225c46487cd08522ce2687c655122a33ae31a910c99b30f941e34cbd89a61872617c571095e30ae2598c2796aa0e2a605c4d5095d301631884d7074d30061e2846507420f1426884cd08ae18725fec841248e22541c38a17942e100a2c8c5850b2218725fbc4d709592fc635e84b08ec3196c3b04beb893e227c44d88912292100c50b838297bb0f2c1e24a6394c6128a5e7cb55070d2f1601780130f892ebe0168e0a97570f2c1cf4ba7880e46ac25048d58caa2452383c49f005a2282182c07903fe273c201844714720a3c3a08655101620ac0e181c703a6073410b81ef1072232433386690d3608e423a83050e0e130c36488d4973b119429e4b998066295a5c5c02d1bf12e1625e849e97070a445ac4b819142127a5bbc38701361f9c43d4b758f9a07ba5b9c02707ca47da5b7c2bf10d92da61f083c496cf00545284899913222ea5b1c1ff00f2295a46ac76f24a223525b0c15316bf00940344b5d884a008c1c3880b10e92d6e8a5840296b309cc12b4b57831600aa5aad14900092d460ff81c6969f23fc3cc4b3983e219a4499c2d512652cde0e981ce966b1c943674b0996022c22597c02d0f7d2cb60a28013005e2ca609788010f892c7e01687c696371f1c42882569633068c0644b1383a207340d38b0d85860aa2580c2ed16012c2635886550eca1d8c3d1877906e92c1613a825696030bcc1ba4aff8ada045a57ac5c7063e06423d0c7a10d212bce16a81f095e322f44244aed844607324c8c42513212b4e06a809a959f07fc5564ac58a0e142c78a4abf8912093435648f5884a12ec47a4aad83b200540e14aa7851e074254bc28f04a6072c0e981c091a3101c27b844707911d8631a86390ec223447e386350c72195483288e104d6297e0ff84290036202c52f48d18ec218d437988d094c746ac8a94a5f9056071a52bc7c1000a44f48af88b983e2071c16a88b893eb074c0e648d186f2195403c88d114be3ee47d489f5084a007435f82f511c2295c31588910c66101437085710ec5297e32a807903fe006c4e784291016100c4158875088e071c1e2826b079623841c3905a94a300bc3e348d186f2195403c83fb093223444fa811b14a210a452f820310161f0252fc033005e384452f8d6e94a3003c528801107ca35ba52fc07b22fd23f68b8882e91a307fc32a80790036273c214880b080620ac22381c3038e0f140e9826b07ca07344708d95042e08a471b80d503de026c3f288408ec3195431a863900f2234414887611f8e07fc47e9097084a008c405882b0f82070c01981d31ca6296e11481cc91fb245486f827300362842474c42513b2008c405844710ea0f141e583868ec32344148811b11fa195431a807911d21d847dc8425003a295c101880a94af21d43e0838700660f2c70884690789202e03c913d112222fc0f784030cce085c48747618caa01e41fd84990de607fc49b82d50852006c4e78405080615c422383c9078a202c2ae86f50a7a180430287a108761d943b08aa70d620c743c64a3584e2007c50848e986f22344148811b11fa195431a807907f612643798915146a3fa451b8ea30052003403d84291c2229441f28d6f0022080c4744a51878a0f1c22b84650a7a291e305855b03c128de25e827518a128d632a891506f218d403c81ff0852006c4e78a11080609cc13884471e020f1401483e5001a374c03d88e91ce9234632a86350c7201e41fd88d11f8e3d7c0ff8a35212e109401189cf080a15c451b8a45851e28e60e881cf121b085c0e9890c946f3f1c84b8023126e284416a826b04e609c444590df1dc2394c3588a190ec6110c3bc88e9042636c4494802502a6143c08b4a35922a437c4c3c273003623b650881c7051e20ac0e8913d11c7085c0f748d191fa18d403c88d1051e07440e782170452074c47688e31f72384421289871082080c0f74987a48e22544c39233142f0f2c22383c4921b1f0c0f748ed8caa01e448a88e31e3638447f48203085207bc4208839107e22548b888c922b248cc24f88eb088e1b341e483c504b2148c29a82d511d9238e0ff81ef1072457c4c248d191fa18d446888e3142e28d47dc8203084a3c6c29a85231892313432a8079126e0b5448683c5088e115c201861d111a224c2c688c922de2864334849f0d8e3fa2486c3cb0782243251ac07903fe))) (q (ReplayFast.packedGroup 6 0x499a946c62b251718bc59952838f6a1ecc35b875d05ea15c416a886724b6085c1b8836d06ce0d7c64991c900f207cc4208895080e459e2238a80992f496c3db87b306ce0d7c4c682f70d6e318e0e4871c961f2c9c32782b92506459c433925b0f6e1ecc30786071502318c22781c9131a168464b8721192615e41e08b0e98c72a04433925b0c32181c6314c8f8c6e323a941c98d1949459e15c886724b61864307860708fa16842278a8118c708a423647718c9e1edc31687b50d5e1b9c25991f510ce496c10b87b90c1e181c9418675083e263463181c9251615c42d082b905aa1dc48b38c9300f246148a9477190ce1dc4672528b8f6e1ed435786e709661ecc1b3835f0eba0bdc23e8d0b22ce3292631c7b70f6a1abc37384b318ea459c63147f380f21fca5bac6351a451dc6328925b042e1ee43da87b30c5a1ac43b886750eba07d420f857118ea454c03c8b74a513008c8a7528386fa4a06316862a96d70bd43af4b27a2962ccc3178a5990ce496c10b87b90f6a1ecc31a864f0d2248b46798677088e292620f807903ea1fce5ba84028e4f1fcc31d8b6a88fb292423e86fd0e4d293e43387b90f6a1864307867b0cee0e3c21e4a418f721ed45208649157929263dc87b70f6a292437e8743164e2cac3248a4e94931ed43f98b6b0c9229643a28a4896d71edc3da8b6b0e8a2c828a5c635190933761c3914b24e52cce433810696631ad458bc64f0c552c5637e87b50f662c52587c7b50f662c3c599874516612c5658b874316292d2e31a863719b9219e9408867104b2d2c6668d170c72209468a4b4b8c6a18dc66e882519c1219e5a588672502194c3dc87b70f6a1ecc941867b0cea07d431092890c6a18dc66e8c410e3a2634011828f142a323a944c7b70f66333462686390046345438e898d051e285464d5283a50232a4433865324b6085c3dc87b3083e4a0c66686390d22118c00e80711a2a2f5c4c6803519364a1e1709285a30607ca941c7410f721edc1b3835f0c6a18dc66e898d003a01c417b8c8f05c207cc4209247070e190431e8b24995331b431b8c7890cf219c9408ca90c6e32c2940c65324ad492e9258386a4ff09cc57bc02315ed49ee0e99150a4af1ee43d9845d0d212d2e92b845d24f62d2a3e7c7cf03e549f6403883ea4f7194c1b3877106e2082a93cc2d50ebd1ea603c87a8a4ef113c2d048b5916a210293ac579094549ce03c840295a701bc5694a3180de28c21cec37f00460e72938cce50d4631d2937c36d06ce0a1c530526d80e224da935c5370e4149a648988d2a2eb1d148ba4a638af2298a48dc67f1235499e4c682f6820f1ee43da86190c1e0dc41b38106a4cb008c1e7876ca4c301c40f7525f80e20b8449b48678c5e219a92dc7b90f6615da92bc65302e149563298418a4a70b1c39e524f800e039c072824b00d1490e06880cb048203aa920c2d50d4548ee10b8aa69847308c6108374a46f142c59647e78fce225a912c13b0ac2058a90dc50b093d32f6212838b080a12cc65e5217851e073a909d18303e1481e03c8203003a2ff40f851ff806624ca8fdc52f23d716745f851e386fa48828efc315047a0dd28ecc02d126547063b2875f0b7212a28dbc425111d46a62b891528dc71ac43718762a32b123c356518d8a7204f25f5c4b907070e0c43a88910806111c5f583c8a30f054c08b516d89120f128b5d1df0f3126461eb8990a2b72244202514789ee0f2247ac02116aa23d289dc18301390e0e1c183cb078e2fae27b8beaa26f080c04d4ef7893e371e1e584f7078d2dd65ba8896910f221c0e84d1f87160e4e25984ae83830e4c0e08d0e975f00c45d74d0f8c72300631a8fc696bb10941c54ae3842e07ca499c7c1179e224450b476184b6133e8ac87c4873b0e7400b80131d350e766b380211a7d0e4e31a87610d7a0df432a862b0382196c03c8c4d18920e4c7dc8633084a0e7426d84d3099e3a8c499802108ae488c1e28f1b07960f9c5e7802f1add0e762128c49189a1af42578a970ae2115c20283c5111a0f2c1f39149132235ba1c9c6351892313452f8ae307320e741c98c0095c718d46248c4d152f1af425784ad0a36164252fc45716d124ce2c8861d0a4e2fc2405c7650eba0c4c3c644a986321e32182c2c70e75070625487610d7a19540ff80790c7218d40e090971dee1094011880b080a21d41c584b30b4a12b427b8304838318d431c84a90caa07fc3b086bd00f2245486f81c1152e24cc6d880151472297c68784b309b23b8489f8279105620b489e880b118207c40f786cf0da20b5410b86fb0ece19740e687630586079c2528363049a0a345714a5f80523b8413c8a5e926718d431c865503fe1af403c802716ba343c25984a509b23b8489f8279105620b489e88c103e224cc3684d0f80f20e8420f8405197b15c42574b5d8c7218d432a81ff0d7a01e425684b309b23b8489f8279105620b489e88c103e21b4416a87670b3a1d8a54bc6550d7a0df431583931437167435e84ae91d30a4412d41c1911a224c44b915f22b21f340f881ef05aa085c0e68a9703a6070483244a98ec21af41be86550c5607fc32d80790c6a23a43198ef7197a0f2c50d8b5d007212a491183c91ea2146c1fc84930d2a085c0f78b67108112a622384570782101c1fc85710ac612a265ec0790d7a07fc77b83c5078e) (q (ReplayFast.packedGroup 6 0x1a4c10b8691088e041c68e8c8914c7080c3f94a5d8852041c2138cb494b30a7c09d4a558f6e1ed45a6865f15451dae00f876a8c831ecc3da861f0c421d7c16a875d0ae202dc3db871b0e3a113c27b828f19ca19048b48c929497008c1c34a33a3da21aa4ebd15904ad24e603c8919a29a454a434c7b90f6e1ed45a48a550c922d32412d257104902de46c80b69077345431c8ccc8f2b18e468a40b78f2a188430f80b724ae31b44eb8639190902de30f9257016d2016311800c8a03457c0e340b7816e18843ca89d71696333205bc61f0f721ecc34986210f2a275c0838a33016e1e5431089d703fe18e462d40b78c0e18543ca86210c3e275c29c8217123224e43dc87b30d22118c22388690a0e14242808be100ea00d40f7883b230202dc4028a4b018520163ca87b70f66292c561863b1009292e199919d123a2926411819c90d31ecc30f87b90d2218843da8ab1156a292432e8a9d08121d74557874310d129260838a338c72346a48cc61f0f721ecc34987b50f7228cc55e87b71582014c3ca86210c3e1ecc30a8607042e275c29c8ab30dee1a442318be1088e2462519c63701f9275e3db87b30c2a181c93140fd820e03f468649398f2a187c92b8cc90c6e33ea48cc053006a01d43db87b503de2b0441d9181016e02d431c863b0666177411d848324d2130a440c07f0835215e061865d00a51e5630f87950f9301fc2cd841a8f2b186430781070c421e5420484af073211123cac61f02e11e4e32e8a848c8b1ee43da87b30caa293c91c86930d6e0b5410b81f31909094e12987950c8a041c3dc87b30c32183c2208857088e18dc63687c90852080c32a87930fe5215e3dc87b30d22195431b87c986e20d9c08382110f6a31b4670820308521da4552425384a6292a3cac1070f911e4e10b869284a7094c3578b4a84a7094c49c86d71696263493742538f6e1ecc30a8607169622048fa40ff8f721ecc30c860701fe094c32a86910d972bbc23646458c6e3312320c6bf0f6a1ecc5b5425381fe1b2c31b8ce081ff1b2c3ca80ff089e1db207fc7950d9603fc4c6876c81ff1b2c3ca8d0b0c1e181c2d08cf70c8232940838d1d07961ee43db87b50c0e0dc41b3835f0c6a18f4322876d01862dc45b28a5d0aea15cc1e2879308d20f1c64482f7122e14dc5929251186606ac16b8a3302fa1dbc36280ff160e072452481e904222aea07fc7b90f6e0db41b38253023e2bac4eb80ff05151e5632086cb07961ee43db87b30c2a181c52c8655149e1a4c35f86b10d6e0f1c29e86350c7a19143ca8a5d03922c1a3cac11b0f721edc1b683670c7a030c19687951232215c14982ad05122baa52cc6bd149f0de48d24a498f721edc3da8ad1159a197432f83c5088e1fca521c10706e20db41b3835f1a3a31740ff8c889107220c91e483799ee109466046cb8c7a1b2c32081070f721edc30c860f08822d1a365c6cb106e18f408387b90f6e198c3208a4d157520de31e87b90f6e1ed441b4867833a1ef42ff46cb8c7a1ee43db87b50d9620de3208b708d9718f406187410e861b2a366c4f709451b2e08387b90f6e183c30386370c6a19046698d1b24ee2d9215cc37106da20da083c867020e339c15c925b0f721edc3d986350c8218f432286cb19e6318c52e46cb8c421894433810718e2339c15c87b90f6e190431e864514b2297435d86af192e324c3658cee820f041c63c810705721ee43db914b0c8218f43228a5d020e496c3dc87b706e20db41b3835f039226348fa8c3719024724144827315d5041e43386cd0c5e041a3b8c02307151db65ba8d168d9b193c3b68771088e496c10b87b90f6a1b323f7c7b50f661fba4a4c079230a49ca3f7c75d0ebe15c416a91888ee32f7415c476da516496c10b87b90f6a193c540922d0cee111c20f81f50fe632a23b5c27903891b369168a490ced0ae65408447057231e43b58b330c5e496c10b87b90f6a225c3e686cd24c11dae43382b919ce31e4599862f0ed649ca366c1f516a50f66011876c85732c9c43386190c2a183c30387710c9e2c3c94782b907b233dc6388cef05c21b2c23e87ef0b420df422786b9236a0fba365c86724b61edc3d986cb19ca1ae463146cb8572219c67b82e124b6085c3dc87b70f6a1ecc4a4871d0e42188427b867703ea07b4420883f22e2456424f82590d9a1b2c59549498392496a1eccb270c9e2c3c94782b924b6085c58883d91292290c0e4847c94870a3c9418c8892934a3c15c87710f721edc3da87b30e3a1c8431086b909ee19dc33a81f5083e293c0fa825108fa25245218d0514c63202521c8671486459c9384a438f6e1ed42bc8ad916421b2459143d996222c9c3278b0f251e0ae412887710f721edc3da87b3247e290c38e86210d7219dc33a81f5083e293c17086fd07b231d41298ad9129211f256cc7b70f6a1ecc5728ae722ea2ba2527d25b042e322403c81ef108222548b384029487496c0e48b0f164e193c94782b90ee2094491f8b1106e20d9c23e8a430416293a521c2510f721edc1b683670512317c1398adb1486192456c4b11964e193c587928f0572219c30786070b420df435c928c8fdf1ee43f78b10a51f0944433925b042e1edc3da87b306ce0d7c16a82f70d6e1d7438d871d0ae2167427b828f22d2339463a928380f2240a587c64f164e0d9c1af8b0f2506) (ReplayFast.packedGroup 6 0x27fc32e89fa81f7014c3ca825301f6113c363c6f51a4503ee0298d210d921b1c08d860706be06ac03d8857020e183c1b883670b4203ec420888702fe242448882150f51244630783670321242630a860f021613ba443c47d00a60b546448079148607c207dc00f0e4e014c23e87f9248e03ec5ae8c0f0052330242bd1c704a51fbe08d860706be06ac03d825306f218541b8836d06ce1fbc8e7887902bd1fbe2d9872700a611f408387b90c32183c1b8836708821fbc363876f1222205c20680f30852274c32f821513891fbe08d860706be06ac03d87ef020e186430784410b661e54393805304a60de423e837106da0d9c10a86630ede2424488885b102e1034214885704d60a1c128800d110e0bd44418a85064e0b92443c01908fa1c9c214805318be08240e389c5105e05149238bb50716009c660485780a602dc3db87b510ae1ba435886af0ed9215e23e87270852014c6908c5511c2082464f8a708cc71ee41b683670d8a1b24146885714f6198c56f48578cba197c53847ef820e186430784410b66060c029847d06e20d9c076840d042a205c488876f0d8e1b243d487ef0222009401480eb14ba26240448a708fdf094c1bc91768f53041c30c860f08821c9c23e80b70f72209c52e87ef15351e5608386190c1e1e5439347458f6a1ecc2ce82f524711cb610b88868e4f041c57e8053020e3474390cabb04a51bf642b8ac68cc31ee43da8661153e2ae432e8ab68cc307d43dc87b522721982372c2bf0ab21cbc26180c38cfe23da029c25300a6030c227914b00a631e2061c60f0e82181c2d08053020e030c63e805318f2041c30c860f088211f43dc87b708522aca061c1070c32183c220847d0f721edc3da857919f633fc2148a81158d014e3a0847d020e0d9c1af8053018615c42bc86fd0c6a1c84684898d05ee33fc23e81070c32183c22084290dc91c8602986350186094c08387b50c32183c1b88367089e1cb422082110e422b1c3a18aa48187014c3a082530c1e181c06185a1089e1c9c396c47d020e18d42148d1a8e4f041c129844f093202dc07f847d00f210144469149119218d468d872715521cb2393c253089e292c62d46cd880e111c36683c881871d14083837106ce030c39383ff04221982061c0530f6e1ecc061474580a61edc3d987450187030c31d8b6c8e8b11f4214872780a61d04083836706be18d439392671a351b5e480913d03e2198c3a6405388fa041c68684290e8a014c0838d0d08fa01e43a0860f0c0e101444688c90f52168436b8d1115531da447547a988fa014c03c8405112e1f3408386190c1e2b4422087a88e8b014c1298745088e0f141e581071a1a11f403c8cb1084a1014446914914963132029c2530e8a111c1e281071a1a11f42b883fd0af21bf467d844f00a6481c65840539a2a041c68687b90f6e1ed43d986d71a221da402986910c4a12bc1c686f516991d160838d0d08fa1d1421492728e8b11f403c888d112e23243e68ad108fa041c6868aa90e8a23aa568c0fd03e12aa60838d0d0c32183c3cac85708822b1a129caa9016e094c63c80fd016e094c30c860708da2bbc32a8d1708fa31e4666844715821a8c1708c9b131a1e52560c1071a1a2aae214847c95532b445608107016e094c68687b90f6a1864307837106ce08345558aa90cba110454c4ad1816e094c666847d0f721ecc225869704522f5a566c2170fe52b0605b825301fa31e255ec01514711c8608382031a3511f623e80b704a6339a23ecce70f721ecc23e86930caa33dc31281d1051e1a5c63880b70f6e0d9c1af80ff0c6a33cc227898d0e36339464982f709ee0f0458a923088fb02dc6388229179601d467380ff042e1edc3d9860f0c0e0d9c1af863519e6113c4c68ce519262aec67b85a105ee0b8423e81f303922104390871d22e213dc31284a302e20f0458a4abb816e1b2e35b8a4e8c831edc3d9926a87ff041c30c860f088102de05b83ff18e20ffc05b87b30f6a187c31086410ebe33dc55d8cf30d961ee4348846917961edc38e828f0d26085c03a898d19260b8448146cb816e187c3dc87b30d22186430386ca8c830ffc30f80b7159a02dc1ff8ac10f66187c3dc86910c32181c04f846d0c822af255dc0b707fe2aea566caef17952b0e0ff8a5695830ffc05b836706be0bdc4c68abd99e62aee31a8ce6956b14bc2584837820e20dc68e4a5594aa2d1a3d4c2d50dfa1ea23f7c65f16791ea63da8ac7168a1d1437243ff8c3e1ee43d98693042e1a4422386210f521fbc55a842906be187c3d987b90d22111c3108693042e1ea43f7836706da0dc43da875f05ea47243ae82d50ae202dc08386190c1e11043db8ac707fe224c8ac825b051e1c0438e8c84956b041c63e4ab3968618ec5a04a818e862d2431d8b4c8cc31ee43da86608f53041c3d486a1020e10a46868c7d110601cc30f87b90f661a4c10b8691088e041c93088410c6e18d444a8cd31a36101c227857919fd1ea6083861f0f721ecc34982170d22111c3d48d0d189a08243f98c788f53041c05b86190c1e110455987a915012ace083836706e208543da8ab191062a923d4c0b7020e18643078441158e187c3dc87b30d26085c34884470e861ea41ff888d22be041c1b38371042a02dc30c860f08821ee43db8c3711062a84551864913092a0630f87b90f66))))) (q (q (q (ReplayFast.packedGroup 6 0x232e2f085e70961224e1e78388910f16645f84883849a0732440c55d04a521a62038857a356128a41dc2c724a61cfc3869280906f21d4412c89124651fce2db843c8fe310d41f180fa8fdf0cfc09c85eb03551fb606980cc8f73091418780b687ef124c1fb47b7836e06ec52c47b38f660e2a3dac0750f7d1ece8bc84a08f530bdc0bc47958052044a3c9c6c109591db6012862f09b2209c8fb84ad095e0fb42ef82528eb3156c3a1c5e701f51c9e3ce871a8e431a4c34c8abf03991bf60a1828f027d1b562cc841a8d8f1afc13346a18d7e0992331c2c70e7d0c1638983048cc3157c39e465f8ab6129429e4645862a0c3c1b0835704ce0aa2320c5310d7212b230ec2d10e7d1866099815e8c1f17a4307461580f60332307c3410e321e9a303c43724a916462b682d302c5140e281808b012a25da281c9eb011a255a23ec55d0ad604fa227c56d02bd10ee2b6873e87ff1b5418c862b0caa1e2a1c8c15b07da01921bac5b70b7a12ba1b8c4d50232044c16591ae86db0a640e7405380a6477a1b3c05316110d7e0298a968693014c2c842b980a62c02129c0530a0508560298390841b014c90141ed80a6482a0b8c0532419041e02991f281f7014c30e40b786ea014e02980b70cb21d0441240b780a602dc312925701f632a207ec1ff157903ee07e80fb05c2014c05b862524ae041c6478c9a820f02dc312805324ae1aec5a5883a81fb02dc312805324ae041c07e8cd30c6e343207ec053016e189492b8ca9016e18940299257020e0dc41b3820d02e207fc07e8637188105c605b86250f721ecc349821700a605c4231925701f60d9c1af81ed107220fc4648807042a107c28686690ed2094c17b8a8b0e862a1a129c0b70c4a014c92b8252842b02dc312805324ae03ec3dc836706be22042b8874d0ed2085417b82538d6a1aec5a58d10842b1e4c54440b780a60dec05b816b8cae18aa087c02315ae0e2207dc0fb19c2014c32b925681f718dc68b4053821e014c07d8c3304a61db41538640821f0ffc083837106ce08543d4810f020e220a087c7270f6e2a8c37e87210cc211f43dc87b3233e19543498447159903fe101926081f71c9c55580fb0e4e041c3dc87b70c32183c1b883670882085452a40fb8236041c30c86150c1e0dc41b6816b01f600a452680270572057c22080eb0f52220c3dc89c512f22a843f88a3c81f703ec087816b001e1e5407f8253089e1aec3d987b70e3613dc55d80531a42330441b8d0b02cf12e4465410f8f2a03ec02986c70d7e191207fc253016e497435a8a61021e113c07f87ec81f705ac3ca811b00a6041c30c86150c1e181c1b6835f0fde03ec0b3843b021e1abc358853d0552348c41b87f2821f02dc3db87b50c2a183c37386e9021e13b20b3c253016e1edc3da86150c0e0db41b3802906920a1c1e386e90d5e14f207dc7ef02d6094c05b865f01f61d6452740fb82d61fbc32f800701f6094c1bc80b70d6e18ac331816702f61d6c0bc466388fa29740b587ef0cbe1adc3d987b70e3613dc129800f08fa198c6828cb91902223c03c8c07126600940178bb28cc7183c30c81070876041c3da836d06ce23641448883154a1b24538465f8e4e014c08387b90f6a186430a860f1a42342c331843b09d6330441b84b9167e2cf432f88d91535198e393805308fa041c30c860f0052293415c8d1708821a8433188688eb31fbc0b5800701f61b0c42b816702f21d640bd485786be0db408d82a90fde03ec3ca8727020e1864307843b10ae1bd492448578c1e1854275811b0c0e14f43f98d0922ca28bc59d812915f11fce37b86f915f51fbe3ca805304a6113c3f786bd0d8d1fbe129844f0f2a014c32286c68fdb014c363416b82d6215a330c6f51909197614784f7146d191605b8a4f04a505b62ce817a82d705ac07d806d0cba05b42b8817d05aa0bd423e8253016e1ee43d9837106da0d9c1af87a9233e19543498447042e100c449889722b21f3432281f311d247220b6c25301f619741b88367020e084430c860f088201b423e8727016e19842ce87a9080a224c8b78abb149e05b435884a1094612cc28583a722c91ea655587268e8b080c351416d88fa1c9c68481c118e905ae3a2885702da1ed43d9816b24711d1607d88570cbb1c9c029847d020e1864307837106ce01ec64482110882039c3508be504060cae5108979061302a405387f282cf183c1b38029032103ee07d811b0c0e0d7c0d5807b04a60de40838167001a293415c888307fe1ed45528a411581059e30c860f020e10ec07d847d0f6a236452e8ab081ff02dc3db87b50c2a183c1b68367051a0a1c35887450fd903ee39381070f7203fc184830b01f6059c1ff8a4d13da19744f940ff8236181c1af81ab00f602dc3db87b50c2a183c1b683670fde215c1ff80fb02ce03fc35886e90dce043c0af832b09da1d14143432b820e1ee430c8371149a009c15c80eb1106279c4a789f30fe226ba07fc05308fa02dc083832b0692345c35080ff14090cae39380530f7220dc505865f11b227b20b3c11b0c0e0d7c0d5807b10ae183c1b3832b032103ee3da87b301f61ea40b3816924711ea607d811b0c0e0d7c0d5807b10ae0ffc393847d020e1ee41b883670f5200a452e82151416197c4f647a986da0d9c3d4828d0d92238464f47a98e4e1ee41b68367051a) (ReplayFast.packedGroup 6 0x1d32940c1c724ef19a4938c8bf105549be1e8810ea4d718d473e5269899e0962933c3d1179d498e152822703a11c761478936868b0d1438e525d866a02da586c1d1161a0732924c3352491496e1ab836306c20aa456a52558c42495292bc3e9078d495628d8ab30959492e0a98155026e073c8fcd1f903a11d0e20e8b6b0e85242614b8909039d492619b81d0a47f180430184f4a47b183430984f4a4731e743ae523183ca073a916c6210c3e1a44335875ca42f187c35482230d294836162815ea417115c3538aa4a40f06ec0dc8110a40738dc31a8e3aa3eb38948f9c6351c55477e70886351c2d475e43d838aa39f0a3c0e551c98c6e38da4ebc1c5105b275c4164e598b721e12729d1c71cb218d472951c78c7218dc73b51b99062214c8b648bd84e645b2326d15f229222f40e283890c9a1b3a8d1c6371cd12bc657886d0a33f20bc8bcc85122db45b40e2517590ee45bc543516d83a6485c12b51678c6e37ba8b2c6371ce9458e31082a70f3a2d1c0e7871d0a4a18728a6c29f04c9452e1508264a273008489bc8a510f6127c1d883889d4f0f9c1e24d2389d6159c08847598b6a16f420d46fb8df61b3a36ac5990daa1d6420e4d218b6a03ea68ed15f10924572279c897080913c6279860b09e12bf617081ff16ea2bf268dc41f0ee1345e8d791b10ac20f0a68ac11123720462688c5711a15343622e8419145f28bc20e4d0b883e106a5b7c1b316dd34263d59162957701cc55d4213866a084a412c07710490ffe1ff84a88a231ebc288486f8b9e21ba519c1b314652f5e2398bd68fe30f843f84d0580e244da664c48519912f8600d8be0967710dc59d4ad380222b4a1c8c029072132a62ac8ca88edf16cc3b74bcb8ca62f2a67fc631005213a48fb4cfb8d8212c230cc2c50c31197e2ef865e8dab196436a4b478d6e468a393c6b70e4d16b61be85ac960301f45804347868e2d1a21dc2d308750c162af8304889f0b4c2274cf78d8209a2679c6c104cd33be00b83d70711339e167815e99cb122c0734ce186f218aa669c6371c21333655f826499931834309848707460e8431884ee998b088c0e84cc1854e074265cc5550c8e1cba65ac5b90f1132c62b2873e90ab08c42614293829e0a4c42a88028eaf31e4304836506ba1d5c3d386bb05ed32a615f872e994b1bcc39e4c9f8a6e0f1a649c7491925326e35e862a992f193c5b64c93864e1e5a647c79d0ec932261f78064990b1a3c91c49f1837a06e44bf808b13e132062318b3c96df15645b74a038112280a63ec37b0ca618aa63cc1b7037205f2541c041150531d601d87c698e301f42318b0898db460c9304c638542074242bc857080908460db83650c3618441b784410422288262fc0ed08191b8610b80c887ff1b841ff4c5b91f21cc262ac67f0a85313628484a294671ebc15f855914661cba620c2a1246930de2838b84943316dc50c4c33878a0f241e584f71555303e6078ea709763ef2607c4b9097a3a6a603c2e904cd2f961fc8493091a19ea5f0c1fd038529765d98a5c97bb177c29d4bd78a92174c2ff44e389ba138c07d4bcb886e106a57ec1ff15fa07c25dac2a713192ece1e3848707912dde0f88b75a2f6071a5b8c315050d2db63579280847b0c7411e820a96d7106c242841c96cb194435887750ec52d4e01383a0969b13042b0813506b2057a48cc071040610a448c4911802e24425a5c84d113e0964250826b169312cc08c4b478be21e9a5a2c4b916692d0e1bd85ad0b3618942584b418cb2202a3acc4850d7a0dd435e8bf10eb212ba59fc4bb0941147e28f84aa967b195c20e4b3b8c0e178420d4b27964e2bba599c20913092c9e5888463164d2cae0dc81bb138603cc4f44b27837a06dc03680cb16212c960388c68964701c46094b218c72306a408c81105512c5627b813c949b000c5264b1180e201bc5de4b0f836e06ec153813a961306f40db80ca960f185c0de861b0376018c035802707dd2c060de81b708be032a57ec00315f7277412c4af980e601bc5e44aef80e22bba194c1b703760ca2577c07318dd2bae206819d05fe203a574c02324952b9e2ee8333033d1dbe185876e95cb06dc0dc8178959b06dc5664adf8d6a099256dc44701952b660038ad7836e06e4568c2d502f12b360dc817a958f0f5c1e78b9a95830794540806a94ab122c52a4abf85920b040e74abd8c42189418a83190cf9084e05b82e90551083e10783630425209601a844b104a1f0255dc42716ed2ae603480630aba125407d45438476120c261453f8a86180c29f4ab78c4a08fe0e881cf04ca09a419b823f059209fc05b4ab38ac6156c1e34ab18a4e0f22555c49f22f20e22554c07d08be1062552c3c90d2a1a5c32a860e953f475c8b686ac953719648e64a978cae2a2e231841895130a8c0e84a878a12127a540c2c5039d29861e283c90aba14f252ec3f9078d29662dc878a94ab090406080e6949f0f3c1c34a4d89721eca521c5ed14830d043d34a3d8d2228de34c824384861ab2517c3c5079222062ef88809417109c1c349ff8ed21b424f9c579174d27b62e2819093d717040c849e78ab615024e9c0d50095263611481d08fbf1f7c02549898b7a03ea221c537027d10fe221860d087d255e38e87230abe1cfa3efc7df10f524461e8838692130b3c09d404d828a013246cc57910d1)) (q (ReplayFast.packedGroup 6 0x502631a9020a80f18e47ce5405a6962cfa555c02315554de632c9378883b196420e508f8c72423aa01c4b30ddd50063e392f6a7ff0a9411281d0a7fb01cc80e53fb8a0e127a9fcc63921214fde31b9046a7eb18e482953a98cae229a483d06b0c6a4192382c7050dfe241c12d4807a2b2201c12c93a90e994fce0198e14a41718d472f4ba789722e9a479c46911e62634114936b078a157490583f8a7e318d48384907920e1d3a9f7c03327db01dc3e353eb898a2cd2595cb2b14e94fa681e8fe38c6a40da59ccb391fc5495e2919256a7cf00cc03b93cca7cb0b84019807527c7133c47453e19f3a4f7e31a8f96a71f008c25c938f26cd4f763ba86eea7b7116c1e453d9805e051409753d780661efa9eacf830c6a3dea3ffc7ff04ad4f4e138825710a64e729b9c6170c2213ac9b94a51802e2942619c42712652e9e5d38c32a7a312e49b353cf884e0e0a9e6c57911a31efc915889711a14f2e21381fd12714a7e25c929ea79301e43b0c2e10ec14f1e2bc82e123114f164568518a78701e42034ba78af2111c5d35271a4e2070a416c82d25fd4f069e087c4a72701e49c953c1900204c29dfc033277b142c91552b5802e4ad29b7c01d26dd4eee2178a30a7731af48d249ff84ea27fa253c4a70c554ede2e18444809b00bc02653b580f201dc71153b388d208a4552898ca7634c3412d53af80ee24ca9d6c6ef0dce0b343304d0d8cae34329d5c89722a54ea63b393a89937196464d53a984d61bba9d3d32f26d94e9613a8fcaa74712ec1c153a1852e48c29cfc2d504b54e7601084bb26cd4e6e00b83d7005e2f3a9ccc08b13f94b869708a370bd214f29cbd2e91c1d4e568c88666a7274e1497b539183fe07ba4d4c9a917c14c760fe8427142e20bc420931ca71f20c442988bca71b131475a538ba08218b482153899ce618b473a4b5b96b6292a9c3c1d925fd4e162128a169157206445552ef8f8e4bba9c1d0dd0c5a437a9c0c4f708ba0f2225fcb6703b220bc97f43d587aa12fc1c4537f80661f1a950d2a125dd456e8ad838aa6fb14cc9bdc46507914de62cf841aa6ef188430f879d245a1d7423284570ef603ea9bac18302294dce0dd836503720dac1448114a6e300bc693536f885e01bc613536d8c6a41aa6f6d36b1bd94ba6234822914b64dac9748614a6d711a41148a5b0c2a017c1e25369805e34ca44cc8990715117e580845ea6cf229443d929ea54312ec01092a0913334442504451913211429b2c0330f694d8e2178aa8a6c314841e34aa9841228c2517c52124ad117e554845f145d4d7e31b9084a6bb12f4250535b8042131461353598c6e41c27aac6371fa53d4e7a9862d1ea94d5e31b8f2ea637291451a52f1a636405288ed2f10c6218bc88e53558d3646829a9cfe70c5a3fa29a8c2e103e54d3e7bd862d1ef94d360f58258a69745c48cf48a9915213229a4d10b0c5a44329a3ceff0c5a3c029a2cef10c5a3bba87cd0f90c5a43ea9a0c01d26814d0e31b902ca6830f3c5e74fef89720ed27decfef0c5a18bc7de4fef9f7618c47f7533f8c6e3ea299ec20303e14cee7f086311f6d1936262864ca5db007c9765339a10a18b48435337803601c40fe9140a227444c316862f2161444e857863122254cd61049140a66710bc104809c968310d45a04e9b8036006474d53318c6e3d0289fc1fd227d4cbe1538a38a27312ec1da87bf22714cb625c8a86876b0ef41da8aaaa65700747c7532984963392744c01d00323a22993c2290e414c96031841100d14c6625d9318a6471e74390532180de1efa98fd16104b14c765f089a524c1237e25e8a868bfb09cc8cf41df9276077c2fe88dea63718b480b4a4f885e293a75dc27304e23aea449c4b911254c6625c8ebaa62f01bc5e75315897644e2059d18101653b4600f8ed0a62718dc80953118c6e400a987c63720f54c36147898ca61718dc75b53098c6e3dca983c637206d4c1613881c6a60713ac08a53018c6e3ee220ec59f08394bfe00f827103894bf631087330e354afe00a92bea5b300c496c52fb8c72443a97cc6371fb94bde0ff882f10824bd64d49150a5e721040f852f1a17218b485b52ef803e09c48cf52ed84f245025a8c01f04e22d42975c1d105860732974c24b25b94b9e78086311da54b961539292a5c70a640e852e18c3e28f296fc14301f14b760e692db83a20b0c0f352d9806e355296bcfb90c5e3f9a96acd670c5e35c21ecc06500c60f2c0e983d8a4e349c433352d3854e073a968c63721714b3e31b905aa59b09d407c490790a6241a965c8fd0ed54b2631b90a2a2eb0f4425c9174a58f18dc87d5175a2ea0e22962c6371ea14b0e31b8f1a99cf339c03352c18c6e35ba0aec1c902ba018a6adc031006e356a95fc02f22862b3a95ec62d146f187c3ce8a3723414aee01b801f07a6076402652b983a6296a95bc4b909763b9295accef005e2d52959c6351f9a0a844c652b1806e2284543515ba2b621d2957c2a114714ab631b8e44a5570a540e8415d82ba057c2b58066a5531804305853aa54f18d474052a59cd218d473752a3905e285e9238895142e292a950d24722e24a7e77b8388a53b14bc1e3529b884a24ca94cc289062e044a94bc425179d4a561eb81d9021d4a4e0ff8a38a523156c27a528f806e1f1a946c30d05111936011864ca5170a840e552838ed2) (q (ReplayFast.packedGroup 6 0x32440db81b9000e265e0bc82d5279630e232ec9970cba0ca40db81bb02760a9c6654a0580f61ea24cbc65d036e06ec09e8531189d140e0de81b90a0628144cb80891519313e31b86391a2520b6138882c8eb70d941ae875b05ed2c561b2835d18f212bc35e82f6961f06e40dd84d90f29133e2678b04873710dc1cd4ad9897249ba40dd22b0f8e15c4428939f18f1197632e83a9161e185c30481b70376463232ec81b051e197240dc1b7037604ea32ec65d1a0e06dc0dd8b151035197656c8c4f17ea197468382510c2e18240db81bb001652e409e84f70a7253046618c5319a219445b64c5398a646dc6534c53801618c49004c4f8cba341c0db81bb027604f4a56828f09ee314ca5d8c4f197618d46574c4f8cba09446838ad9036e06ec09d94ad027a13dc14794bf297250a4a6193d3189e10bc44754c384a252e46048c0329822fe40e08beca983001c39454bf851e206aa5ecbf304e230ea40dc1b70372206aa5dc251036e06e4a5d881b82f2206c0bd54bb8c62186c3088007297201fc1d394290881314e1288ad90cba185c30884ed11aa52e256ccd07036e06ec09d813d051e13dca5d84b318a6127c13588a5240e214c56c825aa97706dc0dc81bb02260454003826b04ae21448b884a319ab15c40bd465d9a0e09440dc81bb0cba4dcc0148113240e12cc1358c53836e06ec09d813d051e13dc628465d8cba2fd4a5692048cbb1974138827518a5197668381bd036e06e40dd865d19aa04ec09e828f09ee095c4289171093e128c25d8571196e05ec11b806d00f62ec45ed8011163d19760db81bb0276197409e4d07998e52b468354b9836e06e41b2835d292e0bdca5bc07f02f152d60038ae493c710a44f184f2a967109c9ad49e3923225ea108c6110c361104a4681bd0852100c44b897b040625e4184821092f72fb400c87be92df33b45fc935b195525460de81b712f6278c4a8809512ca02bc4b74951837a06dc0dc8951015e252a4f1c1b703720234054808b13bd25ee4ad808b13c5256e0de81b912f602544ad54b18d7652be35c86b7292d52b60db81bb0a6e04f2a55c609036e06e430885a1295301ec0bd54a7979228c45d054a5974205145fc54a397722e1c5968bb6994718e46514d079a0e18d467c54a18ae221a266dc63717a5332e66d86351995527e1fe922a984718dc611549d8fba06d2a4dc2f50b3a31e24fcc7a9292d278e0db81b913f2029c4f1549986f2469aa4bc60906ca18441ae82f70b4231e2234c1bd036e11a4065549580f603223d4c1b703720d941ae816d0f51524e30b86090d8214f41e448b5916a07baa48c02d22862ab293dc01f263501ae01181bd03762f3c00283cb22be49ec035548f8a1248aa981c61b0c2210f291cc6b72471097e30b81b90c2206ec35a825f0d824c0aa46c36f06ca082a5d4c63719f12b1e5638ba907a2332aa45c1bd036e522611480c8a4cf00c4933548780f252168aa927287b306f40dd83d88d9b45c444a86cc89bf137c27280fa90b321643974343998a07441a180b6a907109c8ad5473a8e6057aa40ccfb0eb2156c2f385408f0f1e1c3c685850b7e1d62a3fc73d0cc251f62b284aca8f7078c11081cca8f3088c0e6824d154929663c38a5928aa1e2aa3bc69308ca1e9aa3ac2cb288d51ce2b08567095951c635d914aa2631574898546f849603aaa36c55b0b7e03ea8f0c5d90f5608ec8f0546b8e3e1e9aa34c2eb0d8d519e1fe85a728cb1f2c459857ea8c702f40e6491b8986246c3cc546186f6189c31183770cee19f42e2848f0879517e18d820aa8bb124421e545b893615f2123c2470415516612086968b8f171c3c65445892e511263bc1890221319e633863718ed043612e8cfb0eb204340be817f00f61fbaa2bc317032127ae18b89eaa8ab134ca2149e5858a2792a29c32f033d4976160925c847f1ad411f4a89844e2a229cad39503dd29262ed8a4906a9514635a826693cb15844f2544f8d822cb45e2828f0fee09941359440a89b16d42f180fa958b2b142848fcc8eb31b0425747438eb21d0a8e1d1c30261512e165813aa89314fc29e855d0789511e3608264908f211c48f5445849e039aa21c6b3095d1cde2b487368f4311943d05441828a004c07c47898cf219d418e85bf0f1150fe3938663168d1d0e2ad8742a473195491c543d8b6a156c2ef80faa87350e48fb4aff95fe1bb2a1dc073084e10123a5c5790e9550e61d38881095d50de25c8aaa931347dc1d1855b131150d60bc85e502fd50ce0c58112a71b12e49c654318412071a41ac7eb10691ca61bd8728a85f12e444c542d96d617142224109821227b2684c5d51a11293e00e8a4ea56718dc9594abb803a2aea64dc37b19352a6e1bd8a9a809b004c02646d58cb21b5274dc01d1d3550ae35c914aa83311d442a4b3b8ca62cea11bc027046d2fde3598bf6a6f301fc9bc441d80fe10729d9c571030104be097941904ad23ce9d98a5b11e6093454f54298d6219443168ce0a84f432431a90cea84b1dd43ae54238c6a3f32a10c635204d507e22e83c493a70f5c0ec89d2a83b3a740128d68a83736cc0128ee2a83309ac0a18116a82f0de443c416b86f605aa44cc8a510f62262585c37b1615117e03e845ea3ab1dd48ea5415879e4222a09c639201150462838aaaa81f18e4819540d8c7218dc822540ba04e) (ReplayFast.packedGroup 6 0xddc59889f8821f0ca40358c1d00b2109c60c406b80d6043c194803b18520f66318816a870b12cc5d5410f865200ec0878c2880d70ca401d8c2900d6043e35a86b30d6252e2035c329007630a402c8c19085e30943168c7c80b30ca45918329021e307432b8329021e30741bd803b18520dac30d861106ba1b845dc895d18320e145188b8d131601ac01a83d91836001c22e941f0832016422281cf0c5a325c408495d93160ca43708bb9007630a4318810f183a0dec0de81bb114e30b44e88a3112b9274619481fd182525765c6823716410f66194802d12ba262c5c683d9183124e60fe81ee918f00d43e346e18652043c6388c1c865719441bb91b4821f1b841c2810f07f652341948c13007630a40de81b70c3618445dc8655122a10f419546e1870a0ca46098079037a06dc4638c790ae2454c44b87cd03de01ec37048c7837a06dc16a86a300f62b6a1c2c32901de304a087c329182603bc087836506ba31e417b83290f6e2ee416a8c31182601e401d8c2912721a8c0f88579088e112c4208c1f1836491c3ac8185078a12cc26b83cb18323a241c2410f8652304c03c948d037a06dc0dc81bb0ae2454c44688970fc21f3408781790766001c5dc898b003607f40f78ad301362e3418480ab07b228845118c19046e1432087c32918260b5408781f08f2b18b458b410f865203be0fe8c1080770ca401d826b01de2ee40878c1d1826304403981bd036e006c0fe81c7105e20ac44a913d03e207bc16a821718f2231c067410f865203bc6388bb881df1e54077803b04d60ca44e88c19021e262e1948c10821f0ca40de81bb131600b45c6802500c601940e983cb021d262e194898a93a300ec135832912ba30444c5d33718251e560778329037206ec259898b183e12e43ca8c18931712cc0778329037206ec58781131832003c0128329171a00b4608806f000a1f6c4e98c20928b06dc0dc807f195e05ea3d9c89724e5066600d914081df00ec362836b06ca0a32050c1b7037203ba01dc329007602843d9841f183210bc61286530c2e184436281bb037230440cc81150f9213aa0ccc3290142262c01d86c50c2e06e43088be709ea09e49cc81988f670ca460c84271839028619487b31772262c01d8c190142007403792070716009443d8b2f171902864c58329007630645f38021071621ec1948be713161b1430b8611007613d40cc8c1900421ecc5dc81b700de1efc0508c3918211ece4c5832900761b1430b861b0c2227f45f384f51452274421e89450f6527460dc81bb15ba282407889d08f6728a401d83291832262c00e8c1f0f6615c43db4a29865200ec60c841f084e10bc60e8c2500fa194c54549fd837a06dc90380072911262e194803b183206e40dd84b3098a04545f3419b8ed24a0201dc32903362ee401d8c1f131601cc4a28c1c93170ca40cd8bb907660ca44fe49458b361eda0cdc32919322f9c0cd809f128a0ca44c58c17065200ec60f8cf313fb0b5464c8be7182630444e6d13f03fa37e24c5c09f128a2574194803b183e32645f3832900321f1c428825905aa31e42ce8c3105c2304a4aec329037a06ec0168035171a08dc60d4945865201bc5dc43b3836e06e403d8178833709e460840ef8b3628aa01dc32919322f9c362861706d606f41b2861106de0d740dd8499097a13bc01d819901aa03bc5c64199837a06e40dd898b12ba03c44a2403b993212641948be7097a06dc0dc8bb90076305c0cc8b8d0026238403d817b295615c45938b010942306c45280310f7d0666194836b037a0d941b7835d037603be11b8c23183500ee194861119321b1430b849909de2f9c25e836b037a06dc0dc81bb04ea27f4514898b139a03bc593803b0e7e2b8201dc559057e09d425e819b114a214c3df8b0504b200ec190814f076606620cdc559057e127c25085cb0ae2066c63c881f05aa328412c814f18ea214264cc1b90376314e0148110987309e45144b9584e6275a49ac07312692b2606a8bb6955752740254a6789762aaa32ec01b187d0ca6194865d0f6f06dc0dc94a88cbb2b245338aef065231e416a865d0f6e318461c8b9503fa07c441c915f155a3262564cac90cba06f40db81bb0276009c11b8063039233043db8c5295931edc5644c9d83fa1a8a564c6110c36299c21e948d065219740de81b7037231846488c8b18722efc0bd9227084e07f40038ca294cf0ca4516c1b7037228ae03f817a932b06f40db8ac91456029c4ca49f780221f1a4cdc95f12fa02544cd4673837a06dc0dc89510ce628b4533808913ed28b605380ab14590ca63db8328989f2c9c2b89153080e111c4a8475b89661dc23a9c02303890ca60db81bb0ea60ca409e4753995e525c32e8c4f19163244a468c610ae230e465d94b505aa1d4c3ad81fd123224e464e841f0c5e19f265dc65d1872185c1b583650c22006c0fe8cbb083e10a464e862f0ca20e5433e87750512481c2774cbb964e15c432e81bd036e454c44688970fc21f3404d81ef042e5254593857122a6225c3e681ef111a1f840de81b703762efc5698309172a02ac51082370a1a288a657c59b0b3e52e2627c65d06fe31840de861b0c225234648843d084e313c4cb807b177e30e40fe922719470f645ca43298cba0ca42988c53994632324cbcc9118c215c40db81b9132d313e32e8c610ae2)))) (q (q (ReplayFast.packedGroup 6 0xec0db81b924520bd4036807b18ca523463c8bc101de00cc9b287c7112e210462782170a0607ba01fd48d02da32ac01f88e90f6e31940398c8b019e00ec0de828b196e043c3708cb3085208444bc811f023a0484184881b17822814656428b82da322c0678617037218440dd86c5051604445f984f504ea2caa145c6c506d60d94135828b0856167463c82d51a3123a60b6850318c900fe0b68c8b1956033c30b836b06ca1844a468c3b007e2e5c0128bf3050e52f44748cb30dc213d459581fd18c923a6214820914e100fe0b68cab291a30ec00780730076322c0178b67000a20bc3f088e9196610a41048985042200fc04d48e982da033c3708cb704e64cdc632416d803a033c9bc816c89fb142422ec037245507d640683c282db2bbc01d948d0f6e05b4108811d019e07d46158a1a83eb07d401d948d0f6e05b4108811d15de1f1c428811f019e06dc0dc81bb0856309c2598115022609ac1408007296a05ec89a899682db52340fa8aef019e06dc0dc81bb084e10bc22e8ce90dc210ac0b6949b0b3a001c6488c7902220b5413592688857185c0db81b90c2206ec27593730226001c91441f595de033c3a0803b0c2e06b430881f5084e10bc215842d16fe2fe4674948d08ba1edc37087bf09ea33b44528a1b098a338c24f8b3f0bae13f4a3241f5819e00ec0fa948d04221edc08e8121023e1efc44b81b7037201ec0b6922911d2206c4cb817a91d32c242238c7324e6338a3dbc7b713bd08460dc81bb12ce26ca0fac0cf03ea08445fc803b006652345f68995112e23a2108c03b019e07d4019935b0f7e225ca4682110dc231fc474896e8423523401d80330f8244f400287e1042231bc674820303de341405389de8423523401d80330f7e225c1088c7b11d349cc8a984470ae219cc63c821705aa4a12108c03b00661efc43d8b5d11ea08445e784b3088e112c1e58a1b078a331a0facbb703ea2f2401d948d177a23a44b38bbb023a07f44ef4967837a06ec4e28089128523a63df935b112e2f6c8a986e10ae22f6463c820305aa23a20fac03b036e06e40dd89e113660474002935b0fc22f6c04e81f50dc22ef41018bd88f6f06f40db81b90f6e278404489668f6f06f40db81b9012a02344a5475b884e309a370c62d23a911760de948d007606ec6378c4303fa277c08e8a20876700bc0198b86819f1b84067845d0eb631bc1d9842715de00743db8571140e2a1603d948a940f033c22e8c6f0766109c5778405112e007401d93d717791ede3db8759177a12cc01d8033184d1d6e6378aef190e18240db81b90c221684a558c7302f615e4003875a88bb0ecc00e80cf007606dc0dc80a100fe31cc0bd8571164e195c4fe8419177a1174019948f18d127f603e8a9687673194067c0cf076606f40db8a851956281c4fe8bc09443264c4a04a07819e03bc1d98a0693bf06f40db81b91442277c0458964951702bc9424a85819e0ecc6388bc101de281e01d803300e21f0489e81f10a0707f461d40cf876606f40db8503150a033c5e4807b2911033ea46801d00e2109c47480cf24e6266444b8a8b0f9a2b8a067c071037a06dc2238a070f6e033c2b88217230a25ea474c03b036e06ec0f889c5144223a44204a0783fa2eea4ccc1bd0372266454c8089140d2a2e0de81b7088e3274a4a8bba950b140ca46801d00e20ecc01d80331516085c3398447150a109ca424a85839a074c621807103fa37e45f04a09807600cc0389284932706e40dd89af01162712281c01d00e20ecc01d8a09150a264c22e8502951701c400e803b150b00cc9424a099412264e03f89929413085c5044a298142331a504c6e1076601c400e803b08ba140c01987c7108207c40fe8c3f0c72318c62c450398e2007403883b300762f1c01b89f9178e185c30d8bd307de0f3c2814a03807600cc038949c93fb01ec3db80cb019215c42238217231127e60fa921293e3009408949d1865252c4a494501837a06dc0dd80af015624fa1d9c2d518f2262c56b800701420ecc2b88b270eb6140461d801d188625ec44b8bbb132b4d9401d45018dc20b5463c8571164e262c56b800701420ecc3ad948d19ee33cc30b81bd0c3606ec4ca8bc11956006c0fe8501080e313c223844b0392329c1e2806307f11406135850111192656135802301421b045938571007607f40e3882f112a25ec5cc8bc892f7109c8a9475b807606e40dd8c65177a31bc2138033080a223444b914912f6044c3ad8c349327195c20c498b98f218240db81b90c2252dc2d0495d836e06e466a48e9823a1f1a41ac8350f81204600f922a8dc352e41b2835d05ee31e4593857100762514502810f0dc2322c6308c91177e109c019915522a51b86a468c79164e15c401d86e118ca31bc5de84270066455a370c03b18f215c43708cbf19ea2f8c213936527551b860de81b905c21b845e08bc9084e2a1450189928dc30b8401d8c79164e15c430481ad0c3600cc3e387c110822144482889103e207cc8f788e904b21d3c0fc8201042e34246278673132a33c4296846c821f0074077c01b187501ae91d91ee80b32d9c979403b8652304c0778329007630a402c841f021e18c4035948d183a10a461291d51862182430886e1000e0e9c26b8c1f0b4215e44f846e180d60ca401d8c2900b2107c0878631291a30742148c2523aa) (q (ReplayFast.packedGroup 6 0xf1c1e5826100fe52340dd803f037a08dc06781b9025624f44a087bf036a225c3ee8049012a10045d0412b879200fc0dd81bd046e0dac1b781e70c3601ec03f8447291a06ec01f81bd046e0ddc30b81ad037218440e681cf0d0e1a3c346812b061226d44dd89af136e043c0bb8333090611044d8865b10760bec28889b88613033c04580890856529a095d48d037206ec09589ac84c306ec01f81bd046e13dc1bb83290c2e0dac0db81b906de0d749c09147078e097c346817923e20e5c0f3862b039e52c413082a884bf06ec01f81bd046e0dbc96e412b81122702093c12d007e00ec0de81b70376049c0958123137e097c11b84690611097e01d8033037a06dc12f8bc7160e01ec0e480c8825b04b42538b25121a04b42538a29164a259a253c12d00fe028401f81bd007606ec11b8b0106122c444b78951094e03540a28945007e00ec0de81b703720d941b781bb2452262c4b38c7317f63114014811103fa09741058973023e2592253c0a1160206ec01f81bd046e0c24588896f01aa00fc0de8b01162206ec11b8309019e251c2cf922b0142262c16a81b9037606f449e803f16022c4411b8309019e31cc4fc89410406025467e8437128512760198309046e2f1a096ca85094e00fc01d81b903762be409687a912d22f1c5fa8cc7006600a408984b3093925a657c80cf007e06f40dd8237061225a41848af9007e06e40dd80290222044c13584b3093a31cc62281fd033125a69158bfa8f53033c01f803b161e47ac2ce949b17ea2edc2968c7917de00cc60482d527c504b601d8af9094e033c19486170c121ea40968bc7006648ac66391eb0b3a140c2a0412d81da2be4067803f00760ca40de81bb046e0c2409694a3177e48ac1488bcd17be228629691ea825b06ec01f81bd046e0c2401d8af9019e04b45c88c61165a48ac1488c7319061674281412d837600fc0de823706122be4a46812d05aa26ca096c0cf0f7e225c07681bd036e04b42ce88a1138a101c94280ab12d1228601d94a5114104b6067803b036a476c4a88145025a27149158ce2938b1efc44b8a8b080d26ce0678af9007606ec01f81bd046e0c240da87dd18f216744a88145165a0a3c06a8b37008d259e067922a92a3033c9158ba48f5300ec57c84a7019e00fc0de81bb05ea526c91a8c79051e2cb43d48237174a0c2491547a9a91a033c01d8cc3178e31a45cd80330f6a2c1c44b81c9189d129e067803f06ee00ec304861b12ce2a142538cc319be11b45e3803300ee1efc44b8405291a31a4214895119a2085c317864f139218ac3608c8c894f06ec01f81bd046e259c587836b06ca0dbc1ae948d094e2fb45c487a9159225fc0fe8be88f5300fc4b38b0f094e2fe46068bb7037606f411b8bed15f2523418487a902ee26cc10b89c9138a2fba4e4c0cf250d271601f8b0f19ee0a8490249b3819e00ec6279365112d1ea601f8b0f17f22be40dd81bd046e0c2457287a905aa1b044f18c030c5e26863278ce0894f52344b384a7179231bc0dd803f037a08dc5d0803b161e265ea5280d5128226560fe8c42914306f40dc81bb136a251c04489c8894f00ec57c81bb007e06f411b830912ce033c1b2835d0f8e20bc2538c7905ee1d6425984d7289e2ec45c8913f171d129e01d80cf037600fc0de823706122be43df889712ce129c596828f037600fc0de823706d60dbc56a44a7837600fc0de823706ee2e448a98407088e10a45d683c90c5e193c253446980f611a224ec0cf114212724b7c0cf24562f324b3c6090c2216844b781bb007e06f4194861712ce14ec11b949706d60dbc1508ad492cf182430885a10372284c0de8967134125be19486170c1206f40dc853d1342284c4b3d48d01122aba486c1bd019e00ec0db803304be2f1c583807d18d230fc06481fd1219197622592328a0700fc1bb83650c22480491c86310c5e1e32204c4370ca619d21d9cc6922a6330a12fc03b006e00bc5cd40ef8cae464a067c01b007e06f40dd8c4900222e3c11b86370cb900fe308861b007e111407781b7037201fc281817b014248a44c583b306f6185c0dd80cf04be18ac31684eb0226003c0128966819f033c00e86110c3600fc22280ef007e06dc0dc807f0a0605ec2048b27076602841bd83290c2e18241b581bd06ca032c4b783c90a7a2db435d828d229525be01d896f006e00cc5e3496f81de0284067803f083e2f3c613896f097633e41e78a2892df2ffc1e78bf492cf00fc0778409037a01fc0db80cb164e033c20f86170c360c241fc8bcf078a2b1a281c94501dd0ece077803f0c361844329844486130ecc01d40cf819e15c40db81b9145603be981803e819f033c656803f0c361844050843c819f184430d803f087a01fc06786110c3600fc21e84990652185c30481bd036e03bc5808ca70a760c24065803b0a1206f40dc840908ba284c04089a08613184430d803f087a2c0430b81bd037600446448b9681df03bc5e086110c3600fc21e83091599033e308861b007e10f401d81b70372003c003817b164e102428180cf178123a60fe8a308a07003c308861b007e10f401d8b0109fa329a215d15508010c262048b270076033e019922b09ee14241e48ca6807f033c9bc803e851708440b6c10f0116047604a8940821f06f40dc81bb042226bc046893c807f033c01f816d1956) (ReplayFast.packedGroup 6 0xca601d9438861300ec4c443078076137a180c03b28d90ae601d8742855b00eca26429b807650f2145c03b24b90a1e01d834284c300ec9bb425f80761b52129c03b1a1908ae01d84e2842700ec109421580762ae2108c03b1101083601d8ab6840300ec3b641f580761ee20dec03b0fe1014e01d8052837700ec1b341b980760d7a0dbc03b069106b601d82b8832f00ec1294195807608520bbc03b041905b601d921c820f00ec08340fb807603ea05bc03b016d052652684b9235904ae01d83c90bc22ecc25692551a41047636d856508761cfc14d813e819f0a9c0e7871f05a21b6c65840af802e45d2050c57910ad025603e8c80811301ec0d49242808f04f41628162807f0f9494e403b964e033c01d81b903760284003807b025602bc08984b30f7e22940448a870112047406780a100f604ac593803f015e2c3c3df8897008e107c5e68c73089649ca044c149012a0474050807b02562c9c067803f015e2c3c3e38851037606e4003811104d606dc044857102fa0b54663857919be096417a8c8c8293047406780a100f604ac593803f015e2c3c3df8897114a011c0dd81b9000e044c1c684b3083e182430d8447101a49cc27b849f18e5025601f8047014206ec0dc8007015e0254089411d819e028403d812b164e01fc01f80af161e1efc45281bb0372001c0898047071a12cc01d86090c36338c543849f198613dc0fa40af814201ec03f948d007e00ec0de81bb023a02bc6378bc90292330c11b899717410526050807f007e1844023861b088218bc1bb814929622c5a0a4c0a100fe0474057863919e102be05780a100f62ef4067812b164e1efc44b803f0c22011c30d807f088218bc20f83770652185c3048405080615c4223844b18d2193c1e283c9071a18ac4e894af162a14f2057c0cf014201ec0958b270f7e225c3e38841008e107c0db81b922a649cc2b8817d05aa07c40f9820103fa07e45dd85cd007e00ec0de81b7035a06e40dd84490896086c05780ab0a02252c0a38145029216a44368b7d046e2de208ec03f0c22011c30d80a100fe1104317807b0256107c5938377019e06dc0dc8bed17f22edc3da87c7112e21048a992730ae2111c0be864f05aa07cc31582170eae1a62050cad7008e0284067803b023a00dc59387bf112e107c5668571080a00ec01b8b27019e1f1c4208c6f132a07c2050c1b703722b44050412d86ee18c445340a1807e011c21b80a1019e00ec08e8037164e1efc45287c7108206dc0dc817b0ae231345938cfd267a31ca093c37722fd047e32891cc823b25740444095871a0f12046c9fd0b41011e5428047011a336c5e3408d808e2a1419486170c120d941b78095014228b429d857104160232087c7bf10fe0efa046c089164e033c01d87b7023a0234090845d1751025601f803b0652185c30481bd035a06e430d948d08da1edc0938673032e0654054810f023e04742a0853b0de62c3c04a8979129e25cc23885b10e261c644c183f10f5e156447f879a812b1bcc08e87b70076043c08f81bd035a06e404a8959131e0c1c0e487130e3225b44ce899f057608cc3d7920e812b1bcc1b581bd035a06e41b2809512aa07243898719054225344b083f1050e0aec11987af0f36254c48f83011215047601d87b7021e04840de81b91335011e542812b164e00fc06781bd036e06e40dd83a9046e02242b8817d05aa04b4023811d250a15c4516948d0f6e06dc0dc817d164e033c01d8c6f172215e406a8c87021e0bd4090811f1036318208ec3a9011215c4516948d0f6e033c0958b2700761efc44b87c7108206dc0dc817d014e02bc0878121023e206c08e8c6f18c215e417a8c86823b06dc0dc83a9011215c40be82d5164e07c40fe8c4309320ea40448571164e0ca430b860906d606f40dc836506de0d742bc8403012a257c29e850318b9011e09683a9011215c40db81b902fa0b540dd803f037a08dc5428b27008e2c3c0bd8007180a04745c48b91176227345c7411d807e2c3c1d480890ae2523409681b7037205f416a8a8502562c9c067803b01aa043c0a28bed02da4a12087c1bd0376084408e810e82db085c12f4047875202242b881b7037205f416a81bb007e06f411b812b019e00ec1b5836518e62e9406a8a031412085c0e881cd03a6011c0258145079605ec5fd8cff000e044412e8288825b0ea40448571145a06ec01f81bd046e2a145c3816d025a2f320b6c12b164e033c3e3885110822dec5de81b7037215c40be82d5035a2f24a4685790aea1edc5f1928503e20bd4115832f28a608045df82ff10c60964156825a825b00fc01d81bd03762c3ca468bb7028a0a2a095c03f007606f40dd803709390236108808d1325049e0dc899912b6023404589ee81132c9c09681270112033c0db81b90f8244f4634812b00fe05e416a81f103fa30fa095c12d024e022406787bf112e04ac0de81bb0766523420f816c825704b4093808918d200ec09080cf06ca0dbc09587c1227a082c050812d024e022401f81b70f6e10dc668820303e2289416a859f131504ae01d812d0242049c04480cf291a330c3db87bf083e13ca044c4f7019e00fc01d81bd037206ec11b8261000e01fca4683c70792111c04481210f6e107c1c6811308565292044d48d037a06dc0dc81bb025626ac49f8089137904ae27b83c9088e))) (q (ReplayFast.packedGroup 6 0x119a23ac47108d629ca233c3ef08ce2ac2227c2bb028e03ec2e4831d06320d8c2769209071a1b143c086d914e21ab453e8a7b0f5e19242ac847b0366316a116c5c914da17ac50f8197864a067a02ec36300b9051e18f831d063227a41b082f906c6182c2e185bf14e204a44098ca1028e065c02ec05d01d5065e4f48a75138603ac01c805f0aa628ea0a3c9e90e7629c2094c40d011603b4078897100ba058a07bc5630ad603c2079c31d0632035c0748a73062629b4192831f13d20d8c2d185f90b5e16a453a8a790bc20a6c07d8a770ace158c4e18a6f02420afc0ce881f19421ee401c804101d625c206bc31d06260c645368325063e27a4302861301ae16c42d48a7114f2065c248848f090a29bc4b88a7b14e6191c054819f18aa208206bc46f063a0c4c18c831f13d21ebc0d8836105f21d9c07980d7103a0bfc8cd87bb081a15542a5855901da29bc53b89c3091a03d40948a7081af11bc3068a6d064a1ebc0d8819f01ae466c3e585550a9629bc53b8195092a29cc054897081af29b4192819f033a00cc23780f309661ebc17c840d00de03b400c80a70f8e270c4728b6f0ab2051c0d980d711f225c424b849514f629bc32386d10e6103ce3d781b105f229d42a887cb0bfe466c3de840d01da029c07840e9863a0c4c18c8a6d064a0c7c4f487af03620be41b1822d14ee03dc079880f2336477417f819f013e02a44b880e90072113c53a85510bee1f2c4e1847300ba29ba227c31d06260c64536832505360c0453c85e914fe06863a4879881ef0c6418e822d14ee0c7c4f485af0f36156c53a40f386320c741168a77062629b4192831f13d21ebc0d8836105f2103407680f314ea03c42a880f5014e046c07b81a112e103ce18c831d045a29dc1898a6d064a0c7c4f487af06c20be42df829b0ab60c0453c85e914fe03cc2ac89c301ea046c295844e81e70c74189831914da1d24192831f13d20d8c0798798845b0c74189831914da0c9418f89e90f5e06c41b1854b10360bfc28c87bb08ea11c4116451986c60c6418e831f13d20c4c53683251036207c457854b06ae16bc2d48a7514f21e6c30185670ac6270c53781210756146437986f714fe1d443d3479b863a0c6418f89e90b5229e42d1879b01f503ce0d8891d1046230c0cf8477013e03ca3cdc31d06260c64536832506c6177c2f18a7714fe1bdc3cd891d1046206e0cf809f015203ca227c19d05fe1ebc0d88aeb01da13b422787bb0aaa156453789c3071a058c538805d0e77022c4b8444f88e611c4537838d14e10af636c873a8253046c18e8313063229b4192819d0f7a0bfc309846f0c1a0c7c4f481b105f216c457580ed011625c424b8495091629ec5378a730f622f5c3dd8a770aaa155c53e89c30db2206c29884ee81ef0be43de82ff063a0c6407b8925096603c4076836106c604a40b1805d009e29bc2a782bd0bfe1ec453d922128890af618e831906c611e423f822d94e206be53d866f232904a6309856d0ad615840758a7d14de29dc02d87af14762f5c15e8a7310c629541168a64814f29b4192836106c606740cf811b013e057c22780f50c2615142b58a7d14ee29bc0948a6b01e61ebc5368325035e0be4053848114ca035c43682bd039228ea42bc08b01e7039c4b840f181e2270c0798a7481e303dc07889c6845f029c11780de834306bc23b80a90bb60682169c2d30ada46ba19cc3390355015e02b91b0903715b4169873a901b1c0c3cb41b38366156446146618756049428c44df8e1e1982241c48309bd1fc63f881fd0412408a3f8cfc904063e423e1c48523f91ee6090814e82ef181c3178bcb02ee0e6a3a3c20311d61d1c0f847b7891651ba3c7c74f03e61e3c10b82fc8f5317a4348476d9e8e3c841398f868eaf36341e78d8e8e870f4c1eb90548db7115c07d46d58a4e03ea346c1fd003631b2339c18b0231186e1018ea48c2f303c7db8fe1098a3a82308c8fb081918269c69011097a3aba289d319202d140e778827120e91406122867689e713cc1388279210d13ce78082731d91138e1aa88170819129e2e5849b0a8e22a443543518b9a11c4a3342b785aa1d8a060c2bd0c921cba05ec0e9017a02fc0608a1c817b288c05e8a68808b151430981b309ee011407880f314f229d45378a7b0b9615943d885ff10d629f492291ed110a0afc3238cb9094e053c28983dc808b184c15b8039008a03ac27140458072151430981b30b9601142ff881901d6061c5418974808b00e430987b1152601140208a3f28de260215bc545036613cc2e582b70bfe0d442c042b7903249140c38151056e29b2279c54514f20adc2c044df8476037a253c1b3007203ac25384df09c616a42e584f30f5e1f2c8cd840d01e229bc020897089e72a54020898289c72a44020897e89bf137c549848312ed137e020847f1301129e547804112f90ca601484d9065112762ce9235021a23820b9c37d0d720a9c2988641027e0504258810502e511a643d883110ea44f403681fd1351117600591a48857068c09e440182f60c4417b43b38bca17ac67d439782a604f21b7c1e303ca02da1b5c6b70caa323a1b3c5e707461214184436583fa2b4a1afc6b309ae0ca21aec7c303e10d268e2826886530ca42564343890e124c8d0433384d20994924830d016d08fe3108ab50a5e04aa01dc03b047d) (q (ReplayFast.packedGroup 6 0x2a453f80810d0629cc239868101b229f42aa80df063e27a40d8892506c60d5c2df830101f629dc2b389c30d5a174c3be866b10d61e9c31588af0de61c5c3308a6a81530c7418c83630152037453840a9810203dc07d80e9063a0c6406c8a7d00ba29bc18f89e905f20d8c20f81470bba17642ea8a1f14e629dc180856114ea270c0788115070202fc53586f91db202a41cf40bf8fde02fc4b880410bed051e18e831900ba29bc23c808101ee03ec1898a6d064e036453e855501be0c7c4f481b105f217fc3dd881923ba467437b8a7706021584078840c824b11e40d8874906a2173c42b8a730bfe027c3de8197143e022c05f897081ef0c74189831914da0c9c02e8a6f01b229f42aa80df063e27a40d885c30b7229c453c84790e92173c5a740e9863a0c6402e8a6f01b229f42aa8081063e27a40d8831314da1bcc07b80fb0b8616fc2dc80e881ef182c379831d06260c64536832700ba29bc06c8a7d0aaa020406f831f13d206c4492836306ae1ab43be866f0cd62c5c53886b908f248542ee85d90b9e175450f8a7314f229dc2d0852508c606aa06cc0df063a0c6402e8a6f063e27a40d8892506c20d8c05486ad01b21e043378a7f0e7e10ec39c8a710a8a15942af89c301e22c5c386847914ee29ac2ea82b1024a0582074ca7114ea29e423c886e81bf0c6418e89250f621eac3d78a7b14fe29f406cc36301520d84356864f0f0218ac3848738815319ac3564081863a0c6402e8a6f063e27a41898a6d06c6020453880d901521eac53f85f101bd0366301831d06320d842a7855514ea29f4063c6d90e7d02a623c85c90362215c2ff809f0f7a065c50f85e50be217bc53c8a7f14e61d24a33408186320c741898a6d063e27a430185c90c02017453781b105f2107c04089710152287c19280c7123e036407485ff08e629cc0b685e114fe068453c40e986320c74189831f0f5629fc06fc5e302f9036630185c9063a0c4c18c8a6d06c2153c2aa854914ea29f453b82bd0bbe17a43798a7914fe1d243cb40c786c61ef40cb809f01cd02a62e481b10bca17c42f785eb14f229fc5398a770e921eac193847317ae1524461885f1032247417282e7081a203403882570d3a1f84424408186320c741898a6d063e27a42e4805d14de06c41b082f90902020406389c30aae02a450f85e50be217bc2f58a7914fe29cc53b87490f560c9c1d5886b1186221448e83dd0c6a1e5a054c6030b92180419280d9015229cc0b685e714fe29dc3d5812110cd03660cf882105fe1f4c3dd835301bd031e17c831f063a0c644f4831314da017453780c7081a03b41b08081090217240d8836301d2287c05380d9029a2082074c6030b9217942f885eb0c3229e453f8a7714d61d243d583270a9223fc40640d98902180c2e48601036202a40538a7305fe05b42f38a7f14ee1eac2a487ba818f120453689e90c06172430081b1101e206407b91dd029e287c0548a7302da179c53f8a770f5615242ff408194da27a430185c9007201044e191af02c6046c076840d101e477417f814f143e0c940ce405d863e0c7418c89e906260d8417c814700ba25c406380fb045a1034076808b14e2020401c816301e20e3491f87810889020617c8319063a0c4c536831f13d206c40a3805d12e2031c07d822d081a02040458a7101b217240748a7f0be205b450f8a73064a067c23b88210fa6120c1178a7b0d0a2992074c2f906320c741898a6d063e27a40d8814700ba25c406380fb045a1034040808b14e203642e487ab06aa17942f08211143e29cc53b8ae701d211dc17f8a7d0f76151c2a68a7513861b6421d435586320c741898a6d063e27a40a3805d12e2031c07d808b14e2172453c8749089e0d5453b85eb02f9113e18e8313063229b41938889123a1e6206cc01901f6172406c844f143e17942f885ef0bd629e453f8a7314ee0c9c3a480a506aa22dc444885f123a0b944068b1a889f03ec2e48325015229cc0ca816d0bc229dc53f8a790f561d241aa88b7116222243de87bb123a067427f879686ab15f42bf849b07f6258c53a422d94da03ec2e4880f23ba0bfc45880f7029e287c19280a9033a29cc0ca816d0bc229dc53f8a790e921e5c285857c829f17242f285f114f229fc19381a081ef203c45882ff23ba206453689e90b9206c41168a77032e287c2f285f10bde29e453f8a730f560c9c3a4879708ee15f427d85fe818f0c6418e805d12e20c7c4f482f906c60d5c30185450ad215742b580f714fa29dc4e182bf01b6027c063815101162024538814d8fa6120c53d80dd8cde1ab206dc40d102632840a68373023606ac50f40c786320c742b589c30ad229f415f87af0aba29dc18f89e901ee15140d8831314da0be406d80dd081a204c40b919b19420d543e583730646174c50f8a65018e29ca02ec31f063a0c644f482f906c601744e1814f0a8a15a407b8a7d089e119e01c80ea889f0afc2c0414f86320c7402e89c3028e0c7c4f4831305f20d8c07d841101d6027c01c805f14760aec22780ed029e03c2227c9e90b0210342a6880f14ee0bfc116414f863a0c641b180eb00be28ec01c8411028e03ec02e89c306260c7c1b0844f08ce13d41c68a710e7e29f43d7855908ea28ec15d809f0b9227a40d887bb0bfe0bfc922822d029e29dc0909463143d119e0a380fb09ae) (ReplayFast.packedGroup 6 0x1d2419385a908de06c40c380a9101e466c3cb885b0f961bcc37c82e50ab229ac12889c302660aa202bc7b1008a0c7c18e831913d20c4c536808114fa015c3a0875114fe0c9c02e8a710b62023453b80bd0bb202fe539848b0e7502f618e8313063229b41938045063e27a406b8a1f01521e5c37986f90cbe04e453540a98b6211bc0d8891d1186022c2aa8971092a29ba02ec46f09221234242897114de29cc11d86470bb2246a02bc31d0632020453e80450c0a11bc306835700ae1244246848512e229bc539823b0aaa191c02e87850cb610cc35285a111a6126425288ad14ee0eac2e985150de61bdc3d38a7e80bb011402b86050c1a1e0402e85a109ae10fa02ec31d0632015c492840f0a1d015e18e8319010229f402286050c1a0c7c4f4892506c20d5c53885b100ba1b4c36f80a9094a168403f80bd14fe02fc2fa85550ab2035c53789c3143e04d402b800c817f0fec252831f063a0c644f48a710b621ec402286130c0a11bc0d880bf0a720ea42298a730bb2114205fc31d06260c645368327063e27a453885b10f62011423781b10de602fc2098a730bb2485205fc31d0632249428740bda7521e9a054c31d063229f43d880450c261814237831f13d206c41898a6d124a0be41ab8a770a96023453f946b0f4e229c344868b14e629942e983230462035c2ff8b6f143e20644e18c5f0c3102362a587b1008a11bc18f831d063227a40d88313029a29b202ec31f063a0c644f48a71010229f434d80450c0a11bc30681b1062629b41b082f906c60d5c3c2865b011a1e9c53f83270a2228ec02e89e90c5e079c91e80250222016c39d408d8cb629c42d88a7d0d36184c237860d0de6193c3c486210c5e48f427580ed094a29dc38f854b081a204c40a91ed0cfe03041e68a3b03922992040c0450c260d84063405d8c9e19e2022c319063a0c7c4f48361008a16bc53a805d14fa1594063405d863a0c4c18c805d14fe0c7c4f480450b5229e42d78a75053616c453885f30b460d8c0798a1f0bca03ec2b18567138606bc15f8a6f14ee1bdc53683271972244c477405d863a0c6418f89e9008a16a453c85b114e216bc53a8363055a158c2b2856714de29f44e181af057e0d5c18e8319063e27a42d48a790bc61d443d386f30b5e29d42fd89250c8e32e437288f7046219fc532869f0d16196c2878e58808b0c7c18e831913d20c4c536836100ba29bc04080df015229ec02280fb0b7e1e0c2dc873f14f229f4323814701b229ca022c31d063202fc53f805d14de02a453d847f01020c7c4f4831305f20d8c1ab8545018602342af856d14ee270c07880450ea21e9c3888a6b0562263406d408d863a0c640618a750a8a02fc53f805d14de02a453d847f0102037c18f89e903620d5c53e8647011a230c2ff87bb11f2237440c88b1017a29dc07487a70de6130c1a7872e81d30c7418c87410ea2516c53c40bd863e0c7418c89e9062629b417c83570ac2270c078818701d21d4453c408d863a0c6402e8a6f015229ec53e8647018602fc53f808101be0c7c4f4831305f20d8c1ab808d14ee15844e180f101d21d4453c85cd017903a63d386f3032d023618e831914de29f432385450c1611fc18f89e90362249417c835709ee172c2e985d70ade29e45398a1f0ea20d1c37986890d1e299442a823111ae48648f68a6b0e561c5c09986c50c5606ac3c284ad0ce20232061c31d063202fc53f805d14de02a453d847f01020d5c180856501d2159c53b8a7d0ea2270c32387a70de61b9451982310ba629943478a72817f0c7418c80a914f6020402e8a6f024a03ec05f856514fa191c0a740bf8102049407d8545063a0c6402e8a6f015229ec23f80df063e27a417c816114fa191c05f865b0efa067c2ea8a770ac2270c07881151e0a1e4465480c30d3d067e32d81b11186237434f41618a8a06c42af856d14ee03c42ea81518bfe2064206412581be0c7418c805d14de0c7c4f4831314da0d8c2e185bf0b7229c453a8a790a9e049205fc31d0632017453785550102037c18f89e9062629b41b180bf01f6170c2dc8a71024a29e205fc31d0632053c53a831314da0c9c02e8a6f0aaa02a453d847f01be0c7c4f481b105f20d8c305816114ee15844e180f102a217642ee8a73143e02fc53586f9032f32a40b6c8f1233610320a8c2bf036221ac5b78ca104760544233897082c3175437b88c3123a23e43cb872b0e821b143c2414f863a0c6402e8a6f015229ec23f80810b7e0c0407d8a770ace175437b8a331385053619385d50dee48520a3c31d0632017453780a914f611fc04080df063e27a41898a6d06c20d8c07d85c30b7e29c453a83810a9e049453f868f14ca215446e881710c2061c1ef80ed01e200e40b140bd94ea151453689e914f229bc53d847f0362270c0788045030e29dc40a919b0abe19fc3e58a7d0a8621542e885f712e200e405e40e9863a0c6402e8a6f015229ec23f8081063e27a418982f906c60c0453b8567008a270a06cca750a9e11fc0d885cd118617fc46e88191276150c0c38a3b12e203c402d946e8153020418e831900ba0d8c0548a7f0d021a0c06c80e90d5903de09a80f481d30c7418c8a7514e629bc1898a6d124a0d5c3be866f0cd61e9c538839f0c56464c1c0871514ee0f0c1d5905501bb427c170900c81b30c7418c805d14de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c407d4543879e299a295c6b10c5a4f72182c37d0e4e325c58b8305168d0416153871f027e04142c845258f021b9c55e86ea8a331ac432894248a2f511c28ac4c319ed1446014872889ff135ca2144fb9aa600cc69444f588a62da2182c6230c42187c182947d1075130e1869249198a130a277c27d28d11296252816f022913b603e825e89d712c425784e58a4e134407d44df884a4a2420244c3957e02da260c6a7036d126e0c18110892b0f1c03081ce89071af4194448187a2005c01883bf080e13dc2b88389096612aa23fc153027511ee31084ac88cb119436d447799b208741e244758052139408b425380fe094a239c5bd01f5063e0c780b688df1704275446785022b7a228c0250e51113e31a8d9a888b1e941528956882f0a04a3844138c6a35d2207c6391ba90f7e31b8d948683089c390834103a10f7631b8d328007000c1edc2e11a310f3631b8d8287871af41be91a4873b0e7400c80111a850d5681983538c6a40b21a8d0530c6a411a1a7c63920790d3630991e4816701bc01680d5016606d219cc3bf0936101a19ac52d064b12c4184c4ad07922ecc2f085b5156603ea145c30d05150bfe2f38308825f20048ac812e85e309c48b642e78cb22452172c63720810afe2138b5a857b08840e5429b89ee21a210ec5e70439093e2cd8431086a01fc26c84cd01f608f42f585ef168508f60c0817b062227b211dc273003607f450840e38496038a118c79d0caa468451e86ab232908be1e283c907c614d407d422d81f60c1ca19421d80520e8c8fb8485060d084608b82c1034107d623e8a5c839303243db80d08367125c248867a833f492c08b8113157e067a0d7c06900c612541f741a1a532045a0cfc317051106760bd833902fd065e2598a1a830f15c48ad416d8ae2347a0b1c36306d20a220b0c02502a6044c08b818902ca0a24160813a82a314dc153813f08761c7a0a7c42f04122ba20a6cfc504e6435a0a5c59f26f21e745a0412b8c42166c09584b0828f438431a90ec819f188429880cf0c8104e626c8a1a826b136c50d412b8c42187c2cd807f057212ba094c56102250496310812b096103de2cc84ae81e7200c17f819c81d3093416180b681bf1e7432a869281b74674423821c81870bc43b2834104d102f626880c70956183430583c1018602f206cc675047a19e2061c4d10185035e4c682290e321c82063c39f0187188425740c1882a105c30f8007074d02fe1018073038e20bc4158895227a22fc3a38404817b0e9c432839e81530cd40fa40a7862602da046c37d06ee002469181188103150c1a6848280bb1acc26d84ac80af153c1c091e8808b093ca2c4041863a0c64189831f06c20be453689e9036201142378613008229d42d78057010225c424b84950916124453d8a6f14e629c43d88381011a03b4078815f02c6017401c805b117628ec513864b07bd023618e8319008a02044b8804114ea125c53d87b105f20d841898a6d063e27a402b85af08de06c40a8831d063201140408971091629cc24a8a6f092e29ec18f89e9008229d42d7860506c20be41ab85d90ba6173453f8a7714f21d4426f860f0f4e29f453586f3056605b465c4081808a0c6418e831f13d20204537848d0119020617c831f06320c741898045008202044f48a750b5e11bc20688150cfe029c53d823b0c7a130a053c31f063a0c644f480a7008902064f4808114f6029e247808d811629c2040c0f106c2184c07681630072057c08d82f914da015c53a85af08de06c43d8808b14e212342428a6f14e601743dd88bb05fe22b451380a7143e04d453b83ab07b612ec28b405d8ba6176c53b8135143d015e53a85af0c2617d42a785510a8e29bc53e8a77091a137c5388a7f064e04a440791dd194a4672020c31f063a0c644f48045008229ec2478a71092e1cea020c0450c2611bc18f831d063227a40d8831314da0d843d8805714f216a402e8491091a12144b88a6f14e617340408a7717ae15241d5881910d6061c44280ed00820f6c1ee837f0c8e48f436c8a7c808300e402081631385020618e831900ae29e4022805d090a29cc2e6848d14de12444b8831f13d216a43d8846f0362020453e85550c8e230c46e854281030c74189831914da0c7c4f4805714f202040c380ed008a01742428a730b9a12444b885a90f62184c237860d03620d8417c86d9057a137c27786f30e1629fc298832728e6478490a814b1385020618e831900ae29e4022805d090a29cc2e6848d14de0c7c4f485a90f62184c23781b1062629b41b0880f233647743e5855514fa0af426f86f3192629fa02ec31d06320c7c4f4805714f20114538805d0b9a02fa02ec31d063229c418f89e9010229f439d835706320c741898a6d063e27a4022846f0c261ec402b8a7901ae287c046805d14fe16a430681b1124a12542458a6f14e6155432383fd11861eec46e88b1283215ec53284990d16143c277408d8b5206c449280ed030e466c3e5854b0ab229dc4e181052442130202ec31d06260c64536831f13d2015c53c85a9008a184c3068361064e1d242e7805d14fa1b6415e86f30f2e245c8cd88b3030e15f4076849909dd01762e7831d06260c645368749064e0c7c4f485a90f62011423781b106c20be41ab80d7143e01740768799123a230c0d9854b138603dc53b405d8b9e) (ReplayFast.packedGroup 6 0x141c25e8b80901701fc12f48098a1204c2401c0231062214c3df934d10791eee13987308d9f188c91044c1860a1e748d0851d098248b2159c6cf06420acc42c445f86720e0489b43afa716117c87c9353223a008c21387c327061fcc92388950f760e1c1d792728fe720bc4208be10fa7269432f47c3884e01e43db8a1703a621040e682170cbd1ef6257857128751eee22f90f900e64d4c88e80230f8d1ede03c842725462f8222fd38b00e2117a3d8d31f1079117e9a987b10f7a117c88e80230c4601fc095887926924d1c30f84bb11311ec63d89353223a008c3d0c00522be1e8222fc61f0f764e2422f938326a64474011938b0f6e4ce43dc934f006e01c43df47b78f764e2403e88310f861edc3de47c3a7164d4c88e80230c4621e49a381fd26091eee429883126a6447401187bb005a00cc3de934f0f724ce48b6827108a24d1a3decdd30c5a37423ddd353223a008c99047b9853e0cca3dbd353223a008c3d887bf00e24e2a3d8c61f005a00c49c4845f27051ebe31080230f5b1f043df8891098721ec65e433789860992053c337014d1eae167805b235d1ea603d80d08f4b18b4377867d0966346a3d1c36f03991e8615889a517c11e7e26c84db0c651e6e310861f101511de3188a370c2650fa199ccc50c423334199421d878a08741e342ff88ee0bfa350d4690d420a5405b47998d7e09a43b1826706320b0405b479787c6146c1e347918c6a3fe23c2c5790d9a2104428806b0d551e0e23080fa8eaf007c66c84f70ead1de695f8df68edf421431a908c8eaf12f413c8b850e92226c0e987f525be1eb23a4c76b11fa2e123a3c3e326c11d0e9b48dfc8e7f0b3c540435b83a24bac96e835b05511cee01686f88b8f00b4386431f863e171a398c1ff00062bf2397d14325fd1cae31a8fbe8e3301bc00c87c48e2b18d47ab470f8c6a4272386c01f25dd17a61e283c90aba17a4a24834304c24b82385c58d04c1181631a90188bd318142f485df245a4b82384c6ab05c2213a37cc0050f8e457c8bc46f7a5964d72091c12301f11bc63448b67105d1b9634485af105d1b8e31a905c8dbf163491c46db954e47ba36cc6351da51b4e2cf841d00823212368cbc50fee5102355c07926a11a9e2c180fa8d4b10bc98b469f84e61a2234ec6e90dde159492944c3898609a217fc02719b20f9434682ff07891a366648b688d1701cc213939a85070a0c0ac468983b200540e240db8662036a05fc01b017d052e35b814a856301c4346429385620a4a340c4e115fd19fe01689d28723184c1c842bf80e60afa33bc01724cd02ce00880b28ceb1d0c3ab40898c0a0222337c07113990cee08d8ac486170c2c19d45258c5a149223bc3e508ed198603c939081871afc061465f80e624e2325c37b275103de35e80f68c9316dc3e144098c5e1022077c37b01dd186e0118388890f19543d043d5890e44c2161c02107a902a616180a8866b1ae419a461980f2462a308c29f027d08d61bb82348c132c2c1bd800d249e0192301c42900e615e48ab45db8c6e3e5a2e2c1fd0bb516ce0fe82091c4d04a62ad8128842b0854032455989121a622abc0fb060215840d0452b8bce1ea2290c0791169019e065846b00cd146629080fa842b03ec2b080e701ca092c10a427785a641a413b8fa2894f13845b8448f8ef215ea211c77d0ebd0fd62ac8e8687df07f430d433b8ede16cc30842d385a609c41398ee485a74e9474e42cd80ee01d47ff424988464662123c271163504ce9e287ba80cf116407d40098d6200243ca40538b4a129a004c52b06764744358862d0eea1b9c29582cd06760c5432882490cea014c1bc837707de0df41fa800900160dec21e860b0b1a28642e2817b05ea091c5b8806702261cf41698133168d014e3ba86510c5a1ac4373852b059a0cec18a82490cea121434886510cea121430982cd091e014c34a448f859a1e7c39e42498ca21dd43588249091d0fd62af85570a321c3c1fa45578b6e177c07d448f816e1e8c0d6875e87df15a41f7433b8bfe0ddc1bd86e10ca218b43ba8677091e1fcc328862d0eea19dc35886e70a560b3428c8b6506760c342ab45ff8ca218b4358862a8bf7080c56945f995e209622fbc2730412457400d89dc8beb13ac2f9c59301f517c636088970f9a22348af81ff11711456a1582a10a2913562c384d50955040e14f807b0346242409d85f102060bbc05b82bd04420d2612580c88207098c08183488be30624174817886731efc43f8897067244da2f5c2a5053202da2f2c02523c509ee13d827f016d178e2ce8a1b11c20bd432a86e2894b0a04a28805d094a06122eec6590b3210522edc2031c250e6e21b862f0736158c1d345d9a48e45c494f44b18d7212c20efc64b03bd175649a80110852035444687e11a09154e30286570aa5174601889f68b9f1dd437845cd82a615fa2e4c37d0d722c5a2e1c00706bf18c41af45b1a2c648021c8c3ed0722056c07381e316bd16be00a8b1e83071f848a4809d0716060c5a445a3841210a45694591830605f22c0c6371e0515fe00380648afb17542aa457b85da1d7a2b3c00b2869156613882791e89155e35480b68aab1eac90a455388c228f202bc4790b56015a2a8c7ab22d5144e30485132075153603881f082130c5c084454b8d820a7c28a82648a8b1814309853a8863)) (q (ReplayFast.packedGroup 6 0x269422e49ab884e475a4d4d49924aa269609285270b1123fe35e88fe88ef19541bb9201025a50fc1a68476933f1134099499d8c5e0e7a4cdc63920ed26668a18b32932f1adc19549958d7e0caa302c605202525ce4b98004932712ec25c8ef0931f3a740108fb2931712e493f46718ce248e2084c07f06f604240064989803a3efa4c2c4b30012185a4c1c0111ac525fe1298f9092fb006474e49778c7241724bac4b927f525ce8a0826b030519b668e81c68a5720c444c4399873213442044433886619b4295497180e6006c8c5496f912a4f0a4b6c4e900111b1e00d81fd03e2071c16a826b0d8d208e03c802303fa109c411496983fa295a4b3c62f06cd25960e9928a927f0b8449f4963905e21040e189a50cc125862b8919692bf0ddc46a85b092bb00c448a495b853e0cda4abc2790da1203601788d08a6b1b04459419f80622032032c3e5078a3364014815300ca067c29a848b060d23160fe88c492ab297c27281b892a700d44a8c5792315253632a879d264d0eb621283ac929700cc4684947912e50ea4a2c2d506d5250e1e88338928300b403b88d0927f00b400a8914927b09cc00a873a927710949d749398af2142c017922a924b0f5c0168bce923f1094554491da7da467a48dc0371229245e1708914896313dc2b884b0922b01e49e48913a4764a12486c2730df1242e10b835a91ff161460548fd84120274185866891f71194a3c48b784e622dc8cf48f9a7de467a47bc273052201dc58d48f184d6098a12ac02305c223c41478255109221348af913d038a269435548f1839e07440e982170ea645ec35548ef852200cc58d48dd86fa219246bc1f124fa4a0a469c01f251d232e35c88b2918709c412b48bb841249dc4c248b987a2013245bc077118d1dee25c877a916b1d9c2b892388913187c3358489036e1d72260c6b70981043e01a810e91670ddc3178b1686cf009c66c83e506ce0f12299c53317ed22c635a8794915f109432e48ad8a5e0c22454c333236504be259812e80d3474c03443458bd602dc1a281d091131aec150833690db09eca28471f84e212ec628456d8a6e110c52e856d0e3d10461e8841090cf2d54677486384e64a523e8c3d10c35084601482108a6714b4293851b0c62135c440853301f50c2635983090fa11e26360852f06122ad23c1c4b30ae212aa23bc62f08ed1a9600e86a48b2b1614a2a458981f61194753440b804e0ddc2ca85890f06102c5a9478387da21b2218c79d0e4e1594218441b88362dac9db448599ce0192239c48508e512ae29784aa8e4709c4238c2e124d10cc6170857924ea1c1427a91530e9e0cc4238857c8e37201c3e244018802060233cc07103fa006c909466383fa497a2f6c35906c20bda236c5e710c611b215cc6b9095e0ae4258458f8bda163a087c0770896043a27ac07903e510c638d86630e45011e2978046882b10c43e444098cae105422a8782832b18c426b8bf7032a0e7a18ec62f0ca610245e5831d0cf111ee31786530f110c7618e8cb4859700a426c847b07420f9401484f509b2149c29783a1074e0f841e0862109d603ec2dd82ca88f700a426c847b074d10e627a84388b071b04192455d8ac615743c940c18b0602f406044f5899a0f8c92a839e887322a427a88890872116c43348a9818e189425684cd09a20f1c1f093db01f5011e02381408be70f1c1c6c8a9091a0e341f185f3095522a62db85bd0955124601391e288a7092c248805101d508f603f8511047910c631284ae818f22a4293851b0862114c1e084e50872031a454cb690a4e146c21884e508720302444c4f508721052442c20303fa3f7a441c0270aba291a440c6310d664eb42dc84fe83c3009c1f2886f16e60e840f0862106e9090e3568243110514ce1f08533073d21be1f08b530a6712145b445198a661462436c3eb01f521ae020878c8fff4f6413887fe886310d4218415fa41a51d40af4867817a03ea432c6b30f29218e29180fa830f190429884b3030e12c21d6c89710f6100c1d683868987225c26148618d720ca242fc033005e34a2251c4a322fa4f6238bd0c50c6a42f2353c0190036004469f458f8e2e2902165c1190596044a132c269061a099221cc58f0d4d10ce21c843301f51b6636c8ed890b718d485f48598c6a42b242bcda50c6a36a242ac01b0022359a427c023002e35b2165c2cb1a2d1c1e25c8706908f17142d98e04907709c499b415d852a05723d0c0710f41197e0fe807110621f3497a420d853e0832021c07903fa109c021865e8faf109433447058af20b8438282e10af2496438087d690470e2c926887504d644f45798cf290430a04a2840438036210441c87e5248e457c04d8a4b0086070a40fc83d249a20bc259889523521d623bdcfef0f7e44da2b5c56b07f11dde3bd87770c65207631088ca8197179c065481b806611ba2e6c5cd16c1206677b861a8b9b0f14a0b85cd01764ca2367c15313e119ee407836e815302a433d446f8972142c5c044118972504208bc0250d9d02e608b8111156611ba034c27b0d41018e003806900c602e41208410902f1afc32a87628f0f1e1c18c94688213001c17a88e126f2167c084817e9027078c15e460f8c1e204a40ac61f016e51e411181cd01d251da409ca430791203e13e8c06821b1d6467b8cf302fe04344f5480d8026) (q (ReplayFast.packedGroup 6 0x43047df901905c207f433646dba4464a741fd80471b5119fe01986db006619fc29987148cff18d47ab8f210eda3cd44ef83670e6218bc7c145f58d4200cc021867f0be91b6e31a8f8a8cff22b435983790c6a3c8479a879527263e0a2fac0770db619fc92388950c6a3fe42fa8f8a8db718d436d8727a53a488c1e58447084e193236dcf211e6a1db412a46a18d42010c31a8faf0f424022350c69100864fb435085330c6a431448b90188d43214441786a10cff18d433f46a1922e18d482788bd1f391a4603b8c328cff3fe42fe912e8cdf21444178f210eda45b2330c6b9086212b2326c837070d012e31e863f0095189613888ee8c0323fc39345f58a5e0f1c91183cb088e186c3c184068bdf00cc42e45d783823c3a2e7c079272616e43e38b67006634b22dcc1ff12c514b6039885f0d7a1f043d689ad0fc6168c70e44eb88ca1a42244c6bd09110906300824086e3182c1b844cd803a4cca1ccc4cd073110c635b843089cb0de4454447b886e11ea271c4d711010c7621b831c8187030c3cc423984f219320efc23903bd02fe21480be899f007433f43b580020ed20aec60102b9111600d932a87cf133427243c18c26220a11ec59b04790dce8e986a0818310d40604359803a2152090c6510b9d03ce2eb812101e60dca0c1c01d030506c60d884e2860b0d6422240bd8d720c12021c043017a0f041fd83e7095714bc1e48047078d124e03b84931e363fac7f48ea300660a44267449389e60fe47be893d1ab90fe601986f887cf400c299833506850f0602183c10a5e0f241e3844707963e5c15f9012878302f4021837d078221947129013071a24ec82043c1878214b41a1900287830cd41e48447078e0f2c1a1905b057e3ea21a1c343071b38940198f2e868738947cb8f2f208a23dc82140bd80861b042c1851b04ce145c14e8295066a152c360837d1c4a404c7978077006602f482088b1162e410c40a880f29663ada05ec54b1e5e00cc03b86c10f59010e02180bc86131b045b142418b0e1f4c3ac415d8b720c043ac40438b06146c2a586c100f2010c78d8e110066090423284570b0e08446058fe91d4652cc0ae8fb88483152c78d8517053a0a54147858309ee1b041e29479020e02dc6b7880f165a3a8a021c5830a361b04021824104cf297c0ae42418b060f0428b8295051e149c28d84f70a961b0403c846508ae161c605875928e612cc2e0819d249e15fc411826680870cd428b860f0b06146c2a586c1078a041c12083f90926010a137cf811bae2cb478242679ea236945968ed280870a54a3c8a53154a084c10b826704d6198485b80431ba109062c1851b0d822da40aec5f50b0e13aa083c517053a0a542c187ef0a4e146c19a854b0d820f9c07d858718161d642e0817d033a0ba410980070f4609040ae40bd820e02f4137423f842e456436d40bd8a5e0f2422383c707960fec02380bd1f72109c66e40bd87f614bc1e383c9008e111c1e5823f057e42f2023c52f007e1e5c1c682cb008e17bc05e423f85c214bc1848335047e0ea4544937b0f4e0c9401c92570b1213542798255217219bc1a143258a5e0c9431283c9088e297455984ab0ae2462410b81cd25b60934349426f820e09bc7f68e111e360b84019891493c300cc9b8426f84de041a4efcd5f005a380a485c37d01f6161c1b88007121509be19a807904de14cc4f089df006639dc73c82910cc527867c08f7d05c207f41398b7693bf01e43e3891710a2449c5c1912484df0cd403c89df04de00cc73b8e7905220b840fe893693bf0df47a88f81272609547bd827310ca3df2137c07906fa1efc3e387c1122e225c43d882f10a21f8c85e826f2726219489049dd9716355a137c079093245b4139827104de430a4e9c03310750dc60c58370921700345ab819c8fa717040ce42118b0e5152083cfa904224a74297922307f64dec3e9838d017b041c2c380bc8fa7488c223929d07960afc82d42119f520cd41088f41006638da3dbc7b71a5600cc6aa47b7805a00bc6fb421187f608443db81e199b21e5c0f08a5f09c91ede03c905b058b109c3db8bfd0fa508466ca890b00f214cc84381fd06b64bb451c925b0446089c76480b709b20b14108490ba0b6242c02149d184e640924e6d03b001240e2260c4c10b91272642e8ffa938f18d47a349c580f6049a4e1c631206127068a18be0937f008c00f8ece937b007c00a8d46937707f4213924c937301cc42e49b78c72366a4dac07b0469153e61384b30972153a4b9c1fd00e6109c4b948aba27605fa363c841105e1b1a42ec7bf112e109c617943a908b1afc561466d84e619b22e5c209085e25ca2d3c84510b911e692391710ee2186c24f8479094115260c993b288f3172c2d3854908f251922d2cf4b0a6242722a7d0250012408a264c0050fc21efc4678429041219a48a0809d04e60c2a206c26b02864dd2137c1fd084e25ec41e809d0ee2292c2d2827304de10342a788ab099126ce268879a936315c48c54817888e18623c3c1c120b9198633081ff16e914362ce85e311c248d417a849d102e0b04146877d0f0d0d0e7698ee106ce352a118c3430742143411849af9bfa18d470149ad9af61eb46c245598caa1e742ac80de934b13dc5fb4727a82e1af44d2411d86fa48042988641023a1c9a387c70f212d269622e92550d7a) (ReplayFast.packedGroup 6 0x134c03a852c89a700fc19a800f0066094c81984d31d6609c403788ee89a7003c129802500de06d43ee84d289d70cd4003800f0066046c129803f0b0a13ac03a910921521f1c8f5859d14364bdc293819d2202042c2e09429252113ae1488335001e00cc08d8253007e161403a87c7163609cc13884eb25ee175c88388dd2205175e0038253007e0f0c8f5859d14364d14293810b033913ae85584eb026a429a2c2c00704a600fc81a900f078647ac2ce8a1b24aa149c0ce84b302161704759858904e240b494a8d7e89ab094c01f84d5067a3f6c249851b84a60cd47c993e51fb10cf601f82531f6a1af432a859d143622847c984b31fb201d424993650a3621ec16a83890ec60f2c2df833c89ab00fc26a8585007e00cc1298379001a01b43e3882f10a245b4135827304e214b48188eb309b6061490881188b0b0cd42eb44d5807e0cd42c2803304a6135401982530bea42a481980750f8e4bdc99b910104e650a488245f59436167432a86bd0066094c1bc800d00da1be428d827305aa1d8c28785f38c6a43ea2f7c3352379175e12980230b9f42a42c3c635214516161298023002a26fc85586011b4113ae2758075201d15fe2cd81848a5f09c476b452d83fa28e4147925e8a3700cc9f144eba15239043128ece89ab1e8481a44d3a01e40b42678d7e8927007400d8fb481eb1cfc07a42878c6a3daa0fdc1390d4d00860fd802300423aa20fdcfbf003e3b620aec1ab0fde0d5c14340439b522cb476c403f866a124c0ae852f007e010c0fd8e9a892705741fd84ab06b2010a241c4830046005c6b244839f4200546c643e99c9618d4722438f871e349c0118d2c871f005400b8e0886e31c547a842cb8c6a3c6a0f0c6351b2905760ae804307f6078400786a7059604941b8838f06790dd67d786351f5105760ae804306ea006c7df43758086006c120c6351f71057600e804281533c842eb8f1c808f10943264043808e160c28d86c1066e010c05480690b2a23ea054c37911620cd436083370b06146c9298295053a183c054836304fe2a7c67983130d3a1bac30f84d309d502a619a8a59016e2054373947909a61192021c0470d820cdc2c1851b0f120cd41bc80430caa469c0dc863307d202a41b182eb0c8a1df4061858513520902054c6c1066e0a5414e85830a3602dc14692170d52088c679845708ca07340ae837501510fa61bc91a70d820cdc14a829d0b06146c27788ff016e119490b4043808e057c021424197ca0cf20afc789066a1b042c183370a360a7414a89a1102a191445987ef0686301c174815f06320c5c0838be502fa161c19e4239816e088c3d14043808e1b0419a85830a361e2402182390686057c083826704820fa4227c07700f238721f4c85b0c6a3efc561901886871b0419b8295053a1e2419a880f102a04941f44239808e0cd43c480430b06146c1bf83e902be041c1a182390483090433f434380ee01e48f942418066120c1a141078b06149c28d87890b12041c3068241249e15fa11cc0470d821eb419a8043000a18d48948ff104723c221f4c6c1066e0a5414e85830a4e146c3c4880f016e51e411184570f46242a184c03306110f8636089b8867b0f1c1e2851b08c904963cb8367043a00a416583e106e204920fdc4d507920f1c1f48464824b1b542f94047866a011a055c935085203fc0558d04808f011c09281fa8557392c0e08e1c824b0cf41558533285247ec1e1812524aa165429385890686113c70181c11be9113e1a186bd0906113c03c852d1c09120e01789e110be4e4c696444f8f5a1a821a1c6351cf50cf6155853328520f0c09292550b2a149c2c48465078a0f2c03b91fb067a18d47908f571f06277c3d7433d80ee1af401993ef0f7e225c43d8635067a32f480c85b91f7d0cf685f819707110aae19e920303720cf48fd89c700ee00cc19e86350556417219ec33d03720d0a1f3c1c11c2506e61e18a5f024a0f9c0dc4343a4d618d470b8e4b1c5617f42138079142d0cf68fd83c3024a49544aa833d0e2a47ec50d84b3084e0e2c92386350cdd0cf603b803327de0aac19e85fd0e550cf631a90c08557286c259875a83f7011c0fd9429055639dc73981c11c490aae29986c523f61af41e1812524aa0ebc2ca85270b120aac7dc8f510b9e404a155c077089e0e343d641fb808e07ec71b91fb1e8200cc03b86bd06f24ee4092925512aa217482d41fb808e47ec2418e771c222f445ea8dfd1cea0a441398b83142a275c428884d0466074c89e81cf039a0cf410b8343055213d403c81fb05560b6c5b38832890717bc3cb848312aa0492241d1fb09060d9c24945ef80ee47ec2f790b91f723d4413983f88bdf01dc8fd86bd0686113c1e183af0bde3c6c139919f084e285a2f7c0770d7a17ba227c07727261eb40198f1a808f0cd42278043008e480a12ac02f122d011e02385330c6a385c7258e2b2726237473d4047a54e011c31a8e171cfa34e41398e2b0f76095473d89671c950c9644a85fc808f0c942fa9223253a0fec31a80471c951a8631a8e4a864b00e41bf85f50a5e4a7452e847d0c1e47cc19282e1254d17d601c85f5005e19fe31a89de8beb4a9c48b91f2889f1a842fa8043005a19fc393844f007e1b8a33fc033138d17d635085f5008600b433f86db0c6a431401f8de28db722b431a86db007e)))) (q (q (ReplayFast.packedGroup 6 0xde4900901b0af23a6c9b58e1d00e6252c793416386f20094a0b8391244201b47938e1d003600cc90093cd2035054600186050482054474d807903aa18d40b18ed283ab3b640b1c1fd26350546a0b807902a218d400d852d03fa42f451c845d051e1ac411d90b882a301e400d81fd0a5a28e4862845d051e1ac411d90c0817301e416240a38036024e01987a0800704dc00180a2812316341b5408f8c7e199a042c60d0c42187c51b879d0b1a111c920876480074dac0ea8003010a10940398383097601cc212865b072228bc319937d0b12085474d8de723fe3a0a043ce0500663c3a042c1d5072228bc1bc8073084e00749be8589070624cc25c84bb0c3e02145b682151d4902169f98f1e8007075400180730cb60e445178e091f1e18cc789808305063a6a041c03326ca4fbc002889710821f840554003889e07547c786211f7a1b140a88a2f1c123eec78980330106000c74d408391a2245c2b882611f81000e31086c502a228bc9be8589060a06ac04380850106000c3858fc08107062c30680250d8a00fc13580910172077c041873f0b7a16d411c817d06c60c3c0738978810b062c30686c5011e0214048809302c62afc144830d01ce05f42db89588127062c0ef85bd13f502460c580250d8a00fc13580b903be10ec2de85bf141a1b245074087831618340498091010e0aac0b18abf239609b2155c18b0c1a009401f80b903be1cfc2da823902fa0d8c187826d81ce253a0eac07303aa008c136842527264e14499882f119a0824599866703a618fc969838c85074df410a858884db008c1bc8a2f0c3e00fc98e8427142e0e0c8cf84b3097609ac9be858903be144c5b68eb883bf009433941d580e6077c32d843f0c661b1414181ff003610a43f9852d0f424a4c3f28895051e026c04e8935080a284449b8a350b520c0c18580a504da0b6c45d8bc31c8a07540d842838cb6083c3198a2f202610a4104937d0b1218341218aa1042a3abc1388a710c761b745514215804a062c14141df80e6187c1bc801b03be07f43d08a39051e0a9c11d8f530066391c5b68e4883bf188430f83791c3a40549788b6d04e605448cf93ef1e4d028e9b5813700e6077c10a865b087e083c1208425003a24cc5fe93e1040603fc0f8821705c207340f18a9f1542028c7f581c11fd9028e31a863d1c2e028c55d42158482109c1c184b9075e18d47f8862d1fe9077e0398039042a196c319843f041e0aac0118425270a0e0c41788cd233e12cc135826d04122ccc3eb866703a61d9c0ef81cf0dd62a34163896a855701cc00d8429041218143f9852d0f421f9444a809b126a02941558e4c8783029404d4215842a4e3c98e83af0c6a412c316904e842b006c30281fd14720a3c11d83af0c6a42fc31690c0826f04dc9b5803f00e608547078fb7003a109c49980331e320e461e08c9e842b0e4410a83c1a5a60a9c03084428723327c10ac03f00e6006c10a8427263a24cc71180331e59085600d8e4320223d3c9f787f2826f17bc039803f026e42cc98e903c826f00fc2c18635263a40da062c5610c16085205dc03f07ca02ec1c88b9c8177009c1f2803f06f20f1c1e285e70782003429e80c50176074409b82368c4b1ac422e44e78c6a3bb2141c61f0c5a139c1a0811905060a1411c460f912a24d2300c4bb068517d600e8a0a82bf057c7c545ef807e2ce22ebc6351ee517067f486351fe916166759118848309047df458390b242ca021c043051e0cda299cdc31ede2cb47794043a03242a403c80431ead149e0388b2c89ab109c259881f0eb209ac2b88cf305aa4f2a01fd2e9007d049600e81248957007442e445b9e6a10e631a8f2e879351fc551410ba3d6167450d817f021617049484343803a520a19ac85323dd0ade038852c834f0aa40d3818084cf13144ab41bd80e229420dcd05116b23e7a083c1071ae90496213914f2875041e9c98dda818f1cfc8d7406ba50a2144035403f84a6031c01f84d4818f031c08387970d82099a063c107024a06e4063803f066a3f620dcc107018e049401f91ba824b041c0638125007e041c19a90770a66441413984ab1ede40cc0199336824b041c09280c7818e10e41e383c908b606f2092c10703721bcc0838533007e12ac3cb82670c420d9c092835b137a085c1a182b70a4e1edc1584527a7ca0a1a15bcf2b056e3acc42f91590e310d0e83c90351ee2274c77a42b79ffe40c45c18f2a820f094c083415f8c6a3e02083c2b7007e041c28a91bc820f0adc083803f0a2a0cf2083c03f056e14343c486c10a2a041c7b790a9206600cc011807502be2b0c8804107807e0adc28686c1066e160c14784f70f120a1c1a180f5020e18d47768dbd205a01d4596451b850e3dba275d3f120ed0ade01f8253056e0cd483b825327e10ade01f8253056e135619a8e6504a600fc905433da416399215bc2b7007e094c2f742b7856e0cd401f8253067a01d41aa433d807e094c249852d066a00fc1298354856f00fc19e833504a6124c15b91fb09a7442431a90fe856f00fc269807504a63dc435e8655078647ac2ce8a1b24aa149c2758f6d127a13540fe923d0cda0c0415b44eba3d6149c12981350b2a3a347b5858904e21b946ac44d584a647ec3008d5889a7094c79591fb20690cf6129803f09aa003c269833d0a363f6a269c4eb001e) (q (ReplayFast.packedGroup 6 0x1ec52f8341018a019407a8391237d01961f283c7078a179c1bc803f05fe009c006807b018a03ec317863100ca0c1c0c581ab0742077c3248162820302b40808137004e0de4006806d00f633641f2803f004e1a341e285e7018a0d9c317861f03fa006c1a080f5274208e41b18ce5046e0e9451c4137800602b4080802707ca0de467f8235244201b40fe85cd026e261c731413783fa075401989871ed904060568003020204dc01f8eb305fe1d5c4e14137800602b401383e506f233fc11a922100da3884818801b04e6019437c80331e55040601f902a815b000c0568101026e05740c68fb51fb20e442498f1704c201c41bc93650066229443d87c1253e44f47eb9201192e3f6c7ea82e1267906361bc82152542008c0c68ef300e214b49008ef4831b0de401180252442063487e8e5f0722024c7b5418da82e4e3c0c68023282e009403681fd0cbe28e49b3828f05320a942598a1104d604640c48238831b01b401191050a5a06348849429220108561bc90a907223d3410a8ecf137e09c49b592011c8242ac03a803308e108561c88f4d06f200942499221012639020aec003237602b4001815d2542139c001815d004602b49c781370202505c036863521f614b431290fe825f0a4428580330f8a04bc5c0415d8006161a09bc101015a000c09b849302ba3f647da83911e2e085474f939d26ca09869b58e0c842b0e4478b8a2f022e38349b288a510f64a7c1418fd682bb124c0ae92a1042a3bcc1c88e8d0f4200cc6f64215a71e124ca0b806d0a5a098410a90fc84c3124ca0b806d0a5a4e3c0c68261042b28bc9be8589042a18cc385910684c344143169100831b07f4217865f08d20e1c467817d8c7a199a0aed0a900e207f40ae927b1d9d05761c88f4d145e045c7208033266e4df41398589042a429a09bc0032376000c05685872542139c05680030202124c2c3938f2542505c0368635075e197c0fe852d085e4bdc46786690fca0c2c2664101815a000c1bc900f1f264a840118eb3004a505c910806d1c4204048198a2f07223cac01987bf0f8a1f1c9b39159105e12cc8b6826b26fa077c2c4410180060d4a056c003007e0de48508fd1004640ac03880ad020243d4900852d21ed0406001803f017718d487740ad807e42847e8902b21de01c4011852d21ee18d487a8a2f26fa16243bb86de800702b409b80790006009c1f2803f06f20bfc1e383c50c3e18c431784f7088e179c006820f10d2236403d8571017601949d0839124ae1a3407d834104720d8c0c680e7046e0e945a681d102fa085c34782d5035a240c4a4842907e21c0489640bb86f2009c01f82ff001a01ec1f283c7078a179c31786310c3e02ec51780f502021464183818b03be0d0455f828903560982080c379004e00fc17f800d00f628bc07a83e5078a111c03c83c709ee23642f3862f0c621884437848b0966131c11b8ac1093e078c30e810102ba0d1444f917102fa0bb444887f3058b24d47f9416382fa2afc9464137826e02b2051c02707ca00fc66c80a3078904de0398003004e0f941bc83c7078a13dc223800d00f604dc517839101ea52840b140f586f2009c01f800d07ca0f1c346848501ea493a0b1c39106f2009c01f82ff001a01ec1f283c7078a179c317861f02c61464183818b03be0d0455f81ab04720986186817c82c70e445178379004e00fc17f800d00f60f941e384f700e60f1422388d90bce18bc318862110de122c25984c7046e2b0424f81e30c3a04040ae889f068a05f444882ed126a413209bc3790006009c01f82ff001a01ec1f283c7078a111c27b862f0c62187c05d806527421a34236834104720d8c0c680e7046e2d3446c88690ae205f4176835081770de4013803f001a0f941e380bb01ea1a349278236815b02b4001802706f248841b3807907ca0dfc01f86310c5e33641e288850bce111c09b8a2f0722058c4c38fdf08521a8c2c482e1010a3f920b1c0791cda4cec8898f750036020a09bc079007e04dc4c38b3882a3291411d4137807e1612056c00307ca00fc7ca82ff078a006c318862f088e40ec81c83251269028e2f38b9d0c260312043c07913e6487c056889f227a1aaa001c003026e028c0a880870f86058c365826082c71f0c03c839106f2009491086cb003a109c09289331e4600cc70c408782c60e44365808704c3109c0398125070612ec755408786f20094a0b922100da021c2228c3282c71b2c0b192a10d9601cc0928ebe82c70e441bc8025282e48840368023084e04944998e2d00663cda0a8c15100f2058c130838d1fd63a8c21384bb058a0c0c7f68579243e46ac4bd438d80f2109c1c1863509763aa2130c079282e09847f58427058a0c0c0928fec86070704a148fe6858b2fac7f4426180f20984092879084c301e421383830c6a12e43128ff482c71f0c0a8d3e1271e4a840a8826102c63c14155c0730249098675b94170c4a410a0a8c15100e618d421393a31d7905460a88163a82e01b41a881258af2109c0928dc701410546a0b938f0c6a189482740a3826e000c0a880a302c601e436587851f81028e0b1807907220984365936b1d3614b4051426d8af21b32130c16300f20e445178379004a4884900937d014616242bc82e103162d2c89e81f183fa07c2051cf59014639320eac01b0f41058e7c781630722) (ReplayFast.packedGroup 6 0x113e420823f85c207cc11f87c4888701c499e443b8ba24bca1f8c6310d660ca21f4c4e911450f1603f8126845b166c27f4195897a27fa0b1c6391ff1049601880371aa1030621b84d70b8603040ca8606800701cc05c83fb04a2000c092874704c20a2401e8163045a4ba41e2802f005a37d40c68de4878b00544688579078a1f1c428882f04a21c348b68f0511aa13ca1e2c0150f8e20bc344870d0f423aec46a8ebe82c702e41fd8251000604943a38261051200f411692e90d4e0f140b1818d09f50f161fd825100061c3446887c71a8215e42dc8d4f132e35321c1c27112390a261538442845b0fec1288003017204943a3826100524df452f822c84c3031c39f82a723f24b4a092c073007a09849c783fb04a2000c05c81f5024a00541bc8c33005e00b44798e011bea1abc3ca93931bfd09861fd8251000602e40fa8125070609840928015007a1f1c468882f10a215e48b6827104e63b6c7698289159e3aba130c3fb04a2000c05c81f5024a09841c1c02f11e62772130c125002a00f4468857904c20e0c4798e4c870709841bc80b9007a049400a87c7105e21448b6827311a215e40768383155a23cc9008e490c5a16ca1c1d0b90bfe132485b4261807a049400a88d10af2098410a901a84c30de405c803d024a00543e3882f10a245b413988d10af21f043f188cd01da085490090170c5a0982092c073024907d664f8537054e07d20b1cd25006634f2092c16307f60944001803d07061f0c092416381721adc0b183fb04a2000c1c188f3078a0fa43e1885e87d31f0c6a943c5854e15b21c1c16300020fec128800301720e0c0fe8a3911e60a9c696803313b90e0e1fd8251000635ea0b1c0b9007a0e0c1e2857902c623421e2c3fb04a2000c1bc8dab00464e3c4998de1084a1abc3ca8ddc87070fec05c803d02c623442b886b704a2000c01f837907060a3c2b6920124722d1c2f4877708ae14621c1c8d10ae21f1c428894504b502e61f8838301720f1421d92e900f200542968e80878b02e41f8801507d200f205cc38301720f1421d807925d2235414c8e7c88774ba48fa43c587060fc400a80b9005a0f143d088d5209d0fc61c180b907f6094400192e91a72362403b801b0a5a0a646f188d51bbd0f9692482f6874307f468c438387ca0e0c01e83f10c6a00f41d0870525d239e21f8c01507d300b44a0857906a31e841a843e5870602e41f280790c6a235414c801525d2075473a43e58c6a0e0c05c88d520860e841e2c07712790e869748e2487230f2c5554383870618d401e83fb04a2000c6eb87051b050e3625e86fb17090e0e31a80b907f6094400192e911aa34cc6c18dd300ee0a621a2c57900ee4ef2192c4b9279d049603981251b150c2e2bc8940860738a4213802300ee4762152c42915510a462bc8290853307f44c34291805a2342144ced528523b5a0d3c07b1116069a141d0170bfe4052130d015085223f205cc07305061f0c14180b9002a109c499802d04c10a0e05c8605002a075411b426191e647d211bc8f307d102e60b183fb04a2000c42b82370c6a02e46c442378f86360a0b1c3fb04a2000c1ac40f5805a4fb2073c5a10b7605e201ec03f007a0fec12880031ada039c01f803d01ea0fec12880031ada00447ca89171fca00fc01e8f9500f20fec12880031ada00443df88cf112e2ce401f89971fbe10a447588b522a505760e481cc81eb00fc01e8fb7084e0fec12880031ada00447ca80791266039e0169396807b057407a80e7007a01e410a801503fa14b44c392e902c500f601f8885002a01e451c828f24f624dc50a82e1042a1e8411b85b908521f9404d809d007a0c2c45d42379df226d47354215802a075601687a081cf057407a80e703aa039c00a87c300f200fc1bc81fd0a5a261c2c190b52226047a073c015007e4e4c0ff85b9215a2ab43f28895105644f405580e683ab03d401f87c3215d057607a83fb04a2000c01f87c302ba368a0c6c1fd24f505761fd82510006006c03c803f031a37240fe852d130e05720c6c3fb04a2000c00d8079007e0de40ff85b924f61f9444a8d49005248846988429126a341405287a081eb03d401f83fb04a2000c6c081d5007e40dc0c690390c6a4ba4327903d1c4604b449e903a83ab00fc97493b4831b00fc974818d1c4503d61fd825101e9063601f903703b216bc4178b3282c700fc1bc8e6d0bfe39c20aec03f06f2372c2ff8dce826f068c0e440b58fd202d2080c2710e7503d601f8065020203d401f8d81109e00b43484101807e404207ad2e91c45039e4798e42811f07f4038801b0cbe4bdc217887b119e1f94334809d0ee212ec1854065815a01947d28fff26d602b4032907103fa01c400d8e330c6a28e43d09077054e00cc79e406582020de4013800d00f60f94056803f05fe0f1c1e2861f0c5e179c223808f14be0d04062806501ea4e841c8823906c6039c11b83a503a2085c3b7842914c5023e7c69003200a006c1048935085222348af88c9011e070a080d36b020202b40ae81630722109c00e80b900f204dc7034163803a02e41ba415da0b63e84717801b0dc60e440498f38826f47fc7884101a6d602b47c68ffb0036386c039842702020e448ff8f24820302b48048635200502b6056802707ca000c01f837902023f4c17f83c7078a187c31785e7001a))) (q (ReplayFast.packedGroup 6 0x62f780d3000240a4758901d0d4615e48138f91009e3ca42859275113a476c114898d14b64aac147829d03a64f6437b8d7d043e4092000ca5b03a62634147822925d617bc06982130d460a7c13780451dce3b7474580790a1649d446c889d22e2111c8ed87a903260d1c09882fd000216e47714045931a0a7414f807b14b6074c11492eb003e509c2bc86f7008a3d9487485bd28f6092c6db80cd005e205a022c079131a0a7414f807b04524bac171850b24ea23648b884470b721ea40668347008a0bf42de90e285c7263414f82a98c6a3d7a137c29d053e0a3c8688ee921da01e47b3850b246e1d246dc90eb043f51ec2de421398023f320c0c07905c247bc428884d112a44f4480840722a6111c36b878f1f91039e469827881a7039c44480d30552263452d828f03a64c44416930a828b3acc4168ffe81cf034c0a286a3009e14fc1a7825100f6049c04f8229131a296c955947b04260a741b7886d05f2144c27880e70a122c745658323043e169c171414581a60aa42f78229131a296c14781d3028a22245da81811d6a20b4800418180f609bc2848349073a3ab475f857907ca45a40c982d50f5206040bc846b09f50e76284839d0af249d425188a51af2214c461439d905a402a1a4ceb31afe1ffc7ff426f9e4a091e4168e84828b034c2f786a3069e2634147822914b601ec0a2940f27ea15e413783e4828b11c4073c6391e69034e154807b0bde08a44c68a5b25d60a3c0e980d3024e51ec0738889176a0514350850700f2091c9478279905e2f82123cf3f105a3a3a0a2c1450002008c00f8e891db63b0428485ec828b0a3c0a280370a121a3403c84fd0c7a4f020a2c68d00f2091c1a440e781a651ec114807b024e296c0e9898d25d60aa42f780e70856084c14e886d073a051432280792612170c01b8639228a09e488c439d8046007c36c4145828a01e42d985bb227218e47ab43499eb244e474a41458b66150a069ca5b03a6263414782a900f617bc1ce80d311122ed40a28d5b0692141c03c8691251e20bc0da87dd0a4e4f247638d9311724162293d0b51dfa420c13887528a0f3bac416906e86932ed44448a5b03a626341478377069201e4348928f105e16e428393c91d8e41f43b58c9720fd141e77e91170ed6325c88d4349a1ee198c8374247877218fa0a2c98d051e296c114807b048e00dc284814500f2141a0a2c5270289091e1a48079048e0ee499842478c4a3a541238f4886933cf431d814481a701ec1ce82a90bde1a8c23880d31ab60d2429986458c7243d2299c5330b8718e477d453380f206d43ee86390b850d2631c8f7681a71a8c03d839d055217bc238898d051e08a49758a5b00f60d2403c80d3006e1424283d3c104df064c0e440d388e2296c0e9898d051e08a403d826f0af216ec03c80d3006218e46af40d3a316204422383ab0a0e03346af80d3155509be03c84711f16141c31b826e8693191401b850900e20a3c03d85330a924f04109819306911a8e2f780e68d43008c76846919ef2245c79f417b834601ec0bd888a8d1b18dc4df90712146118c77646898c6e26fc85191391dd919fe31c86728a873dac7468f6f0a863d32339c63721f917b6170828f22d247bc2b8884b23b604c40c981710bda0602337c6390b99193631290790c9320ec77a404f80f611c414f804f244218a44ad442b834624240e6842b03a1150e28385428c8b18e47b7463f9e7244e474343b98af247bc48b925910a20ee44b7463d832615c40b845278c763cf47628d910a12149a31dd1ef10a201c43e3928f006235620a2c6251b8a3dc477a814500e214245944625806200dc6b042a9a5f20aa42ed44a38a12128a154c2a91112187695986391fd50aa62f780e7267e2ed44c6828f0c3a271435382a88c3b114c8f7863710a63ee498a8ea288a718dc7f642a9938a01c409286370c39039e11492eb14b6263403d813728f610ac22982a9042611ac19f80e6885701ec0d181710192120402d842a826f296c114807b026d18763e3885123de3fb2306ca5b045201ec4e28137826e0d6a1cec00f001a0ddc1ce45ef86222c2a273c37b09cd07c603881f08bd3409c6db85d1805e1e822e6c6371efd170e88792bb1b9916f6109886c8b7718e474945b3806e1e821cfc631073d118e13891b926290c4603e846304520c444fe45a9902602da26ed0590cbe40021cfc4dd073d16260e692dd0496033206cc62f01b1161e1e783d11b79114e58987a887cb00dc28491c28623033422981cc82f705ec18883e482e306040b8817a87cf0f9c70b45498a164f042a493bc815302a478b45859f9a07047e4456d8b3e01fc5e587f086bf009c1af4561807a3f4229ecf9304063f5229cc02f0c0514de2bc880c8a471cfc2918297027d14b6016846c80273a5c0098d6281cf039c0d344fb8b761682279c02f08ad12c6258918a8573166c15c42c5858a3f6a236c06f08d912062ef85a10c1614e213dc87f112e21ec24041418a620a9c96981410209055e3ac89e719f5050602a813e820b1ae429881050c8104ee10b91ce819709ec56f404f834604ec0a08157009e032c29c44e78ca62db2266c4b3083e228a263c62f023d11c60818470890b00446ba4471853e068c3ea8909244911b6008883488d310a400c948688bb10a4353948688af01c422180112305) (q (ReplayFast.packedGroup 6 0x6b40d18773034e083c064817908b215c42c6875100b60624a2b81ed027a1a742ad84f70c2e45a449881e912550c4611486550e421e7409b430fa44208a432a87210f3a0d045868a5b000e04dc0288b18861b09c425d852b10790be613b92b705ef46e444c428b875e473212ac273237250ba10fc1a3162507ae31c9088837b16e484641afa00200f4815417b892613f478b415b80621f1a00bc2e103e1000697480171112000402281159112040e31b92fa818f4be47e2408b8c7242ca000c001002e040c444853f00f608d404f8359011617bc08a80c702b605ec1148a5b047e074c1a383f325ba17a412682450a161a4c327843f0fe22a748a88a8f105e0e0446d417b9eb63ca403c81698af207f44e7943a82b740a47b385d11b71031e000801700f608d404f8359020622240638229131a08fc14781930cde0f9431c85790ce5031e52d81d3018e4fd204fc07b013d04562f78001002e040c444807b046a0d6408a900d1b3e427484f8f4b212601c449c4115800201ec11a80171112040c1ac898d051e08a411f8193258a142401b93c100e21812063c62500e22702045c001002e01ec045809f90f2263452d8629053a19ea045c5ef002e222400081030452296c11f834701164b741268697088e18747c88f151f8601c419d88d88117058c7e740618ac23e9a00bd2e900c2000403d82350bde005c831906f1f4e416404f83cf20f5005e00b807b0002022c2f78061046a000401280c7022a00740ad82b7260e407a0add0db207e43dc7bc803712e5045684a901121423d3c85a82e1006e006c48a40c79f8a3f947ca8fd11f6e3c64170801d1235005e03085ef000201ec11a801720c641bc6c990591f4e0f4404fd05909ba21ec2fa40958c72420200bc5ef00c2000403d8235002e031c1ac8095013e0adc815901f1b02109c0398676818f01ec0d1822902b9005e03085ef000201ec11a8fc51fca3e547e88d6d1f6e0b8400b895c813f436c81f86250f41025684a9011216a368c03882e103fa10ea030d2e900c10226170845680c3000403d823500c2022443c837b011602547fe8fa320da4154830865f0229025604f80c7012a00dc01181178c6e1e8480140959e923cf404a81158af2251a063cfb11f1a3c447d280710a12109c050409f9f423fec82f8f3920ae142401b801b00e215e491540958cbe3c92045c115018d022609b800100f608d4030848301163ff47d18d8f176a0222045c483045226345da823f051e4b640c9809f01162ed496c8a5b03a6263414793310a120f9440493c10ae21ff404a915f22a207f40398ffe81173fec0458f38813f3e34788808b8a1201c49e040898ba23cea033cd79200e02bc792406180c215c400080890d4604549ff807b10f251ec314862706f6045c01282350452263452d92eb0f460a3c0e9818900ce0234135828b23a20c642b381790b42064c2db85b50cfa068402d809f0fe22484491808b1251027e12b884922be0f9496286370ea63c6a033c18900f60a14340811102321eac2da81af00cd020600d82b680c301ec35193ff080206a40008089022a21e4a3d862706f6045c0128039046a027c114898d14b61e8c147818902fe0b54186830f0626096c088811910a2056c02d8061096645c4066844708e6116433e93270d5a1c440b487f1124224b4493892f0c8e02020b4c49f150e18dc1d892c51e360afc7b5411583460a9c23f40c780f621e41bd81a3043d02260bd81370ae2000403d823506b202245da8229131a296c11f828f03a6064c0b480c704d6095c428884922be04540de8753037e07f480641bd9f663e446b481bd1e2904561ac83e513ae07aa063c22925d6345418885a10c1616d4063811483d73c3c791812500e21d820f2c2f9034608fa0bdc00100f608d40bd835903ca4ffc20081a9012a07ac12a8229131a296c14781d313ae09ac139826f0d5e4b742c4836308b20bdc0bf818b01f6138439986eb0dda18b43c542559f9e3e446b48f1504aa3f0a0f5c09500f6000411a817b03ca4ffc200819306b20c8c4c68a5b051e074c19f8509006e4f0440486370ffa476c8af884b0386096c0f5807320590cfe14793570c6e3dac1dc8f80864701ec9ff84010326000411a817b06b204944c6828f258614249e080710bb507960bd822905f1023608c85b5011906be0d485a082b3009439f8abf03ca2d7c0ac8563035d02262f0808885f30744586833f047d0b8e866857921d509be87582b7204908fe03d815c843f05ec240839683ef1f0489e823e80034ba400040d384e2016603883a0809f01c40fe8058800317bc06980011112013c7e290db203e431c76f9063026301e406dc27105c20e82027c5ef01a6036c80e80011112013c7588ffd205215e4091900d00e609c45da8f29138a35f43789020824709c400f940481b717bc06980011112013c5da898d051e04c406d8ee90cc63b0a06dc07914b6074c4c6828f11121bcc04f81230af21bdc17180db20d21abc2bc801f043e27144598d8f0a72419a06dc57900f209c4170826f1186496468c884d0a0a07dc48080db0e9d0b8e4168f3a84df09c4384421f8c024152091c01f20da3d9c13888c31636214401787f91b72271484f84bb02461c7a098d0d10cc64182027cfcf1f223f0c7d1898d0af20a3c0c0400181a60004022d13321b1) (ReplayFast.packedGroup 6 0x245c7f642c59fe6245c7cc404d826e2ed4092825b14b6074c4c6828f0bde000435c88b3069e01cc4da86a7009a3aac48b8e96809b1efc44b81b50fba1f14400928f10a22c1402689171ac63e6c4d293d8809b35dc162804d07564f621a7cf0f1e463c740448d5084b7263414785ef1fb63e4c170825b10a2213489e85ef176a3c5c7c9834f00e2124c947434f8bde3e4c00086b9116614f42a6434989861f3422143238c720c1e31b8fea84af193c45986930b1e1a520dec4070c7222540de9008843f437431a90e4826f296c114800100f6478c09b821f1085063e01f80d0822742945a88ece81a319fca134001a5d2000202dd0a1007a4162022cf8d04ae3e92010c029060e11d40898abf031d0006000805b1882008402280011882040a063c0790c1e1b1a010c021018e000402d88890646502c52d80d10d7e22cc2f788890692433c84e90e9097207921a4c9db055218d42858a5b03a617bc11492ab23a6006c86490df212e01e43a4846f1dc200bc27782391b610c8e02d88890042502c000802100b622242f78a5b03a608a49558655018e0d3c87290cf0646427446a8348869f17bc31a90dd038243221a4c8e100f6271411a92dd06c60a3219dcf5b1eca07047b040218042016c021c8892819008602d8889000217bc06386bf00860cec459863906922224011801500410d2631b90fd224642ec03c877a8677000402d80c70c7222242f782290caa296c19d824d0d2a18dc22390fd13aa447a19dc9db11120dcc135933703c700dc337404394b6074c4ed85ef1112235403481e30c72006c021409f8c6e447a021c0430a121732021c6bf11c209ac14081c5008620c498a85808043008404f8da8862307fc33440c780b6031c0bcc8890425031e00080c700b5034632a80690c5a1dd43548500818f310430e408b801241a202dc0010bde016c1148a5b0caa074c04590011f4e418c8378095062605e482c832320f9022e02d80010116407c1a781791299022e00086550452016c2f780c70116431c068879d062605e434c909521aa111c4ec40d18bde016c04590c7018e296c0e9898d051e000486c860d0382425486a802301a205344eb408b8452000432a808b0f3a1c840bcc3110001022e0638a5b03a62634147805b01160cec03c817901a2008c5ca863922310c8e01181ff13b21094487927082f3296c0e9898d051e20b40bc81ff0c7244520bcc02314b6074c000865506ba0b5431c8efb00f6087c1918178867717bc02d86448117183404540c780b6031a189c6b711660cfa156c65f084e1eca0f2c0230cbe26aa0d6c079251e16e2090c02303fe4bdc51c928f054e3da202dc00100b6079418881ed120d034611492eb14b6263400086510d621e5431680090eea002c188821f01920344125848b035a06ec3af8683055a1a74253812083db18e431b908883cb016c2f780010452296c0e981ed06263ff47d19067038207fc83581e501be415434d8023084a49c2189c1ed06262534a09431384520cec1898229067e017a189ca5b03a6195411481e526460c4a0f2c229067e27140f2433f8caa4c8a19dc6552646095a189c079038207fc82e9151004620c41d642579f5607047d741eda6b241820b8c1fd147104f63e385b880bf18e4846405b80020c4c328813d0bde01ec114898d14b64bac1478311043e0cec3d480c9088e1164235824b035a05c40bc85710b1a07b409b860d00be014402d800d087a517c31186e10cfa1ce457a85570ade12cc250889f114a224442993c304ae27447c8431184524bac52d898d0ca21adc9ff80df0f3a0c4219dd01d1f862634147822925d6296c03d821f0f52032422c824b035a05c40bc858d0c1a10f4a2f823b0dc24332189c13d0bde000411486552646296c0e9898d051e08a4975865500f6087c064824b035a05e4191833b034e20b41898eb086773f0c4168edc8647296c114807b043e032412592eb03120d0405b4317a132070484e43139dc6070477341a78b0a3e420bdc639209d04f6000813d0ca205ec35b93ff045226340d38a5a86231aa407481ad08450a6e17681ad0bd648c20bdc07b02f6000409e86510bde08a44c68a5b043e4bac3d480c9088e1164235824b035a05c40bc85710b1a07b409b860d00a2017c02d945d100a517c370867d0e722bd42ab856f0966128444f8891278650320bdca5b131a08a4000813d0ca20c4409e817b0bde000410f822925d601ec4c68a5b0192092c0b8858d035a05e40e9828f06262714a2e849328be275c37082730c72441209ec17b0bde000411486552646296c4c6822925d6195403d821f01921ea4125844702e215c418b831300b60d04586813d00e60a6a18bc21f00f608a49758a5b0192092c0d68179131a05c40e9828f0caa0c4c4e280510e420d0440284930eaa1d4411c89d703120c5c139869d0a050c4e114823e82b700540ad430f804600546d0417b8bde000418785db131a195452d822902f60c4635b93ff034f037c3ce80e903431df42bd417b826e51ec11492eb14b6263403d89c5035a069c2b8858d0b2e087c3d480c902f2111c22c805100b64844a2f843d00e251843708af50aae06841cb84b302f612848d593c2843f08a410f430f8bb60004187831128f6000432a834104524bac11c83770c52188c00587210f3a2c344c6828f14b6))))) (q (q (q (ReplayFast.packedGroup 6 0x82e42888410e5a13d208ec13d1fa6096c099802d00ea04743e388410c6a3f644cb83130a7a238a099c37f1ad604cc1238d6e826723541bc81c1041635d409986a6848f0de496a92010825082e03a81c1010635d42d88d50827b096c09e800300ea24f400a88d521f6040477881330c6a441209ec00311aa096c6de8dc104e60de40fe823b266e0a3c01981cf198a35640f385b106c22afc1688dc304161c9453e4013802604f47fe41cba0aa008c6c78675005a07640c3c0d51555059631783c2827b004c09e8f8d1ff6386c01182531ffe019403b8d79005a0594a14929b200905960328f8d200e400c7fd803f200212e46bc8cef10e61f74267413d8026386c12990031ffe096c6bc8f8d0c6a40244cb82a52009013601180151b3d004e0268f911c0a00fc7ca80131f1e25fc7c980ad00ee358c00e802d0f7e229443d929f1f3650a494d8f98802701347c8803f1f2a381412d897f1f26004c9f0813394be235432a83790d6e265c3a391cd26fa0c4c51b830508ca09841118020802701dc6b1802d1d2e004c3df93ed000a235445288510fea3e6c5c28b0504ea12f427b828f01f21b440a1813f1e1d048e704803f1c1e0c9470a411d802235aa026c04d02ca061c70f8eb1203a09c400f90210246508408e813c8247408475881cb201a01dc138801f18d6319c80f84bb28161bcc8dc870d0246229443d80330ae615d424f82c30ee2108409941cb84e2007ca04902712be04f20c3c18700063aca0c3c0ad00c6061c0c5c0031c41061e00f806f02010596026825302ca0fec0c38eb1201a09c400f8c6b18ce0fec3a0901f097611e48cf4165809a094c70f902100de3ac4138837b0dca35f40aac07f22fd03b601f8e631c824e3c72e40b9807e36846dd938f1b81018e0018d7e809b013400d8063046a01b412d80b9000603b471082e71c5103b612980e7803635fc818902d005a035467f81d9072102e6139823500da02e449e8e250de207646fa89d7051e073c66281e712120554164816518a502e600182531afd018e026802900c61ca480e4063809a387c037801b01da1d041fd8063204a25b431884e919fe408c41384c9091a00cc01684411e5235f40c586ce80c7039c139823500c60fe47944063a04209cc362815302c212cc05c883110a607145ac81d3051e018c0e540b991ce257c59a9026809b01341238379050a02e470e8d7b00de24f42d78283105e08245569012817303b4129801b0e8206bc9c780b910be0bf4a1483031c42389c03984c8860701bc18183811afd0c0e00d8005229213242fa8d8507ae410217ed0310606361a05cc2fd28520d3c0fa80b91afe38841c0d363205d0d3e7958df51aa6247c79842fda0623ccc0fa80b8850b091c12dc25300c9091e00d900d1c3e01bc1238d7d005a06d43ee84cf2041091e026901f201a009439480251c3e01bc00d901d084e091c7948033024a153a123d01d084e00940a98a89274208e41b1932503a6262c812828518ed08fe016949d099d06e6037801b1b5a00b40da87dd099e4322026c04d030f00fc405901c809b013401f9027028b00fca04404d8036013435e803f027240340788e1e827b23e479440f1884e00fc0c3885d00663ca2073c93d1af902fe1548f64809b00fc03b8e1e806f1ae40734019800204dc05e8019000204dc1b9804d1e4a00dc2f78fff017e1ae400d8073139217bc7ff80730036296c0e986b91166266480240bf809a3e3200cc001026e01340a28019017e1ae496780e783ca197c25988970f7902fe026933e8033051403c8001026e0dcc02686b90452296c45992e303a6083c0dc9473003202fc01b80e7003603c2073c0e71d9503c603c813c817f07f403c8f491e863a1c00d85b9017e10a43f2826b07ea027426b80f080333c447d58037003106e635c88b310c2136430f80d709590066214820300f23a6400c8469000a111c3f0809b00f61fb20a2c04d0bde4d62026c137000202f402641258036172a082c427030502f61be82290caa480406f879d0e420bf405e851d091101360828a5b03a6263414785ef000204dc1b9804d06fa051409289c5088a275c9a19357006e179475d8c97037105160828137009a04940a2824700020dcc4c6828f06b24d5c114823f032600040398037069e0edc9e04247809a041409285ef2685051609b804d020a049452d81d3131a0a3c2f7800106e61ae445989b50d4e091c01b8145037301cc3e38b1b105e09c45998eb8824b26341478662820b00041be8a5b03a6263414785ef026e0dcc0268105206a3cdc01b801b00e61f1c4178851166606e464b904c820b04140008a5b03a617bc09b8373009a271400d85b31ee23e0496281fd084e4992082c001026e01341b986250bde1ae408290350702362c00a85ef206a296c0e989b51d7e01cc3974105800204dc02683730c4a041409283590b6504960008137009a0dcc31281050bde1ae445989b504b61a9c0d68124820b263414785ef020a358479b8079002a1f1c42885b916b23e1446e8f888703006c4dc901a86e705048f14105820a3dc21a7c4b12781096e08d89b50c99049641d8f0a820b04148f1404d826e096c5da80010d72013403989c5258600dc092834f06bb0074980434f8d72245c42e8fc0824b111442e8f8e809b04dc12d8bb5024a01341ac86371f2e) (q (ReplayFast.packedGroup 6 0x1af40978fc711663ecc8f58a1b096618d47e68531014a3c5495a8d68825f010401e808f1f8a0f0c3198041007a00e47e181a707861e742ce89b31435023e01e80410026382c097808f1f663f2c25c80751f8e18d47e686b7014a35a400e80ec825f010401e803909323f2c7e18e0b1f92069c08e8fb3097210940a4857124720dac3b382d505da17e43c6826b05a616fc0ef8d690fe228c208ec79d0caa1adc1bb895f08ee18ac95485450f3628dc1a68bdc811f0ddc317811f0425010601c803d0026010408e808f1ca2393c2ce8a1b026a13fc2598deb1c7e09c44dd408f9c9e023c72a8009096623540f28e3e811f1b143a088d5011e38fa08ec03d0082395c00980391c9e041e03c829881f31ebc1d740a58f3a0c1405240b98f3a498c052c09b06de0db411c409b8ca20682026c2ed0471010600981fd007a013400d80b900ea00e404d80410532029435e88dd21361fcc21380f910b9029684a90d7001212cc0f240418ca207f484990c703721af446e90cd04e608ec336828f05aa07440e7822706de16740208762813707f400d8075041e10fc08387f314721f949f7811d084e0ab404d80a527d9041e0fe80752126431c86590c903721af421783c32802197c019887b119e3d6c1c38667019e4e8432383c88173004c01c803d009a02e207cc2ad0fca0f0205cc1fd01721ac400d807511da09ac07c86510c5a00243ba86e90aca28e4929828f0e2249e493640f980ea07f400d80b911da09c413586c50e8204ec07c81070f4228e4019811d03ca023c259941b1dc6461c7b0411d862e0a9c7a541079b66023c6cf40f9a126023c86540b9803601d43d0803303fa006c14c8a3921be3d8c31a82a721d1013646a8013007a07f400d807502a207f400d8075017249ec4768a390f423b9413580331ec64e841518153047206246294039807a004c01c8e0b009a202c728404d809a395c1bd874105ce17fc71f808f1ca90136139801b03fa071c41787e50cda01c416a859f26f201fc20f88aa8073004c01e8039009a3f1c173865906f617fc2cf807f083648e4a1140f78f6a50ba026c04d10163f12026cfc71f9601347d984b9003a01d432c837b01da35a49bc807f0e52107ca178879283a059c3fd885326ca0b4c58280f909ee1bf478a40ed805a219a026c37b02aa35a49bc856d023900e601e801300720134173801b06f6196435880750bfe18ac0fe80ed0b3203dc3cf850f0ec60b5409e90991dc609c43d840ed83fa01d4869909521aa10bc97b865f248e233c0be8a4a809b00e401e8013009a03b432c81070d7a097c2cc8c9b01ee221c00386330ab610cc2ee840908aa0f5447f85bf0c121d741d2868f03a1041e076801b21ae05340fe9337047619b4019828f05aa3d7491881d115121b4c11c40ed820e202c6d7404d878a013202ac3c30b320e6407b404d807a03b40094039802601d41bd803d009a015401c82e70bfe07f400d813f05aa04ba09fcafb04e204f4a0d8728827b1c7494940558d8a0dec17385ff00aa04ee03a85af105e07f455690972776437202acdb31b3e1d04047404d809a004c01e8659027605fc139823b266e0a3c019807f039e074c1bd800d10f204f402a8ecd1e9604fc27b874882ff426c03f813d80460dec43c82f882770f14026412383a604ea026c013007a013208ec41f1461013632c80ed009a02e40838d9f00fe0952076c0ed03fe01d400d8151017103b60768107805a016c05c40ed9b66039621b9378817301d486f8db5010b07642d7827880b709cc99b403d807e004c02d8253010a00f472e4085815a02e47068079010a38241c781232852384c1f3842503ea24cc4f08df2810b23547068085132e477a042c3791c260f9c42384290e8e50fc52f9201010a146205cc0b901ca50a43628741000639040478e6081cb000c07640b991aa000c73180710531016e01f801300ea039412980ad017200f402d80611b760c3c0168107285250048784107807e00f40568dbb00c201d408e40b98026039412980ad017204f4a14810702fe00b403a835901ea00143df88410fc2225c61980ab1f7505fe083802d00ea3ed47ea801d000a1f8421785fa820f01d46b38d6b1ae200740e08425020e24cc0fa80331aa104f612980ad00ea04f41ac802d00ea1f1c3df817f04160b544a0857118660dac120417f9f6a4f447eb413d815a359c6b583251ae502e600980e504a602b405c835903aa50a43628741000604f46d040b9815a01d41ac80b9005a24f400287db0006429c26790fa8173000c05c413d8f86023c6df4133803a3ee2097c6590b3e4de403f942d02fd03960098075007e096c072803d04a601846dd88d5023b24f487940e58026096c1298a5f027a04cc08e80e5002203d44a0857104160b541b580f504160b5c16d802d00ea00143fa81b50fba1f043f187bf112e22944a0857510a2210446a87410b8204bc62b8feb01aa02ac0258ff10c5e050c754821d07961cdc55581d303b6077432181cd0aa2269c34289a2828709d425e8b05170a4b34368828f09ee050c09f8f20825f03d410582d705b600b403a81b50fba1f043f588e510820dfc0e086351896311c96b80d503f23a8c014812f043a0f2c555804903a60aec0f741f9805a01d43df88a504ea0e320f7c1cd042e0354016807508da07bc05881f91491) (ReplayFast.packedGroup 6 0xcc436b8cce80af01dc01687bf114a487c2bc8897080a16ac91585472316113422480f5120a319c63587cb24a2479c06085ab01ea21444178077127a45b402b84cb09be0d2a060c5790e961d3419386ff0af902b615b8d7c814f004c00180859b7200b400a87a12051018e8688dad010a4072025c07503ed0106020804b00ee007c08081311af9012e03b85c71b71010600f90d11b5a407401680750e4500f617081ff242500e6774857f21b5003600980030072020401e837b0082436c03f88791dd220ec0198f67001a05040a3404183fa006c32b83c5213e01fc1bd8879061a3ba201ec03d21c202146d8403d8102006c03a80631b7100e6001804b203e408400980391afa0f14806807f0cae006c1bd88791d6209c48dc88cf11ce010481188dd04de4fac15c9026807301bc810803d00721b94811827301824092035cdaf1b6a0fc46a2404b8006012c00d806b0cae403403f837b10f23ac413884bb05ed01ae6be803da04200f4806404b80060f146be806f0b5e20bc81080390d3e4e1c81190251d6210dc1f4403d80de006c11f40038006012c009803d04a638f471980651a56005403c806b007e38d49e687b703ea480a035ce3300ca00fc71a80131c7a4f34901806b0f6d012e01e80ad000600fc12980650036029c83d8d9301aa00b402540e381aa012a053c075027e029a025c1fd155a20a441587dd227a012c9308217039a4b74071824d048a260209fc02d003601d49e6806320e1029e032801b1b2207f40538a391b360a9c3db87a0811f006c03a9491011d02b601e80030026422c12981fd003601d403294911b3900f601e80031c350276452887b103100f601f8253035e000c01e825300ca006c6bc830b1ffd01ae3a38261051100f600180132015000e01e806b013a000c12980ad1a5e005415b409d80d6004c00182531ccd0216016801500ea16bc227406b807a004c129808505c201d404e8015005a16bc035409d807a000c0098253010a0b840568dbd0c6a370c04e830f056d027605680030e8e09841448d59006619e2042c0ad00ea000c87f80851b89018e0fe9490807b00f4129818a807b094c01e809d0046018c001902d07ae039e0ec8045805a0112031c0ad00c50276001900e808b01bc0c34041885e08240be814e807b094c056800300c60054037893d0202039c7594039802a01bc10494908027004c01c80411c0e01147d1825300ca359401684831f4200fc7d380751f5202747d59429007a3eb204ec0651aca3e847d483d709064a5c7d24045808200e40228fab132e0dd2022c0410072004c7d182531f4a096c6b28e070cb601143a3826105123c4404dc0750022020a045c65f10f5010601c8041013641540098e31013a022c8319061032e0792045d06120aa04fc83381e5096612e4045413f80ea196c0ff8425038241ac32a879d0e42276410b844726aa4e5204ec039008202744059062813b00e402080131c62026c09f906720aa19641bd9065004601d40fe81cb0bfe41a425c809d1e7600cc40d936525da41ac4528ec30d6e1e7418284a102b215c411c877d0eb9027601c80410136415483484b91c62004c03a81fd0396027420f9378813b008c1c5924d10ea09ac13b87e3004a054c24d809c827f419482a802300ea4db40b892f7054e4dfc79d409b808200e409f90630d7a026c19590668137010401c813f20c61af404d9061002638c403a865b03fe23541e19069038241ac06784771e7614a428e803325da3b0c47f879f0052465c11880fa827f010401c906506ee04fc833862f023e4db209fc499008200e404d90610026196c0e0906b027b235408e409b808200e40098e3101360394833409b91aa196c832837726da0cfc2d882171e7600cc15840418072004c0209429013638e409e8e2f2726094c719413da85238e40ff825b05ce34ac719801500f2070451c8e3b054e1de471b409b808250a401c809b002604f41fd8065029207d43db813e82931dbc9c98786827b50a409e825320e504f603a825300ca364482b8483005a500204dc8d5008300e40098041013604f43e18e2e827b0fec0328d2b002a01e471b9203132e1d1c71c8261159e0a248af87b70009026e02080390026026c1fd8065090604f204dc09b0e8e01041fd8065002600e413082890f6e265c09fc3fb00ca006c0fe93ed105e16e40e1908503b2365a09ec1d507f601943e18d8c8137010401c809b002503b6232822e814f0fec03281e081370fec032801b011e18d40ea8d9a811f006c0ea8d94808300fc01c804104a641ba020c3790072004c12980651c6641d46c88075008241cc04789970b62415c8388f3d09724ad2047c25309d5010612980651b220de49f890770b623cf495f9070807b12e40764039802600f401c80411c163f0c03a808f0d62026c7e288d5078623747d98fc9034e033c78a8033003a1eb204dc6b11f86382c32a88d51f66029c31680090eea12cc7e386351f9a1e7491c92630ebe026c2b882d522e61284135889b0dd2452439a8cef047235a2053c8d50caa01d40d3879d025e3ecc7e484250caa3f1c053813b1ad20074492413b82b20d0411c412f8d62123a053cfc70f3a3ecc7e484250caa3a744c788f5097603b48ad80331ad215c43908f15274248e41b58223014d023e01e80410026382c03a808f1f8a))) (q (ReplayFast.packedGroup 6 0x2d620a0cd81025301bc3bd40f59af6033c809404980920404001803d00fe01d44638841016603cc32b8045002e446a079c0811bc102ce00b90c28093000c01e903b00fe361c07a90172092194c022c3d1006a01bc06a8045000a1efc33b81d70fb621fc98a841f0092106422380b30a5a0efc19780f281eb03d49b192d081eb00d403780f4820300f40018101025209cc01a933682531074223865900fe09cc01a8129024700d409141299af63604990942e82034de420f803d000604040948075006a23a432c837b1b4e18e49a0828b1bbd04a6001803d02024de42cf807f0cb6107c32c841b247207fc03a8035000a18e43f08ad31bbd04069bc841f1b0e405c02dc06f0ced00f609481010006016c01e413f810239fa02dc0310c6e016c73a41298202000c10a803c8203000c060800300fe00f408080db05ca04a4001803d000600c4139813180de4cd2094c00300fe00f408080db209200f4018807f00de08248a082351d75040603f86590b3e4de45e58435020238a4713884704e617dc43582d50ec618e435b8e2a820301fc2cf8bcb26f2107c20e844700620404139812380de14b458d8123228904065549048807b01fc080812901b600f469b8d350f7634ea01ec075006a231c4178851007a09cc8ae81c705c207fc6ee403d9bc200f46ec4129820201fc2cf8bcb025234dc423827300e223b2094c0350c72016c03f859f1796052c6ef41019a5200d403780050f8a457c8ac88bd1b0d03d6002915f1b0e09cca1840f187be000a023c44b07a2011a04bc0050fc21f6c06a81fd266e025c206804881cf472400140db8c0e0c74354868725b9033e1e980e6818318dc71240b191aa4c4a056c4b31399004e01a90312076004c6c340ab8cee344427e40a189721f42043c6e52219019631b8e5e80c722cc08e4061a5ce0f0a02bcdcb07a242c2020c15b0bf9004e22589428007004c00180411f463f3c02b8f9105c2018401287291f86018c7e380651f8a00747d986351f9a1ae48cb82010ae224647e44065804a1ca47e182e10af2060414781d12462085c11386ab047244f40c48b4a80c7004c00180411c16015c0308fcf1f223e8c0318f1515124e8411c81890d9e12cc7d18fcf00c63c5401287291f86012c7e380870c6a3f140b98fcc80c700cc02540618006004c0208e0b00ae25f47d18fcf1f2201d41708fc7009600cc78a80631f8601847e2806511ba0d7c3598fc906923eca032cf9105a618d468c8fcd0fe2033c2e440619d3a0b8403a8c3d010e15e425984b5097612f425b81811f663f2c14780270c6207441d38217083e4f1c3e780610141018e74e8fc70e5201fc32b83c51f6618d47e6814119823f1410b84bb03e61f3444c40618ba6112419687030aa9015e02080031ad20044001801300823f3c7d18f911ad22ebc0258e0a8083000c009803f00823ec47038fa704a601947d28d650af225040088d648083096c01f80030082094c030806300ae0044016830b0133012c7c940579c0a015c70640639ad6358c02bc0730f09010601f8003002638647f28d7700de004401687bf0f8e001444b88410fc2094c7ed8f9f041602ac4a082d5058a010410b81e9039a07445188057084e3f0202bc2570d524b6a020c571005a00143f081b52302035429680b107fa064c2c8809880530b8448991ee801b00a402b4003800600347fe801b001a000c718807520ca07f43d08033274e3cea00ac075002a00b400287e10b5e20bc06a81fd056219e499b8be11462025c10c821b05b20ad421681b0801b000c009800d1cb6020470f400d80060034009804100c603d40608101003602041be887900ee036c3628273015a46e40a3889710f6109ca1d87710ae212cc25781610d723ca4477902681b7009403b837d01b64094359818509b601740788593242204a43678540820301dc00d813f04e204c48dc810110f602b40a38427098a1dc20a3d021201a18d445986b9204d040681281010d662374261902282030404812413f81023ac2080c35f201903060098003001a010407a807720520404774801b053243ac06086b311ba197c26190e68203004c001800d205203d403b818c81eb4344040901c81b740941f8900c818343ac1f8909e80d701ac6cf40ada0461fc4214819a810b005c0fe8b7480c7006c0098003001a021403180ad127e000c0208013001a018c0568077005a00143f080f5105e168c81188dd204a1a7c81040ad8026000c0568084814f24d43f385a280af13648cb8621074d010602b80030082020480f404180ae020402080570036000c00680a71d624074060900d004a15e403b943b0686225c25987bf237200cc13591871e510306001800d203a01dc0538eb1018200cc794815327422a2411c81890d9e314c259826b2696487a060c5790f7e180c45288972046487c2668404814f029c03a80da814f407481080770e1a00cc2bc8c6b18ce09c400f91b90c6a229444b9275243e101c2a384b70892267a02bc01b0082004c001902900ae3ba4009800320521e840198f6702a60094814807503fa2a2447693a1047209ac63b405780ea0632020c0a70026000c0068063008236bc49f901e8083029c0098003001a0104031801b0af201dc056802d01ea1efc3e0918b2456210448288a5112e111c90f84050a8e16ac02b82e10f1e) (q (ReplayFast.packedGroup 6 0x21c1ad868701b1021e544847d052e02dc11186a904ad011e3188377008e03d202fc0850c62003402f864b1b22021c839405f800600344db8003001a017c001800d0c7240240149088811f0d948044085801a000c042808f0c5e17240f6408f801a000c047844b014e02bc31b80ac815f35e46cb81ff1b3236746cb87690852463c49a40a7810a00340018165143613442ce83c30f361e740f64085801a02140578003011e112c03b8035001a029c45986c301e203cc31b8f411982085c07c8077201615e406a80b5080d03c66bc80f101f307f499740a780ee112c31c80f901e6040431b8107054e05c40539004820f01dc7928f491e863d1460a87690af207fc20388d70a42223416c82df0432457c46481c3062219940eb8248820342442bc81bc81e718dc07940f99b2e35e46cd92e501e103ce22580770a12236484540f19b3a3554059c50911b102be1bb80af0c5e047c058c003001a07b2057c00d0006023c1fd83a9023a07b2056c0a72109023e0068003007a023c9ac809780fe036a047c62f06ee047c072899a807b000c006803d26bd02169878002807b021401e40879ffe00a48384085801a000c31b900303fe023a01ec00d01e100c603a936509fa233c2b88d0b062100a603a81ff2921003604b8029001a000c01e8085018201e41ee92ad0c6e237401886b30f5a39ca042c0c107ba18dc734863700f2391401883d1067219dc1db949e807b025c014800d000618c404286b3065200f403c863711ba171493d8dee810b025c014800d000623540438031010a18dc73480531cf1021e0438d28812f0214014800d0006025c03280ad0c6e020473c40ad808e167c9bc841f07ba02b431c86371c8a39dc488923910ea1d9c45f8310815b18dc73940978052000c032800d0c6200a400183a90c96394a043c0811a750216014803d8182000a014c00d000600f40148085010e112c03b86b3006a18642b881850c6e0e0c46e8ed30f5a3bfa043c44b00ee1acc01a8631065213fc2b893c30706273c46e83ee810b021422580770d6600d49f6882f10a223748c58571030a0bc475787ad1d7102162258077006a26c427f4029801a00f40018085006a01d403088c710a200a403a88c7105e00d43da887b010e018450d81350966237408985870c35021e359822d0c620ca426b84ff143615c432482e10e350216001800d007a4d0c030c6b300b704ac0b5405796ca1b8416a89f8809314245438385021d011e31686b102d500a6014863721fd00f6001803d006a1e82022c1ff139500f6001800d007a0114983803500ee112c8c5857927ed011601a8077000a452436280411b0223548088047015a1f42020c03500ee1f0444887bf089648cc22f80b0807b000c9a18003001a4c1c03f86390c6e0f3432b80450027404c0969044801b003401e800300ca459408380c0801b000c02088b70006004c0208049006a112c1c18619290e15c420f8637001a00d403b844b0f7e015c968827b122e3782006c00d1e01015e01a838300ee18dc02b83c301f24b4202bc37f02720182024c003008222dc001863720850106001804100ea231c428882f117a00f496380028083000c02d803d2061004e001803d00260124032916500f201041ee405380f21f148b7857924ea0edc30c40498006004c01e8e2900ca34a401880731219004e0248003007a004c04b80350896021430c87b5112e49cc43d807525a2108422f80571b96340c6808087021e186c1388052812f000c01e8049002601d44638851105e22f401a87b510f601d485390f31b821f441e884b3012e264a009c035015e021403b8013202d02be01a903104e601bc46387bf2282451458d885110f608cc157915d06420bec807902b015e36845d18b9f112620ca024c04900ea000c01a803d118e2144059827322ba450417081ff0c7218dc45b90ff06ee0ea4079862f01eb047c33f40f3823a4402059c049000600d403a88c7007a4b1c22586370c3202cc8868579224902ce1bb83a90c7218dc2dc83af0166047c89140b3823a44a2024c04900b6000a042d3ed0bf9016e03780f28093000c01e8049006a40ec8189051089615e44b8404986ee361c02484c702f501268248aa9085240c201ec003007a012402d80b301ea09cc4058101010a00c4067880310f502160428d3a8203021472640f580fe18e473e8657057102ce02d8e291c3a09cc03f8d2907a218e471582b9029e194c713405b80b601d405980f3918e17f2059c05b00ea00d440587b5118e03cc43d88410166033e1e8859b0fa2292c259841f0829016e06780f51016040432b87c9083e016a080c273006a0ea46c58c67172601bc0cc91451636231c1028207055e21448ae863705ba20ca07ac0cf0b3601fc1398d7b0246111c59e40cfa5a2361c03793630cee412420f86530f91012601e80030092033c07a813f255a468c25c80af1a760b848ae8853226d03d60679379083e196403f80f504e604040a08d3100620f44401887b1495050613984b9285e0ed440141019a5a00c499b40f5a6f2107c69b8e4900e219da067ce231a5238a40578e1c809300f400181010092033c03a88c710a245741708637217a1dec88840cf809200f400180f5028202bc0679036815f0f441398ad9014212e40578411286e076443d887709f2214c460915d0566) (ReplayFast.packedGroup 6 0x39420f888515a500f6001800911aa00f4072863902963aa201ec8c710a2235401a87c522de1fdc01e8041186e12f458288df04ea2e14966828f04b213dc27c82db168e050c149404181ca18e40a58ff4807b358c7cd80e5033e052c7ce4013878619543ce80df0e4219ac91c400980360022006c6390c6e42ea004c00901ce003401e80090026000c02692ad0082030401b80811ccd013601e80410d72016a006c03d001a01042ce836b05360da402640418012471c001403d8012039c01e8009001a000c02b91a30082030431b8e791cbe245c03c83bb077a2362020c45108c6010202bc003001a004c004803d234619541d48057004a056402691c70f3a1adc048836b0ebe017c05284a9063e18cc046920080bf1954097877502750136179804c80af118c8b340419be202046f4403d8012004c95680028013000c020803d0012015c04593590c6e07b401b900280af194c03f82b903d9002601e8003261e003401e8041000600d4009805f059a1efc452887b00ae002431b900300ce41c2004c0090d6e02e2004c0a1001212cc9fd94150c35015e01a82cd0f7e225c82b89771ff6112c9e192730ae215e420f905f00ae029e35b80a480bf00d4967806f00fe0dec327865b0f7e18dca17805f075e229c0f540a1814242244ba90868143224c847408b800600f400992ce80cb117ca43405fa0f650bc843403d8082196c001805f11ba00f401a93ed10a220bc45e8637075e410c1e18917224900f602f804111ba0194001806f0079017e032804100260034001805f011600d4463882f10a2467c45e826b04e20284053844b0c6e443481b94870c32245c20f857100ae4442053c7bf10f60ea48798eeb0c5a1914357926321de056411c83cf0f02500c30d40a18142021622580848143231c8cf826b006a1efc43d864f075219fc3448025007a18b4357926302b208e43c086ef0f4a12cc18d8389256204441e781531ed5017e01a8061118e20bc42888bd00be428480890b10896521c30c8917083e15c402b90b480bf00d403088c7105e214445e805f2592112c3df8639014222941d4919f04d6029c31686af24c6056411c83630f021bbc25989f3094215c40dd86372179029e01a87a1202d028680c90c1290e186448b841f0ae2015c862405f80c2231c01a80a108961c3402f8eaf290e186448b841f0ae2015c76d40a18e1a3b3a042c0350f7e117c412406180ea01dc807405f90a220bc8cf88bd0a5d010602f80410006004c030806f010a00d4463882f10a222f48b682710c6e0ebc1e180a1014e112c8c58571030a412448b912a814f40bc0fb910281433ae477789171e150216050806f006a1efc44b88af010902860509015214a01bc46387f2814301bc01a88c7105e214431b88bd22da428c138844b231616e47578571030a405a047c44b126901860378003001a010404788c7105e214445e916d04e211440308f06811f000c0068013011e00d446387bf105e214443d940122da02840128124814309c45278eb6811f01bc01a88c7105e21448b6827108a21e8475740418082004c0068003006a023c82c907d200201d4a00408f80de4b3c01a808f0f424012047c035000a50049b78209026210bc25d826b1d5a00940c140418006004c0328041011e025603a80772055023e0478035118e1efc44b86370cba0254212910a812b42bc2dc9010811f428481590f102421912020c041011701d403b9342808300d43df889700820214225845f0cb9021631b87a12059010601a8637118e214441788bd2146112c8c58579008216e485b4041a02e010480d4065801a000c31b806f06f601fc43c80350e1a1e8475b40138006004c03291c880cf014c84540658026017e0018035022d011e3ce80470aa6182c30983ed018a1e6c218840a808b18dc891403d918e20bc42888bd258d004e009803d06ee000c1d480450c5e18dc7298e25023e0adc73c4045875218dc7298e731c4a07fc03c81ad265e37f2009c03d00060114327803527da214441788bd0c720dfc31b87a10026410a022c077006a1efc22588970c6e24d43d09040807b00f40018065078a003201ec003001a009c022803d00de00d4463882f10a222f41bb86390f4240cc64b9030808b000c00683c500de00d438688c7105e210442888bd22da09ac02292c719fe13a443883eb03be1102022ceef008a3aca023c37712be4804a1f85450a76179c970400d8036003201ec07f02ed003600680e7001a000c023803d08964b3c1ef83d1057d00f601e804700060034033805f010a4d64327807f019e0ae43e48875083e1f8c31c808e810b193c82b807f057225da02fc64f1b2201fc02f4067800600d40068067010a1e847ff4085807a139c058406780060034023803d010a4b3c9ac8003001a00f403f81ed012a019c64a907f2106400403781fd265e3cfc133801480cf193c01a806f01aa02ac03381fd265e3d1404580a080cf0f44033900725a602840e987de812b0dec1e8859f26f2107c52588750fc618e40478671240102166c68d9106f6021464b89b6810b364c0948d9880bf0ae44db4047800600340428047007a23741bb8c97012a0ddc64b88d527f2112c03b8952808f02141bb805f192e000c006808500be011c4cd80878c9e01fc21b8b3b1796181c2c58455045603ec4ce85690a4a)))) (q (q (ReplayFast.packedGroup 6 0x2040144031a8e209a4135805e805300848e3802100625034014862f00ea000c33f804900c219ba014d40d0062000c02b802880934d9441288a5083e0122014c0750c7200a42258637011602cc89340299b8643f4014910080af01d401a86bf012100c60188089000500c68e38003011e0ea4a06809500ae023c04a80750cae00c4045c6390c6e19bc88f808d1ba900c631c808b0c6e449c88f876900fe00c204ac6bf065601d401a80918c722b0c04f40578c5e015c21b8007072a0e8c1cd83f708f5023e35a83d880bf0b5402f408d853e03f2045d1232252413c0148dde8043006c010408785fe1ee40514021800600840438e3f1ca61aec4598e1f1caa07fc0448e4f00f24aba044c2a1066603ba043c0031112008411b800311124a94129808d04a6021c00188890112000c045829f111205c48fa408b800622244d740898236028c08d80890c6a39e43a193cd1cbd02267408e650a6e34e2043ca5f0006222412986bf13b60cac121848714c2111c044808b010e023603980711c41022e00186bf0656276c6fa8dfb018e37fa043d1f5011618d40438e7a8117000c4ed8743108a39ca044c9db0145021e95f8d38810b1ad456140218006222401040819112000a02fd285228a085c4b240218042017a033d0eb1162439a032c0330a91017e001805f053e502c03a817080bf02fc01987a12815015e1bb80031162036a010c003111200842c193e904a60254001806127d2015c8878f770066028c0718dcc80af024c2eb405588ea03b201ec2d504c500860018021007a01dc9f3805506e20a7c0b8860480ab015403b800300ae01849f38f7f0146277c0718d5e80af15e403b800300ae280414f87b9042e088c0e7836703ce2afc48482d104c605d416a87cf0e021bd45814057a7ce15e431a80a31282357202aca5f27ce15e400180551e6a280414f87b91512088c0e783670196079c0e9904f0a461cfc55f86f701da11d475e405580064f9c2bc89410c6a3cbc02b8d82807b094c2e7800304a600f402a800304a601bc02f80639ede018614f817080bf000c12987a1005a18d47b58dbd00af1ee417f405594be094c7958a01053e1ee45448223039e0d9c06581e703a640c4291873f157e03b4308847509ee1d24759403d81260d52010c03d00aa1c5c52f80770006015c0af8a01053e1ee45448223039e0d9c06581e703a6148c39f890901da18440d2802109ee05c482887491d7d015e019835080ab094c269403d8006002401e8c410e1e276c62086bf1166502c03a86bf067600cc020cac3043d00f6001803d00aa276c620837100c2010202acc410c0900f600189db18821afc4598a5f0486121c5308447007a276c02a851b018e4f5202ac075008300cc3e386c6807b31044ed8a5f0d7e22cc121848714c2116c32a86bf11662354620835527de20bc47082f504d647040e2868f13e9002608480038006002499f803d0012334c001403d8082002401e835d000501362138fd2809701dc04240418006002402080350c6e3fb40258f96808300f402a801d007a01040018009009a015435e80351eaa01dc22587ad0c6e1efc13d8fe7064635bc46e80a480ab000c0049300809b202c020404780ea1dea020c03d000600240209301008e3f4c7ee8f970266112c03b80350f6a0192023c637000501060018009007a00d41bd80470bfe01042289379130a107c0378e9b184e18e40538fbe808f00f400180090082114402380751d3618dc7dc8fdd22723a8a023c0351f1e3e5c7cc83cf0d49010601e800300124de420f85db06ba00d43da863710f63ee44888d6e807b00240238003007a18bc2e48322807b0024020803d0006114c31b8fd31fce3e5c22582e108521d12023c03d0082000c00480470bb618dc1918fd31fba3fb4660844b00ad011e2ed80750c6e3f4c7ee8f1b1fda112c059403d878a00f2020c0410006002402f40418006002401e804106460c4c111859d05360daa020c00900060ea4033803d000600241d4832311aa009c0238a9a807b010401e80030012013431785c900c618bc2e48035280e012c0b1404d807a0154020837f000600d40048081009a112c35389830c7218dc242886125ae17546b740819ad63f6c7ea80891f25013601a804d00ee0b143e08891011d015632b803d00aa01fc2cd85ad0f922dac230824f086a147c07d4055807a195c03f859b0a2216b43e48461047a10d40ce81ab06ae0642020c03d0006002402a8f550d7a22cc0fd844b0d7a00d431c80410c3215c431b919708ba3f9a033c13d0645015e10b93c6807b015c01e40638c72121202bc01100060024960403d807a015c031800300124be2031c003089601dc01a800912a2114a02bc003007a002422583fb075218e4020805f027a015c2ea8d7480bf0ddc31792010645015e0018009075204f47f84041806a01dc3e0889106fe0ddc7ce8637011e4b5c900403d800600d4004803d0082013604c8fda808301bc0048003006a01047f2804b1f29010628880030012231c4728657008218e40268097025a021a026c035118e2144420804b1ff23fcc755812d01fe3fdc10b8aa71609010600180090cae3a5c7cf807f0c723e7409680db1f3606547cc403d800600241d488d5007a18e47ec86b700c500f603785110012000c01a87c10fc600f46b68f9526f2) (q (ReplayFast.packedGroup 6 0x206c0058635234e3f4c04183ae80433ecc7c78fb500625262008c00504a6343a004c00523be0044002800906463f32008c009000a343a004c0051672000c0028253010e00447ec8f9d1aea01bc24280211e4200240164021a7ce026c7fc89951fe100460018005010e008400882cb14be0a7c3dc8cc5039e08740f383e305920b3c02a401180de094c8dd8035005218d40088d6e805300a49df403586fe52649f080318c6a070496b402180de094c3538021001200c2016c29f198a28040e7821703ce0b2413182d503e64a14420802d04da35da018c6a700de094c31a8fed1fa60a446b7402184a64efc2b88021005318d47f685791fa500861bb86bf246a0bd432a88e10656235414a8763051a1dfc1ff40098d7e0cac4ed80a8800b000c0028515000a002401f8e528013000c00285150052000c002802100121b0402d803f001a005406840298006001401080090036152c360805b116600a431b863900ea00d4360803f01a2447c891844b03fe17c497693c312c23c0a014c03f042213fc5fb85930a82008e309855d08820e7a010c003000a1454a0680098006001428a8003000a00242a5803f017d00260018005006600a40108023006201d400480150d8200fc02d90ce80630084014803300060014018802307c1008600180050a2a000c0028029007601d401986c1007e4274459801b007e0084872403b8a2a00fc8134031804e010a014c003000a00a40188015028900c6002800300621b0401f86f30c6a087c45990968063000c0028029028a006c184402980060014379803f01a2009e360805a80431b045614015904607f426a4009a8560a84135805f19ed00160018889000a040c0028003002a00a40028015001200840018889004e1f0c81e4027911243d200ac0052266005401087c3000a3f8a00ac005001202ea002c003000a222472980150006008400480050f86222419e4015800622248fa80058042008c002804b0089001600188890006008400a8045000a00c40138077004600ec0b490ec80774e4c1bc8023007a2e9c1368041053e28040e78217007501067c188b11f0d00f60118f8b053e280402081cf042e176401dc1d30079009e03b80230066009c0119365112e00ec876857912f500ee011936510f622941bc939327ce4a7c89688b1225d00c600188890006008400a8045000a00c44ed87c31ec900c635f8077004600cc4b44005808a01dc00a80210046000c00280471112008c01d8f35204e0a7c5448cc501962e9c018404780462224002905327ce409a002c07723a6310432a89db1e6a409c019837909ca1f14002829522de452494f904f208a01a44588363209608e44c88d88808b005401080090046000c0228075008e22240314045802a00240018043911240ca00ac639004200240118003008600540228075009201841544049804201143e18048807b20bc4208753007a13d2024c04500ea000c010800900860054379802300a617cc2ec882f10820a1c14f8a01039e085c0e9804880a71ad419b829f0a35011600180210012010c00a8023008a3ca480e9029053e2a2466280770af2032c81284b92905011600180210012010c00a802300a601dc02b8045005a019c5d385d91e6e362c82388e5053e2a249d08239168a0ba447840678556414202bc6b5066e0a7c21c40458042008c02b84b90089015e9e6905080a700241a9404580461efc04e4015804600cc022805300ea005435a896880a700cc80e83452051011602280478046024a022c3790066008c1a9807727ce11bc82888b125364132021c00313b6010c15480430006008400480470f860112023c9db087101164ed82868087000c010803305ea2384135806f0caa008c9de91450ae2074c57680c2802b11bc17193bc8013000c004801500862224737404384a618e47284015800600840048015008600d403a8023004e040a021c2530012000c0148253001244ca00ac00300120054004863904a6407a014c88921b10056444903c8013000c00480150c7218dc4448e76802b00240108003002a18e40118047005201d4011913900860a7c4448a89198a032c022404380fe01d41bd863700863a447be88b1082e022a021c88910f23a4a020c29f11122a2466280cb225d00a603a8657004614249b288a5265a18e401486bb0d6a127c25d8f0d00fe11440558dde805300a40b5403b9112414a018c889209d0056004804300050026004800304a622247294009801200840188003002a195c020803a80931d4c0f9803d84d600f2020c02300fe197ca17403b84a6222401d80750046018412982a880773d94874829f0075005603a8023006601240138023006601d432b825306f6010400a807f01ed00560119365114a094c87480152435010635a88b10081005625d8cd7256e114400a8db4809300cc03a825306f6008c024881b111243b2024c067010a43aa018c0031112094ca05402980ea00d401193651586229431b932d075d009e35d82a1006100860408027001a0082013c01b0042009c08a8002804f00840148003004e22cc35d83a91ca600d40244027800622241d48e53078a009c01a86390c6e503433f8053224d009e001802706ee469c32a88a913b620148e9829500da08e41b182eb28d2030c1358571006a13f409893371e6101263d0940c8053) (ReplayFast.packedGroup 6 0x1412880030042015402082290cc215640218012800f001401f8f9100aa001c005800500120b84128803f000600847d986b9007621449d84009800a094401f800900423f2c46580111f91002e002803f1f9d001e01f8fc3000b094401f849900421ae401e802b008e09c4139800b05aa0b8400280dd21d600dc01c90d0800b001400d803f06fa13b49108007003e04d47718edd006a16e2005c04704e609c4135802b007a0944010800b0092001427686b9007e126433c81f1005e210401a80251b5a00dc0354035807e3b3401d8edc804b00fc0128035002e426a01ac03f06fa00d402290cb0bfe4332024c04704e209ac002802b003600f4005803f06fa19e40178049009e21e4012807d056e427c02290d0809f0adc7744049807e0adc6dc4047808e2374024802b003600f412880210d7200fc02c82b7118a0374873882f007610bc92390d10716166c1c94049808e00142768016808f00ac01e8005007e0df4038801b03fa016415b8a3905aa0a3c50a90eb000e4882015c04703a600aa023c0050012094401f8047136a09da023c03d0012002c01f80490036011a024c4910009011e03881fd037e20bc5b381511b6900f6002803f003600f48068009204a09cc01581d3261a275a01ec03f00aa407412880210d72001401e8eb1257209c421392ff15ee20bc25988950f7900f601f80550016094401086b9203a00f40178d7d0bca0012015ca5b0009002e00582510031002e01f800b00aa3d6a005c2510032094424c800b004200fc7948079003607f401b8f4b001205447b1401d80a6005e0158047009201e43598009007e006400e801700063e8c7d980411f9e23744c68fc9051e0cd4261404180060124023803f003e47ac32a8fc90382035c7e640178096006401f800920aa07f400b8ecd04e2010402c909f05aa16741b58020802f1acc004803f09b6061409a8571213e037400b8919107e42643168806803b00fc00e801b1f65012e01b80208093011c004803f06fa000c015807b131a296c00c828f03a63e447fe882d1d6221e40254047807e011c9a1901c808f0124015c00304524bac4c6837d244200240238515053a16f4a3d802a8093000c52d81d3131a0a3c11488dd001200fc00c80211f86424c8659061009207fc868915122c247ba025c0571af901262ca83c30ab21e7495e881d01f6147497e4033853a09a2005c0190015008e4658020803f007c4058000803f013c00f8001003200fc50d802309663e8c7fe905503ca4182011c0490066007c0258022806700cc027800100060df44058a1b11ba01ec43c90c91f86424c8668dad0966218a02bd00d20421a2c7944033803e01cc019801d084e00040108a1b09660e2c43a889100ae100a011c00106fa008a025c04f003e18b400080210006478c015800728f60a6a019c073009e1944806805d212a1af42ce88dd213600cc766804b04ea1d8c16a80591f6500ce02788dd2136425c8f5837d1f66000c00d82730c6a01ec43c86f9006600bc6cf405d89320002027c01f06ee18bc011c11f0041007e35f832b003e1274000401f8ca2000435f82f50bc616740258762801300241168bf709ee008c26b83f1007e0064010800300be41847d18ffd0c82007c03c8f3b03fa28e4248828f165a363a004c35f001208b401184d707e21b1401f837f00320084320805d05c2013c78a88cb1ad213cc7e4404f807e126402780d300d5013e069804f1d1501767588f911e52408480e805d1af9017e00c8ec28047135c011827f0f2600243a086b30c6222249d684e311ba1e2a011c4d70f261acc31886ed288e157c16387130e79002635984d707e200fc46a8009045a0d7c27f84ad0bbe017c010854104222374011405f807e145400c8ee91f9e43448708f6720da36e402ec073097d002626b864100420834004405b8b2606a49174057888e130202ac5ef0005014e029854b0001014e0018bb500410136160944a80971af4025923d095d012e35e84af17e248fc1804049807e0002023c467008e129402e802513c9011e410828109b606140b78118808b01e40fe81f1020a20e2020c07907b500463b48010806b110c0388203085e0102008c0110069010e28e81b68083060c41c403ba48e225401d403d80e612aa01dc01d084e05b44bd403585c2110a003c007021500ce01f85a480635034a05402d807e055a014c03f2901006600c8002804304dc00140018002000a008d19111d500261be86b30fb1000e001801101020022001c011000a02040018b38802300440408005007e084a008c00501020c8a005cf19007e3c52001c003111200148ef8003000a002c1838fcd04a63f6403b8fbf1f3a0044790803313124d949f388a510f63fe494f8ff5285224cc2128ff08023094c7ec89db15120a7c7fc8cc50af2032c7fa84b90685002e31c849900220014001800b004201bc0148635026500861208021003a00b478a8d511e2e0c2c791402d803a2a2414f8cc5019600b47c98f911f3e3e6c03b8ba6805b300401684f70c222ecc2b583c6805b01d414f8a89198a032c00e802d1fae1c1c6b5402d80ea0074016402185962a2414f93a1004208e427b82e904c609f4018888f0c6a0132018c6351d45008614f8611092a3002005c0110012001400189db0596008400e9235051e0bd49ef807500ca))) (q (ReplayFast.packedGroup 4 0x1454001807b004e003c0938009001a503419180150cfd00260038027088e00fc004400f8a96145428b82950006296c114837d244200440128cf300f6009c003844704d6003c0e9801d0d8200fc0098363051a08d48bb84ad09ee006c004c7f10012152c28a800314b608a41be922100220ecc0168571001e009c01f803102f203444e78406803700340f1801b077e0f441e7840e803721f48af81c50645004e001822925b9004603d87a901921164028946e800f004428a801300360034003401b8a6a0042009c0070c6e001c31c801300223fac02a8015031d004e00380110a2a5032003c011000e0a5428b400780221b04009800306fa488403d8515000e0d8c60382e9062a0c640868571003608a430a81b301d601440e6401b807e09ac0398011088e101c446915f006223140bc400780221b04001802300f6006c28a80b7000e007c6798025019203840ae4025876605d4016401f839a007c0088003004a145412e805b14821b0400d80e90aed0096360802300f6145467b8813057a092c0e4861502ea00a2011c01b229a0a7c23881a3009a09942d4401b85de00ca009c055002214540c74011803200fc010800b000a3ff47d1802320aa012c02a906080170dcc0014009807e01c49fe400584a2006400240078442089405b4005800e) (q (ReplayFast.packedGroup 1 0xfc834906720c210a4007906d0ed222ec7d1400f817a003601080098a1a14541be800314b608a403d922100220d1c00480cd0d2e014424b946e8013) (ReplayFast.packedGroup 0 0x2002400c800314b6074c006800b0bde005c0028009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40175 : (runProg 6 (evenMask 217) (s40175,get4 s40175 0) p40175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h85 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s40175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R Z7636 u85 85),(R u1 Z3 1)⟩,⟨(R u6 Z1103 6),Z5137,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R Z1893 u33 33),(R Z6212 u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2472 112),Z7065,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u6 Z249 6),Z3652,Z7716,(R u6 Z249 6)⟩,⟨Z1343,Z5453,Z1343,Z1343⟩,⟨(R u48 Z2048 48),(R Z6484 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2815 119),Z7172,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z498,Z3869,Z7810,Z498⟩,⟨(R u32 Z1530 32),Z5697,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2200,Z6641,Z2200,Z2200⟩,⟨(R u51 Z3017 51),(R Z7280 u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4809,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1723,Z5926,Z1723,Z1723⟩,⟨(R Z2320 u13 13),(R Z6822 u85 85),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3202,(R Z7387 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R (R Z7654 u85 85) u116 116),(R u1 Z44 1)⟩,⟨(R u83 Z1180 83),Z5213,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1925,(R Z6270 u116 116),Z1925,Z1925⟩,⟨(R u113 Z2508 113),(R Z7110 u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z305,Z3703,Z7741,Z305⟩,⟨(R u83 Z1401 83),Z5477,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6524,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2864 u55 55),(R Z7208 u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z519,Z3992,(R Z7836 u116 116),Z519⟩,⟨(R u32 Z1573 32),Z5744,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2223,Z6708,Z2223,Z2223⟩,⟨(R Z3050 u115 115),(R Z7318 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z749,Z4889,Z749,Z749⟩,⟨Z1760,Z5998,Z1760,Z1760⟩,⟨Z2342,Z6840,Z2342,Z2342⟩,⟨(R u119 Z3251 119),(R Z7512 u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z159,Z3524,(R (R Z7673 u85 85) u116 116),Z159⟩,⟨(R u96 Z1235 96),Z5325,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1974 u70 70),(R Z6368 u82 82),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u51 Z2636 51),Z7129,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z336,Z3761,Z7766,Z336⟩,⟨(R u96 Z1440 96),Z5506,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2153,Z6568,Z2153,Z2153⟩,⟨(R u113 Z2939 113),Z7238,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4736,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),Z5807,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2240,(R Z6752 u85 85),Z2240,Z2240⟩,⟨Z3105,(R Z7347 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4937,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z6130,Z1796,Z1796⟩,⟨(R u112 Z2387 112),Z6860,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3321,(R Z7530 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z7697,Z187⟩,⟨Z1293,Z5416,Z1293,Z1293⟩,⟨(R u119 Z2017 119),(R Z6450 u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2750,Z7147,Z2750,Z2750⟩⟩,⟨⟨Z385,Z3842,(R Z7786 u116 116),Z385⟩,⟨Z1484,Z5635,Z1484,Z1484⟩,⟨Z2178,Z6600,Z2178,Z2178⟩,⟨Z2990,(R Z7259 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z616,Z4765,Z616,Z616⟩,⟨(R u96 Z1648 96),Z5861,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2275 112),Z6778,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3155,Z7365,Z3155,Z3155⟩⟩,⟨⟨Z1015,Z5064,Z1015,Z1015⟩,⟨Z1845,Z6164,Z1845,Z1845⟩,⟨(R u112 Z2429 112),Z6882,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3372,(R Z7549 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,(R Z7641 u85 85),(R u65 Z23 65)⟩,⟨(R u6 Z1114 6),Z5158,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1899,Z6226,Z1899,Z1899⟩,⟨(R u112 Z2476 112),(R Z7085 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u6 Z261 6),Z3658,(R Z7721 u116 116),(R u6 Z261 6)⟩,⟨(R Z1355 u82 82),Z5460,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u112 Z2064 112),(R Z6492 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2827 119),Z7178,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z502,Z3873,Z7817,Z502⟩,⟨(R u32 Z1534 32),Z5704,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2204,Z6648,Z2204,Z2204⟩,⟨Z3026,Z7285,Z3026,Z3026⟩⟩,⟨⟨(R u77 Z703 77),Z4829,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5962,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2329,(R Z6827 u85 85),Z2329,Z2329⟩,⟨Z3207,Z7396,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R Z7659 u85 85),(R u65 Z70 65)⟩,⟨(R u119 (R u83 Z1193 83) 119),Z5240,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨(R u6 Z1934 6),Z6282,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u113 Z2518 113),(R Z7115 u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3710,Z7746,Z309⟩,⟨Z1409,Z5484,Z1409,Z1409⟩,⟨Z2130,Z6536,Z2130,Z2130⟩,⟨(R u119 Z2870 119),(R Z7213 u82 82),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z531,Z4336,Z7846,Z531⟩,⟨(R u32 Z1577 32),Z5749,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2227,(R Z6736 u85 85),Z2227,Z2227⟩,⟨Z3056,(R Z7334 u85 85),Z3056,Z3056⟩⟩,⟨⟨(R u77 Z765 77),Z4903,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1765,(R Z6006 u116 116),Z1765,Z1765⟩,⟨(R u48 Z2352 48),Z6846,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R (R Z7516 u82 82) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z163,Z3553,(R Z7679 u85 85),Z163⟩,⟨(R u96 Z1242 96),Z5368,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1981,(R (R Z6378 u82 82) u116 116),Z1981,Z1981⟩,⟨Z2646,Z7134,Z2646,Z2646⟩⟩,⟨⟨(R Z347 u67 67),Z3810,(R Z7770 u116 116),(R Z347 u67 67)⟩,⟨(R u96 Z1450 96),Z5536,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2159,Z6576,Z2159,Z2159⟩,⟨Z2959,(R Z7242 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z569,Z4750,Z569,Z569⟩,⟨(R u32 Z1628 32),Z5812,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2247 48),Z6757,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,Z7352,Z3121,Z3121⟩⟩,⟨⟨(R u83 Z967 83),Z4961,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6138,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,⟨Z3326,(R Z7534 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3617,Z7702,(R Z191 u67 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5423,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u119 Z2022 119),(R Z6458 u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7152 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z404,Z3852,Z7794,Z404⟩,⟨(R u77 Z1498 77),Z5646,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2182,Z6610,Z2182,Z2182⟩,⟨Z2994,Z7264,Z2994,Z2994⟩⟩,⟨⟨(R u77 Z648 77),Z4779,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1652 96),Z5865,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2285 112),(R Z6797 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3163,Z7370,Z3163,Z3163⟩⟩,⟨⟨Z1044,Z5089,Z1044,Z1044⟩,⟨Z1853,(R Z6178 u82 82),Z1853,Z1853⟩,⟨(R u112 Z2433 112),(R Z7041 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,(R (R Z7554 u82 82) u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3452,(R Z7645 u85 85),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5177,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1906,(R Z6238 u82 82),Z1906,Z1906⟩,⟨(R u112 Z2480 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u6 Z265 6),Z3665,Z7732,(R u6 Z265 6)⟩,⟨Z1376,Z5468,Z1376,Z1376⟩,⟨(R u112 Z2071 112),Z6502,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7182 u116 116),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z506 u73 73),Z3878,(R Z7822 u116 116),(R Z506 u73 73)⟩,⟨(R u96 Z1548 96),Z5713,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2208,(R Z6664 u116 116),Z2208,Z2208⟩,⟨Z3032,(R Z7309 u82 82),Z3032,Z3032⟩⟩,⟨⟨(R Z723 u70 70),Z4848,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1751,(R Z5982 u85 85),Z1751,Z1751⟩,⟨Z2333,Z6831,Z2333,Z2333⟩,⟨Z3223,(R (R Z7503 u82 82) u85 85),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z7664 u85 85),(R u1 Z92 1)⟩,⟨(R u32 Z1210 32),Z5297,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1951,Z6290,Z1951,Z1951⟩,⟨(R u113 Z2556 113),Z7119,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z321,Z3733,Z7751,Z321⟩,⟨(R u32 Z1419 32),Z5495,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2135 u73 73),(R Z6548 u116 116),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2924 113),(R Z7229 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4396,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1581 32),Z5781,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2231,Z6741,Z2231,Z2231⟩,⟨Z3078,(R Z7338 u85 85),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4910,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1773 51),Z6018,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2363 48),(R Z6850 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7521 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3560,(R Z7686 u85 85),Z179⟩,⟨Z1254,Z5372,Z1254,Z1254⟩,⟨(R Z1998 u55 55),(R Z6384 u82 82),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2712 113),Z7138,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3823,Z7775,(R Z352 u67 67)⟩,⟨(R u96 Z1457 96),Z5584,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2167,Z6582,Z2167,Z2167⟩,⟨(R (R Z2971 u50 50) u57 57),Z7250,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z591,Z4754,Z591,Z591⟩,⟨(R u32 Z1638 32),Z5834,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2254 48),(R Z6765 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,(R Z7356 u116 116),Z3134,Z3134⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5022,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1822,(R Z6145 u116 116),Z1822,Z1822⟩,⟨(R u48 Z2405 48),(R Z6869 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,(R Z7539 u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3632,(R Z7706 u116 116),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1315,Z5434,Z1315,Z1315⟩,⟨(R u48 Z2032 48),(R Z6464 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2777,Z7157,Z2777,Z2777⟩⟩,⟨⟨Z471,Z3859,Z7798,Z471⟩,⟨Z1505,Z5652,Z1505,Z1505⟩,⟨Z2186,Z6622,Z2186,Z2186⟩,⟨Z2998,Z7269,Z2998,Z2998⟩⟩,⟨⟨(R u77 Z658 77),Z4800,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1656 96),Z5869,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2295,(R Z6801 u82 82),Z2295,Z2295⟩,⟨Z3182,Z7376,Z3182,Z3182⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5097,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1866,Z6192,Z1866,Z1866⟩,⟨(R u112 Z2437 112),Z7052,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,(R Z7559 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3458,(R Z7650 u85 85),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1151,Z5191,Z1151,Z1151⟩,⟨Z1920,Z6254,Z1920,Z1920⟩,⟨(R u112 Z2484 112),(R Z7094 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u6 Z269 6),Z3684,Z7736,(R u6 Z269 6)⟩,⟨(R u83 Z1395 83),Z5473,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2083,(R Z6510 u116 116),Z2083,Z2083⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7204 u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z510 u73 73),Z3883,Z7830,(R Z510 u73 73)⟩,⟨(R u96 Z1558 96),Z5720,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2214,Z6680,Z2214,Z2214⟩,⟨Z3044,(R Z7313 u82 82),Z3044,Z3044⟩⟩,⟨⟨(R Z745 u13 13),Z4868,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1755,Z5992,Z1755,Z1755⟩,⟨Z2338,Z6836,Z2338,Z2338⟩,⟨(R Z3235 u55 55),(R (R Z7507 u82 82) u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R Z7668 u85 85),Z141⟩,⟨(R u32 Z1219 32),Z5312,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1958,(R Z6358 u82 82),Z1958,Z1958⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7123,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z329,Z3756,(R Z7756 u116 116),Z329⟩,⟨(R u32 Z1426 32),Z5501,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,Z6560,Z2144,Z2144⟩,⟨(R u113 Z2933 113),(R Z7233 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4728,Z557,Z557⟩,⟨(R u96 Z1601 96),Z5788,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2236,Z6746,Z2236,Z2236⟩,⟨(R Z3100 u116 116),Z7343,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4918,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1783,Z6106,Z1783,Z1783⟩,⟨(R u112 Z2377 112),Z6855,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7525 u82 82) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z183,Z3579,Z7690,Z183⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5410,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2013 119),(R Z6394 u82 82),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2724 113),Z7143,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u6 Z357 6),Z3829,Z7780,(R u6 Z357 6)⟩,⟨Z1475,Z5613,Z1475,Z1475⟩,⟨Z2171,Z6592,Z2171,Z2171⟩,⟨Z2984,Z7255,Z2984,Z2984⟩⟩,⟨⟨Z605,Z4759,Z605,Z605⟩,⟨(R u96 Z1644 96),Z5849,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2261 48),Z6771,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3150,Z7361,Z3150,Z3150⟩⟩,⟨⟨Z1005,Z5053,Z1005,Z1005⟩,⟨Z1839,Z6150,Z1839,Z1839⟩,⟨(R u48 Z2409 48),Z6875,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,(R Z7544 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3639,Z7711,(R u1 Z213 1)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨(R u48 Z2041 48),(R (R Z6472 u85 85) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2783,(R Z7162 u116 116),Z2783,Z2783⟩⟩,⟨⟨(R Z483 u9 9),Z3863,(R Z7803 u116 116),(R Z483 u9 9)⟩,⟨Z1519,Z5673,Z1519,Z1519⟩,⟨Z2191,(R Z6630 u116 116),Z2191,Z2191⟩,⟨Z3006,Z7273,Z3006,Z3006⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4804,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5875,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2312,(R Z6818 u85 85),Z2312,Z2312⟩,⟨Z3191,Z7382,Z3191,Z3191⟩⟩,⟨⟨(R u6 Z1098 6),Z5107,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨(R Z1870 u116 116),Z6202,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2461 48),Z7058,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,(R Z7566 u82 82),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R (R Z7637 u85 85) u116 116),(R u1 Z4 1)⟩,⟨(R u6 Z1105 6),Z5139,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6214,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2473 112),Z7066,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u6 Z258 6),Z3653,Z7717,(R u6 Z258 6)⟩,⟨Z1349,Z5454,Z1349,Z1349⟩,⟨(R u48 Z2050 48),(R Z6486 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2821 119),(R Z7174 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z499,Z3870,Z7811,Z499⟩,⟨(R u32 Z1531 32),Z5699,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2201,Z6643,Z2201,Z2201⟩,⟨Z3018,(R Z7281 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4810,Z671,Z671⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5930 u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2326,(R (R Z6823 u85 85) u116 116),Z2326,Z2326⟩,⟨Z3203,Z7390,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7655 u85 85),(R u1 Z45 1)⟩,⟨(R u119 (R u83 Z1181 83) 119),Z5214,(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z1927,(R Z6272 u116 116),Z1927,Z1927⟩,⟨(R u113 Z2509 113),(R Z7111 u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z306,Z3704,(R Z7742 u116 116),Z306⟩,⟨(R u83 Z1403 83),Z5478,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6526,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2865 u55 55),(R (R Z7209 u82 82) u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z521,Z4132,(R Z7840 u116 116),Z521⟩,⟨(R u32 Z1574 32),Z5745,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2224,Z6712,Z2224,Z2224⟩,⟨(R Z3051 u115 115),(R Z7319 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 Z761 77),Z4898,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1761,Z5999,Z1761,Z1761⟩,⟨Z2348,Z6841,Z2348,Z2348⟩,⟨(R u119 Z3252 119),(R Z7513 u82 82),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z160,Z3525,(R (R Z7675 u85 85) u116 116),Z160⟩,⟨(R u96 Z1236 96),Z5342,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1975 u70 70),(R Z6370 u82 82),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u51 Z2637 51),Z7130,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z341,Z3762,Z7767,Z341⟩,⟨(R u96 Z1444 96),Z5507,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2155,Z6570,Z2155,Z2155⟩,⟨Z2942,Z7239,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4742,Z565,Z565⟩,⟨(R u96 Z1606 96),Z5808,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2241,Z6754,Z2241,Z2241⟩,⟨Z3108,Z7348,Z3108,Z3108⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4953,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z6131,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2388 112),Z6861,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,(R Z7531 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3614,Z7698,(R Z188 u67 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5417,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u119 Z2019 119),(R Z6452 u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2754,Z7149,Z2754,Z2754⟩⟩,⟨⟨(R Z400 u70 70),Z3847,Z7788,(R Z400 u70 70)⟩,⟨(R Z1487 u13 13),Z5639,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2179,Z6602,Z2179,Z2179⟩,⟨Z2991,Z7260,Z2991,Z2991⟩⟩,⟨⟨Z617,Z4767,Z617,Z617⟩,⟨(R u96 Z1649 96),Z5862,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2279 112),(R (R Z6794 u82 82) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3156,Z7367,Z3156,Z3156⟩⟩,⟨⟨(R u83 Z1021 83),Z5065,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1846,Z6166,Z1846,Z1846⟩,⟨(R u112 Z2430 112),Z6883,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,(R Z7550 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,(R Z7642 u85 85),(R u65 Z30 65)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5161,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1900,Z6228,Z1900,Z1900⟩,⟨(R u112 Z2477 112),(R Z7086 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u6 Z262 6),Z3660,(R Z7722 u116 116),(R u6 Z262 6)⟩,⟨Z1356,Z5463,Z1356,Z1356⟩,⟨(R u112 Z2065 112),Z6494,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2828 119),Z7179,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z503,Z3874,(R Z7818 u116 116),Z503⟩,⟨(R u32 Z1535 32),Z5706,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2205,Z6652,Z2205,Z2205⟩,⟨Z3028,Z7286,Z3028,Z3028⟩⟩,⟨⟨(R u77 Z704 77),Z4831,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5964,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u77 Z2330 77),(R Z6828 u85 85),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3208,Z7397,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3491,(R Z7660 u85 85),(R (R Z87 u70 70) u82 82)⟩,⟨(R u32 Z1203 32),Z5262,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u6 Z1937 6),Z6284,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7116 u85 85),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z310,Z3715,Z7747,Z310⟩,⟨Z1413,Z5486,Z1413,Z1413⟩,⟨(R Z2131 u73 73),Z6538,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u119 Z2876 119),(R Z7214 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z532,Z4344,Z7847,Z532⟩,⟨(R u32 Z1578 32),Z5750,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2228,Z6737,Z2228,Z2228⟩,⟨Z3073,(R Z7335 u85 85),Z3073,Z3073⟩⟩,⟨⟨Z775,Z4904,Z775,Z775⟩,⟨Z1770,(R Z6008 u116 116),Z1770,Z1770⟩,⟨(R u48 Z2359 48),Z6847,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7517 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z164,Z3555,(R Z7680 u85 85),Z164⟩,⟨(R u96 Z1244 96),Z5369,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,(R (R Z6379 u82 82) u116 116),Z1990,Z1990⟩,⟨Z2647,Z7135,Z2647,Z2647⟩⟩,⟨⟨(R Z348 u67 67),Z3813,Z7771,(R Z348 u67 67)⟩,⟨(R u96 Z1451 96),Z5566,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2162,(R Z6578 u116 116),Z2162,Z2162⟩,⟨Z2962,Z7243,Z2962,Z2962⟩⟩,⟨⟨Z581,Z4751,Z581,Z581⟩,⟨(R u32 Z1629 32),Z5813,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2248 48),(R Z6758 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7353,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4965,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1818,Z6140,Z1818,Z1818⟩,⟨(R u48 Z2402 48),Z6866,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R Z7536 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3618,Z7703,(R Z192 u67 67)⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨(R u119 Z2023 119),(R Z6459 u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2771,Z7153,Z2771,Z2771⟩⟩,⟨⟨(R Z405 u70 70),Z3854,Z7795,(R Z405 u70 70)⟩,⟨Z1499,Z5647,Z1499,Z1499⟩,⟨Z2183,Z6612,Z2183,Z2183⟩,⟨Z2995,Z7265,Z2995,Z2995⟩⟩,⟨⟨(R u77 Z652 77),Z4783,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1653 96),Z5866,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2286 112),(R Z6798 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3165,(R Z7371 u116 116),Z3165,Z3165⟩⟩,⟨⟨Z1050,Z5092,Z1050,Z1050⟩,⟨Z1857,(R Z6180 u82 82),Z1857,Z1857⟩,⟨(R u112 Z2434 112),Z7044,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R (R Z7555 u82 82) u116 116),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3454,(R (R Z7646 u85 85) u116 116),(R u1 Z37 1)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5178,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1911,(R Z6246 u85 85),Z1911,Z1911⟩,⟨(R u112 Z2481 112),(R Z7090 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u6 Z266 6),Z3666,Z7733,(R u6 Z266 6)⟩,⟨(R Z1385 u19 19),Z5469,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u112 Z2073 112),Z6504,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7186,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z507 u73 73),Z3880,Z7824,(R Z507 u73 73)⟩,⟨(R u96 Z1549 96),Z5714,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2209,(R Z6666 u116 116),Z2209,Z2209⟩,⟨Z3035,(R Z7310 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z724,Z4850,Z724,Z724⟩,⟨Z1752,(R Z5983 u85 85),Z1752,Z1752⟩,⟨(R u77 Z2334 77),Z6832,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R Z3232 u55 55),(R (R Z7504 u82 82) u85 85),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3510,(R Z7665 u85 85),(R u1 Z99 1)⟩,⟨(R u32 Z1212 32),Z5307,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1953,Z6292,Z1953,Z1953⟩,⟨(R (R Z2574 u82 82) u116 116),Z7120,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z322,Z3735,Z7752,Z322⟩,⟨(R u32 Z1420 32),Z5497,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,Z6550,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z7230 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z544,Z4512,Z544,Z544⟩,⟨(R u32 Z1582 32),Z5782,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2232,(R Z6742 u116 116),Z2232,Z2232⟩,⟨Z3081,(R Z7340 u85 85),Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4912,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1774,Z6020,Z1774,Z1774⟩,⟨(R u48 Z2364 48),Z6851,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7522 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3561,(R Z7687 u85 85),Z180⟩,⟨Z1255,Z5381,Z1255,Z1255⟩,⟨Z2004,(R Z6390 u82 82),Z2004,Z2004⟩,⟨(R u113 Z2713 113),(R Z7139 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z3826,(R Z7776 u116 116),Z353⟩,⟨(R u96 Z1458 96),Z5585,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2168,Z6584,Z2168,Z2168⟩,⟨Z2978,(R Z7251 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z593,Z4755,Z593,Z593⟩,⟨(R u32 Z1640 32),Z5836,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2255 48),(R Z6767 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z7357,Z3141,Z3141⟩⟩,⟨⟨Z989,Z5025,Z989,Z989⟩,⟨Z1828,(R Z6146 u116 116),Z1828,Z1828⟩,⟨(R u48 Z2406 48),(R Z6871 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,(R (R Z7540 u82 82) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z3633,Z7707,(R u6 (R u1 Z201 1) 6)⟩,⟨Z1316,Z5435,Z1316,Z1316⟩,⟨(R u48 Z2035 48),(R Z6466 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2779,(R Z7158 u116 116),Z2779,Z2779⟩⟩,⟨⟨Z472,Z3860,Z7800,Z472⟩,⟨(R u77 Z1508 77),Z5658,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2187,Z6624,Z2187,Z2187⟩,⟨Z2999,Z7270,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z659 77),Z4801,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1657 96),Z5870,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2300,(R Z6803 u82 82),Z2300,Z2300⟩,⟨Z3184,(R Z7377 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5098,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1867 u116 116),Z6194,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2456 48),(R Z7054 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,(R Z7560 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3460,(R Z7651 u85 85),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1162,Z5192,Z1162,Z1162⟩,⟨Z1922,Z6258,Z1922,Z1922⟩,⟨(R u112 Z2485 112),(R Z7107 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u6 Z270 6),Z3697,Z7738,(R u6 Z270 6)⟩,⟨Z1396,Z5474,Z1396,Z1396⟩,⟨Z2084,(R Z6512 u116 116),Z2084,Z2084⟩,⟨Z2840,(R Z7205 u82 82),Z2840,Z2840⟩⟩,⟨⟨Z512,Z3884,Z7831,Z512⟩,⟨(R u96 Z1559 96),Z5723,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2217,Z6684,Z2217,Z2217⟩,⟨(R Z3046 u115 115),(R (R Z7314 u82 82) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z746 u13 13),Z4870,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1756,Z5994,Z1756,Z1756⟩,⟨(R u77 Z2339 77),Z6837,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R Z3236 u55 55),(R (R Z7509 u82 82) u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z146,Z3519,(R Z7670 u85 85),Z146⟩,⟨(R u32 Z1221 32),Z5314,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1971,(R Z6362 u82 82),Z1971,Z1971⟩,⟨(R u51 Z2633 51),Z7126,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z330,Z3758,(R Z7757 u116 116),Z330⟩,⟨(R u32 Z1430 32),Z5503,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2145,Z6562,Z2145,Z2145⟩,⟨(R u113 Z2934 113),(R Z7235 u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4732,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1602 96),Z5796,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2237,Z6747,Z2237,Z2237⟩,⟨Z3101,Z7344,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4920,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1784 51),(R Z6114 u82 82),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2378 112),Z6856,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3317,(R Z7526 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z184,Z3589,(R Z7691 u116 116),Z184⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5411,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2014,(R Z6396 u82 82),Z2014,Z2014⟩,⟨Z2734,Z7144,Z2734,Z2734⟩⟩,⟨⟨(R u6 Z365 6),Z3830,Z7781,(R u6 Z365 6)⟩,⟨Z1477,Z5614,Z1477,Z1477⟩,⟨Z2172,Z6594,Z2172,Z2172⟩,⟨Z2986,Z7256,Z2986,Z2986⟩⟩,⟨⟨Z606,Z4760,Z606,Z606⟩,⟨(R u96 Z1645 96),Z5851,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2269 112),Z6772,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,Z7362,Z3151,Z3151⟩⟩,⟨⟨Z1008,Z5055,Z1008,Z1008⟩,⟨Z1840,Z6158,Z1840,Z1840⟩,⟨(R u48 Z2410 48),Z6876,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,(R Z7545 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3641,(R Z7712 u116 116),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1337,Z5439,Z1337,Z1337⟩,⟨(R u48 Z2044 48),(R Z6474 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2784,Z7165,Z2784,Z2784⟩⟩,⟨⟨(R Z484 u9 9),Z3864,(R Z7805 u116 116),(R Z484 u9 9)⟩,⟨(R u32 Z1521 32),Z5674,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2192,(R Z6632 u116 116),Z2192,Z2192⟩,⟨(R u51 Z3007 51),Z7276,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4805,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5883,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2317 u13 13),(R Z6819 u85 85),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3192,(R Z7383 u116 116),Z3192,Z3192⟩⟩,⟨⟨Z1100,Z5118,Z1100,Z1100⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨(R u48 Z2462 48),Z7060,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,(R Z7633 u85 85),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3433,(R Z7638 u85 85),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u6 Z1107 6),Z5148,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6216,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),(R (R Z7083 u82 82) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u6 Z259 6),Z3654,(R Z7718 u116 116),(R u6 Z259 6)⟩,⟨Z1352,Z5455,Z1352,Z1352⟩,⟨(R u112 Z2058 112),(R Z6488 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2822 119),(R Z7176 u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z500,Z3871,Z7815,Z500⟩,⟨(R u32 Z1532 32),Z5700,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2202,Z6644,Z2202,Z2202⟩,⟨(R u51 Z3019 51),(R Z7282 u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u6 Z689 6),Z4812,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1734 u33 33),Z5942,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2327,(R Z6824 u85 85),Z2327,Z2327⟩,⟨Z3205,Z7391,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R Z7657 u85 85),(R u65 Z63 65)⟩,⟨(R u83 Z1191 83),Z5217,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1930,Z6274,Z1930,Z1930⟩,⟨(R u113 Z2515 113),(R (R Z7112 u85 85) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z307,Z3706,Z7743,Z307⟩,⟨(R u83 Z1404 83),Z5479,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2110,Z6532,Z2110,Z2110⟩,⟨Z2866,(R Z7210 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z522,Z4320,(R Z7841 u116 116),Z522⟩,⟨(R u32 Z1575 32),Z5747,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2225,Z6731,Z2225,Z2225⟩,⟨Z3054,(R Z7332 u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u77 Z763 77),Z4900,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨(R u48 Z2349 48),(R Z6842 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u119 Z3255 119),(R Z7514 u82 82),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z161,Z3540,(R (R Z7676 u85 85) u116 116),Z161⟩,⟨(R u96 Z1238 96),Z5362,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1976 u70 70),(R Z6374 u82 82),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u51 Z2638 51),(R Z7131 u116 116),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z342,Z3763,Z7768,Z342⟩,⟨(R u96 Z1445 96),Z5508,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2156,Z6572,Z2156,Z2156⟩,⟨Z2946,Z7240,Z2946,Z2946⟩⟩,⟨⟨Z567,Z4744,Z567,Z567⟩,⟨(R u96 Z1607 96),Z5809,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2242,Z6755,Z2242,Z2242⟩,⟨Z3109,Z7350,Z3109,Z3109⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4957,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6132,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2389 112),Z6862,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3323,(R Z7532 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3615,(R Z7699 u116 116),(R Z189 u67 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5418,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u119 Z2020 119),(R Z6454 u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7150,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z401 u70 70),Z3848,Z7789,(R Z401 u70 70)⟩,⟨(R Z1489 u13 13),Z5644,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2180,Z6604,Z2180,Z2180⟩,⟨Z2992,Z7262,Z2992,Z2992⟩⟩,⟨⟨(R u77 Z646 77),Z4769,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1650 96),Z5863,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2280 112),(R Z6795 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3157,Z7368,Z3157,Z3157⟩⟩,⟨⟨(R u83 Z1023 83),Z5072,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1848,Z6168,Z1848,Z1848⟩,⟨(R u112 Z2431 112),Z7037,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,(R Z7551 u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3439,(R Z7643 u85 85),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5162,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1901,Z6230,Z1901,Z1901⟩,⟨(R u112 Z2478 112),(R Z7087 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u6 Z263 6),Z3661,Z7725,(R u6 Z263 6)⟩,⟨(R Z1359 u82 82),Z5464,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2067 112),Z6498,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2829 119),Z7180,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z504,Z3875,(R Z7820 u116 116),Z504⟩,⟨(R u96 Z1546 96),Z5707,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2206,(R Z6656 u116 116),Z2206,Z2206⟩,⟨Z3029,Z7290,Z3029,Z3029⟩⟩,⟨⟨(R u77 Z707 77),Z4837,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1749,Z5966,Z1749,Z1749⟩,⟨(R u77 Z2331 77),Z6829,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3210,(R (R Z7501 u82 82) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R (R Z7661 u85 85) u116 116),(R u1 Z89 1)⟩,⟨(R u32 Z1206 32),Z5277,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u6 Z1942 6),Z6286,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u113 Z2553 113),(R Z7117 u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z319,Z3716,(R Z7748 u116 116),Z319⟩,⟨(R u32 Z1414 32),Z5493,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2133 u73 73),Z6542,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z2892 u116 116),(R Z7227 u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z534 u9 9),Z4356,Z7848,(R Z534 u9 9)⟩,⟨(R u32 Z1579 32),Z5751,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2229,Z6738,Z2229,Z2229⟩,⟨Z3075,(R Z7336 u85 85),Z3075,Z3075⟩⟩,⟨⟨Z777,Z4905,Z777,Z777⟩,⟨(R u51 Z1771 51),Z6010,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2360 48),Z6848,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7519 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z165,Z3557,(R Z7681 u85 85),Z165⟩,⟨(R u96 Z1245 96),Z5370,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,(R (R Z6380 u82 82) u116 116),Z1992,Z1992⟩,⟨Z2648,Z7136,Z2648,Z2648⟩⟩,⟨⟨(R Z349 u67 67),Z3816,Z7773,(R Z349 u67 67)⟩,⟨(R u96 Z1452 96),Z5581,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2164,(R Z6580 u116 116),Z2164,Z2164⟩,⟨Z2965,Z7248,Z2965,Z2965⟩⟩,⟨⟨Z588,Z4752,Z588,Z588⟩,⟨(R u32 Z1632 32),Z5814,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2249 48),Z6759,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7354,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4984,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1819,Z6142,Z1819,Z1819⟩,⟨(R u48 Z2403 48),Z6867,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,(R Z7537 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z194,Z3619,Z7704,Z194⟩,⟨Z1309,Z5432,Z1309,Z1309⟩,⟨Z2025,(R Z6460 u85 85),Z2025,Z2025⟩,⟨Z2772,Z7155,Z2772,Z2772⟩⟩,⟨⟨Z459,Z3855,Z7796,Z459⟩,⟨(R u77 Z1502 77),Z5649,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2184,Z6618,Z2184,Z2184⟩,⟨Z2996,(R Z7266 u116 116),Z2996,Z2996⟩⟩,⟨⟨(R u77 Z653 77),Z4790,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1654 96),Z5867,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2287 112),(R Z6799 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3177,Z7374,Z3177,Z3177⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5093,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1859,(R Z6186 u85 85),Z1859,Z1859⟩,⟨(R u112 Z2435 112),Z7045,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3392,(R (R Z7556 u82 82) u116 116),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3455,(R Z7647 u85 85),(R u1 Z38 1)⟩,⟨(R (R Z1147 u70 70) u82 82),Z5182,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1918,Z6249,Z1918,Z1918⟩,⟨(R u112 Z2482 112),(R Z7092 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u6 Z267 6),Z3668,Z7734,(R u6 Z267 6)⟩,⟨(R u83 Z1388 83),Z5470,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u112 Z2074 112),Z6507,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7187,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z508 u73 73),Z3881,Z7825,(R Z508 u73 73)⟩,⟨(R u96 Z1556 96),Z5715,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2210,(R Z6668 u116 116),Z2210,Z2210⟩,⟨Z3037,(R Z7311 u82 82),Z3037,Z3037⟩⟩,⟨⟨Z741,Z4853,Z741,Z741⟩,⟨Z1753,Z5986,Z1753,Z1753⟩,⟨Z2335,(R Z6833 u116 116),Z2335,Z2335⟩,⟨(R Z3233 u55 55),(R (R Z7505 u82 82) u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,(R Z7666 u85 85),(R u1 Z101 1)⟩,⟨(R u32 Z1215 32),Z5309,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1955,(R (R Z6354 u82 82) u85 85),Z1955,Z1955⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7121,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z323,Z3739,Z7753,Z323⟩,⟨(R u32 Z1424 32),Z5498,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2140,Z6552,Z2140,Z2140⟩,⟨(R u113 Z2928 113),(R Z7231 u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z545,Z4692,Z545,Z545⟩,⟨(R u96 Z1599 96),Z5785,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2233,Z6743,Z2233,Z2233⟩,⟨Z3082,(R Z7341 u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4916,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1775 51),Z6028,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2375 112),Z6853,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7523 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z181,Z3572,Z7688,Z181⟩,⟨(R (R Z1275 u9 9) u17 17),Z5388,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2006 119),(R Z6392 u82 82),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7140,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R u6 Z354 6),Z3827,Z7777,(R u6 Z354 6)⟩,⟨Z1466,Z5586,Z1466,Z1466⟩,⟨Z2169,Z6590,Z2169,Z2169⟩,⟨Z2979,Z7252,Z2979,Z2979⟩⟩,⟨⟨Z594,Z4756,Z594,Z594⟩,⟨(R u32 Z1642 32),Z5837,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2259 48),Z6768,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3143,Z7359,Z3143,Z3143⟩⟩,⟨⟨Z1002,Z5046,Z1002,Z1002⟩,⟨Z1832,(R Z6147 u116 116),Z1832,Z1832⟩,⟨(R u48 Z2407 48),(R Z6872 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,(R Z7541 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3635,Z7709,(R u1 Z206 1)⟩,⟨Z1317,Z5436,Z1317,Z1317⟩,⟨(R u48 Z2038 48),(R Z6468 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,(R Z7160 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z475,Z3861,Z7801,Z475⟩,⟨(R u77 Z1511 77),Z5661,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2188,Z6626,Z2188,Z2188⟩,⟨(R u51 Z3004 51),Z7271,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u77 Z660 77),Z4802,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1658 96),Z5871,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2306,(R Z6804 u82 82),Z2306,Z2306⟩,⟨Z3189,Z7380,Z3189,Z3189⟩⟩,⟨⟨Z1095,Z5101,Z1095,Z1095⟩,⟨(R Z1868 u116 116),Z6198,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2457 48),(R Z7056 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R Z7564 u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3462,(R Z7652 u85 85),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5208,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1923,Z6262,Z1923,Z1923⟩,⟨(R u112 Z2487 112),(R Z7108 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u6 Z272 6),Z3699,Z7739,(R u6 Z272 6)⟩,⟨(R u83 Z1397 83),Z5475,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6514,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2852,(R Z7206 u82 82),Z2852,Z2852⟩⟩,⟨⟨Z517,Z3885,(R Z7834 u116 116),Z517⟩,⟨(R u96 Z1560 96),Z5732,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2218,Z6688,Z2218,Z2218⟩,⟨(R Z3047 u115 115),(R Z7315 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z747 u13 13),Z4873,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1758,Z5996,Z1758,Z1758⟩,⟨(R u77 Z2340 77),Z6838,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u119 Z3248 119),(R (R Z7510 u82 82) u85 85),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z147,Z3521,(R Z7671 u85 85),Z147⟩,⟨(R u96 Z1229 96),Z5318,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1972 u70 70),(R Z6365 u82 82),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u51 Z2634 51),Z7127,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z334,Z3759,(R Z7758 u116 116),Z334⟩,⟨(R u32 Z1431 32),Z5504,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2146,Z6564,Z2146,Z2146⟩,⟨(R u113 Z2936 113),(R Z7236 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4733,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),Z5798,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2238,Z6748,Z2238,Z2238⟩,⟨(R Z3103 u116 116),Z7345,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4922,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1785 51),(R Z6122 u85 85),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2385 112),(R Z6857 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3318,(R Z7528 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z185,Z3594,Z7695,Z185⟩,⟨Z1281,Z5412,Z1281,Z1281⟩,⟨(R u119 Z2015 119),(R Z6398 u82 82),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2748,Z7145,Z2748,Z2748⟩⟩,⟨⟨(R u6 Z366 6),Z3831,(R Z7782 u116 116),(R u6 Z366 6)⟩,⟨Z1479,Z5618,Z1479,Z1479⟩,⟨Z2176,Z6596,Z2176,Z2176⟩,⟨Z2987,Z7257,Z2987,Z2987⟩⟩,⟨⟨Z612,Z4761,Z612,Z612⟩,⟨(R u96 Z1646 96),Z5852,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2273 112),(R Z6773 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3152,Z7363,Z3152,Z3152⟩⟩,⟨⟨Z1009,Z5056,Z1009,Z1009⟩,⟨Z1843,Z6160,Z1843,Z1843⟩,⟨(R u48 Z2411 48),Z6877,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,(R (R Z7546 u82 82) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3642,Z7713,(R u65 Z233 65)⟩,⟨Z1339,Z5440,Z1339,Z1339⟩,⟨(R u48 Z2045 48),(R Z6476 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2785,Z7170,Z2785,Z2785⟩⟩,⟨⟨Z496,Z3866,(R Z7806 u116 116),Z496⟩,⟨(R u32 Z1522 32),Z5679,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2193,Z6634,Z2193,Z2193⟩,⟨Z3009,Z7277,Z3009,Z3009⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4807,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5919,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2318 u13 13),(R Z6820 u85 85),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3193,(R Z7385 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u6 Z1101 6),Z5120,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1873,Z6208,Z1873,Z1873⟩,⟨(R u48 Z2465 48),(R Z7062 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3422,(R Z7634 u85 85),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7640 u85 85),(R u65 Z20 65)⟩,⟨(R u6 Z1112 6),Z5157,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6224,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2475 112),(R Z7084 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u6 Z260 6),Z3656,(R Z7720 u116 116),(R u6 Z260 6)⟩,⟨(R Z1354 u82 82),Z5459,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u112 Z2061 112),(R Z6490 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2823 119),Z7177,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z501,Z3872,Z7816,Z501⟩,⟨(R u32 Z1533 32),Z5702,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2203,Z6646,Z2203,Z2203⟩,⟨(R Z3022 u57 57),Z7284,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z694 u13 13),Z4817,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5958,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u77 Z2328 77),(R Z6826 u85 85),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3206,Z7395,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R Z7658 u85 85),(R u65 Z65 65)⟩,⟨(R u119 (R u83 Z1192 83) 119),Z5234,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨(R u6 Z1931 6),Z6276,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u113 Z2516 113),(R Z7113 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3708,Z7745,Z308⟩,⟨(R u83 Z1406 83),Z5480,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2121,Z6534,Z2121,Z2121⟩,⟨(R u119 Z2869 119),(R Z7212 u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z530,Z4332,(R Z7842 u116 116),Z530⟩,⟨(R u32 Z1576 32),Z5748,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2226,(R Z6734 u82 82),Z2226,Z2226⟩,⟨Z3055,(R Z7333 u85 85),Z3055,Z3055⟩⟩,⟨⟨(R u77 Z764 77),Z4902,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1763,Z6004,Z1763,Z1763⟩,⟨(R u48 Z2350 48),Z6845,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,(R Z7515 u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z162,Z3543,(R (R Z7677 u85 85) u116 116),Z162⟩,⟨(R u96 Z1241 96),Z5363,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,(R (R Z6377 u82 82) u116 116),Z1977,Z1977⟩,⟨Z2645,Z7132,Z2645,Z2645⟩⟩,⟨⟨Z346,Z3764,Z7769,Z346⟩,⟨(R u96 Z1446 96),Z5520,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2158,Z6574,Z2158,Z2158⟩,⟨Z2958,Z7241,Z2958,Z2958⟩⟩,⟨⟨Z568,Z4746,Z568,Z568⟩,⟨(R u96 Z1608 96),Z5811,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2243 48),Z6756,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z7351,Z3115,Z3115⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4959,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6134,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2390 112),(R Z6863 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,(R (R Z7533 u82 82) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3616,Z7700,(R Z190 u67 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5422,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2021,(R Z6457 u85 85),Z2021,Z2021⟩,⟨(R (R Z2757 u50 50) u53 53),Z7151,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z403 u70 70),Z3849,Z7790,(R Z403 u70 70)⟩,⟨(R Z1490 u13 13),Z5645,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2181,(R Z6608 u116 116),Z2181,Z2181⟩,⟨Z2993,Z7263,Z2993,Z2993⟩⟩,⟨⟨(R u77 Z647 77),Z4775,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1651 96),Z5864,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2281 112),(R Z6796 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z7369,Z3158,Z3158⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5073,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1851,Z6170,Z1851,Z1851⟩,⟨(R u112 Z2432 112),(R Z7039 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,(R (R Z7552 u82 82) u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3451,(R Z7644 u85 85),Z35⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z5163,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z1905,Z6232,Z1905,Z1905⟩,⟨(R u112 Z2479 112),(R Z7088 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u6 Z264 6),Z3663,Z7730,(R u6 Z264 6)⟩,⟨Z1360,Z5467,Z1360,Z1360⟩,⟨(R u112 Z2070 112),Z6500,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2833 119),Z7181,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z505,Z3876,(R Z7821 u116 116),Z505⟩,⟨(R u96 Z1547 96),Z5712,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2207,(R Z6662 u116 116),Z2207,Z2207⟩,⟨Z3031,(R (R Z7308 u82 82) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z716,Z4840,Z716,Z716⟩,⟨Z1750,(R Z5974 u82 82),Z1750,Z1750⟩,⟨Z2332,Z6830,Z2332,Z2332⟩,⟨Z3211,(R (R Z7502 u82 82) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R Z7662 u85 85),(R u1 Z90 1)⟩,⟨(R u32 Z1209 32),Z5278,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u6 Z1943 6),Z6288,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u113 Z2554 113),Z7118,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3719,Z7749,Z320⟩,⟨(R u32 Z1418 32),Z5494,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2134 u73 73),(R Z6546 u116 116),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2921 113),(R Z7228 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4360,Z7852,(R Z536 u9 9)⟩,⟨(R u32 Z1580 32),Z5778,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2230,Z6740,Z2230,Z2230⟩,⟨Z3077,(R (R Z7337 u85 85) u116 116),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4906,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1772,Z6012,Z1772,Z1772⟩,⟨(R u48 Z2361 48),Z6849,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7520 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3559,(R Z7685 u85 85),Z178⟩,⟨(R u96 Z1247 96),Z5371,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1995,(R Z6382 u82 82),Z1995,Z1995⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7137,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z351 u67 67),Z3817,Z7774,(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),Z5583,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2165,Z6581,Z2165,Z2165⟩,⟨(R (R Z2970 u50 50) u57 57),Z7249,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z4753,Z590,Z590⟩,⟨(R u32 Z1636 32),Z5816,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2253 48),Z6763,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7355,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5001,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1821,Z6144,Z1821,Z1821⟩,⟨(R u48 Z2404 48),Z6868,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,(R Z7538 u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3620,Z7705,(R u6 (R u1 Z195 1) 6)⟩,⟨Z1312,Z5433,Z1312,Z1312⟩,⟨Z2030,(R Z6462 u85 85),Z2030,Z2030⟩,⟨Z2774,Z7156,Z2774,Z2774⟩⟩,⟨⟨Z470,Z3858,(R Z7797 u116 116),Z470⟩,⟨(R u77 Z1504 77),Z5651,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2185,Z6620,Z2185,Z2185⟩,⟨Z2997,Z7267,Z2997,Z2997⟩⟩,⟨⟨(R u77 Z654 77),Z4799,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1655 96),Z5868,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2292,(R (R Z6800 u82 82) u116 116),Z2292,Z2292⟩,⟨Z3181,Z7375,Z3181,Z3181⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5094,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1865 u116 116),Z6190,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2436 112),(R Z7047 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,(R Z7558 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3456,(R Z7649 u85 85),(R u1 Z39 1)⟩,⟨Z1148,Z5189,Z1148,Z1148⟩,⟨Z1919,Z6250,Z1919,Z1919⟩,⟨(R u112 Z2483 112),(R Z7093 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u6 Z268 6),Z3670,(R Z7735 u116 116),(R u6 Z268 6)⟩,⟨(R u83 Z1394 83),Z5472,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u112 Z2076 112),Z6508,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7203 u82 82) u85 85),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z509 u73 73),Z3882,Z7826,(R Z509 u73 73)⟩,⟨(R u96 Z1557 96),Z5716,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2211,(R Z6672 u116 116),Z2211,Z2211⟩,⟨Z3038,(R Z7312 u82 82),Z3038,Z3038⟩⟩,⟨⟨Z742,Z4859,Z742,Z742⟩,⟨Z1754,Z5990,Z1754,Z1754⟩,⟨(R u77 Z2337 77),Z6834,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3234,(R (R (R Z7506 u82 82) u85 85) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3515,(R (R Z7667 u85 85) u116 116),(R u1 Z103 1)⟩,⟨(R u32 Z1218 32),Z5311,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1956,(R (R Z6356 u82 82) u85 85),Z1956,Z1956⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7122 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z326,Z3741,(R Z7754 u116 116),Z326⟩,⟨(R u32 Z1425 32),Z5499,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2143,Z6558,Z2143,Z2143⟩,⟨(R u113 Z2930 113),(R (R Z7232 u85 85) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z548,Z4720,Z548,Z548⟩,⟨(R u96 Z1600 96),Z5787,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2235,Z6745,Z2235,Z2235⟩,⟨(R Z3099 u116 116),(R Z7342 u85 85),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4917,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1782 51),Z6102,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2376 112),Z6854,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7524 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z182,Z3575,Z7689,Z182⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5407,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2009 119),(R Z6393 u82 82),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7142,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u6 Z356 6),Z3828,Z7779,(R u6 Z356 6)⟩,⟨Z1471,Z5597,Z1471,Z1471⟩,⟨Z2170,Z6591,Z2170,Z2170⟩,⟨Z2982,Z7254,Z2982,Z2982⟩⟩,⟨⟨Z600,Z4758,Z600,Z600⟩,⟨(R u96 Z1643 96),Z5842,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2260 48),Z6769,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3144,Z7360,Z3144,Z3144⟩⟩,⟨⟨Z1003,Z5051,Z1003,Z1003⟩,⟨Z1834,(R Z6148 u116 116),Z1834,Z1834⟩,⟨(R u48 Z2408 48),(R Z6873 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z7543 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3637,Z7710,(R u1 Z207 1)⟩,⟨Z1325,Z5437,Z1325,Z1325⟩,⟨(R u48 Z2039 48),(R (R Z6469 u85 85) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,(R Z7161 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z478,Z3862,Z7802,Z478⟩,⟨(R Z1514 u85 85),Z5671,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,⟨Z3005,(R Z7272 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u77 Z664 77),Z4803,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5872,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2307,(R Z6805 u82 82),Z2307,Z2307⟩,⟨Z3190,Z7381,Z3190,Z3190⟩⟩,⟨⟨Z1096,Z5106,Z1096,Z1096⟩,⟨(R Z1869 u116 116),Z6200,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2458 48),Z7057,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3417,(R Z7565 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7653 u85 85),(R u1 Z43 1)⟩,⟨(R (R Z1174 u19 19) u55 55),Z5209,(R (R Z1174 u19 19) u55 55),(R (R Z1174 u19 19) u55 55)⟩,⟨Z1924,Z6266,Z1924,Z1924⟩,⟨(R u113 Z2507 113),(R Z7109 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3701,Z7740,Z300⟩,⟨(R u83 Z1400 83),Z5476,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6516,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2861 u55 55),(R Z7207 u82 82),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z518,Z3886,(R Z7835 u116 116),Z518⟩,⟨(R u96 Z1561 96),Z5743,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2219,Z6704,Z2219,Z2219⟩,⟨(R Z3049 u115 115),(R Z7317 u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z748 u13 13),Z4875,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1759,Z5997,Z1759,Z1759⟩,⟨(R u77 Z2341 77),Z6839,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3250,(R (R Z7511 u82 82) u85 85),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z158,Z3522,(R Z7672 u85 85),Z158⟩,⟨(R u96 Z1232 96),Z5323,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1973 u70 70),(R Z6366 u82 82),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u51 Z2635 51),Z7128,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z335,Z3760,Z7761,Z335⟩,⟨(R u32 Z1432 32),Z5505,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2151,Z6566,Z2151,Z2151⟩,⟨(R u113 Z2937 113),(R Z7237 u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4734,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),Z5800,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2239,(R Z6750 u82 82),Z2239,Z2239⟩,⟨(R Z3104 u116 116),Z7346,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z904 u17 17),Z4925,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1787 u33 33),Z6126,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2386 112),Z6858,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3319,(R Z7529 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z186,Z3596,Z7696,Z186⟩,⟨Z1287,Z5414,Z1287,Z1287⟩,⟨Z2016,(R Z6400 u82 82),Z2016,Z2016⟩,⟨Z2749,(R Z7146 u116 116),Z2749,Z2749⟩⟩,⟨⟨Z378,Z3832,(R Z7784 u116 116),Z378⟩,⟨Z1481,Z5621,Z1481,Z1481⟩,⟨Z2177,Z6598,Z2177,Z2177⟩,⟨Z2989,Z7258,Z2989,Z2989⟩⟩,⟨⟨Z614,Z4762,Z614,Z614⟩,⟨(R u96 Z1647 96),Z5859,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2274 112),Z6777,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3153,(R Z7364 u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z1014 u19 19),Z5058,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1844,Z6162,Z1844,Z1844⟩,⟨(R u112 Z2428 112),Z6881,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,(R Z7547 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3651,Z7715,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1340,Z5442,Z1340,Z1340⟩,⟨(R u48 Z2047 48),(R Z6482 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2786,Z7171,Z2786,Z2786⟩⟩,⟨⟨Z497,Z3868,(R Z7807 u116 116),Z497⟩,⟨(R u32 Z1523 32),Z5692,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2199,Z6636,Z2199,Z2199⟩,⟨(R u51 Z3016 51),(R Z7278 u116 116),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4808,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1712,Z5923,Z1712,Z1712⟩,⟨(R Z2319 u13 13),(R Z6821 u85 85),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3194,(R Z7386 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z1102,Z5123,Z1102,Z1102⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6210 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2471 48),Z7063,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,(R Z7635 u85 85),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40175 ok40175)
