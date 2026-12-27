import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s36107 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3359007) (lf 286731) (lf 286731)) (node (lf 1035927981531660455) (lf 981896874993221667) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13691846788) (lf 747687706754334756) (lf 13691846788) (lf 13691846788)) (node (lf 106390194915959185433296928) (lf 747682203089190932) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112709673787525) (lf 3227987) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142112670088899641358) (lf 7895963151853741735960) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15906480269) (lf 7748326140072920563720) (lf 15906480269) (lf 15906480269)) (node (lf 131957301805228) (lf 8560181045397803286550) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1243039678521868309) (lf 3187075) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16443220149) (lf 6862963501421172195358) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230484) (lf 1125976880844013580) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16712130743) (lf 909835987386417188) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 819740898585133084) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 111061480046600) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185242) (lf 7305586271203111387150) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2056415) (lf 9003074066341757288518) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 1080983764853276707) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865450695) (lf 945864784204152902) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1982694) (lf 111061814788116) (lf 1982694) (lf 1982694))) (node (node (lf 43433863553039) (lf 3408225) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819226791) (lf 7526983236581629083676) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 9002758780282980319240) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161132188794928) (lf 909817295017377818) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782210711) (lf 711647908310794256) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 8855274911780210950174) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7305649320498383061004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 9224317882944665042980) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882915351) (lf 954849988058570782) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 1098966829160628236) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 6125057700878335901710) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 1126029662771691628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728962057) (lf 3473719) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560118005452542083208) (lf 6198808649475800924176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512009) (lf 6051162634893771505672) (lf 13490512009) (lf 13490512009)) (node (lf 1621357445551554600) (lf 134153975529492) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837190414786694) (lf 3342697) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702673) (lf 6862972507520915324956) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 8560235080896750436360) (lf 7583965201) (lf 7583965201)) (node (lf 2056435) (lf 7748524308352129875994) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 981863889644314640) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 8043618181331607306286) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 909835985775804428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 1062960573874798630) (lf 16980599027) (lf 16980599027))) (node (node (lf 270367) (lf 1134999473396146216) (lf 270367) (lf 270367)) (node (lf 1564855) (lf 1125988427059118094) (lf 1564855) (lf 1564855)) (node (lf 14832853205) (lf 9224119712466432475150) (lf 14832853205) (lf 14832853205)) (lf 3211535))) (node (node (node (lf 7379454317793767399556) (lf 3293511) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686309) (lf 9150485859658302554128) (lf 11879686309) (lf 11879686309)) (node (lf 1495245659191222284) (lf 9002650693891923230728) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1941613) (lf 7305649325995941199894) (lf 1941613) (lf 1941613))) (node (node (lf 6493974569610265067656) (lf 3277173) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16308986003) (lf 9297996768450533867548) (lf 16308986003) (lf 16308986003)) (node (lf 120410953392339) (lf 909805199449767948) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 9224317877447106904090) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738707979) (lf 900803493190197272) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624059232283) (lf 9298276023513268551766) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 9076842996352382992396) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 9076897053841562697766) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 1080959575597277230) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 1062938032812687382) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 9224317870850037137422) (lf 6375989279) (lf 6375989279)) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1135019264605519907) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 1098968479837356068) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 1044919782924828692) (lf 1826977) (lf 1826977))) (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142112670088899641358) (lf 8043618169236979400728) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1504253957957607494) (lf 6125057697579801018376) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16175128783) (lf 1098989369820086294) (lf 16175128783) (lf 16175128783))) (node (node (lf 30238650343447) (lf 3309947) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 8043564129339985739806) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 909809597496344588) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 9002902910864219226148) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237069837) (lf 927827290380328988) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074925) (lf 1098966828892192776) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 9002686725987477143566) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 9224480031222948347974) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 1135026961187029059) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575865442438) (lf 115462277578785) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638257831) (lf 1098969576328445972) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719405) (lf 8043492070646436053020) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 7748524298456525225992) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177937) (lf 9002749782979330211866) (lf 16175177937) (lf 16175177937))) (node (node (lf 7896026205551489900690) (lf 783705503086960656) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12282290327) (lf 9150485867354883948574) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415303) (lf 8707601870102859120652) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 9076897052742051069988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614550798350) (lf 1116979577060089886) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 725162012908371982) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956382669815962) (lf 8560027918612425900046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 9076843034835289964626) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370119) (lf 3350935) (lf 110511187370119) (lf 110511187370119)) (node (lf 12483674284) (lf 7822122127965194256400) (lf 12483674284) (lf 12483674284)) (node (lf 14027399305) (lf 7748263089678137262088) (lf 14027399305) (lf 14027399305)) (node (lf 128108608430249) (lf 1062964968028782612) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 8043591149838238384156) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 8707908112678497615880) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 9076689881661633511450) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 972865490711134344) (lf 1116971880478695440) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120639513) (lf 7896161325630509187124) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 9002902897670079692812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067032763) (lf 8560235097389424853030) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319071) (lf 918828887084392492) (lf 1319071) (lf 1319071)) (node (lf 516157) (lf 91270269943828) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 8707754993589701623822) (lf 14832804045) (lf 14832804045)) (lf 3457297))) (node (node (node (lf 1155085) (lf 3539273) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 6198808653873847435288) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323595) (lf 738665108095533064) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 9002749780780306956310) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252833928) (lf 3211639) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133053390684306) (lf 8043708243428550230044) (lf 133053390684306) (lf 133053390684306)) (node (lf 133605361377491) (lf 9002650696090946486284) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513849524) (lf 9224416956638909235226) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10404369013426366930954) (lf 963853888912908312) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548475) (lf 88520753422358) (lf 1548475) (lf 1548475)) (node (lf 14564368585) (lf 9224470992137856385036) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 1044946177512767558) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 98967322140804) (lf 1116991671687995444) (lf 98967322140804) (lf 98967322140804)) (node (lf 1515697) (lf 738678859909857306) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 9076861011850404134926) (lf 14967070879) (lf 14967070879)) (lf 3473689)))) (node (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 1135020364117164099) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762757849154) (lf 1044926383820439590) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777873) (lf 747687700647411732) (lf 1777873) (lf 1777873))) (node (node (lf 918820095555379332) (lf 3473751) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450159) (lf 9150548914451132366872) (lf 1450159) (lf 1450159)) (node (lf 12322848423588720590862) (lf 8707601867903835865096) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174932143) (lf 9002956946363166375958) (lf 16174932143) (lf 16174932143))) (node (node (lf 1252047977422454807) (lf 3473789) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11437260579666835849238) (lf 6863008537417445982238) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1098999269854716114) (lf 7305604284502109274124) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393833) (lf 1044946175231066148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 846764701413228684) (lf 981870486713819164) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8389107757) (lf 88520081440780) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 6125012664882062114830) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 1108000970611015762) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3408175) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 1135043453861691459) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098593321030) (lf 135253487526006) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577781959) (lf 945864778902454292) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961593105864873598986) (lf 3228003) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288703017) (lf 6862945485923151052828) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 9076689871766028861448) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 909818394529021978) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 837748700024881168) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 8043744273325080887326) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 7305658327697637818380) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531562716496056) (lf 7748524314949199642662) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 122606218076303) (lf 900812289283219496) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309023) (lf 747675612126429198) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 9224110705267177717774) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 9224471030620763357266) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001391241) (lf 3473729) (lf 92919001391241) (lf 92919001391241)) (node (lf 1523886) (lf 7895918111459421437968) (lf 1523886) (lf 1523886)) (node (lf 8560262142083443769480) (lf 5682236760618164142088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 6125012669280108625942) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072140) (lf 3408241) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12550856885) (lf 7379535384781250838556) (lf 12550856885) (lf 12550856885)) (node (lf 16174948553) (lf 9076861008551869251592) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768820) (lf 1062960573069492250) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1269787) (lf 702645109250031640) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8043681238323460374586) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1062960572129968140) (lf 8120901719) (lf 8120901719)) (node (lf 1135045111048782010) (lf 9224317884044176670758) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 303139) (lf 1080958476085461027) (lf 303139) (lf 303139)) (node (lf 499769) (lf 137449758998548) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 1044946173754671118) (lf 14832738461) (lf 14832738461)) (lf 3195157))) (node (node (node (lf 42333143965709) (lf 3457357) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906218125) (lf 6198817661073102192664) (lf 15906218125) (lf 15906218125)) (node (lf 13758980237) (lf 1044909887320129544) (lf 13758980237) (lf 13758980237)) (node (lf 13429734148749316948012) (lf 909818394260586518) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1269907) (lf 3342711) (lf 1269907) (lf 1269907)) (node (lf 64324987297813) (lf 8855419025868775440412) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 693631310173995020) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 205616728432694) (lf 7305658340891777351716) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 102815008776339) (lf 1116976278525206552) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564859) (lf 725157614459142152) (lf 1564859) (lf 1564859)) (node (lf 14564270233) (lf 747675606019375118) (lf 14564270233) (lf 14564270233)) (node (lf 139104664527069) (lf 1126010970805583942) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10846928735012546469922) (lf 954865381221548067) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 581699) (lf 945844442769276954) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 747680004065902612) (lf 1827023) (lf 1827023)) (lf 3244315)))) (node (node (node (node (lf 1351813) (lf 3260711) (lf 1351813) (lf 1351813)) (node (lf 89464347790445215167578120) (lf 1135023662652096579) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 127008023060679) (lf 111063962533921) (lf 127008023060679) (lf 127008023060679)) (node (lf 876611) (lf 1062939679260966932) (lf 876611) (lf 876611))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 1433767) (lf 6641539521041959993372) (lf 1433767) (lf 1433767)) (node (lf 14027448519) (lf 7305658325498614562824) (lf 14027448519) (lf 14027448519)) (node (lf 1695919) (lf 9076897045045469675542) (lf 1695919) (lf 1695919))) (node (node (lf 118208171548823) (lf 684626310546522128) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639143) (lf 7600896314765679738910) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003799) (lf 8707556834106585333772) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077753) (lf 1126010968523882532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 990895282853224588) (lf 1134992876326379548) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107357) (lf 747686058225090572) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 8559982882616152113166) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 1108013065238921320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 7822104113566684741648) (lf 128105521160329) (lf 128105521160329)) (node (lf 12101532535098593320968) (lf 1099008062255956076) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528037642313) (lf 1126008766681628692) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697607) (lf 3178857) (lf 113811198697607) (lf 113811198697607)) (node (lf 7583703081) (lf 8043555121041219354652) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 1062960571861532680) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 9002758790178584969242) (lf 16846348531) (lf 16846348531))) (node (node (lf 84626873552489231146975240) (lf 954842291477438480) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655849) (lf 7896026211044618059816) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 8707610877302113878028) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 9076689888258703278118) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843104918) (lf 981877083783626787) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1044923633766301710) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 8560036925811680657422) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 9224480049914646020200) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7379382255801213173892) (lf 3162439) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068316686594672459788) (lf 8043537100045640073232) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14631403723) (lf 909805199181332488) (lf 14631403723) (lf 14631403723)) (node (lf 1117020816129196200) (lf 8707556839604143472662) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114908697059469) (lf 3506545) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308936851) (lf 7896044218846057807900) (lf 16308936851) (lf 16308936851)) (node (lf 50033618231379) (lf 9224479997138087886856) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 8560235090792355086362) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50029725442059) (lf 774702703288090648) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416524441) (lf 8855419042361449857082) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 8560235083095773691916) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 9224416963235979001894) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10773132750418941878306) (lf 1135001672419401772) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 96718788214909369626001440) (lf 891801246972297238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1126010967047487502) (lf 6376087631) (lf 6376087631)) (lf 3162391))) (node (node (node (lf 9887797112474236461066) (lf 3490127) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8707709976289488437388) (lf 7895918115857467949080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513101) (lf 6051225685288554807304) (lf 15906513101) (lf 15906513101)) (node (lf 132507057627309) (lf 9076545764274534137878) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 6862945487022662680606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 111060069810188) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538391) (lf 8707610890496253411364) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952629915) (lf 756690503801831452) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1532059) (lf 738678858701897736) (lf 1532059) (lf 1532059)) (node (lf 67626206978075) (lf 1062927584632930318) (lf 67626206978075) (lf 67626206978075)) (node (lf 1139548161054572732) (lf 9224317901636362715206) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 100617059377319) (lf 981894675969933347) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295834757) (lf 1107974029354909722) (lf 14295834757) (lf 14295834757)) (node (lf 778321) (lf 1062931982679457812) (lf 778321) (lf 778321)) (lf 3440925))))) (node (node (node (node (node (lf 548875) (lf 3490079) (lf 548875) (lf 548875)) (node (lf 1035923583082487942) (lf 1080976068271767587) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14228717700) (lf 891802896977936420) (lf 14228717700) (lf 14228717700)) (node (lf 1827037) (lf 891797393312530452) (lf 1827037) (lf 1827037))) (node (node (lf 95118293082253) (lf 3277139) (lf 95118293082253) (lf 95118293082253)) (node (lf 1360121175547961382) (lf 8043537104443686584344) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 130306960629901) (lf 8559982879317617229832) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399170220) (lf 945866982489210902) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1243039680132481045) (lf 3219847) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16443154597) (lf 8043555122140730982430) (lf 16443154597) (lf 16443154597)) (node (lf 14564368595) (lf 5682272791614206427148) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440055) (lf 7748524313849688014884) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 33537051025429) (lf 837755297094647836) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 111059802267656) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 909809597630562318) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 9076861042636729712710) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10134610055) (lf 3457321) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 1117012562409111587) (lf 128104447402149) (lf 128104447402149)) (node (lf 963883583378350214) (lf 945864782056669254) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1908967) (lf 945847186716147732) (lf 1908967) (lf 1908967))) (node (node (lf 25840603750411) (lf 3440993) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745419407) (lf 7600770212876601507868) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 9076545756577952743432) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161131920359472) (lf 7748371185964799000602) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 118209782145159) (lf 711647910458277904) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292327) (lf 9150422816960100646942) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 909817294077853708) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 9224416962136467374116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696870927) (lf 963857187447529502) (lf 34636696870927) (lf 34636696870927)) (node (lf 12684992669) (lf 1107974028415385612) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 7305649321597894688782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 1108019662308687988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454791) (lf 3359035) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 6420169578360718196752) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 6124949611188743929864) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 135253487173652) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927837191354318991) (lf 3457387) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686383) (lf 8043564128240474112028) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 8707809033486695284744) (lf 14027448525) (lf 14027448525)) (node (lf 1990867) (lf 8560181047596826542106) (lf 1990867) (lf 1990867))) (node (node (lf 119307280507017) (lf 1080943082922598416) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120639541) (lf 8855419035764380090414) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 7748524300655548481548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 1098989370893828134) (lf 16980599003) (lf 16980599003))) (node (node (lf 270365) (lf 783720897659125804) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 88520752545812) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 909835985910022158) (lf 14832853197) (lf 14832853197)) (lf 3244303))) (node (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 11879686285) (lf 9298059812248247402512) (lf 11879686285) (lf 11879686285)) (node (lf 12249124504285802504204) (lf 9224011622776840503304) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930667) (lf 909817294748942358) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7674566190327676371080) (lf 3309941) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102266796671122) (lf 7822320292945868685340) (lf 102266796671122) (lf 102266796671122)) (node (lf 133605092925651) (lf 7748272099076415275020) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 8707908122574102265882) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10404224882845128286218) (lf 918817891968114712) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 67624193450011) (lf 88520082333708) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 9224416948942327840780) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 9224471006431507546150) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95119098552453) (lf 1116988373153112110) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548473) (lf 1098966829831716886) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 9076842997451894620174) (lf 14967070935) (lf 14967070935)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1135019264605519939) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027664488512367419458) (lf 891803996489564198) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810649) (lf 1098962979258581012) (lf 1810649) (lf 1810649))) (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 1360121175480778766) (lf 7600959361861928157208) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 12322848423588720590862) (lf 7305649318299359805448) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175128751) (lf 1107996569074843670) (lf 16175128751) (lf 16175128751))) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 6862999530218191224862) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416787) (lf 7748308127873434304524) (lf 16443416787) (lf 16443416787)) (node (lf 135805189939383) (lf 9076689887159191650340) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 33537050976269) (lf 954848888546943004) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 1107974028146950152) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 9076473702282449567758) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056881) (lf 1044950575827714130) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355901063) (lf 3506477) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 1117024657037197379) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 115462278226002) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 1107976775717404692) (lf 2023655) (lf 2023655))) (node (node (lf 9961448981879765196810) (lf 3539297) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288719401) (lf 8855148809891132719132) (lf 3288719401) (lf 3288719401)) (node (lf 13893165199) (lf 8560181037701221892104) (lf 13893165199) (lf 13893165199)) (node (lf 16175177905) (lf 9076536759274302636058) (lf 16175177905) (lf 16175177905))) (node (node (lf 7896026202252887867526) (lf 783705504496336912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16577388711) (lf 8043699237328807100446) (lf 16577388711) (lf 16577388711)) (node (lf 119311441649815) (lf 9002749775282748817420) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 9224471005331995918372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86441664369572614550765582) (lf 1134993975838007326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 725164211931660302) (lf 4228341807) (lf 4228341807)) (node (lf 1810525) (lf 8707601871202370748430) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 9224416987425234813010) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111943) (lf 3375425) (lf 110512261111943) (lf 110512261111943)) (node (lf 12483674284) (lf 8043483056850111528976) (lf 12483674284) (lf 12483674284)) (node (lf 15638143177) (lf 8559919828922833928200) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803273) (lf 1108000964973576212) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854089) (lf 3309933) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879653521) (lf 9297969746852769595420) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 9003056017858387312648) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 9224263834251578359834) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878685320454294) (lf 1134986279256350736) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416639157) (lf 8855392017465150701620) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 9224263826554996965388) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 8707809049979369701414) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319069) (lf 927836086473351212) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 108862456250388) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 9002902898769591320590) (lf 16980353237) (lf 16980353237)) (lf 3490065))) (node (node (node (lf 15944059559947) (lf 3375437) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906218149) (lf 6862891440528599253016) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082829) (lf 747672307484491784) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 9076536757075279380502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 133053390700690) (lf 7896161312436369653788) (lf 133053390700690) (lf 133053390700690)) (node (lf 120410953375891) (lf 9076437672385918910476) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 9003074042152501477402) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426501148682) (lf 981868287690563608) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16845873339) (lf 134151224172660) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 9224479999337111142412) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 1062960576022282310) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 98967590576260) (lf 1135006070465912884) (lf 98967590576260) (lf 98967590576260)) (node (lf 1515681) (lf 747686059164614682) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 9224470993237368012814) (lf 14967038159) (lf 14967038159)) (lf 3490073)))) (node (node (node (node (lf 1122437) (lf 3162407) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 981901273039798307) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 1098969579348983846) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 891802890870751252) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648401540) (lf 3211609) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702695) (lf 6198817663272125448220) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 9002749773083725561864) (lf 114912858300615) (lf 114912858300615)) (node (lf 1892559) (lf 9224317875248083648534) (lf 1892559) (lf 1892559))) (node (node (lf 1252047979033067543) (lf 3506557) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11437512784544570728486) (lf 8043600158137004769310) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1761367) (lf 909811796519632908) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 1062960573740580900) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 990879889489084556) (lf 981870486714081308) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389107741) (lf 725162012774154252) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 7305604285601620901902) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227907) (lf 1126015369120530514) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3440943) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 5756068777307456864272) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460473106039095304) (lf 137452510781562) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781927) (lf 1044943972181000212) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 3260771) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 7379454319987958022172) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 9224263824355973709832) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 7748380193164053757978) (lf 16846332147) (lf 16846332147))) (node (node (lf 13745439023113) (lf 900799095143424016) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8855419026968287068190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 909818393589497868) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121530463204868280) (lf 8560181054193896308774) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 122606218043535) (lf 918826688061136936) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 891801246435426318) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 7305658328797149446158) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9224480037820018114642) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 8043492064049366286352) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 6051171642093026263048) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465800) (lf 7305604289999667413014) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 82209907429036952849072136) (lf 3441009) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16308953269) (lf 7527109337371195686940) (lf 16308953269) (lf 16308953269)) (node (lf 14027399313) (lf 9224434961141814099976) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 1098989370088521754) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 17044376608779) (lf 711652306357305368) (lf 17044376608779) (lf 17044376608779)) (node (lf 12416622761) (lf 8043699252721969889338) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 1098989369148997644) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 8707908129171172032550) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1080958476085649452) (lf 319523) (lf 319523)) (node (lf 499761) (lf 725164212468531222) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 1062960572264185870) (lf 16980353181) (lf 16980353181)) (lf 3277077))) (node (node (node (lf 42334217707533) (lf 3490125) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 6420178589958019465240) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 1062924286098046984) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788191944845393964) (lf 7748380190965030502422) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608667668) (lf 9150566931048665137180) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1089990970819895442) (lf 738667307118788620) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1684412239320891446) (lf 909818395200110628) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120409073901723) (lf 1134990677303123992) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 88519813005320) (lf 16845889723) (lf 16845889723)) (node (lf 16711884953) (lf 891790796242714638) (lf 16711884953) (lf 16711884953)) (node (lf 139104664527037) (lf 8560235114981610897478) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1324083581899038754) (lf 981886979388424227) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 680003) (lf 1044923634571608090) (lf 680003) (lf 680003)) (node (lf 14966972575) (lf 891795194289242132) (lf 14966972575) (lf 14966972575)) (lf 3277083)))) (node (node (node (node (lf 9597689991) (lf 3309863) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 981902372551442467) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118210990497927) (lf 111063963279430) (lf 118210990497927) (lf 118210990497927)) (node (lf 876579) (lf 1107975676205760532) (lf 876579) (lf 876579))) (node (node (lf 43431850270731) (lf 3539291) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819226767) (lf 6715326497336932417564) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 909818393321062408) (lf 114912858267791) (lf 114912858267791)) (node (lf 131956832059566) (lf 9224480004834669281302) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 118209782161559) (lf 684626312694005776) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639127) (lf 7822257243650597011486) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 9076491715581447454732) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 8560235096289913225252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302559) (lf 756691603313459230) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 891801246301208588) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 8707556835206096961550) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 1126027463748436072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188972293469110281) (lf 3424565) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 6789194545579406164104) (lf 7895891089861657165840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 1126029660020228204) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 115462277578772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 3211625) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703057) (lf 8855211860285916020764) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 1098989368880562184) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 9076545766473557393434) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107210772) (lf 963849490866135056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655833) (lf 8043618178033072422952) (lf 3825655833) (lf 3825655833)) (node (lf 122609976533143) (lf 9002758782482003574796) (lf 122609976533143) (lf 122609976533143)) (node (lf 67627146502203) (lf 9224263840848648126502) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8191210140627843104910) (lf 1080956277062393896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564859) (lf 1062938032275816462) (lf 1564859) (lf 1564859)) (node (lf 8389369933) (lf 8707610878401625505806) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 9076897092324469669996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379454313395251101828) (lf 3211591) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532865974057410596) (lf 7822230214356251344912) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14631420107) (lf 7748272096877392019464) (lf 14631420107) (lf 14631420107)) (node (lf 1117024664621220008) (lf 9002704744784033169430) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 97316511015049) (lf 3539313) (lf 97316511015049) (lf 97316511015049)) (node (lf 12550856851) (lf 8043618171436002656284) (lf 12550856851) (lf 12550856851)) (node (lf 1522263958689046594) (lf 639588114242846732) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 8707809043382299934746) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738724379) (lf 783709902542848024) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 9150566947541339553850) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 8707809035685718540300) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019293) (lf 9003074048749571244070) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1315075283132653602) (lf 918829986596020270) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1564861) (lf 111061480161302) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 8560235084195285319694) (lf 6376087583) (lf 6376087583)) (lf 3211543))) (node (node (node (lf 9887797121270329483274) (lf 3539279) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1433647) (lf 8043492068447412797464) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 6125012661583527231496) (lf 14027432077) (lf 14027432077)) (node (lf 139104127393965) (lf 9224119716864478986262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622757) (lf 7379454321087469649950) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 945832893064839180) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775538359) (lf 9002758795676143108132) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 981886983818403986) (lf 774704902311346204) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2056379) (lf 747686057956655112) (lf 2056379) (lf 2056379)) (node (lf 67626341195803) (lf 1107963581577723918) (lf 67626341195803) (lf 67626341195803)) (node (lf 1139548160517701820) (lf 8707908146763358076998) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 127005338443943) (lf 1080973869248479299) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295867525) (lf 1125988427864424474) (lf 14295867525) (lf 14295867525)) (node (lf 761945) (lf 1107967979624251412) (lf 761945) (lf 761945)) (lf 3473693))))) (node (node (node (node (node (lf 141841429446666) (lf 3522847) (lf 141841429446666) (lf 141841429446666)) (node (lf 1035927981128999046) (lf 1080976068271767619) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14228750468) (lf 111061681578020) (lf 14228750468) (lf 14228750468)) (node (lf 1827033) (lf 111061009383444) (lf 1827033) (lf 1827033))) (node (node (lf 112710479126669) (lf 3293523) (lf 112710479126669) (lf 112710479126669)) (node (lf 1360113478899384334) (lf 7600842268271616311320) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 8707854109071898132620) (lf 8707556831907562078216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138554371571884) (lf 1044946174291542038) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1243039680132513813) (lf 3244411) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 134702591025317) (lf 6862972508620426952734) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 6124994649384040972300) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 8560181053094384680996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069845) (lf 900805692213452828) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 945844441561317384) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 7748308128972945932302) (lf 138003542139091) (lf 138003542139091)) (node (lf 137455464071358) (lf 9224434995226674561094) (lf 137455464071358) (lf 137455464071358)))) (node (node (node (lf 11208351879) (lf 3506473) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 1117012562409111619) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035941177416278150) (lf 1107994370789785670) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577798375) (lf 1044926379994693652) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 3473761) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819226767) (lf 7822131141761518780444) (lf 12819226767) (lf 12819226767)) (node (lf 13893197967) (lf 9224119709167897591816) (lf 13893197967) (lf 13893197967)) (node (lf 111225898279994892218925104) (lf 8560027925209495666714) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6715326495144419672198) (lf 756683906732064784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292311) (lf 9297996769550045495326) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415315) (lf 7748371178268217606156) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 9003074047650059616292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 52228882915343) (lf 981871586225446942) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 1125988426924900364) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 909817294212071438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1126034060818202740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499207) (lf 3391803) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 6862891436130552741904) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 7305541231908302716936) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 137452510461972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927837191354310790) (lf 3539307) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879686313) (lf 6862999529118679597084) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 9002956938666584981512) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 8707755000186771390490) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 1080943082922860560) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825541145) (lf 8043618184630142189620) (lf 3825541145) (lf 3825541145)) (node (lf 9076770979996205891734) (lf 8560181039900245147660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067229403) (lf 1107996570148585510) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 270361) (lf 900814488306475052) (lf 270361) (lf 270361)) (node (lf 1564847) (lf 88521021014036) (lf 1564847) (lf 1564847)) (node (lf 16980353243) (lf 7748524301755060109326) (lf 16980353243) (lf 16980353243)) (lf 3293455))) (node (node (node (lf 1812045835) (lf 3424585) (lf 1812045835) (lf 1812045835)) (node (lf 15906250925) (lf 9150548910053085855760) (lf 15906250925) (lf 15906250925)) (node (lf 12249124504285802504204) (lf 675614712372822024) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68726792478765) (lf 7748371183765775745046) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674638256168252850316) (lf 3342709) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133053390700724) (lf 8043681221830785957916) (lf 133053390700724) (lf 133053390700724)) (node (lf 118211795902611) (lf 8559928838321111941132) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863540) (lf 9003056027753991962650) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10404368998033204142090) (lf 927825091357073432) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1414164371881811994) (lf 88520216551438) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711885015) (lf 9003074034455920082956) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 9224480013630762303526) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 98967590600869) (lf 1135002771931029550) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548465) (lf 1107974029086474262) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 9224416950041839468558) (lf 14967070927) (lf 14967070927)) (lf 3408153)))) (node (node (node (node (lf 9798992004) (lf 3260709) (lf 9798992004) (lf 9798992004)) (node (lf 22542605918217) (lf 981897974504865827) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468216364308684866) (lf 111061815795750) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1810641) (lf 1107970178647539732) (lf 1810641) (lf 1810641))) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 7822320290746845429784) (lf 11879702695) (lf 11879702695)) (node (lf 1504246261309030414) (lf 909817293809418248) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 1974479) (lf 1126010967584358422) (lf 1974479) (lf 1974479))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161687) (lf 7822230222052832739358) (lf 65425170161687) (lf 65425170161687)) (node (lf 16443449557) (lf 6051225687487578062860) (lf 16443449557) (lf 16443449557)) (node (lf 9150697582724241866934) (lf 9224263839749136498724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 963856087935901724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 1125988426656464904) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 9224047654872394416142) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 1062964974337228882) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3522861) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 1135039055815114787) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 115462277963858) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892551) (lf 1125991174495322132) (lf 1892551) (lf 1892551))) (node (node (lf 9961593097067841052682) (lf 3162467) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288719377) (lf 9150296715071022415900) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 8707754990291166740488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856721) (lf 9224110711864247484442) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551489900678) (lf 810727102260609040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16577388695) (lf 8043708244528061857822) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631495) (lf 9076536751577721241612) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933528) (lf 9224480012531250675748) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 87421577519247) (lf 774711499381112872) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 738678859104550926) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 9002749776382260445198) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 9003074072938827055186) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92918464454789) (lf 3408193) (lf 92918464454789) (lf 92918464454789)) (node (lf 1425580) (lf 6198817656675055681552) (lf 1425580) (lf 1425580)) (node (lf 14564270217) (lf 8707493781512778776584) (lf 14564270217) (lf 14564270217)) (node (lf 136905372803241) (lf 1126015363751493652) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175837705) (lf 3285391) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174686377) (lf 6863008536317934354460) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 9224416946743304585224) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 945866982757646362) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576584) (lf 1134986279256612880) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639145) (lf 9150539922645040398388) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 945866981818122252) (lf 5973401685) (lf 5973401685)) (node (lf 16846315707) (lf 9002956955159259398182) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319065) (lf 954857684640227372) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 115459526115348) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 9224263827654508593166) (lf 14832803997) (lf 14832803997)) (lf 3522833))) (node (node (node (lf 42333143932939) (lf 3391821) (lf 42333143932939) (lf 42333143932939)) (node (lf 12684992653) (lf 7379400274593406222360) (lf 12684992653) (lf 12684992653)) (node (lf 14832738507) (lf 111059801374728) (lf 14832738507) (lf 14832738507)) (node (lf 68726792233005) (lf 9224110709665224228886) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237139) (lf 3277175) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 8043735265026314502172) (lf 1482805) (lf 1482805)) (node (lf 1089990970954121427) (lf 9224011624975863758860) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440148023) (lf 9076861018447473901594) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407060603027) (lf 981868287690825752) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107355) (lf 137449759055994) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 693632409685622798) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180253) (lf 1098989373041311814) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1368103) (lf 981884780365135907) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 891801247240732698) (lf 1450145) (lf 1450145)) (node (lf 1827031) (lf 693636807732150292) (lf 1827031) (lf 1827031)) (lf 3522841)))) (node (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 1080980466318344259) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127007486189767) (lf 1107976778603741222) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 111061680554004) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453732493) (lf 3359067) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 6346391615862070296604) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 9076536749378697986056) (lf 14027448523) (lf 14027448523)) (node (lf 1892527) (lf 9224416954439885979670) (lf 1892527) (lf 1892527))) (node (node (lf 1252047979033116695) (lf 3539325) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11437512784544570728470) (lf 7379535385880762466334) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003847) (lf 7748326142271943819276) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393785) (lf 1098989370759610404) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 990895282853224602) (lf 1080949679992627228) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107381) (lf 725164211797442572) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 909811796653850638) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 1062977068965134440) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3457327) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 5829855753602429288464) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532535098123534344) (lf 1108000967859552338) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15503777959) (lf 1062958370958917652) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198713999) (lf 3309923) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703085) (lf 8043537106642709839900) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 945866981549686792) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 8560036932408750424090) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 900799095143686160) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 9150566932148176764958) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7748380185467472363532) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 8707755006783841157158) (lf 2056315) (lf 2056315))) (node (node (lf 7010483411371519295630) (lf 927833887450095656) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325111) (lf 111061480095758) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 909818393723715598) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9003074085033454960744) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723173) (lf 6862945479326081286160) (lf 59927477723173) (lf 59927477723173)) (node (lf 119860593524939) (lf 6124958618387998687240) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117024664621465768) (lf 909811797190721558) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 82209907429036952849055752) (lf 3457393) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550840467) (lf 7600896313666168111132) (lf 12550840467) (lf 12550840467)) (node (lf 16174948497) (lf 9076897037348888281096) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 1107996569343279130) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 32437673631771) (lf 711652308504789016) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 8043708259921224646714) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 1107996568403755020) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 9003056034351061729318) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1351717) (lf 1116987273641484332) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 738678859641421846) (lf 466993) (lf 466993)) (node (lf 9298154428528259072156) (lf 1098989369283215374) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293461))) (node (node (node (lf 42334217805837) (lf 3359055) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 6862900447727854010392) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 1125974681820758024) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 8707610882799672016918) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1728659) (lf 3408249) (lf 1728659) (lf 1728659)) (node (lf 11363716799950966136868) (lf 9298140883638609985564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970954113170) (lf 747674506507747340) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 205616661053494) (lf 7748380198661611896868) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 837756402579759250) (lf 711654505380560924) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 725162012505718792) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 111060204027918) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703836) (lf 8707809067571555745862) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1324087979945549858) (lf 981886979388497978) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14295867593) (lf 1062938033081122842) (lf 14295867593) (lf 14295867593)) (node (lf 1826975) (lf 111060740915220) (lf 1826975) (lf 1826975)) (lf 3293467)))) (node (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 1117010363385823299) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023109831) (lf 111063963017286) (lf 127008023109831) (lf 127008023109831)) (node (lf 194620672196642) (lf 1125990074983677972) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564847) (lf 6862900449926877265948) (lf 1564847) (lf 1564847)) (node (lf 13893198023) (lf 7748380183268449107976) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 6125057707475405668378) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 702640709056036880) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577405111) (lf 7896044219945569435678) (lf 16577405111) (lf 16577405111)) (node (lf 103367511432038939215151174) (lf 9224065668171392303116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 8707809048879858073636) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 17044242358287) (lf 783713201077731358) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 111061480079372) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 9076491716680959082510) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 1099008065007419500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989885655154697) (lf 3359031) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8560118009301034123428) (lf 8043465042451602014224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 5239505895649074839560) (lf 14564270279) (lf 14564270279)) (node (lf 62129453998121) (lf 127556905664532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 783713206245908614) (lf 3260777) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702701) (lf 9297933718055750565916) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1107996568135319560) (lf 7583965257) (lf 7583965257)) (node (lf 2023667) (lf 9224119719063502241818) (lf 2023667) (lf 2023667))) (node (node (lf 84628054252200188107210760) (lf 963849490866397200) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639543) (lf 7600959370658021179432) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 9076545758776975998988) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946297033705294348346) (lf 945866983562952742) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 8191210140627843072142) (lf 1116985074618007587) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 1098966829294845966) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 9002758783581515202574) (lf 6241755165) (lf 6241755165)) (lf 3326221))) (node (node (node (lf 7379454317793297612932) (lf 3227975) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068532865974057410572) (lf 8043618164838932889616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 8559928836122088685576) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 9224065673668950442006) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059465) (lf 3178869) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308986039) (lf 8855274910680699322396) (lf 16308986039) (lf 16308986039)) (node (lf 1522266157712302146) (lf 6124958620587021942796) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 9002956948562189631514) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50029859659787) (lf 810731500307120152) (lf 50029859659787) (lf 50029859659787)) (node (lf 16711622809) (lf 9298140900131284402234) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 9076743917160580661260) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 9076861025044543668262) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1315079681179164706) (lf 954858784151855150) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1564857) (lf 945844442500841494) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 8707809036785230168078) (lf 6376054863) (lf 6376054863)) (lf 3277079))) (node (node (node (lf 9887797121271134789642) (lf 3162451) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 26941189316623) (lf 6715371531134182948888) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 7305604282303086018568) (lf 15906611405) (lf 15906611405)) (node (lf 138554573168844) (lf 909835986446893078) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 16443187381) (lf 7895963155152276619294) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731860) (lf 1044912086343385100) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130791) (lf 9076545771971115532324) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983952621714) (lf 783712101566103580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 891801246032773128) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 1125977980355641358) (lf 67626072694811) (lf 67626072694811)) (node (lf 1139544861982818492) (lf 9003056051943247773766) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 127005875364007) (lf 1117002666804314179) (lf 127005875364007) (lf 127005875364007)) (node (lf 14228750536) (lf 747687700647411745) (lf 14228750536) (lf 14228750536)) (node (lf 761937) (lf 1125982378402168852) (lf 761937) (lf 761937)) (lf 3490077))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1117004865827602499) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 1044925284308811812) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 945840589646282772) (lf 1827025) (lf 1827025))) (node (node (lf 112711552868493) (lf 3342675) (lf 112711552868493) (lf 112711552868493)) (node (lf 1360121175547961358) (lf 7822230218754297856024) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1695823) (lf 9002704737087451774984) (lf 1695823) (lf 1695823)) (node (lf 1974503) (lf 1062960572801056790) (lf 1974503) (lf 1974503))) (node (node (lf 1237015) (lf 3277179) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925860) (lf 7895990176750040891422) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 7305586270103599759372) (lf 14832804051) (lf 14832804051)) (node (lf 16577880247) (lf 8707755005684329529380) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537051025421) (lf 918820090991370268) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 1044923633363648520) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 8707538820807587446798) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 9224471024023693590598) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 1135026961187029027) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575462789254) (lf 1126008769299300422) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257863) (lf 1062940778772611092) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863536651) (lf 3490145) (lf 43433863536651) (lf 43433863536651)) (node (lf 1450033) (lf 7895918118056491204636) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 909835985507368968) (lf 14966972615) (lf 14966972615)) (node (lf 16175177961) (lf 8707601877799440515098) (lf 16175177961) (lf 16175177961))) (node (node (lf 7895918115861830975622) (lf 774698305241579536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16577454263) (lf 8043681222930297585694) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748119) (lf 8560027917512914272268) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 9076861023945032040484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52231030431771) (lf 981871586225709086) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091037) (lf 88520215658510) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 7748371179367729233934) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 1126035160329830518) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550791341) (lf 7379400270195359711248) (lf 12550791341) (lf 12550791341)) (node (lf 15638077641) (lf 909804099669688328) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915945) (lf 1044950569250865172) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 7822230220953321111580) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9224317867551502254088) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 9002902905366661087258) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 828750302635278472) (lf 1116971880478433296) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 7822320306140008218676) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 8707754992490189996044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067229371) (lf 1126010968658100262) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270353) (lf 918828887084204067) (lf 270353) (lf 270353)) (node (lf 1564831) (lf 90170758299668) (lf 1564831) (lf 1564831)) (node (lf 14832853149) (lf 8560181040999756775438) (lf 14832853149) (lf 14832853149)) (lf 3440913))) (node (node (node (lf 1812062219) (lf 3457353) (lf 1812062219) (lf 1812062219)) (node (lf 12684992677) (lf 5829873772398985314328) (lf 12684992677) (lf 12684992677)) (node (lf 14027432139) (lf 693629111150739464) (lf 14027432139) (lf 14027432139)) (node (lf 68727060930637) (lf 8707601875600417259542) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252850312) (lf 3162487) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133053122248850) (lf 8043699236229295472668) (lf 133053122248850) (lf 133053122248850)) (node (lf 120410819158163) (lf 8707502790911056789516) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004367540) (lf 9076843004048964386842) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 85232590957989897477251082) (lf 954846689523949592) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414197357364871227) (lf 10805583892) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384921) (lf 9076861010750892507148) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 945866985710436422) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 94569275629700) (lf 981883680853491747) (lf 94569275629700) (lf 94569275629700)) (node (lf 1548449) (lf 1125988427595989014) (lf 1548449) (lf 1548449)) (node (lf 1827035) (lf 9003074035555431710734) (lf 1827035) (lf 1827035)) (lf 3424537)))) (node (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 1117005965339246659) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468220762355195970) (lf 945847192018108454) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810593) (lf 1125984577425457172) (lf 1810593) (lf 1810593))) (node (node (lf 774704907479523460) (lf 3424599) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702671) (lf 7896134288639582126104) (lf 11879702671) (lf 11879702671)) (node (lf 1504253957957607438) (lf 7748371176069194350600) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1974447) (lf 8560235088593331830806) (lf 1974447) (lf 1974447))) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 8043591150937750011934) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 6125012663782550487052) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 945866983428735012) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 963856087936163868) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 725157614727577612) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 6051225688587089690638) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 1098993771356258386) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 1135039055815114819) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 127556906131560) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892519) (lf 111063962533908) (lf 1892519) (lf 1892519))) (node (node (lf 9961593105863934074890) (lf 3195235) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703087) (lf 9297870667660967264284) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 9002902895471056437256) (lf 1712209) (lf 1712209)) (node (lf 1085497268139327664) (lf 7305658335394219212826) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7896026205551422750854) (lf 819734300642795536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 9298113863140357341214) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068499) (lf 9224110704167666089996) (lf 135804653068499) (lf 135804653068499)) (node (lf 1121531563521802424) (lf 909835987520634918) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 122606218076311) (lf 783718698635870248) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309039) (lf 747686058359308302) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 9076536752677232869390) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 9076897078030818508882) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499205) (lf 3440961) (lf 110510650499205) (lf 110510650499205)) (node (lf 1523884) (lf 6862900443329807499280) (lf 1523884) (lf 1523884)) (node (lf 15638012041) (lf 9224002615577585745928) (lf 15638012041) (lf 15638012041)) (node (lf 132506789159081) (lf 6051225692985136201750) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82208726765350394861289480) (lf 3375473) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 8043600157037493141532) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 9003074032256896827400) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768852) (lf 1044946174559977498) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 972878685320454280) (lf 702645107102547992) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416639129) (lf 8043618185729653817398) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 1044946173620453388) (lf 5973401673) (lf 5973401673)) (node (lf 16846119099) (lf 9076743931454231822374) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319057) (lf 981879282806915107) (lf 1319057) (lf 1319057)) (node (lf 1056831) (lf 135250735710228) (lf 1056831) (lf 1056831)) (node (lf 16980353229) (lf 945866981952339982) (lf 16980353229) (lf 16980353229)) (lf 3178773))) (node (node (node (lf 24740957921293) (lf 3440973) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906349229) (lf 8043483061248158040088) (lf 15906349229) (lf 15906349229)) (node (lf 15906480331) (lf 945830694041583624) (lf 15906480331) (lf 15906480331)) (node (lf 13429788193594314407980) (lf 7305658333195195957270) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161207443) (lf 3309943) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 8043744272225569259548) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380739747986) (lf 675616911396077580) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 205616728432726) (lf 9076897047244492931098) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 120409073885339) (lf 1080947480969371672) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845873339) (lf 725156514947497992) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 738668406630416398) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180221) (lf 1107996572296069190) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 30239724216359) (lf 1135007169977540662) (lf 30239724216359) (lf 30239724216359)) (node (lf 855787295642878112) (lf 111061480194074) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967038111) (lf 738672804676943892) (lf 14967038111) (lf 14967038111)) (lf 3195163)))) (node (node (node (node (lf 1155205) (lf 3227943) (lf 1155205) (lf 1155205)) (node (lf 89464347826477860678582308) (lf 1117009263874179139) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 113812943986823) (lf 1125991177113255974) (lf 113812943986823) (lf 113812943986823)) (node (lf 999920078052524192) (lf 1044925280483049492) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 918828892453707908) (lf 3440987) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419407) (lf 6420178592157042720796) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 9224110701968642834440) (lf 114912858300559) (lf 114912858300559)) (node (lf 15503843503) (lf 9076861016248450646038) (lf 15503843503) (lf 15503843503))) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503480342) (lf 7527109338470707314718) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 47834326425623) (lf 8559982881516640485388) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 1107996570014367780) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117414157133615939724) (lf 1116978477548462108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 738678858970333196) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 7748326143371455447054) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 1099005865984163944) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3506479) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 6862873421732043227152) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 1126027460996972648) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1107994367903711252) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288670225) (lf 6862963500321660567580) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1044946173352017928) (lf 5436465169) (lf 5436465169)) (node (lf 2007283) (lf 8707610884998695272474) (lf 2007283) (lf 2007283))) (node (node (lf 48929945329673) (lf 918813493921603600) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 9298140884738121613342) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 8560036924712169029644) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732002907) (lf 9002902911963730853926) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8191075032088930599054) (lf 963862685005930536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 945844441963970574) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 7748380186566983991310) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 9076861061328427384936) (lf 3244301) (lf 3244301)))) (node (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 7379454313390888255504) (lf 59926403915789) (lf 59926403915789)) (node (lf 13826097355) (lf 7305550239107557474312) (lf 13826097355) (lf 13826097355)) (node (lf 1080992019110232232) (lf 7748326147769501958166) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308986037) (lf 7822257242551085383708) (lf 16308986037) (lf 16308986037)) (node (lf 1728595) (lf 9224470989938833129480) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 1126010967852793882) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029859676187) (lf 756688304778575896) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 8043735281518988918842) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 1126010966913269772) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084829) (lf 9076843010646034153510) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 29140078370853) (lf 1135001672419213347) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056817) (lf 747686058896179222) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 1107996568537972750) (lf 6376087639) (lf 6376087639)) (lf 3326229))) (node (node (node (lf 9887652997286160605194) (lf 3457359) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130303739076749) (lf 7600770210677578252312) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 7305586267904576503816) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 9002758787979561713686) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741415444) (lf 6715371534432717832222) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1744981) (lf 891789696731086860) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 8560036937906308562980) (lf 16712130803) (lf 16712130803))) (node (node (lf 981871590655615122) (lf 711654507528044572) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845889723) (lf 725164211529007112) (lf 16845889723) (lf 16845889723)) (node (lf 51133398278171) (lf 1044913185855012878) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054703804) (lf 9002956972751445442630) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1324087980348203042) (lf 954873077803057219) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 13758963845) (lf 1098966830100152346) (lf 13758963845) (lf 13758963845)) (node (lf 778333) (lf 945838390622994452) (lf 778333) (lf 778333)) (lf 3391773)))) (node (node (node (node (lf 11208302727) (lf 3375401) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 1135024762163740739) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393151111) (lf 945864778902454305) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 891803990382395412) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3375457) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433743) (lf 7379409283991684235292) (lf 1433743) (lf 1433743)) (node (lf 113813078204559) (lf 8707610875103090622472) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 7305649328194964455450) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532423) (lf 702640711203520528) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 8043618172535514284062) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 6125057699778824273932) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955257345633878072) (lf 9076743930354720194596) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696870935) (lf 927828389891956766) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058205) (lf 945844441829752844) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 9224065669270903930894) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 1108015264262176876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728896521) (lf 3424567) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560081976655523119240) (lf 5829873768000938803216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15638012103) (lf 5682227753418909384712) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 129755928952852) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394321764486) (lf 3309929) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702697) (lf 6715398554930970476572) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 1126010966644834312) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 909835986715328538) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107194376) (lf 981863889644052496) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825639465) (lf 8043618180232095678508) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 9224119711366920847372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702428286225432634) (lf 1044946175365283878) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 1318945) (lf 1116985074618228776) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 1107974028549603342) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 9076545759876487626766) (lf 8389369885) (lf 8389369885)) (lf 3162383))) (node (node (node (lf 7379454317793767399558) (lf 3260743) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90673421238059478307602444) (lf 7600959357463881646096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1495254456089575501) (lf 8707502788712033533960) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 199019792793707) (lf 6125057705276382412822) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 114908697043081) (lf 3195253) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308953235) (lf 9150422815860589019164) (lf 16308953235) (lf 16308953235)) (node (lf 1522266157846519874) (lf 7305550241306580729868) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 9076743924857162055706) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738740763) (lf 837753098071392280) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 9150548940839411433544) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 9224317869750525509644) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 68727329366077) (lf 9224434977634488516646) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1315079681447600162) (lf 981880382318559267) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1564849) (lf 1044923634303172630) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 9002956941965119864846) (lf 6376054815) (lf 6376054815)) (lf 3293463))) (node (node (node (lf 95117487743109) (lf 3195219) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637770711055) (lf 6862945483724127797272) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738445) (lf 909811796251197448) (lf 14832738445) (lf 14832738445)) (node (lf 138554573168812) (lf 7748524306153106620438) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1243022086335823893) (lf 3539321) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058213) (lf 8043537107742221467678) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632852) (lf 1062926485121302540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 9224119724561060380708) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 810733699330375708) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 111059801481224) (lf 16845856923) (lf 16845856923)) (node (lf 12765570287955625000986) (lf 6124994650483552600078) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2056439) (lf 9224416980828165046342) (lf 2056439) (lf 2056439))) (node (node (lf 819750800968704134) (lf 1135017065582231619) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 116561924391044) (lf 747687708901818404) (lf 116561924391044) (lf 116561924391044)) (node (lf 1056857) (lf 738675003700232212) (lf 1056857) (lf 1056857)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p36107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168a891c37f04a110367e3840c8f8b22743e2480783a2201a890c51b0821447e170862080c3019c0305005803e4012594c7110de52986594809f14c144762cc845a91db233447641df83a2077a483c8cd120d446e05080a914a1423e1f8840c80ff01fc13c480783be18748478806a23300640f3500f87e2403c7df41f787e2074c0fb511781d606b40be4fc987e23f227f6cfed03e9445600890a6a03f008c0d680c4916f22dc30e4869803640123e1c01708011e4e0e9901e8163027c0508b0880c3067405880050f261f0a02fc061000e017a3f6c1c301f20d1409f4437827e10dc43487eca22700d4159806f21851b5e36b8620a2230e8c0cc510f8f160ae431e86a4829b0b1c0724047808e0532886c4d5059e039a885c3a70ef52a162618a84a213132c2e186168d471e2c3515107855e1a82370c6e1220b172c3bc510386ae1b74397419983960662880c6bd21ff03d427a50fd87261d8a87dc6b921b142de00990b6a1f3046c1a790eea1ef180c3038484a1eb158c2f584c50c2d43ce01180bca177180485d81aaa1e3070c1c7806f031d4046002901102c51f261a4855d0c021f2409d50ef8ace052a853c01d214d43b6011909e903b20740fa50eb852e0942874c3470435439e238809090d3215c43447cb91521f2a872c2bb09820342871c4e5001943863138838a1bf16bc23050dd801e003286dc6b121b3189431050d78c92188286ac535024d434e009844108011ff645487fc900b1adc81b47a78f4e2012815d02b0d494346220805aa19f03c40bd50cd86f6168a865c5a308b143262528456a18f07142df80f72179208e46b88228fef07143fb47e791f21f9a862c84f07b10b6616c81eaa187071409f80d521831f9c47c87c6907b245c41e47eb91521faa85fc11b207542f61c9818ea12f1b2484b50bb9002227a85cc6010f931f9c47c88a28f471e8c3e44801922e20023fbc13f0fee063a474c90311d142de2278400a16b03d400647cd8f4e1f3241cc6b70c411e7e078800c85eb1e7c41c82f4915b22b430e47f78fee24343f248d58f462352469c0f106f20baa433c8d710cd1e8646987a110ca10e2859c015001942c600c800ca15f219447c88d2a15b00447e550ab83aa0c1a413c7a7104d42a6009823703cd429e076800ca14b03b480c50a381d64062850c02b0019427e075800ca13b00b431a909b8532081a84cc2bb09821a9284bc38d0ec9242e486890aa12b1b0c310509383c20c1a848c7a70fd9423e48088aca11b0de4171508b8d820df407882eaa11318b42145087835a05da806c03f10261ea648087a883ef3fb40fb481d903a403420750858a6a10a2841c02b08514206079800ca0ff0bc40ef507d8be2185a83dc64d0e6541e616281e1047541de83b838707062af283bcab707222b822a8c5510f120cf41d786ed07b21c74453884e832b072c0ca506f8396171c8375075877a07e482d5073a0c21682539c0a1013e29ca838c6b30c4141be2f28616a0db15a4288506b898a1794831905d0c2e114c834c5690809419e26886aea0cb18241f750638b82170c2024a8588a612b253bca77013a2a12426c84d07b14176262905d0c2d418627784f10d7e169282fc1e10489417621e84aca0b70ccc82cc6bd05d123de3d388aa914f1e8447b4829921a20a2179c3a905e5222648688888f4b1e944538600a0af0e442dd866d04be11944158873915221ca82ac4530b411f6e48187da85e70e0419b83d905e620e4486884ca0a715bc398505182d6220644087f191d61fc2827c6510e652e5e5cb83eea09b1944371483b91f220ea825c6b90c4141263148620a08f0e7416283ee828f07340a341b5839206d2822c5cf0ef9410e0e481cd14e13fe67fc87daa08318bc310503f8d82188281ec1cd0ae2053281dc1cd029940e60e483b9036920567fc8814a06f18b431050358c56188240bc817206723ac3e14843922e210a818c37b04a140be48687f6a05b1e2c351902b87b2235446b8850920b23ac4825029887e1082813c269011d409635e8620911b245c44650238d7a1c32810c8cf10eb245c43a48c79202231a80fcfed03e522be457861ca03b18ac386501b90321f7646687dca033007480250178afa3ffa430c89d10c1405600d80bea0273f7440950118f261fc23cec79d1039403e40e8411201b1e7443147918f220fc442d84109ffb0fcc7fe47c192061f02805c1d31f8d4026430889d1035401e00984008f2b1e540025005802600327ffc3f31ffd400e00d900181de00327ffc5151ffb104426f8ffb90b63fe6481887e8f1b1e3400248118f3a20427fbc01708e2101226ec3f309b93fd60328fcc9f9f00147e781de8f9f24043e74ff38412079a0b4c065030205a27f8c01d0019221644e88849167187426e88b3110723344414fef887e194a7f6c61d102a240c4574feb88de19f27f4c20f03e93f9e00b800c9fcb012c1214fe3830204127f0c50b0dc53f7e459861c9fbb240440347b392021eca3c9c8eb0f253f6e06b801b01813f66013800c9faf1e4c0024fd581ea0baa7e2cfc510291e6630e88b50f2f1e643cb80049fa703b47e8c02300193f3e40389010f193f360c0807c9f97006c0064fc988223f1e42d8fc58f221e3e3c780049f87240c42d48b1916218727e0c90310293efe0e981f69f7b12f415c863d0d45) (ReplayFast.packedGroup 6 0x8124dec9bd2425492613d824c93d31c444f4524781e20de40be524580364202921c01f001949062cc8458a47f11c422b475f8ebe215291ec02d084d48ee134801503cd48c60089230a4731afc310523787fa48d600b8484918f231c33948bb804222ea919c20f03e548c611081e6a45f0bc40ee500f890e403a809c20f03b6404c0f9522d8f3a2302915c30924530bb417350dd80424372913c007084d48968a98410a2d345a422d46ef8e221bba911c861211d48860338796a43f0084213521d84e2093290dc1d3116144f6031913ca12f018c84b521983b6485e40492159f8207d2909c8af242322ac3214fc59f8a07d2907c7b110c548361109208a41711dc22b5209803e080a903c3510e6148162e085a4a40700642005201805a081a8ffc3c3037547f602a8359029d47ee35f859b01e613ca8fcc0c5017e47de16080e8a3eb221426f51f397be0fba8f8c567029d47be28c84daa3db0c3c0fa51eb8c4618828f4c59b01e6465a8f3c5f3037547960dc80c4a3c70e748f0c2bd07dd477e3168424973f2e7c1f751dd97e20fba424c7110c85211e42488468da31c4436851db83ce08240f951d98032470c166840123af133435751d58ada052a8e9c8ed1031472631491c8a3a31a7432051cf861207d28c5c5192315473628a840ea397131c21251c98446080a8e3c3530485471618182e6a387006483382cd0592079a8e0c2cf018146fe11a91bd860a07a28ddc02d004e36828bec44f22f946e624c9184a36f0d4439751b581ea0ba28d9c4f309da0024289913aa363144c20751af8a16100a8d6c21103e946ae21f8400a353142c20251a786b61cba8d2c43910ce227a8ccd19909e5468e2b18546a34316142c78616918f231c456519f9fba46028cec50b233713c48ccc0090809465e35f84f4a32b10ac1fe519390c2103a8c8c4f909b5463e009805aa31b00b48b9518b861e04528c4c0130882100a8c3c34910a9461621d8424a307189c21f8424a30308340ed517f89ee220c26d517d8026100a8bdc4c3080145ce3139172a2f30c3c7df517790060f628bac90311dd21de43b889ea2e710fc213517189ee10128b7c01722db100c20085610b92185a8b5c5650e5d45a62ba84dea2cf10ac27b8402a2cb08343c9514d885645342015161885e103a7f9c01904a63fcc8b0516386120824102516188ba19ac200842b0c81457e176915d8e221b4a8adc9030c39456620084050856455e27b9155881e454e7fd84daa2a304cc08987dd0f29453e3a98672a29b13dc26d514b860a087c0f45149899e039a8a3c7410c4145162e983a7033123d647a890b0ec1450e3178293043a080a8a0c47f080944fe1df81bca27b032403d513b880610ac207511385da1b9a883c5150a32398287ec21303b54346442880ea17b0a8c101509781923f5c3db807aa0eb23a4379504791aa1a8253bc019080929ce1f98004922f1b041be890d81e20ba2481c88509b5240600c81ea91f31104010805891d71b0407682ea91c300ac84f48dd8d42235e46a889e886f156c21b48cd897e444a3e4c1c50f9123261a69074918b29cc53b47ed8ab21fb2461c78b220d011e1ac80469177004c86848a98f0e43f244ec789212d21e60e190bc90af0d4c823471f8f121c7a38ec7890e3906360e1818c831f070c0c740cf838e033a38dc7890e35076e0e881da88170fc4205440f87e2103a0eec1d103b907660e881d881ab071c06a40d1838e0342352c78b0d4904fe0e2813e8277071409d4139838a04e209ec1c502791d863c387608ecb1e1c3b247638f0e1d8a350c78b0d4120b642b882c8fff215c3ff4849915221e2401c8a91005001642480048fc321243f047d790921f5a3dec8490f791ec642487b08feb22743fa47df913a1f7a3eac89d0fa91eee44e87ba8f5f22743d748a191ae228243bc8d710ed21c646b8870906b235c41a488f91f2223a445c8f91115219647c8864907f23e441f486d921a21b2422c90d1089225648b88949173233447047f3919a1fca3e9c8cd0fa522d647588c88f6f23ac3db455f9206157a455c90311751eae48187aa914b240446e48a3920222e232fc8c50cbd2286461865e8c3b22d430e46019156180244fc8a50c01224e451860090a722843004851913e18022afc8930abd0f6642983d88f3721441ec40058f36001226dc3f309b5137e1f984de835307040d440d3838e034a0fac1d303e907c60e981f083e7074c0f9441187e210420d5c1c10355443e25e910e811302248884a858bca2a120a6c1cf0299439e00b90e6a1df0734877510d8032100a872c1c721c942663c59098a0ff074483f50858056421283cc35320f1409e00a902681d3073c07440e3839e038a070c1cf01c1039e0e780e681cb073c07241938396064a0c8c1cb0321065e0e58196837b07240de41b9839206e27dec78b1f79053e0e6814e829307340a4414b839a052a0dbc1c9036d06ee0e481baa1f3073c88648f7839a43e2427c3d9109e208647c882090ab0f6430088f710a9212e42583d8a2730f6442b8854a26f06b405f51358c5a12ac01384289fd3074c7f4512f87e244ba417c917105d44ce2388278a2633f0c404512f83a62072892d12504a1216e1af8253049d1fbe0b5885b12061fba896c37904a144ae22d8173018944a60098450a24f09c4127512586f2)) (q (ReplayFast.packedGroup 6 0x4c7c90185c92219472e83391cb0d5d4d0e319904aa6831594396533f8f5200fa197c029065e081a4a5c51709b5251e26980e69287174c0ca493b84ee024a499c34b23c524be134824e92530f1c2fa81ba923b17143bd4551928624a4497891d1266252c4a3893b055e070c1c986390aa14cf63bd86e8a39309848e4533b852a0fba8e4c2670c52088c12391c90402001c1da81e906960fba98cc26926314ce61358680a6334c641265337858202d407253358d6240d2999c5e70e9e1e12998c3c5265f0eec128532d8ade15ac886532b80324c3a994c8950afd4c9e1e08784a64b17c41dd8784a6074c0c22b532385861aba990c5e30c2e158c2b0910ca63f43d42f5910d0ac2185a981c01926054b7e2f192dea63b09ac342531b8bde47fa98cc29d049e4c3600a826924764c1498681eaa62f1a9c33f5315800e4c3e127824d03ce07ac9848395261d4c361ca930ca62718b434d5311849e0934987c3b7261b0afc1f7530b8ba20662984c1eb06a6079a92dd25b22b94c1e008823303d14c16134801524760d4c0f55303a40612948358458a60317bc0dd52b3805a4aca97ec01104424bf297fc0250c5e0a8c10352fd83ce0e740f452fb8a7a04aa516c02d08512826133824e940727440f549d785324bba4e8c395049d271e4e88a03138e19a450449d193a219ac33389d693a327443368a2ca5f320fc862513388de44ca900c63524014bde0998040a5eb1c4495a8642a3fb15c48fe52db8ca20912875c297004a18bc96d90eaa5e70e941f752f18b2e465a977c251072e0932976c28d05920932975c29904994ba61b692e782ea4b961d1824ea5c743e416780e5243a1abc31792e2909f07440e98033068a213c10a52e3845a4822970c74f25194b7e2b191088ee709bc3b9867e82df09c48938095073205bc0ca52dd88da10f430b52d78c6a00b496b52db840609341da92d9869a4b0296bc203069a09441da92c7a58e094296ac3bf02424b4e2f781bca5a30a6431785f525620ee40de824d0052081c101831f25814b3e14a8250a58f0934960c2c5072e0fba95fc297004a2f1e3178202972f088c3148658931b13744bac7d7110d254e130824c929f009495f4921882612b248cc6130c12073c0e481cb039a07440e992c70012002c07880f501da24645f58bc917fe2f5c8138b990302253c4ba8133021606745bd898d175e01642a08413017d24661f581cf0392072c1f383ed07c207340e892c112424b2448c8bc717d22eb45bc819d00b225d44a9818101f22e5c4d083f501214b265ea92c316e9248696081cf039607449648bd517a62f0c5d4902712422e4a964d2c1039207340e88919178e2fa49648baca587073c0e6801f25854b365e1818117a54b2e5f5818117914b1e96292c70396073c81392cb216124660e581cf204e073496089192587004496152cb839e07240e581cd03a64b2c5f58bc9173206044a7891d12ea4b345eb8133033a2dec00d8baea59b001c01190a7175e03245bd52cb839e072c0128029003e24645d48bc317a62e4c5ba89218302032448e4919839e07344908bc516ee2eac5ca813301922462490c1cb039a24845c78b71174e0604099894e924307240e5819d12ea24845b7818116e524860e481cd033a254c490813317214b1e96281c9039a07440e98bff178e2fa496380250052007c5d68bd516f24b260ce813312a54b1e00681d1258a2fa45e381d317fe0fac0e481cb07ce0fb41f081cd000e4b045d6924d17aa06744ba8953030204cc5cb800f16f149360e481cd24994b160e481cb06f205d2961c22100ad4b060e781c9257d24860e781c9033a032449052bf852e02f293dc63124f5467e10681f3233e204a95ec1c9039a3f0c7e0841103ea04340878a70951f073c0e481cd151e28ec04f8a78a5771b0c278481d87e2207295cc67f0d020e8495bc5cf0ef14ad643088bea56718d421252b185320942957c5ef036d4ab608a84110fc2218a955c01d213d4aa62b092a78bd6185a952c009000e3f0c3d58fc1081e01040fa851302620c2409547b580f600fc3d587b4a5471b0417452a1877217a40b981b880ff0b1c03f529f9f823f0c20786ed03e94a7618182e4a5370e8c0ca529981d24a5e160824c8df746dc37d87030c411c1638291b6a52b159439852938c4641c2948c0ef0a6e1aec278504f86b6413a947c82904b90d0e1a186c90e354a362f683c10e121e12945c251049a0e5c1638278a51311bc22b5287874a19ec3bd52858ae60d740a75283859e03a2916c2110c8648b40fa52818ac615c4095527f8ae6052a93ed0710ef949ee015853d085149e636c8620825b112c32c41298252002c09652778b2e116235cc6b9206949d614c921ca4e712043e152718c461a9c34d526f8b8617242794483890649b63538680a4d71454205526984ca0932933c24d0406081c132834d07dd49969288b36a4c7055c570526180c61e5a92fc48f03521e9c43d525d8daa137492dc88511c5496686884dca4af121c847525588e242da581c25304992c065738b2b02aa2d4a54aca951606056c580525381ae01628b1c37f049d2aee3338aba9fdb22ac474864322c61bca59cc1d31fd92bde10881f2903b074c28d830f103929f657b8b39021629f2928cb5d02aa2bd2927c379049d49361948124a497229c4495213805a) (q (ReplayFast.packedGroup 6 0x72c0e78a4b037e1bac2ab86370e3a23fc89c82ad05762b0c3478af08aaf1bac18a8c3b0f0e072c0e78a4b039206fc30a83ed0d5e30dc57882bb0c72199c89c8ae5160223fc2ab83f515d91ce63a986130c120fac1f087390f0a1cbc35987508e731d4c0e481cb155229ec18a81cd0dee1c0437f8acf025204243a88be6862b18241f087350f0a18ac18a85798dee1882290c893111e14821e7c1c9039615e218ac60f07ce1cd43bd81c903960c541e7857982be056c39c8aae879f1cd430483e10f0a1bac0e781cb27f20f3c2bc8a7502ae291426084b715ba1c6e3468ad48af31d5c2ae83490c1e0f9c39a877b24c61e1c2bd8579039e06fc0e5861507da492c3d2863711fa1abc38d875910aa2afc0ab8a4505762b7255fc1cf0392293c15d8b20879f183c1f387350ef6498c3ab860907c21e143758abf079d4fe60e481cb1646055c56f52638392072c9314abf839e072c53a81570766291456084c10d1e2b7253ac1cf0392293c535c4c1096e2c843468b188eaf07240e581cd14d6055c53a43cf879a0f2c1e7857b0af207240df81cb0c2a0fb42ae924b0f4a18dc47e88d90d5e1c6c3aa86a11642055c56e43158e6a18241f087850dd6183c1f3877b039e07240df861507da073418a86af18722afc58f8a5d16ba2a245ad8b590f0e0e4c1a4855d057613043ab87cd212244e40d1819f27e743940c0813a957f073c0e481bf06c20d8c53d8155166a2cdc5298abf166530e60e781bf0396073456d8af515e6292c5378af106c20d8c55fc7870692157415d84c122721d5e47f88db0e361d5435043158e6a18241f087850dd6183c1f3877b0392072c31b93f306c20d8c3ab831511e72bcc0aa8b34862b29ec37581cf037e072c3c483490aba1c7447988fb11fe20f446a91391872492c9fc81550bc2177c0d08a4b15d22bbc18a82ad0d321c2455f53f9839e072452990c1055a4fde599868f161130e60e781c91872055452990c1096e2ccc3468b2c9873073c0e58a4b218212dc578875b8d1a2ba23abc60f07ce1cd43bd81c903964fd457a87570eb6436c61c53f582aa16fc59b4a7b8392072c0e68a7b02aa29ba925c78906921574925871ca7e7073c0e481bf0396073458f8a5d16ba2b6c5448b5b0f0e16fc1a4855d0e3a23ec47e88d521822d643468b550bc212dc3d253f18c2a0fb432686aea7df034c3d1879aa2ef042419d91770355498e9318b24a7db1af482053eb86960cca9f4c51523214f9e9e68863211d37fe15e82789bdf37fc6f7529b8b8e4a6a9f2c369049d4f8e3f88164a7c30d542b6814e8aaf155c363871aa7bf4a4c3c253dd8bde06e29edc08d26154f661ab86df0e654f5e16380e8a7ab019c00253d38a1a143c30b53d188de11629e7d08925be477a9e6c1d300094f2e21384c5085119960e8907f05e2187433286d4a7931ac43105051a6ce15f482853c788b2130c22d53c58d661d9c3a853c380260ffa9e0c5c309094efe4558808a43f110490f50878012421a9dec5f50f094eee2e1910d09964c829dcc303276f1adc37453b585360a3c1f75141802e45029d9c0f127630ba41a582eaa75f11c422a52d9876a07ac96c81e8a75b10f420152a989861afc93786bf232e4aa427953ab8a06100a9d4c7d310194e9e0078fcaa74b4a242f28458a7471acc34a8620a7430bf417248b387e622ca9cfc627087e195a9c1c00901212e769c1860f0c122e7426b92c50b411e463c8887ea73b095c0ed539b839e07244a75399a732018c0338b94a7332e3c0328baaa7074e1c9c1538b860607a29c1c1cf0396439c9c181cf0396439c9c553978c5e0a6434d53958c5a10829c9c6b723d54e462898126a71f0494094802b0a7d4e2e031938aa7072e3c0329382a71b008c05f538b80ce4b145ca50298c4e40a29c1d2c517554e0628a851717c94dee3129024a02b073c0e49014973b4e045ce938b26f6018c9c39382a01307cc804908ea7174e045ce806700ca4e1c5c75389839e07340098056a70f073c0e4829f094a030a9c2c1cf0392009c24f80bea7072edc2cc8baaa7032e749bfc1cf0396439a9bec42b00b14b1607892c4a6f70fac1f383ed07c22e7c2cc8b94973b2e746158bb500ce2fbc07992c4973b073c0e48b9d053e02f29bccb75041a2f5286ac1c9039a03bc86a4b9d800e009400d802700464dec5ce8c05853e09425cec1cf0392072c5f78065173a023c8138253048e030c2438c04a57b18ac35d8620980b0fac1f6823b181a2e0460d8bdb180a4af49bc537b80164b1295ec20d257a2022463c755118d4de66068b81230230129bbc7e721894dd61c98760a6e7184c30486330c6a151a9b8c6b705cd4dbe04e8baca6db073c0e682090066017c5b7536b869e081299bc4c9266d4da61a9834b0409280e11983ef04ce280a9b3c57d09bd4d960ba85c703314d8e222802108494d8602b805d09a605326ffcd6f033a37fa51dca51021228ea9afc05d00ae158c2698616a1830aec26086a28a930d242ae813d2182034a2a2c5490c0a15129aec5630a7d4d6e04e83b303554d661a682bf03f2090a9abc5f503794d5600e812ea6a703d4361935305d64d4681c83b9037614c49a853538d8603d41df92d503764d462f484f4a69f15f426e534d88e21f0a9a5c30107dd4d262b48561084d4d1e2e385a28dc30e8437053458826) (ReplayFast.packedGroup 6 0x72c54e807107ea2c5a280c61507da1402366c1c9039e293c30a83ed098212fc5908b150a03192c35742f983f607240e58289153a16cc0e78a4f0eae06fc30a83ed0f4a214c3008913104a40bc44487cd21220be459086af27e2192c57c8b15056e0d1457a42f983f607240e58289153a16cc0e78a4f0eae0c5430983eb07ce183c34e82bb05f21b143be87330e5e498c31b86251152199c3348b17152a140458d857716160d0457a83f5162915de0e481cf149e0fac1f3857700d20354019830703c22be22bbc3e707da09e40f083f50cad14060e481cf149e072c54e83e707da03e43668879161601a413c81d503c22be4019834504350be60e481cb153a0f9c3079375164a1df436d850116350a2617c81cf039607ec0ab8a450bb60c5430983eb039206fc30a83ed05122b74357868f0d0e1a3447f8ac115aa030c5aa9263055a027425b8bbb17821e1c3bf9293177e1cbc5de93f90e261c543af428985f2072c0fd81570eae0c54309860907d607241f081cd0e3a0a249fc87010dfe2b34094810917ce1dfc4114289839e072c0ab8a451582027426082bb0f16260c0ae85db0eae24640df855d0aee1e94428883711b2200414486a326b618ec0848fc48aef072c0e781c907ce183c2d885ad0aee2b8456b877d16aa1a4c061850b176d1c7617c81fb039e072c0ab8a4509821e2c2ed8757037e1a5434c8ad5013e2d5438e93f90e021bfc5668ad90212154c85d471d8aba1c725aac1cb07ce183c2d885ad15c22b5c39cc6d70ef91c760e781cb148a130415d878b0c2606fc30a87a510a2180446c88750f9a1a8c24880d30c6e18e4203803108a22b4217cc1cf039607ec0ab8a45130605743ab831512320f340d1819f07660ec45608acd0d1e1c0456e93f90982152401987971562206c92581f903e2305c3bf871c83f707240fd8b1f0e722d6417c88fb87661fb63478b4085f3072c0fd8adb03922c7c30a83ed0e722d6435788ff24a20e4c2df81cd15120be45ad855d06921fb447d4b3596aa1a445a048fb839e29740e48b1f037e1a3c3468b4116aa0ab42f084b710a923d647a871e8e7307340fd8a8905f22d6c2ae83490fda072c56d81cf14ba072458f83eb037e0f9c30783ed057613043e492510ef61df4359873903120e2c1c78183030e2d1459f90c3006200cc59d81e120f241241224739839a2a240e78a5d03922c7c0d1819f07660ec42a48b41169e1ce4018803326b22cea0c4c8fb09820aec42a83d9030a06243e587eb21ca067409d48fb857623ea3e4c2bb0aba0d241c987c911f7069c0d281a107b21f2c3f593f28f930e4c2df84c1057615741a488550c02068c0cf87cd21ca06043e442f98fda07ec0e68a8905f20cec61947ed83f6072458f831503960f9c307878b0f0e2db45ac92510d0e49f217cc1fb236e2d9417c81cd1512072c56d81cf14ba072458f83150c260fac0df83e70c1e0fb41ec884d218a1f2c3f58b0f121620845a88b35167600cc3f68b5711f61df439992510c6e192c2df88a904362d640ea84c10cd2035459f806904f12cd60fd91b716ca0be40e78a5d062a4fc459a84c116b146de0e48b1f076230ce3808b4e96cb072c0fd8adb03922c7c1f3860f07160e4c5a28c3324a12cd60e68a8903962b6c0e78a5d03922c7c30981bf07b221343f5890b161e2d4482788fb16ae16e42ac80f910aa068409d4b0f8fd61f2c2ad8af491f71b1436d92510b7e1d8217cc1cf14ba0adc15d8b3b27e22d620fdc1c914f607ec0aa82f90aa615745988b350dff184c30483eb07c21bfc411c73127be1cba2abc1c907521c0458942f9839207ec0aa81cf14a60e1453d83eb037e0f9c17c8aff00660adc1a28b6516661e2c260855707522c4c3808b350c76208c86180d501ee1f1c58788a710421c7c87486c52155208e1a282b7006607240e583e707da01a40378181152a04fc13c87e903aa208c8744557868a0adc01983d911f61f2c2ab4b65839e072452981bf0d1a1a3c59680c3161212dc05883ab16ca4fba17cc1c903f6055453d82f906760d245898701166930ce36e877c8e03184c30483eb07c21c0439893df236d0be60fd815503920c5417c83ab1612492c34c8c330e3b18241f0871d0f0930ce3bf845b1865492e1f3860f0ef64e8c3be42f983f605540e781c914a60be415682bb27ed0be60fd8155037e0be41c2884b1086492a280c0f90a01492e0fd8385062a0d9a5b3c61507da193c3574af5806a12fc579c13f0aaf060406a42f983921e2c3c48b3327e22cd20fdca7b07d6073c0e481bf03960f9c30783ed1552292c1d6855715ea1df436281fb0dba1b6c5648aed07020d0407d855916ce23ec55a93f115e20aec86287e7107604fc17c8031006a075496d8ae491f700cc15b9377027d07ee30783e70396155c57a877b0efa1acc36281c915520eb40e78a4b14f618541f68af30692157447f86af15e20aec260924b07060e0455c8ac90c4207ec55a80330c761c7c47d83030f4609e403480d483f70fac1f681e1047a07ec128524b8396073c52582bb06921e240e48aa9037e212c417924b27f7027404f8ac30d322ba2925c1cb050e4e8c5614c378062114247fc60f07ce1d663be87398c120f8486d93de8aaf07240e58aa9075a29ec1c3873915e60d242ae85570ea61c7636087508aaf18241f087850f0e)))) (q (q (ReplayFast.packedGroup 6 0x2c7c0bc8613037e43c43fb87f90ffa00cc3f38b3b0276413c0cf88dd0f120f620c7c18f11ba1b1c5ab86c9168a073454483490db2073c52e8187167e01bc15986c5030605e40fd866107d60f9c18381d507ea097c5a88b0f1055063e36281cf14ba061c59f82b3031e2d643c38183039a2a240bc861307d606fc39991b720f6192c59d8b51068a2c3c1ec46d98d8a073c52e8187167e0acc0c78b5900de0734544861307d6072c5a980950db22374399907b0c964db459d46d9839e297425d8187167e01bc15986c507d60f9c3648b45060e075482b41878d8a073c52e861307d60f9c0c388fd07a20adc15d8b3b16b241ec46e86c921262d121e8c18711fa073c52e81c9163e07ec0c78b590cf22d4c25d807107a21e8c068809d013e2cd21e8c1cf14ba07ec0c388fd031e2d6433c8b5300e2073454483eb07ce1fec86387611689063e3c38183039e29740e68a8903922c7c0bc81fb0cc2184c1f581bf0f92237439991b70c6e426446d913906761c0446341878306073c52e81cd151207ec33b867b16b22d4c03885bd030e1fec0c783d101ee2d121e8c1fb07d60f9c3b04187839e297426082bb03f61984823418382f2072458f8153039e29740e68a8903f60fac1f3860f07da0f441e9838f030e0e2c0c18393167e2d145ae867716b227d40188033006a1b6459d8b510d8a07843bc82450d82435a4fac1cf14ba13040e68a8903f6198430980d521861f2c2ac855d11b22d5c46e86a50c6e4f6236ccb3f168a073c52e81cd151227d448c83eb07da00c4019803516762d443cb81e1101e09140ec90d70db2302256cc2bb098240aa56ac1cb039e292c56d817903f60acc15d8ab90cee2a62566c60907c22a6e99a878491af130446b909894d707ec9e28a6a953307240e58af102aa2cca535c60907c21e1437e93c891bb05e446e8b5a91ff0fac309872f0d7644043828fd491fb05e40e481cb24c923d6135824a91e73f8c3e7878c91bb07240e588f2918f05e40e481cb169e2c440ab8acc914f229436a4343839207340038009024d05e60e481cb02f20d0a43cc7111fd9208e8f58bf28ec309ac183475f8c120f843c247598c56409239cc4a508b51c7e15d86a08e2b0aec26088dc8df315748c346cd81ea3f5431084f506524dca351c47708b1198e181851088171c8432941fb8392072c0bc81fb06872fbc18ac25105f31a6422d42898cba231a0fdc40b039607ec144815f039e07240ad8a3f05f22aac260878b02c206fc1f3860f0a021a8c18a90c111b21b343d2431583f60a240af815b0a02102c0e581cf039228fc17c8aab09820aec3c581cd14ce058418a861307d606fc1f3860f07da18dc33186eb0efe1dec61d8aaf0b620e1c334885311261e9454a890b114e1d843628733155a0d2431d834307b22a4c54c83a903c22a6c195823c8cc71a8c280860907c2198c3c246cd8b6216b455787391549198e0e581cf039228fc260878b12ee24640df83e70c1e1e5c838877d155e16c41c3861d10a6198c48587628d47072c0e781c9147e25dc48c861307d6188c316862f0c561a543498731152e030c5518aad01422efc5d98bb9175e18e431d929f0f1d15de37c86208a03072c0e481cd14ce154c2ae8aa70dfe2ab2205c1cb03f60a240ad815f0392176455183e70c1e1a4c205838707022abc54c92790ef9102e14481fb02be056c0e481cb0bb22a8c34c8a9707561a4c0e68a670bae2a9c37f8aad0692073c51f82f91556130415d897702c20c5430981bf0c2a40b431b86390c762a7c549841308a21b34025928d184e081c205900b182d0be60fd828902b6057c0e481cb0a02176417c450183f60a240af815b0d4615dc0e481cb0c2a0fb435788ff155e0e1c2d887870c6e073c51f81cd14ce0c540df87a51126244c41288650ec2140454f80350871140636281c9039618541f686af11fe2abc31b81cf147e073453383eb07ce14045b38aad15261b2401982b721d242ac54c46a3839207340e58a670ab6157454f8501155915de14481c903f6057c0ad81cb039e28fc25b82f98d1a2a8a144c1cf03920a245278a6b0eb207ec3ab82f927f215740e481cb05122a742d981bf0ebe180484887cd0f4a23f41a481cf149e18541f686a3163215dc357868f0c6e23fc582871f24c60ab405086c715ea034458d8715162915de0e482890d462c643ac81fb0eae0be49fc855d03962a742d981bf0ebe180484887cd10a221d41a481cf149e184c30a8abf0aee2bd44008b150062114420384888d471d640fd875705f24fe42ae81c903960a2454e85b3037e1d7c30090910f9a1e9446c8349039e293c309860907d618541f683e10d1a1a643498b21157e15dc3518af50c762c5457c88010062114412192010c421c1c3608784900342443e68af28ebf07ec0e482890bb22c6434c82508d9b1dfc366471d8392104c24e8b150c7230ba366c6130c120f9c307853f0a8e1afc07787510e7213ca2bbc63705122afc0e48b2103f61d5c17c93f90aba0d240e58a9d0b66073c52783150c4623fc860926311b223441c987cb121623d445486c50d8e1b24333866916362c2c58b857715290be63ac81c9051207ec366875f05f2175c38e475983920a241f386150c1e0fb43c5878716422c943ac86ae8ebf072414481fb0eae154c38ec6ff16391c560e481cf149e) (ReplayFast.packedGroup 6 0x192c568855b087103361f5861300c229ac399863702f207ec0e481cb02be033454980d50d4e2aaa06ac1c9039a072c0bc806102be299c0e78a3f00660adc1a2897702c207ec3308919037e1e2c260909911b2236c3e5882701aa086c3ca8fd70fa61edc28087eb068a1e9409f85af0b5a3f8c0eb807c812b05e403080b107d6184c53587330c6e07ec3308095209e067c0e781cb0eae291456e818715a1067e1f5861300c229ac399863702f207ec33081cf0392072c0e6815f147e299c5558a9f030f130484c855b006a1e82066c0610392072c2eb86ff154d02c60e481cb27f2057c55640958c260fac0e580b1012a2b7a058c06102f2184c1f581c90396057c556809594d641ea030c1790c260fac0e781cb00c22b6c5258095056e0aec55a8a990162237483d864d266a1cc2058c1fb00c202540bc81cb15b6073c52582bb153202c456a88fd05662ae433c8ae70b7612ec15b8ab5055a2b0c1ea83d703922aa40e68a6f0cc20fac0df83e10aba033409e81070212042c0d08acf15de1e940fc89130666227456482d30e161882066c061012a2b5447e81cb039e292c1598ab903f605e456d82bb153219e457385bb09760f4c1eb81c9155219840df87e50fce242c44987630bc2061c57440cb833a069485c813c8163072c0e78a4b056e2ad41568ac305662ae40e68a6f07d60fb40188035019a032c572864f048a090c13b82a3171d02560e481cb00c22aa40e78a4b27f602c41f3860f012a1cd40674095839a072c0308a6f0162073c525809500662ad401a8ae50062184c1f5861507da06243a090d708a2090c0c7c6350c4106261f3860f019f2b343bc4095816202540e5806115b6072455483ad039e292c0fd861307d606fc06987cb0312063c46e872f019e440c9e28ac916da0e041ec418f8396073c0308a4b012a034c3e58adb03922aa41d681cd14de184c30483eb037e0f843c483490a920f64083810902160e045678aef15920ccc2a182d30d9906260e581cf00c2292c04a81c915520734537818911ba1524084810b159e1c2457741898dee1bf431040cf839a072c0308a6f06761c0456740b1839607240308aa9039e292c0c48ae90162027434c8ac2816301840e588fd016216dc57681c902f216ec58085f715b60e1c3c3809515520eb40e68a6f039e292c0df80ce8313072c03088fd016216dc57681c902f216ec58085f715b60e1c3c3809515520eb40e68a6f039e292c0df809f019f45dc567870111ba0d243cd87a301a600d41fa8ae48163072c0308adb11fa0e1c3c3809503922aa41d681cd14de073c52581bf019e061c574809f0bc245dc37c80b0830f1cd430483e102f201843c286eb0c56184c1f5868d279230e40c1c7330dee47aa067c1cb00c22b6c1c3878703922aa41d681cd14de07ec33081bf0ec6245489c833b069202c60c78ace812b072c0308adb039e292c0bc84c1096e1d6c54c406182f207ec3308919039e07240c18a7b02aa294c4d38187012a02c41e583630756155c46e855d031223f49fa88a9121e244448a87e70f46067c09f8801027a060425b8061019d067e0bc818302aa07240e78a5314f6061c04a80b1079607ec330836303124fd447e88a912262c3c593891111aa0eac58483a9162600c40198aff26b218dc3279099153106260bc818314f605540c38095016207240e583ab16120ea458981cf14a60e140fd86610d1e2a642608189152a19ec59580710b7a067c46c887308c5067e0e781c914a6130438f4189898201bc12e882b10521f2c46880d50d4a00c4019863726b22bfa04ac1cf039205e40c1815514a607ec0e5878b0f0e2a6459b86750cee2cac04a807116c5061e0e781c902f2060c0aa8a53055a0aec584868f153102c60e481790306055453d80b106760d240c78b128163060c1c281bf0f36213446a8187031205e40c181550392073c52981fb0cc21a8454c868d0d1e02c45964189837e060c1c2884d030e1e6c46a87a3039e07240bc815514a607ec33081cb01a201bc0388a95160219e438f8a98830f073c0e4817903060554529838503f619840e584bb09822c0454c8679152a01bc947418383f6097c0e68a890bf623742ae8789034e060c0e78a5d03922c7c0bc81bf07ce183c0c38b590f920aec260818916ba068c0cf83b307621de42a48b41118e1d040188033006a2cec5a890d726b1061e0e48b1f11f617ec46e8789034e061c0c181cf14ba07ec33081bf039617fc89c83d1122a2cfc0378ba1012a19d447e86d98b7e1d922ffc1cf14ba0ab43f645fb834e061c0c181cf14ba073454481fb0cc2184c1f581bf236e17ec5b587330c6e2b645ac907b0c962cec02f8033171117ee0fd825fa78a2b320d3c1cd15120cec1a488c7031f1c0446e4187839a2a2430986c5030e0cec1a488c70df623720c3c1fb07ce183c362818f16ba1de40e78a5d030e2cfc03782b30306073454481c9163e05e4330861307d606fc2fd818501f203dc5ab8b450a220c1c47f86bf03aa2374310825f0f121574414884d0d2a1a1c0d383b30e2a2d0a2fdc1cf14ba061c59f82b30306073454481bf0db217fc2fd855d21e223743fe91b707b11b660e78a5d030e2cfc0e68a8902f207240e588cd16a21b642de85b916020fd45ab46d9839e29740e68a89030e2cfc4668b5100de0acc36281830392)) (q (ReplayFast.packedGroup 6 0x378432e8ddc8f3718142d14765910e4d3a3b1c57508ba1162131c2630ec30a44126475b937e26f237cc1c50df11d5e0088a028e8f0fcc8ad4741838e213a21bc1c5086d1c7e1db930c8e3b10ec96e471b83a21e5a159c6230565097e261825e84371ad410d471587e24f32385c46f27491c2600792aa8e0b4f5c94c4701a5ae480237fc28d12a51bf626a92e28df7003c92946cd8962437a326c3f12241102e312840a8c93009485e42418d8643fa11fc24107d208fa300c44b27550b6600482d88bff09ac98a45fda1d64bfa2fdc0ed249917e60e492d08bef1adc94e4047839a011a2ddc5bf1151060e014818282f303b40bc45b787464f6a2d8c56b27b116a601590d48b4f18d4516457b8c4e4d8a2aec3c72779155e1e393568a9318d491e45018ade413a25dc5650e09124626a928288cb03d495d446386ba49fa21cc3bb26650f662e7928687af1b0c7ea43d58d8646d2044c5cd01110f4e2e9910a87a34a7c32143cfa39a14548a943cd84d607940f58009002209349ac82e687970814103821f043a4cea1e4c36905fe0b921b1c3a505df172c3bd42b38d4e195213bc2eb072a0c1a12fc4c50801086e28584f103f7002420141bf86d24ed20d3c0ed05cd06962d486030b4d068627c88b2833f18bc01481898526081a0c3c51b081d060e3198331040d05e635e832d05cd058635b86e6827b17143bc413987361d1c3bc40cf838a0d0442640cd88ce1004058c4c508ad02563aa8be680c307240e581fb0cc205e403080b102b6057c06680950bee17e42ec8aa3019e2abc1c38763122223540e581cf039228fc346871f1555033e0e481cb02f20184058815f02b6033404a85d915461a4c8a38188819b0f9c3078735019e0f3a04ac1c9039605e404a80610162056c0e6815f14ce15740e78a3f0f1207ec33081bf027a0f241d58a9702c20334557876312261e94260868f155503360fd80950f1205e403080b102b6057c0e481cd0396299c2ae813d07920eac54b8161027220b41e681cf147e19840df80cd1542061c0c18a94830f01cc12e41618392072c1f3860f0b6216b45578aa50d2a451c36b8778827b07240e58179012a0184058815b039a057c533855d039e28fc3c481fb0cc204f446d8161152a0e0c15981390bfa16c42d78aaf154219d43508aaa8273245433081c9037e072c300876302722aba0b0c1cb039e072451f81bf02c2180425d84c1154219e455541618392072c0c3413d812a05e403080b102b607240e681cb02be299c1a481cf147e1e240fd81bf02c22a5409e81878b6216bc557867b154104f60bc81cb03920184058815f037e02543c4815b039e28fc0e68a670692058454a855d03f6198409e8aaf030719dc38a8aaa82c30e0c1599138827b02540bc80610162056c0e481cd0396057c53383490aba073c51f878903f619840df83870ec644e448982bb05661e945558a95097619e455041398396073c0e48a3f0976130455086751555035644487e4816307ec12f80b081970aec26080ca819b19ec12740b1839601840bc80b102ae1d5c06685af0b5a2b5c0b081fb02f2018406680b102ae072c2d78ad30b5a2b5c0e78a4501aa2b7426082bb012a1d5c1a4855d0cc204e40ce813d208e1fa20b0c1cb02c22b4a09cc1cf0396291426082bb01a61f2c46c90990c7204e20b0c1cf0396291401a813987ea2b42066c1cf039601840bc80b102ae291406a8add0bb602543ab855d0f1203340fd40d5839e072c03081790162055c52285db012a1d5c1a4855d0f1207ec33081bf027203545588161113e1e944388913030e2adc159818315a619d483b885507661a3c56041878272072c33083eb07ce19dc931889d21262b120c1c1cf03962914039846482c301840bc80b102ae072c0e78161148903560fd817900c2055c09c81cf039629142ed80950eae0d242ae8789037e03540b0c4b70e3504e60e585b10b5e498c33a8ad281ab00cc15b80cb819618043e680d2816307240588af9012a01840bc81fb14ea1d5c0e481cf149e00cc15b81cb153a16cc1a4855d0f1219840df880111b618042ec8b1901aa1a3459040d58c764262058c1c9039e293c0588abf055a1a3c58240b180c207240e58a9d0b66073c527809502f21d5c1a4855d0f1207ec33081bf0162035431b86a711ae2c8206ac1c903962a740e78a4f0c2606fc30a80cd16421a3453a868f163221443008b0510ea1f3484888010142124457a8031080e114458a40cd8cc206fc38a40b1839205e40308757012a07ec33085f90bb2175c58c8b1d01621a3459081c903962a740e78a4f0692157430986150e3a1c7c46c88db161e200461b8b14816307242fc86610c6e02c435286a7164102c60e4857b03962a742d981cf149e1d5c1a4866107ce183c46c88d1161e242c58a88a90c92498c8a38778812b07ec12f817900c202540ad81c902ae2c8c30983eb03061cba04ac06102f207ec330861307d6073c0e580b114d61ccc04a80cd0eae291409c80d5098212fc56e864b15a103560e781cb148a2ac401982b701aa034a09cc1cf039629145588033056e0d140e48a9d07d6184c39986370cc206fc1f3819d03461a9c56e878b21322b6446c88db0fd6209c09c821b03aa0bbc1838ac481ab073c0e58a45156200cc15b83eb0c261ccc31b87c70f96219446c86a515ba) (q (ReplayFast.packedGroup 6 0x3b2290bc623207d483673d80eb1d79473e3878658a1731f843ce90b8a36f145426d51b585da04128c3c6b10e421b8a54ec65d153945de30385a2a2eb15f47b8515b8a2a4d9a681c0631a05454e2e285a28ff73f047ee87fa918f1464463415d82ba1e5a8a7c1d303a23be28a4c1d303a23a721b6c26f06da093a193c3270bed451e0ce9050a2570b2c07351219ff2136a889c0ed1bf1442e3538656a2071eac97b415d8a321f7c442815c910322040b451018ece1ba287fc133022543c613592eaa1d7082497b448384e2120a874c0671b9d437e2e2867ca1af06740b550d5801209ac98750c78c62412a587cb0f03b543160788e50a1871e7440887fa9adb03c46b6415d82ba462a84cc067033a42643ca444388861c9c3294d8780ce06746c387948fdb45e428c87eca18303b473850bd81da37c285dc0f11d7542e68c5917901460012855c0f11c0127c60788e0c93171c3c889415f934227c40af815514264d1c4c550998fba0452849cc0d2631413e961904ea12303c4758507b81e23a7283bc6b10e421b9a61bc0ed186d2c7e18193b9163e07aa481c5191205419613481eaa0af1b9c1b186e4a09f4bf49068221246208140f482bd077a4da41f75047a6d2478a0b8d31904d22aba08ec11d02e140be37486e3205b0d5c94a4b2783a62c9a16fc00b05be0b6413383ca85ab0024134930503d60b5417f93b5049140ae12982489ca7394c07580ef1d81394e72980f31cfd402e07680f11bd930de0788e5496cf03d45b3411d801612ac14f9135023a03120b8c171186d3fee09981029fe303cc75f4fed84a601bc126827b01553f562998428895312a424d86169f8f17bc05f4fc58b3a11623fdc20f0ff533860328ce09bbb460465b4dd383a607447784b1f84a6453a151c4ab05464afc6e98b1f0181374e25582a3257e030402984249b0f1fcc0b541718016301414f84ab02e2031261dd175165130e628c874682bb057426f4c37801612ac6029135053e03141dc93dc986710bc099821100812d9607a8b64981313e426e4bbd877206e25adc0f516b52eee0788e04977303d40788ecc913f0ddc128487190e2227a432c86510dd2e8614f921c97130fc47e38ad696db19747224b6b9aca01947754b6781da3a3a5b2c0ed1cc92b7656e80c096c717cc22d4b37833a2cda5aec0671a292d6e07680f11cad2d667ee8b5296af17cc0dc4b55830213e44c548f380ca074417888f282db05b40c94b5384ae41fa5a8cad71ff6252a5a7c19107324b9246dc8a511b52d16602829f094a44aa5a1c0650e292d0616486ae967f13e44a54b3b858a09e2592c1d31649165e2cb845a966f146c08a4b3590363efa599c7c101552cb62ce845a9657485c0ee4b2780ce1e62592cb2116470fc4910474f894a30143a7845a9643083c407881b0ff7076c3fd9232962f002c2528b1708b52c7e1658b12963b0fc49ea413f8222045419d813e9637218c443889c96331a648914b098a2e2c2456b4b17980a0a7c58ad2a101892c4e1018207069a0912588c20f245d2c3e54b867095a32b446c34b0b874a1dea584cffb09bd065604980910746065257ac2f109f22bd2582c44d27852c0610988dd8e36237257fd0d1245d2be609982f109f2084c57ac103275248ba579c811245d2bc62b3814895df0dec127479189f21e424bac13309f20bc44a5897502052b7e554922e88eb03c407a800b094a116c22b8adf08ea168c2f4829f01892bb6107821319392b7e22b8adf08b52ba6217821325ed2b9e28b841095bf164c56f4ae5853e0932570c15902091e4628b879112952b7e07880ed00160dec818829b049e06e404380be95bb02fc1e181b895b7129491f4ad9853e40c256bc517081d2b5618c820695a70a741f74ad18cba3632566cdbb0cba37020cac195011a2b32567c37107dd2b362e384588a83180c30585409593023c04985d103292b162f5845a95870fbc83286130a812b0621585130a912afe107820d18b92ae622d84570bc6170c2d14ab7811e452404b4ab586ae1cca558c3550ace40ea557c1cb039e023a556c39507ad2aae250878495531ebc4074aa788ae17942d14aa384560802550c7cf02052a7e127839d060d27461ce89d0953b1d5439e4a9983be19cc54bc8b510152a56183837b06960f5a549c3bd23c52a26431840e94f70ed41db920094eb0e640ca4a6b8e9229aa537c683012e0e6c4a14a6b87361de252ec45b278e4a9a529c01f0409293e1a7814a94970f0c0de4a458582039a516c5c50ee9269e07a89a6940722e4369470185321c024fac6910d0526f614c9030934f0cac1734915845a0172487c49d08b64f3c22b490d8532060a485c35b0e6523fe0e888b7102208348c087fb0f2523f607a82e682df05bc22c48fb8a2a1d1a46ec80f03b9236e38786d291af17042e4845891ab083c46348d18ad61cb2466c7c922b9231e18781f523a62ca23d8c7b1118111ae24a846b08ad22a64308885113b1044449c48722d121561bd83d4909f0934415c27b03e5209e0078ff0902b003c853480186f60ba23fec20d230207cc3fdc25324911fe62cb92772552116a3fbd1cf05cd1fb640a84da888b008422284268fd70de448647e98a7a1f9e01584268fcb1f2436a47cd8e2a22da3e4c8b910191f1e1bd91268f4b376432e8dd28f47373432e8dc88f43) (ReplayFast.packedGroup 6 0x1a3c33f8ef880a3066c923914903a2074c6008bfd009a010c0e381ab123227b4028836906f6091c1f789cf066a0c5c41e884b07120e441c789e7144e264417e80838ba61de2028c9ed03a2074c72f925318022ff448c89f305c623ac0aa8eff13220d841cf83ef066a4be4188404d878a071a021c1c7008624fc15d868f1441010e0e381ab1232074c10c8a21056a0ae44e789b9009a099c0f081e304d2279c07280e10c1a181c0218051214e08cc110879f12d606dc1f78197134a0ef44c889ed01ee04246f8404d838e091c0d5891903a201340fc829507ae215c4f382e305ca03c407686b7036a26946f7808300a208a44b583ef01ee0e8c4c8408381c2039c041860d0c22264428880fd142501360d581d103a60134070823b20f2020c1ac89e7132225ac07b8e10809b07440e98da1038e010c02690a70f3e397c8a4819d134a0f0c0da4219838e06ac0e881d309aa039410c82990d2224bc22d8ef2843343e40d584d501ca003c85381c7123207440e9837906d20dc4123903907de273c4d282b1137201441a68229046625ac4f681091cbd071e4ef81c7055e0ab45108249127d071e4ef826d035624640e881d3043224fc14189a5013a0a044198821107e071c1b4837107de0cd418b89ed069a0d3c4dc896b0066085218bc33503a60c44189810f0dd6286c2f6936284b30f4c2e9921d032d071e4ef81d304da086449f8283134a02741408831108a20bc92381c7035640c448c89f304b2264419d83ab144e1e1c1c3884b066a0c5c1f7433b8746092a18bc9df04da0a0c4d281d3043224fc04e8281106221144f98259132220cc41f882f248e071c81883db078227b418b89f30756289c3c3838710960cf419d84639446118c4b543ab87a6174c89381968507277c1368219127e0a0c128431793da074c08380ed06220c5c175833d06761bac35b8a2312d615cc397428384da06ac48c81d306f20da41b8903907de06ec0838335063617cc4f68a0d062202844208835050109b61d583b313e6269412dc379125108664ef81d304320a0a124c1ab206207440e984d50dfa039490e86af0c464bbc126883904d23bec3bb8eff229e1d545134219a06220bc46781ab049a086407380e5001e4874043808304d209b48538a0108b2264412d8a2104921b761bc90ce84b707440e986fd1de5092641788cf1062211448c878b09721a843338a270eee1dec30181b7134a092456789f304b305541c283648493070c19a82fd10960e2c4f342198c1a12bc26784d51402288435086610cce2c2c51341ab854e0f9414881ab127e0b3c16382cb274626e410c8929134908669d189cf13be07440e981c107660a0c4188219105201a490e825915de0e441c78a2707a6264210cca210f16273c0e88831105e20a410c8991071e212c12c825b067e0d1c03a86610cd2279c5118a01144e1b748224219939e07440cb85d10ba6289c4e3839104b506ae14889df07ca0a9c0e981ab13720b1416689cf2746288449489a5013a0ecc14088370f964394034806f00e6264450085d1032d06ae0d5855707d206ac1c182090522277c15381d103a6269404e83b3050220dc41987cb104209246d08c5301a6086410a9209097e18dc1a3863313f2414c51143838066207c4b542498522277c0e982a7134a02741d98281105e491c0e383e504c2273c37f8bb1049227b419c8383109509264e7829113be074c15389a5013a0ecc140882f038e2ec412482d113ce0e2419f884a84930a4412441ab84120a444ef83e5054e07440e983451006368413089cf274624a44d28bb10355200e14889df013a26948968928868b00a419481fe83570e0c08381c703a602741d98281068a20dc417896b1006212c0d583390bbe27b408d8a1a903f00c401b903d13f10e0e1c8838f144e250c4c8434583a2074c0198345056e08541c48383103e279c4f9883d05a20c444f65373a6e63bd29d1c37904914e6e14e9377a14e06f29bac2cf01c94dce28a8dd2a6db1a341bd81d103a609343ac84390aba116c06280c3003612441348ef2a6c70dc41bd8784a5b34b64174535b8d6a002c278800725ad4d5e35a84f2a68f0ef416183eea67715bc39653338d661ba4371856f06ae1cc298cc6a7220b1a0433e83a522094c3e35a850b09e14c3630f930588b213cc27a85c925fb158452e440d885e1032971c5c10ac2178c30b52d7a5ae100a96ec34b06a21b9296dd2df08da43d422d52d7880a4b7c27952d188e210026b9c57d1b0d02ae0ce80aa96332c645964cf79ae6018c67b408b81164c2a3abc22f0ead0b7e30f82de854718b415152bb87e21e5a3a0c3f127cd0ade15b8740a09f007c82744438c4e110a48ac01f12294aa69dd8a7694e7074c539509b8c5e426a4d3c6bb134d1bee00d86fa91f3004c47c519d8d6a4672222c62708891fa631887e88bfb4e6c2fe45fb805217ea065c1c701951996471866482df11dc0b74bc785322f1a953c4a108b54a7e14883eea53b0b348e55299893a477a949c26925d54a3e1079218a50f1d9c3715283893a422293fcd3324fb3bcc0b8c01502e149e62be8b0894a718a41168a52a4cb08dc00881e8a18b03b486252638d4e194a929c1d303a203b472f525181da39f2926c2710d09492e9d48fe28d0f1a1c33e5249890e489291ec7532463094c342522181e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc0e881d32562368448c82811df60a4414e828305d64a8c1a5934a850707440e98e5f01ea41ec77a819d20e21d643168efd0a8a14644d14281a562010c1288083180a02cc0e881d31b4207440e98e5f0d820a7414082eb25460d2c3bf833285031b140e881d3001603d40788e111dea13e40e981d11dea45240ce89a10b82144430285610b424a0c4d185171ba509b635b93a084b70e949f242599d4e1d5475442198b821e6c28841ab85f60c6412d40b3835602cc07880f50012418c2f385a28167086417183bd049e098405988c9049300640f4421992320bec127829d23c506ae48c86c103864a8c17582fb077a06aa0e1c91914122bbc13081c300121b0448c82e5077a0fbc1a681e8842f418c2d1421592660baa041cc050105071e07880ed037101461ea92a300a207162d181a38b86115a041c2510786010c2f4891923fe08640de80830522093c059812123c64a8c82c855c824324640e881d327660c6c35b86bd0d821b0c1718efb1dfa3bfc77a82ed10ae0d5c70884f924ba13743aa887d1df22294159915d1ded02ce48c8a0907de0bec18d82e2810724641948029051a0bac171861f26d2068a028c3d525460692026c3bf05d5010e0218c05009a020c02180b300a1034e37f83ee81670dc41b48919063a02ca067c0bd16ae0302028c37106d20134021891900a202ce9da895307dd01461bd80b313be01441d9828280a3020c1a689b90166277c155834f12d607141a88a230f120cd416889e706f60da41bc80430132074c1408051105e289c425825907162642026c043053e020c02682d113ce0dc41b4804301322464067832d063a0fbc12682a7123207440e992c1058e0b244dc893f14420cfc1c184c1042a034c3e58824819f277c041804d05a2279c1b88369019e010c04c891903a2074c77e824d038e0fbc19982c721e604841208a1b226a4dca0e3c1d103a60cd418d8351069e0d3472f8a2312d626e415582851066208441d8215042e04cc38882f68357478c12740cf8bfa010a041c0430bfa020c0ff89ed0166277c1d780432062279c19b826d03a2074c77f8ef5019e1af489682511dfa45241af81c7106620fc18881070355033e0e9826d03a2020c0ff8ef5008602cc8188eff0fd6069c17291491cbe0d7c06786eb035714640d58a1a83ff1b0c47e41ab8132074400081d309ae41442a2819b237612ac06240cf93da02cc4ef83af0106279c19b81d304920c4a059c29f0085020e13689ed008607440e981ff052e2ff4600808313e60f5c1d48ef5019e0d4c05989b8819f07fc021891913a24ed2059c1d103a6010c14b8c0105da0d5417e896b1df6384427c925d09ba0e1c43e82b70f9e24fc08280b3248e26940aa91488107010c48c836906f606ac0df8247066a0d5417e8353139e25ac4dc80cf056220f44258391071e289c041899083ff09b402181ff06a624641288371258d07fe4f689df075e02640e881d313720aac19c82811066208441f8215062207fc154835505150aa6083803103a2074c0a3828b9c2204cc4b541ff804a07fa136c9ed0086026448c81d103a609b417f82fb276a277c81883af05160a044198821107e0aa44dc8339042a0c441898031020e1bac0a3896b02120a0a154c04312320bfc17d93b503c20932145c2ab055226e40f089ce84db27b40d5826d1066071a136c9ed009a06ac1bd89e7066e074c41f83130dd609b418b82838aba2692136c9ed009a06ac0e989e7066e20fc188810704da25ac1b8828312320fbc13081e5045e051a136c9ed009a06ac1b889e7066e0a0c02180991232074c0e2826d276a0fbc4ef82a704c20a044e781e5105e0e24166884b0f162882136c9ed009a06ac4f38337019e09264208835038f010c04c81d3053e0a2c4ef41ab80860ebc14f89de819f0dc41bc81d3062e0c444d28107021a06e42f78a1a809b3014021c04d019e010c17f8282808701340e381ab1232010c0e1c2fb15a5064635e82ea8087033c4f6824913e60ea402685f7008624640e889e705ca0b8c19b86c121aa03c4076892f0eee064451389910f0e070c179805101ee118a124c04d038e06ac48c8371048e0fbc17d81e5043e0d644b581ab12320dc41f7804d038e091c17d81e50466279c4e7837903a61c7c070893f0322264403780f719e9070600482e6819f01340e381ab12320ef415d83ef05f60d34067826d13e5033e0d581c7077a246402682bb07de0d445118789063609244d282fb069e25ac4f3804307020eb406781c1108a0d9215dc36914110a0e1b4826707920b64171425b92320b9416f82e2838326940e081c7077a013402181ab12320fbc19a82fb06a20d344f38a2300a2289c12d826d848e079212dc9a5248e27cc49781551322174c0cb4249877a08640de81b50c060de40bd824f125e4442026c1c703a2074c02682991b4101460e8838d0d920bd4426404d80a201320d1c9d107dd014614c81c6809b013402889a50346086412d82eb0d7a1b042ae421981e203b40da41e393a20b8a0d1c04d035624640e881d325aa090450d8ef503c60fbc1b492e50345078e0e881d306360c7472f85191df9068e86781c70bea47fa028c04d038e06ac48c81d103a6066c9239149033a068c9298e5f00a20c6c1f7836913e605544c8839f07460e9c95182e9144e3bfc35b8efb0eaa) (ReplayFast.packedGroup 6 0x12425c0011f91211600090109083073c0e4938c907f40c434a903e907b00046c3483b84a21d6421c483586f60182419c37b171920c6109821117fd20be0009096905300046b948258516208631890248f2f00043cb481f8aea0d7c030480380564bea3f7c6bd05cd1e6e16282428f174cb4280843f156a09223c4c6b723891e1e1ac90ee8ec315b40a447518b92144238fc21f05f60922364c019049207ac10e92f28d1f13e461d464d8bd6150a30dd32d0e6115462178643256a103a284c63320451306181816086270064117831300bd013636180f507720132231c7cf1ff50f2e1c1814a8793006412492c103d50f061958aad134d0efe2f182a6868b0d141008203065600b42a343ab8eee1df42c285cb054d0ea639892950ad613c21c6c8b911790e2e3bb891d05ea1dea1c4c35503fd0e0e2b3856d09e10e062b68a4e86d711441b2c01308090d8616580e8867f15842e58616867b0e843bc433b803a049219cc36b25450cde75f91751ecd0cd63179208810b133c04285d109090cbe2e9877c863b13549ba431984c208bc0f343178d6e0c0c96c4313858e079a188c635209d0bde1cf819885eb14249ab42f3869e42fa16fc3f30f2d0b6e00391da85b31aac95c429389f226347f1428386962bbc549903085030a8419741d3866200a410241d1823a00320e1c6b705d1065e3138620824317042f3861681a70a4c11382008167019c86b4043853a4a7a000c0d300020dec3608919008602cc17283c1049e478412840b3800240c4021800112320f14141404381660004021857506f640c434c845b0502070c17d92a281670a6405940d380021b04021857506f6096c3a840b3a0620006021891903a2000405980d3032e0adc16c81ff07ae0dc416d81d302410b6e31780d285b3074402180010166065c15b86c30aea03d494684f4856f3a84158cf190afa3c3a0e0d1070a2e3c2a0cbc1c10562034c0d589190f0a1af4195819705cd0ac60218575254d07060e0800b01a60b6c84d41d38532034a0e0d2b101a506ae1b892ce832f1e1431982990243080442b824c81a702cc00080430aea24640e881d322923bfc2be8ef301a63bd2059c0f106f2010c2ba817b000207440e9824f0b6e11649588ef280030ac417d800101070de4078808305c5000615882fb056e000435b86e506b60d440e091bc81070d34124400181660ac404182d902420bec1f180430aea074c1298269032e0924983834d03fe0aa422d845908ba000434c81aa800307fc124820903a6443421580011d7a3d4469f8b551c5900060e982a900020bcc17b87b50192129417a41ab85620bec983826907d2010c2ba81d3010609241a681ff0552116423380e905b2246422d931f04d608d48ec835b07c6065c15b83dd07ea15440d5800b0a2218140e380bd05be0bcc17a80c905ef343c2be8d3485eb36442be8db685e732742be8c7a85bf34fc65280c91b8106ae158808305f609241a681ff04a20b6417386bd0a2218149b14083810606aa16cc0430aea0aac021857503a60aa42368458856f0ac417d83e305b21ddc3bc826b056e087c0f242d985620bec1f186b705b21dec15b914b0632070216cc6b705f609ac1e6823502bd0ade021857503a6173c2e58459054e0aa2158c91901660984133933107dd0aae28382a685533cf47a3857d1d610a9e36180f509e5048602185751232074c7b18eb90afa3d347a180d38d8603d4982405191ae4bf2021c121008601441bc837b01a60a9c15482ab240a29da155c12100a22464021837906f6034c15393030553170c22985a4854f01441b8836912320a9c1f7804306f20dec06981c502420bec0ff834d03d2006409042a7824209843b04215863a07fa0b5c5c30b49057e18181e48243010c028837906f6034c10a81c506e2057c0dd812103a2074c6d08eff22920d7c21c81d10002074c30d828d1cbe06740b587f512121cfa146c0f50519085609081d103a6010c028835f01a60de48a4837b1dfe057c6d08281042a1d6477e428da52214dc196817926aa0a169f08128850307440e98ef2842b121c48c81d10002074c24e84951ba6405c77a85830c2e085472f819d0fde193210ac0f50d86149c28184f082bf0a7c02180510242057c21c936d03c718ac34d41c5838a06920afc1d103a61294779412180a20dc4021891908720a6431786bd06560804103800b258e0d4c17340d38bce010a059c9192655020e1b8836912321bfc1f7831906e20da448c86ff07de087c17d80830c3e0b9c00481e881070dc41b489190796001c04182d7262a07a4123821f258d020e48c83690796002c1b882e705f6034a028c0430bce010c1288083180a02cc95881d303a20a0410a80ed053a0a4448c812107de078c1968efd25ce014477a89d107a901468a4873509ae06944e88051090e127480b8dd28243010c1288083180a4ac4140821501da0a7439a80b303a2074c18d83d704da093c1718ef51df604841aa91490252384410c85e309f2057a10ac29d0e6a02cc0e881d31b420a1412782150bce1e12145c3d727d60f5210ac9190d7a085482c428583a2074c72f8919001603d4078907b1dea06940ce890f1ba6145c3ac854513450a060218251016607440e992b112323bfc14080ed11d64a8c1de834b0507478c57742818d82010c1288083180a)) (q (ReplayFast.packedGroup 6 0x18240e481cd184214fc9c781270612008c0fa8bb3103627b603382de93bf4b145f680ed03920734196828d14021af409482eb1842008c289837b1766309c41dc06713bd20ce076802b1fcd0b6e02b8833002e0b6a419c05701da20cc80c8b7c906703b496281cf039207342d4802b024e144c41d8841273223e441949df8afa2cf2419d2c516ee2e1459e85750afa20cc030484183920734076802b024a049c2d48841083a4e144c68a20907703b485042db81da0034853802b16f9015e16d883b0392073402b83090252144c207890910c520ee0e481cd01da015c18481250046289c3098609271e001c19d8b710bf62ebc0948513081e21647ee81ff05da073c0e58a1b204e2abc5ab8bac80af2e242fd8057181e1b0c5138c1505b603b430983eb039e07246008baf00ce242458e88630a26423c2328487181a115c1fa930f23d6304c3978c110e22298202bc05717120fc407681c9039a20ec28983430252049c01189df176e09045ce878f1f823efc0fa827b041208345d681e905a209424efc2db144e18241f0891910363efc13d90310f09217627b84649077015c897820d081e218c4ef83f1258a073c0e5883b175a409c9cc93cc80af2e24513840713da217407685fb0392073402b8b7116f6298e011939113bd015e07685fb0392073400e81270a26015c0078a1b18022eba50dd2c513be4e6458e4057839a0724076801d024e144c2fd8fcb00ae2eba4f6c0ed0c2618240e481cd0a7e290c5c2485d81da07240e6883b0a260d0c1208127003a2dcc2fd8b7b05b6019c1f8885d16de1e5c0c0881b0e823efc050827b143521762fd8b7b258a18240e781cb0c1e409c5578b7904a64a3c8738b87242e169241dc40f10c6242416dc5fb01da4b140e481cd17d60b6c5bb801d0676049c184851313d90b6e5c492c517e21b0c07681cf0392072c1f381cd05b6144c094812708ca0c240118bab1076206c430908f090e2fbc22b92f107ea2fec87392890a162e545fa838b17ee03243aa8a62907717ec962883b17d50b6e16d92c50bf62fac20788630f3a2e245f886c3107746b441142dba58a17ec5f589df1756103c60b88630f3a217481988591fba1ea45c48bf101da07240e6830903fe04941eb82ed000e30ec5ca80c9007e08340f78be9015e121c16d8bef048e20ea4efc0ed039207344ef4c178bf64b145f580ed0392073460b8bab13bf008c4ef83090249305e431879d10b23f742fd92c517d6073c0e580992732409c3fe8be89713289c20380ed0bf64b143098609039e07240e581cd09ae14fc9c781270612008c00e8b8917d62ddc5d58bf90a2a47348978863041a1e745f48fbf204e446c9cc8740971307340e480ed0c26101c3048a2709ae14fc0938023271e0c241f885fb182e14545c48c1500ce1e3c3a08fc1090e3efc618827b107720ec22d4c17839a07240768613080e182451384d70a7e049c011938f061217ec207885f10c6220c476879d187240c437a827b1f7e3052513c0ed258a07240e686eb065a1af4094833b05d6144c1bd8c3510be220c60b8b77144e4d9c5c64c1783920a340768c3510c6280401192c507d60f9c1f683e1182e47744848bb6982f072414681cd065a04a428980ed0d7a0bac1bd8c3510be220c60b88591fba3f0c4318a010046001c0bc82ed07e24b1461c8c3b27321e3a61dd2c5039e072c8138aaf17d22d5e1298b5698734d9c4848bc0982f17ec9628beb181e4d9c60b4c3583920cb40e691b1025130be1f88b8b03e530060e781c9053e43ca5fecbed17632f2c0c08b9a90632ec44188c10976308341088c06972f3f8c3e7878c97171e5c40d4b89977e14545d94b57841a076259ec3f316792cd63cb8b3493bf008c0e781c921e6277c05f4b559f86213259eca6d09bd2bee4848886951705a43f888b694af073c0e48a57013e2bea52fc1cf039a297c5458033167928fe2898a3e964707240e58176963b0fc451f4ad388de1002567c3fb09e5205e057881703e52af61af8a9c9577083446e4ab5a42a1e3a559c06505bd2ab621f8402952729b426e4a8989ba2e74536c005110d015e0e781cd00ae0164104842b225d27b60e781cd0026015c02c844f13d9290e00e8126947f00145444a27971614dc5c24a2395762af2510c0090c1207240e5860f00c205d42d04a01839207345004a1b839e07240e58a43015228fa509c5170a3630d2506d2c3081e2e04215842f172e30ba500c32d02491fde10481e10fed27e6388922c93e7184c1f581cf039618541f681cd048611445be8a4714da00cc55949ed87d6073c1f681cd0412090c9be912e93cf2ca447688ae93bf09ec80749cfa11e001443149c788561d024d2c62d207d063e3098615031e26924dcc1cf03964e0a4d2c62908a1268e1f88c1a93431e5c407499187ce0fb4899498d85ba1882000c00124c10b7e00082de881b000420648fb800223ea4b5c00121710576000815c8f9b00043e64943800230e249fc001213124ce00093d4925f00047e7491980022c8a484c001163923f60008b8891d7000495d41a180020682144c00105111e66000879891670004459474780021d1a464c00122a11e3e000878e8f1b00043c648b780023f5a3cac0010f2922c600088b6915f00047ef48ad800222b242bc00111611876000861c909b000445740058002) (q (ReplayFast.packedGroup 6 0x10bc5718b4701ee2a32065c0571752183c362861309ae14445e184f907d6073c1f383ed07c2073447c917d0026006c561805908561e7c5e9801b2712082402b8bd907d61b14309873300622da40e781c9202a02f4243827b0d22032c17892c920122f5a065c1cf0392072c0e68ac7161a296c5438b49169a2d2c0c285df0aa60d24065466380ae2f6a2fdc26b03cd0b7e16f8b208b53184c30a90d908a11686243884a86870dec1eb42db80ae4e045098bdc85a7015c5e9851b17f105761f9815c83b3145c58d405780ae03b496286090392183c0e682d3065a0a3435e880302520cec1758b8516fa144c5bb837b0b462e342be81d91ff90b4e41f875e83b3121c22d8b8082b33f74917415580ca1e5a02bc0570bf64b1430481cf0392072c30781cd02b22fac0ec8037007228cc51a815702aa4b2c51e8a3705a62e620ecc05707da17ec1f5803103b208ec2d092c502b22fac5ff81cf17924b2c5cc8343006a03dc49282db11b90d0e02b85a10bf64b145f58609039e07240e5860f039a29c40ab8155150629fc169c37b21ce16920ecc5fb258a05645f5803100ae10ac0e781cb204e2e645e492cb00ca16841a18c0b07e21e343d987cf2406443422e84f700f200d40804159a58a056416981d9041208345f480570856184c30782490cc64432169c057258a1b0c2d48bed085e208a0ecc15900ae03b496286130c1207240e682d317da10bc5f987f703b24dec9c741d9a58a2fc4184832d03ea2fe440d8515110a07623fbc0ed0c2618240e481cd0aea1fdc03042d3a58a015c215802b25322fba0ecd2c509be2fc20acc03100ae03b40e481cd02b216a40158125061207641a185a105a600d4538895702a62ad22d0c1cf03960734520803514d10d0e0e481cd01da00ac09285a90bf64b1430483eb0c1e0fb41a142d382b216a40ec81c9039a03b40158125061200c42fd92c50c120fac0e7860f07da0b4c52683438486189c81f85a3131a0182169d2c50c12073c307815302ae05540fa881b0f2e24c4866894083b3015c9628609039e07240e5860f039a00dc01c8a33146a055c0aa8a3d219a28da0acc057258a18240e781c90396183c0e68159006e00e45198a3502ae055451e8a3706f6168c146936282b300c402b842b0bf64b141f581cf0392072c1f681cd02b208ec1219027068600d42d08bb105a64e644ef8181185e07645c7827b2406231454288328b43015c1a1803507da17ec1f5803102b208ec0e781cb204e10ac96281cd12a2168416993991081277e5c880c9174d21060e681cb0392299c4a88c2f0f1a02743e78ba7020220ae27b910c8b430d0c1f685fb07d600c40ac823b039e072c81381c91736019406487971766206c011882b01790d0e1f685fb07d600c40ac823b039e072c81380570856168448f8343173601943c687b300f21174901434387da17ec1f5803102b208ec12192c50c12183c1a183eb006217ec1f68159108208ea2d0c3ed0bf60fac01881590476073c0e5902704862ec42d0884183b20fb42fd83eb0062090c419c06101da184c30481c9039a1fde9bd938f05ba47aa2d0d2c50c12183c1a1c1d9242e168a0ecc1cf0396409c96282d327320fc45c586c301da1fdc427415982b2015c9628609039e07240e5860f03b224945208a4d05b605540ab879714aa296440d837b0b461b0c1a18c03085e47ac60343438c12183c96281cf039229340e58a4102aa29541bd815714b2168c0e68057085607d4184812909c244320ecc057039e07240e581cd006a29a4538815303b2409c5d88153185e0b4c04e8b8f03022e9a0eccc03185e0b4c9b741598062015c2fd83eb03960fb40e681d5041a08ec0ec8b9d05b600d4534815915050b6e5ce81cf039629040ac8a5883b3015c10683ed0bf60fac01881d50476073c16d8035124a076216dc1cd12ae07663cb81d885a703b40e481cd14c5076607686130c1207240e6880f103607d40f9830904f6093412981d905da05e40ff938e824740340fa405781da17ec96281c9039a048c02b85a90056049c28982d305b64e645db8bab175e29cc4438b3d26ce15d441a8bc085b7015c01580ed10820032169c1c9039a03b402b802b024a0c240938513140216a409185fb258a02649cc82d317d62fc45fc8bc514e62cf444388f10aea136c379806109ee13e438782dd05a21b9c5fb42d382464b1404c9399039a072407680570056049c28985a905a62f3459e85750afa01841bd8bd085a7048c9628099273207240e680ed00ae00ac0928309024e144c2d485fb07d60f9c1f683e105a62e7c5cc82df167a206c7df857d04f640c45d242d385b607240e680ed0056049c50085a9258a18240e781cb0c1e03240c0891f148e1e3420987b300f2117422b85a126c6018202bc12305b6015c07685fb258a184c30481c9039a2e6c5f68c0b179606044ef89f30a7e4e3c50d834304120834601883305a607a24f9c057258a2fb40c086c3106717ec16d803100ae47ac4f9412385b6015c07685fb258a073c0e5902710662fb46058c03041a277c50d8017001a008c5d980671442073c0e59027180603b40068aaf0246094c0ff82ed21ce268c4974a2181320b6c0e781cb204e015c60185fb181608341f683eb006208ec1a1824108ca024454283f514ae297a50dc5fb18164b145f680ed0c26) (ReplayFast.packedGroup 6 0x1f40e481cd1502042457e4825904a03d436187590c2618241f583e70c1e065c39888c5060e4c3c285862109e61b8c20e85a525122472462c6c3032e07340e788f90eb2015c1f583ed07c207fc1998635005a210614c8b12904b20d43ac83eb07ce20948388833860e2152412c61307d61b0c0cb873100ae0f9c1f08635104a0ccc3a481ff1fc20c1a411cad92731207e5aa8ae690030fac0e781cb07ce0fb41f08c2b21ce2e7a3a0c3eb07da006400682491fca4432331c009159d177e00484e7080916a631380570c2618241f583ed0e5e150c32c84450a9208ea2a9c6b7208110563e980fe86931b0c8f542db827219fa0fec65d0c3903de03e87950fe603da0c7c065167903de0ce8163103e02560ce93e3116d018603086090392072c30785a301e205d203ec05700fa11740c789b91726002416d809517c61adc07880f517a62f741f9840509ee1e5c3ca80f71036220c176934f17ce41c41bd903105ca09ec18481fd1f7e2f5a0c7c05717b6015c9bf8349031e13dc2a98bdd07e62e4c03e845d082a3f1407b82ed100110561a485530829063e2a9807d08ba10141fe8013031e105696285a8831f10ac16d807d08ba015c81f8457031e121c20a8bd70e822f622d4c07d08ba182430790ca8aa7015c04a8be300fa117430986090a16467420283fd0026188420c85a90a8d103626e908f09ee46521a4c057012a1adc5f142db973a01f422e805708b22f6a03ec05717b6208c5c9807d00c6198a03ec05710462e4c5ed834900fa094c12b8be108de09340f8c4570d221a0203ec057069207544118b9317b6072c0f88bd31786060403e87b7116e25ec4c8898683e3015c04a8be317b6210499a805703e22ea44118b9317b6073c0e68bdd07e600144178b7511f22f6416d8b1a8693015c5ea8019081a094c02b809506922f8a206c057012a2f8c5ea933517ca00640f88ba910462e4c0e781cd081a2f5c2a98b7511f22f641f887150f1a218c44387b300fa177c5ee82db229a47322efc057012a2f8c4118b9317b61ad428591b30b324b322a9c057003202545f1882317262f6c0e780c9105e44f430c83f3126e1eec5ee846f1196142c58f8be0881b015c4118b93012a2f8c31792c90c4220bc35a83f317b907c60e781c9129e015c5ed938517b207c402b8bd7039e0734206801b202a177c02c440d8aa6015c5eb809517c6073c0e48b75081a121c061827b185e08249c59378881b015c04a8be30e82212c206842b0a262f7c86d821b05b507c602b8bdb03e2198e9c38ba883e3015c0f8801316e907c602b81f10cc6015c4118b9307d60f9c1f683e107e220bc129824d04f618bc3118bd723e6084461741f180ae2f0c02b8823172603244198bdd07e61e343d981f100f120ce02b809517c61df635a86208cc718b45ec4349860607aa065c3330685025602b83eb039e072c1f386c5019602545c99027060d025602b80951752154c06582ed0d8a0fac1f383071786198c1a480f701e22c8c4208575173a2a4c5ee40f780ae2f4c03280f686934e1402b86130c1213dc27c8bdd01ea1b0c2328019221a151c7e585a8812b025403180cb0d8a015c1f581cf03960f9c1838bc30efa13dc27c8bdd106629dc5e9845d0302247c1a480788efb032c04a82ed258a018c3be483381ea015c4198bda8efb015c5e181cf03962f4c07b875f8302247a1a4c7b7116d07c60c092c517a5025602b80c916ea018c06582ed039e073404a84f711f22f641f892c501ef015c4628bc2812b015c0648b750d8a0fac06583e7060e2f0c03181cf039a23e48be910d17b210ac1f8809509f22f7451f8464812b015c5ec8bdb07da0f841f5805707ce47cc1f886c501960c1c53b910d08560bb40e4860f000a11bc43188e50efa2f84847915d013e2f943bf8095165d032e02b81cf03960d2402b80cb17ba03dc0328bdb10822f4a07bd2c500ae1d7c5e181f11752154c07b84f7118b2e5c5e9484181e620ce2cc8b228ebf015c0f88ba901962f745e182f117aa1b0c0ff80f50492006402b83eb039e07241f683e1129e3f2c19990d90485154e02b83f117b24e145ed41f180ae032c5ee8bc3039e072c0e680990aa620cc1788bd507aa07fc124801903d61d7c1af83090412094c5c992c517a606040f883f1123e2f6406488f916e907c60c080570f2e1e34422881b0f6601dc064809d259207c45eb48338132154c07b84f700ae2f0c0e5882317264b145e98fe303021f4c4bf87949047015c0e581cf21ce2f6a3afc1cb039e409a2a9c0571752073c0e58063069103de02b80cb17ba0f540ff846525c20a9a065c05717861b1430981cf0392072c30781cd07e6135c27c8511019603dc2a98b7511f22f6433190e71726018c002878d10c6221c7ee84dd0aea1d7c5528ac7013e0bc48478bd50fef10ac886475f80ae072c0e790e7172607345ba88f917b201bc83f8bd52592116c8868bd70bbf121c4e3455380ae073c0e580c906932e4c873866281ef073c0e581cd14b6292407b8a388197183c362861309ae144402b8bc309f20fcc0e481cb1752032c1a48bd301e205dc2ba8a888693015c26b83f307d6073c0e583e707da0f8433190e7270a2e4c5ec8ac3069201940c0800515d6221c9c0934f0c4a40fc5f3434987da0f841f5805707ce47cc5ba8613039618540e68bd908a2)))) (q (q (ReplayFast.packedGroup 6 0x2b4c12f84050ad2418c1864b8d8e2248444264a378696094451b824e864b03b4192837105c52d265a481f2971718d490946d1859603821c6c7110da20e343214b898c5a2dcc841843d0a760c32554c42f21fa0324554803e970f11bc8644b85a56615242618740970347fc0974b7da41e0102529d0f314a603125bdc25715312de60bb8a8702f52dde9df8642823f047c0be4b75a3f6166c8b1837f011205ea5b9c02b08492dc632e8cc296df1b4c5b4c8a511592d5e5aa8e8b0a6a3dba5aac5330a6e39f25a6d28d21352d2e03990fc9693028401f438588524f2c1c24b4787e601943ca4b2f800e2a142024a1b84820144153428d81da286c9a9828c964703c417493b30ab5251e360908b05061faa160c2c1128d17d61e385f4808b134c02280e694c7158c2098a628b7f0d6411d43938b7e0e4c0c64b1f8582039212dc25b0eed2c4e35a9198961b0f143c24afd80ca33e2575caad1fde4e7c003835b22d645ca51cc77114712b8e202912907f92b3e2b1830c958f0ed430b4ac387360b4a55ac5e70b3d015e02b8788955f0e5c1bb82d2954b0eec54d46d987261b62549c44b08052a3e204848a951b17a40dd452189b2175c2904a8986ba15cc81d4a87877206f22fac5f503712a0e84390ec9503172453fc4cb0619073626781cc94fb15cc1ae872e8d4312e43504a79872a0edc169459785320944317909b076a165a4c8c019005a18d410192130492079c1de899094e74a249e883e115a529c6281830c94cf182413386ff03561c7c1694a63898a1142530c00714bf115c52ec3e108b1296e23885a094af0fc45aa91cc94ab0c3c28d8112922b142c48a4a5389920d82528c623221529362b784c50619292639684510a7210a2523ce110422385a520c20f18d528fe7378e790a2a39ca51ec499061928ee240840494731a9c33e486f911621ba51bc3bd0ab528d62f285c10a0612a418683e122f528ce0c08094944f049c09780f78ada03da510c023035a049a50dc28d0a6e06440b9824094273efc80d8114941b210400642299fee48fc27b9248844b089411482d29403130c223840093e71ad44efc50b1345271e20083ef88f60fba4dcc5610a7d268e4d184f0862f002c060405780ae0c5a4d1c05725ad264602b90468087015c021498d80ae45b2364c0570d910cfe02b833e929f015c9a3405180ae0142498c05714b9245602b935a921f015c986428380ae0a0a090c0570241231602b92e28793015c1e4484380ae4b6a380c0570e01210602b90d485ab015c16a44a980ae12a23fcc0570ff120d602b890e9067015c9e9483180ae4f3a0dfc057037d1d5e02b87568bff015c2ff482580ae4d7a411c0572769200602b92de8fc7015c954474180ae4d1238ec05723911b7e02b93108c2f015c960461580ae4c82309c057263d182602b932a8b53015c38e45a180ae4c0a2cbc05724cd156e02b91e287df015c8b743ed80ae46821f5c05722110f9e02b90f487c3015c835438580ae41f21c0c05720b90c3602b861685a7015c1f7427388ce115a0e7c05708de1014003890e822f294c48a8117070106461968190839b021c9eb41cb8032079c1249203080619e432b865b0c4a15ac36f83570e5d072613982cd03cd06c60d891f8829b03940a69296827f049c07bc34f029d01f61f8807c819710ac2014057a58a015a030ca770489015e30483e10eb21e143ac8061039e072c06590e71046015c5f682d301ee16842cb40f781961d6402b806117da0b4c1f881cb039e439c4118bf100fb001458d405795b2072c0e780cb21ce208c3ac861300ae1824030854700fa07241f3819d07d603dc09f8bb112ed04fe3ac861300ae182403085470196072c0e790e710460f9c1f583ed01ef01f40ce8735039207341f889090a3603dc3c7888710962c7449f8a790fb6121c186859708b615d441e813f030203e426d8800827f0e140e481cf14a2073453c80350ab601f409f87e310860d9a1f5c1cb039e032c87388230eb2018461283f10b510f9e03e81cb039e032c87388230eb201845d98bbf07e2146c002884b090e165c58d8bb68197032c00b8ad9176a1d64618806113462fbc033878f0fb624cc43186090c2a12b43ac861300ae151c60d807d039e07240e68b370a36061c1878a3b151e10ac60680351702007c02c40cb97de015c3a0882300c2268c3ac83eb07c22b642d483e7019516a65d18bbf179e060407b43e7904601844d1874100fa20943c78fc307d6184c3ac85a90a161cbc28d8a0d0e8216a428583eb07ce20ca412c82300c2268c56c83ec8e83208c2d484f700c2306c3ac807d142601844d187951106136c61545a98b5220d2307c6bf09d916a603089a30eb2184c02b86090a8e01f43078b9d20e60024201842b15b20fb43c78fc3030e30c21f6c06117da2ff407b8bb280c318b431083ed0032184c30786b70d821b0c2888061155a0b5c170800d005a1d021f6c1cd039e23e43ac80570c2618241f583ed07c220942a18841066608ec41885a9118a01f2420c60900ae184c3ac88250a8607340e788f907da18d4016918d108120c630480570c26150c0e681cf11f20fac1f683e1066608ec49885a99062189c21f91730b521964003800b0d6e2ab436f82e6906320c45c38b79041e2dea498c07d0392073453e48c5918a043c0869042918b) (ReplayFast.packedGroup 6 0x1aa433e4cdba43e110460d8b9d0849306e12f9184981f084c0ee4a538046294a290c54d0a41273e1f889ce812b019c04a4285850a07fa603c59b180d03562ac80d497971aec80e4333869a0cca5d2c26717490f2e36183ca900703b44014a8f8bba2a3a0d8c6070361074601381d08383041c0e0482987e620a2247c48f12012eee1f888ae975f13e460d4ba787ba2eba2cbc9d70b2d0a8e01282a289ff0d4c27f4143803a050a5bec0f121192dd60048b749627142c589431180220c42510c0eb1441072600c81c8968f18b48dc4ae78c46498a069c62901a50c66008831895ab00448274ac7869a2b1a540c4ab181d1d261cd874894db170c5d34a6b8ad22a02506c5c514d506460768190850318bc14045f98bfa17e243dc0631fd9199640786648f9b0fc43e647a78e421ac437183a120ed17d60758126845718a411587290ca917862698053225512de2ff8a0c891f006420286e10d0910b6217821116fa4582142c01d004611949a9828487630fcc536430b8c4e2f2a0d4cfc30352103a16ac565061900f601e810701e217d20a9c4d301c500f601e862f02a600f2101c62f02a7002c84d829925d6080c56a8ac704a100f643f8fc315ce121c44383f3000a145c43e87cf10fe1f6c7e18009007a103c215842d080613dc0d4830b07620b540998101022217840a9925e87633f043ed80a5014e044401c81f285ab21fc28b8fc3081e10ac7e088830062002c0048bbb168e0b5410681f304f603146fb41a99f821f6c089803903e900f6243888707e6001428b8883001600f4710923f19ea2d1c0318e01168a35c201ec87f0fb61eac09981130222178405281a9091e10b425b803c83530ec443e87cf10fe3f0c004887b0f4e06a40a9810109ee44ea16ac00905aa38549688cf285ab221c1f9800500622eec66d8afd05aa35d266dc0090802002c9688cdb1bf602fa5ddc0090802002c6b68bbb018a02fc968846723ed37ee23387049bef35d49688cda9be7091411f834d240137be25e863d221e42bc2184dd38c5a1f9a040c4cf090a02042014d87a28a1a125f7c56309a60c32577c529061914862d68520947f28fc5778f390a2e3d3a577c5190a363cc2523c3ed232d1a962f483b902e606ea15cc2b90d49290600d80c489ff0b1482f43c5948213fc523437797de2bbc35987670dc60d5c1ce826505a60ddc12883c50ab535ce2e185e3061931a62e185e520a930ee3188533084130e68c98be0986b2f6c30ac5910619184e2d0846708da1854309845a8313269c1958633031121562f185470c1616921a1c04304a10a0e1a1828310a930c61bc912d1646093a617d27b0d32060a615c2fd06020b4a613c0270c623f52612c46f20d22b4a610c6bb09e922062be8881269d2f4e5e9923d1837496483f4087a16e45f422790a924ca08dc043805f182f0d548ea4c15885e488c5f04c1381e21af41bc8a3698230a7c12681cd0181303e01391de981b006c06b80ce95d700b431a8202839708dc22781ca8887189c21f865308861c8c2b58aea8ed31d9c3b48484979710fc5e54c0b87e21e62603cb7506fe448c006817d180702dc600c3c325a513fe10682131c490d066f98c011bf504ee43a848881ab03ec1a084ff01aa04ea600c5151bed19de16486770d5d08f6166823c97ff061c4308be0948331c45208c6891a31b6c4684bfd9df632841098f548e931d2448e408b873e022a5fdc5c30b3e4f04359928687df20042f183ee97f3158c265852f230e173c1864bf787ce1002579c2f122ba083c57988e4938f005c4e34bf58936009c21d842297e7119c1864bf1a6764eac3964b9ba47e4b447fb84c517352fbe359910097db083c5954beb8ad616c490382e697d3001c2f285e901892f9e1f988ac903f0fcc40f418983120f5a5f2c58d14352f8e285935697c30fc430e4273892609ca5efc70b1066125c9444bdd8f12481c26041898312081c9b48a7897b713d42798bd98a5a2f5e283830c97ab2da48ae4bd389f20bc492e4a8b80ca2a2a048c0912536024a48bca77221a0df6265848482f747ec27b859b01e6245c1be82ed020a05fc0bd4bd180322ab25e7c61f0dcd102e201840b099a20ca5e6c49708ad2f2e2138425179328045ce464d884e193421245f38be602ec5254bc58a161ad41fe86630805050e0778527028604aa541ca83222e0e640cc4a3d894e28f25e1c5192242462a5e0c5c9061902d626480b4834f0bb40d348f1965204543f0c7e111e12efe2f185a4976f1c445af43218c66087c19082008a130cac2844bb5861e284a5d9c0f500ad2ec635f91ea86670ccc10e82d2975f0f7c19182429467018c5194bad85f6156a0d1c5e9175a168c0d280bb03452eb62f491fe975701941f88a8a972b1b045ca48038c6214f4196870d250a200a5d4c851111a147a5d3c5e509860c325d2c26117474cc4169472f8ade1cba5cfc3f30f1d2e762f5898c8af7004c222917d21a615ec2b085c90bd6280418643b5876a07ac0f4834d0c2d29b653684da973720cc1fa859308b1045e227801322fa045c92143cb879615b452783889733120485b4b978cba22bc4838a9c972b0dec51bc2e9146e0baa3fbc0191202079c17682091ff64bdc27b87f697271aec27984f10b0614941864b9182fa05dc1cc930a816b02d45224b8f8d46482c2f28477002e)) (q (ReplayFast.packedGroup 6 0x13ac0998e7d16aa4a342ef45b58a16196c186847d14722b8a09bc5ed00820fc432d8f6d026e16d4186908b08fa2b8c202917d000e0024653813316aa4a341f8917d194e04cc73e85df8aba04922dac3f108f2056c1fe8a77194e10ac2238f0102663da410982f1181e2d5c15cc71116ed04de1f88f6d0bda010432d84f70a0e1384271830d095e11e40ad8ca7026604dc5ab8b550572111c35692031e024124340867d05e23cbc12987530fca460215cc3f11eda306460e865b0cc23da4388872d144a281c2d7845f10e621b446c88530bb2283c34c868d13c6230c515415b88f21124803404187e238bc1f8865b07e6144c2ef870f008211f423c830d1ae614bc85785311cfa044c1878f2f0d860a9c07a904917d5044e08987e10de501062ef870f07e219844b1815b12ce0ff42028a770b6a10ac0098f01194e19ec4b284b108be21cc46c82b91ed2084c32187b100810ae631b86510c96255c15c896e8cf70f9c53182ab09d247aa0adc9630bbe1c3c1f88c19183a196c283815b12ca0f9c2f58961080249cc186874512a1157e04491450d05056e258866107e60fc428984f709ca141c27084e312da16bc2ec845f10d621b443a889510a6122c2bf809902a2056c08089510fa2064c2af8675885649ca0adc15102ae056c4aa935112bd177e1f88c19183a19841f989710bbe3db433a850709c225b433d89630b5e1c4c4b089650bb212c422f886b10ea2254245857f013205440ab935312a925861f8865b07ce17ac939830d1a8213243ecc07112351c4e4b184e112da141c27b865b0cc204044a887d10fb61c4c4b283e70bd61004939830d0e8b02248a284c70d051c4e2d783f307e2144c2ec84b108be21ac4368875112a214c245857f0e262d5c0ce81108cf725c42ef867507f611e41fa908c8ceb0fc47b689670d8e1b2c4b9895d05d6173c240833d1a8245148fd895103023afa175c3a1080a29dc00483070d860a9c1a58a0d05d5177e1f886b5122a142c37187710cea0ff48cc85df12c6178c7f38bef1a82451448d807112a119d61f8865b090211e46a091451ae625445f181811fe1196e33083f307e218442a585630aca15842b3840324e644341fe801308de1d146a08ca71c5e3d9c29385251cfa3dbc099896712c2196c35a86e30cea19ec8a2896f12b225446f7806f12ae0d8448d465b92e20fc41f98f671eda1c4436386cb1ed225cc4ae86750742196c80783068e8b15842b183fd08de100c009800924e6159c2b286050c22182c1f985230a5614a471d8cb51f223a0c099896712e21f64865859f17f63e3c38886c71f161d144b950cb83360fcc4b68b911d9a064c0ab89508fb315942b383f30ac6158420183fd08de148c71d852b1d06004c65a813312e2443478785291f22144c08889550fb23f748658f8f06ee1572865c3f30e2248bc7c582090c4e19623a2c745032d42fe2cc8a1aa1731c444cb50af9f2214b47b74a6989ee0bb407e80fb0dce1ba4942914514d142a63a3916714ad428628c82f109f2496c8c8509984d6240284bc50b06ed422e35f847d0a0e16148cc4ff9a1fe3fe48c842d985b2471a383c707264d39be327929c906b0bac1ca82e68b5310e4128449d8b1a39ba210c49d08ae127431688350842116c2f385a8906b20d4139908b211b17b44c644739ae6116a234c47308d20c32845c5ed0b51418e58687850d360f7c8eb46f5861e47b48e986f499e3018c0338cf08f7b1ef44434835800e20d2392c5e708b5087e39282390565087610e821f05a50a8e151843f15012f7e2378c2527a210148318bdf0a2112ee25d83510e5e109a560cb8d1582279a841c56d02551dae359876b0dc941f62018751080106460bc819105f641ee1b882d292972b5c8b3894aa03f432439c84a50b86407c80a81b30b4541e60768b9494f303d43fc429b91ae15a4186428f851e0a6c2ad8a78809f013c3824f4f8cba3d3a83bc06719b941ae1b4839d0495036e980812a819f0b4c411801b01b6033a82fc2ed061207fa82ec58d0b0629c42325059981e4156898916090bb144c42e455184261542829c36924d20b4a828c2d3008649a219cc0f507560e8419c504f86f23012823c51517c222149b35045804e4202821c51509f20ec281dc515163540e6184922903b9409e407881b0ff926864d09180a03b005c23d83fe9587159c6b943b7876e2b0a80ac02301892ea61aa814e88131774204854f175140460f18438a01f0d341a981fe83f30d340fc4b35899e038a509c2ed05e205847bb41cd8e7243242528c05053e4a8412681cd0185045697686ae814b0fc40528a13022a4ab43ee80a70f2902961f8900f10c6104405480a51669403e3ce871501463efa55ac55d02ea05f42e38ab4a01b4f1c22c8473061940267fb934d247e3ff646b85691fdb128c1864fe58856495a7f0c4a106193f7e88188089faf48bc86891909fab0d649b54fcf88fe0ffa197c3a7065d21c62ec88710d993f2626384569e9f0fcc3cc4a7994f2093a57fcaff1811303627c8746852b0a5416940bd8016035c60683b9017939e63ca87d31ff539be2c1830c9cbf1b94374856b240d0f46217821111560f422bcc60d0c0620cc2bc933a9bf7130c4908b9c9bef170c87b85a4924317ac4904c698bca29ac63485c308a641820fcc2bf03f208ea679c30d08f2) (q (ReplayFast.packedGroup 6 0x1d5436587e110d618e451785cb142921ae4ff85cb13ed1f861f883f31ece14f47418539088240f465a833f8fc2259c19f897290870fcc7c68f931f1e1d547418f8b07e23d9c1ee83e907c60d341ac877713de25cc5188109135606f401391cb145e18e44ff8441196a1f860998e3a8fb31abc99182cd15d51e2e00b80130bbd1c4e30686110e251d6e0b884848e8b26940bd47138a221b5a36dc6db145627f431e89be8db71b6c4d8863913751b6e31f863b13f51b1e36d809f12921b1c4a646db93521b1c4d546d9833a267c49180a113391b5e21d840307fa001c26191848d9b14e457746b3880a200420145859f9a38c222fc449061905ee22f804107e60fc42f6877f02f63dd44dc8f770a7e4d742a2860b0aef0fc41f9910d1e063d9c0018ff708060ff46a1801308ba095c7188ca916a6203c3dd8fcd227a3b046e2859d150505ee3bf85ed02f6002407784e50a8e158c201417b87e21dfc3fc8f6f08be3db42898e2f0aee05ec5d88f6882f71bbc47787d502f515de1f887f90d7e38bc3bf8f6f08be3db40208f6b0bda144c75f857709ee1584283830d0b0a0fc47b78f6d002e11ec20084d1088e3da439687110dde281c51588e70cce229436745859a82064c0c091eb1ed21cb485c45778ff20fc475f86bf1c5e117c7b680411ed61dfc27989a30b0a10e43f180171e0235040c9825705e206044bf897b073a15da341c3f11d7e38bc6a081930cb706044bb45c78d26116a22fc28308bd15de6ff825086fb2c4c1be8bc489632c4c4218bc488bf1acc1f983f10ab210842588d4320e20e24315845f0a7d15661f983f11ece18b483844b1802e2e6a22fc5e315890e261f883f300823dd430c85630aca15841fe86e3179e443422e875305da2dec78140e995ba03a48fb83df23c90bae30c8257041e2c3a151c46d17e5052e52783890295010632d804108fa11e40bbc5ed061904ee2ef864a823343fc71d40418082046432d866121a605dc09d83fd087e10ec15185350a5a14cc18682b90d6a1dc481742b98b562bc41fe83f3267601cc7208e431c7a1c445078a07142e25c4258855908be21bc27e407387fa4cec5788405002e10ac53b8073057215dc1098f971d0a0bc4099896712e2257436382eb12e50ae665e8cbb196e1c4450b897101f2265c2e382a680e701cc6468cbd19760ae465b407380e615de78a8f111cc63c5c1b0c711026625c2039c57700e63a2474282b9857248ba039c13325ee258c4ab87ab06c2202448d81db245e01cc6a9457787e22d5c7d18adf25ed0a8e020813b07fa10fc2158a7721a604641f98cb51f1638ec787821305463e3c91788090f5622ac97b86431d061c4429e8f908547201402041cf90120a8c3d585df007d04ee020865b039e100421d8bd902760fe62f6883282770fe40348041039e100421d88c5087e10640bb811907e63e3c341813b0aee4d0209dc06907e228945078a070bb212c4366813b10d51a0e02081cf080210fc1f981191f16434c65a8c2d185210ec46281770cb61c5c3888f910a7a14e4741830d0b5638ec3b0813312ca258c4b684b110e10fe602081cf080210ec462843f083205dc86981190cb619841f983f90f1617b418685ab0a0e173471d8d4d196a3e2c7c786830e223e4429e904b1d061d84247813327ae25443ec89628d070fcc5128a0f140e265c2ec84b108be0604994886a87f301040e78401087610fc20c841b085605dc86981190cb60fcc1f8861907f214e4857852d149235347878cb51f163e3c10987110c86281c3ad88c106c220445a5894887f313dc1f9830d0a0e35347878cb51c763e2c7c7821305e248bc404880f0f561f5401f92f71fc6177c74190ed1d99073e0bb800707f2073a33dce3d03023b3a2afccf91a46353c6998d5515e6354a0e7d1df008102260448d8682ef0104209840124e60ff40bb84c70abe1324257860d083a198433d8937123e16f422f88731226073a325c1331235073e32d81cf0c96144233dc041082649cc1fe81770936107486981190bbe192e271862080df192c03780711391192e4c3807312f5177e1f98d4d196a03246e741cf8d8a198436c86d7129905de020841307fa13dc9019273080217ac24390d30232196c1f988c510660c3419f85070b9a35347878cb51c763e3c1788177246241fa0bbc00900060fcc404880f0f821f547fd8fe31d063b340bb90870336373c06480ac8233073c13988c527a1010632d83f307e201047b3846f0bbe14fc5c78d4302323b049e892890b160c341f3815b01622f3426384c9195214446e28feb0192436c36d8945126a252431c8f728bbf178c2dac5eb08a904660a883f107e601047b3846f0cb6115c309870b0a7e2e3c7188b4f1a86060435e865b008214fc1f883f31e063d9c237862121b218cc7b98f31041e25e4344823f1fd6004c0ad833f0809010608c8040826f19f434486208233196c2378119093a11542f582ab0619046623780b109c20142058c0b107f9010632d83f1008204dc23c815b194e0bcc27583fd080a29dc0a484c5088e134c8fe8007002e3c0408c8f69017e35041098dc301922492275d3e103fd04de020865b026e1394283830d0a620f2a09bc04111ee196c09b8ae322fa2ea40ff413780822b0c153404187e238bc2f6804107e204dc48a90970b6a11e40ad8b13194e) (ReplayFast.packedGroup 6 0xfc40208f6b0e8a3dc4030850b1eda1d5471786190932100411b845d1e02095c19fc2f11531073e030874500820fc4299852f0a6e14945aa8f711ed6370c19f850b0a0e04d47b6830d0eea004c3aa8449080237ec2678a11129a027c05081cf13550cfe1f8804b00c214cc0208f6b0e8a3dc419f8013086613fe7b68755093513961ce89ea89370fc46a086bb080a100c4d18e2f0996121407985cf0ba23afc230c181133110ce1f885331a82370c5aa85370d7601048d484031346132c2428e2f01e6174475f92af033a196a19fc3f1009601842998d411b862d5429b8ca70da2032419f8e2e809701843a2804107e2012c299852f0a6e14945aa8f711ed6370c0898f6d0eaa046409a84fd0c1a1dd450c901d088e298c2f085011422253436380a1039f30044f2413587e2329c7b58f711eda1d5428387610eea073c717411987e2010403085331ed61d147b8852f0a4a044c7b6875516aa14dc034803102321384283830d0eea38bc3c384af08f611245148973141627fc09a85af086621942304119802e04ec22f84028227005c28591a9027629fc201404b80c20fc408c8113001e012c0298f0101be14c429380ef13e608b611684fc87f30f947b4422d88f6112485b849881bf0fc47b780411ed61d147b880611cfa037c2b1844f0a8e3da430185e304424cec1fc42218a160a9a06fc061235e0fc47b7820909323db41168f2f1c5e0c3c1788b2a80a7148c29a852d0882193418680df0f0e23e2025c119022608dc110800f00c20fc4289813b0936158c220844900a6012c1f38dc31ede3cbc18690810bde14c475f8e7d033a1b6413d8bb48937443490185610a16138427284e308f62f6c24c411380c20fc465385230a5a13fc3268113061a11ec90141138a5a044c11f802d0c9a180208cc0610062046424d85230a5a14f4326830d08f6480c11f802d0c01193600b85071f9d180600b85230a5a0c34871901c8a7b018408c849b09ff14b4291843b09fb04ec186449b806201843a2804107e23dc47b58f6f1ed2005c165856308a2183423d91a926820fe67b6877507f10b2e03082cb01de27cc24cc3f11ed23dbc0208f6b0e8a3dc49a08f6d0eaa1c4451887750b96173c1fe43f98eaa0f963888a30859717b42a3861113190466030874500820fc408c8f711ed6005c09d82cb138e100c2988e2f0f0e142c73e81330eea3db43aa897285970fc430080411ed61d147b88031088e0c342f185311cfa0a9c2858761047b1dd47b68e2f0eaa073e09989728277141c8a0411980c214b4089c43f138d01861f983f11ece01842bd8cb5087e2a04089853d0a72271c2ef86d109f9044e1f983f11ece018421f857b196a189c10485131f22044c5b992b31d063cf418791ed10361f7c08c41138d1a0fcc7c883f11ece018421f8a810af632d4313851308863fbc387928506b645ac71d81130bd6107c5e4849910660b2c3c5830d07fa246c49c85d101f2247a089c3f107e63d9c5b992b31d063cf4099830f022501861f883f31ece08f421d806107f20fcc09d804107e23d9c11e8419088210ec209856308561d140bb83f31f1a180c8a081cf20c629da0e7c3f31a9a32d41f88f6704123c3c11f81cf273901861f883f31ece08f4220813b1f223e2c0208f8d0e8a3e4c7c793410eaa1c4451887750b961ddc2e783e507c6018211ec3f302763e447c580411f1a1d147c9823d1f1e4d043aa871114621dd42e58777221a0f8c436423d82760fcc1f88f67008208f427f864d108617ac20f88310a86192c24d860b0ac248da421c3f307e23d9c21292b3000e002c02b823e90630fcc65a83f11ece17ac20f864b05961e2c27e464d87e604ec11e84ff07e23d9c015853b0c960064294c701047d13fe1f983f10c5a3d9a11ec3f307e23d9c01080132312158411e853b0c5a192a11ec3f307e23d9c316864c82770fc41f98f670c6214f429c8529027608f422080130c9508f61f883f31ece08f47c58209196a13fc54083f307e23d9c29e8e830a7201047c6842b087620cc36691411a9a1f8453b8f0f1c763f7c9ce47e18d62173c371870f0c8622fc3a0c7af25ee38ea27fc3f3196a0fc47b3853d0a7214a409d8631059613fc3c585df0c9610ec41991410d99192e60d898c85971b4416580171836039a27fc3f107e63d9c29e84fd87e63a0c71d833f8f0e192a09dc3f31d060fc47b380070042106c0138047131a100465a84cf08f604ec71d423d87e20fcc7b385290a7214f431880411f1a1d147c98f8f0eaa242c421823d005a107c01080270486373c1f282bf05961ddc4f2894d0142284211ec0410e8a0fc41f98f670c6214f429c85291216210c5a3833f0fb2476411e433f87e20fcc7b38b470d9a14a448580411f1a1d147c98f8f0eaa0cfc5158a310b9e1ddc50383a50cd6275219fc3f107e63d9c5a386cd00821d14318853d0a7214a448588431f1a3e4c7c787551d063e2c6168c290e2e1f843a08413088240f465a84fd09ee0cfa27ec5ab09fa173c3bb8a7710d513f61f98a2f143228444f589730d3e13fc09989d909fa19ac4448a0b10a620c42ec8a288e830fc41f98f67168e01047c687451f263e3c3aa8f8b0412477c3a08f0f03ba203445c86d509ee21b4517863913fd21b62e78777278621ae1f282448fc30fc41f98f670d9a01047c687451f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4442e182a68223010408c9235080501861f8861904a62d0436d8f7f1ef638cc7be8f050eaa0cfa02ac04b00c2044402a811988a6286a02ac061022217ac02a811300960ff42b183e7093a0aaa089c56117ad01560888061098a015408884c3009601842708458822304442b080610ac601560fd80548223012c088846708e5044622b804a81f7199c4e940e98a4614b415180e90a5a148c151849308262f641fe40e984e6127422a40618096108403040d782662562030c04b0c26012c1f883f304123c0c0208f7500c215142a087450006304c7608ab90bd6168c22c845d08e2350c9ce8257101e1eec2c24061809601041f983f100c203a407d8f7501ae0fc41f98f031e62008c08381111d82394c0d68fe710d2294c15f81f90b7e0492088c20900060fcc1f88fd3002e004c6a18e31273a095c0c08809101e3f043dd87f503e63f3413d845d04a2294c22c835f033615d40b340fb80c2012c295853b093e0a8c22b40e980c2008c025804101ae03a423a8fe681d30a5c07d40d78c26012a030c3f307e2018406b81111e6200a4074411187e20fcc020804b0c26350c7ba82091e064e744048fc103e609ec07dc24d25de2cea074c7451699037e014801d047d035e02580d708e229849a640d78096005c2388745213e4d342f080d7012216d206bc01708e2085c22c40558d860152039c0f500ab015451b40618842012a02ad00f06d20dc430b86de80a74cc43c2404b8082012c30586110ac6158491b80610096148c29285610ac62a4c165404b8096037c540805300aa1834030813b0096037c013860301ae104c03983f7208a03a2039c06100aa141c06f8533087e17bc2098419085604ec02580270c1a035c02982090a2629dc03982b9047e38f470a8e4319f239049ce88791011037e03080550a0e183430180d700a6082402083f11ed6329c73e854709fa350406f8f01273a20243d586bb0a0e0fc471792f7085607ec93783fc81bf0fc40208f6b0e8a3dc400c910d14ee126c228875517f23db202ac1110096035c1f8806100a6037c07d8e7d194e01047b587451ee2015411e80170d660882088c0d707e20184025805301be03ec73e8ca700823dac02a82090e8a144c6a089171e024e7440487ab0fb60efc1868113122a38bc09992f70076044421580c703360ff426180be82270fc47b5823d1ee103ee296802709520c348c19185087618d4886823e81bf035c029804b00c21d14020850b01ba2f640138b4681bb0fc409a8e7c81af012c030874500820fc429a80ef00463dc47b580d70a1613842838f6d0eea38bc3aa8fe71a822a0c75f819308c1035e025802300c203bc06b860d1fce0fc402080610a6a3dac3a28f7100aa03747b687750eaa25cc50c8e2f01f203ec4cc82f713d50376025802300c214dc07785310a6a014c02a8745008214f45f180190b4a06b409281f914a5035e1f8805300c214d465387451ee214dc07785310096010427e830d0116006471780d71eda1ad42f78be324de171482683fc81af0fc47b582091a823c049ce880b116a20243d582570c321d54178867308ba0ff4215803f01ae0b1413c83a509c9035e03785d313b1022e011900080a7012c03080130116400c029408b8026158c2b0840280a7012c02a805900c2014c2838bd9061a14bc0454053a312014c04540598026006c22480dd00b1014e1f880531a8201047b587451ee2004c030820901ae3c049ce8257101e1eec27f86bb00060fc48d489a308ba38bc0798fcd1d7d035e03087e3054d022e1f880531a82004c02080df0a8e08dc78090f714ed014e025801b00aa018437d811900a6035c2b1808b0a8e17ac7e3405580c2159c1ac8055029e04640298787011714c4089822c80ab0d642b3814f00c21e1c29b83f1011635040208013046e015429e917d0931022e29a87868097018404585230a6a106c5ec8787009623e426790d28097022c030852308362f6421d85350f0e01043a2850b0a0e1dd427181cf00961b4429484330c9a194432d85af0266065c9a0850112e21c447d387551f3d196e4b9803513fd19460cb83e58e8a32fc0208cb90eaa32f49a083e5196d19364a6891b0b5e04cc65f8755197116be74387551d1914a66ea8cbb1aa616bc064891a88370184294841b0c03200415344339c7e391467c8c6d1aea1d54219441b811614a421f80410832106c737918914c629dc9cb823e8bdf1ad481785cf0b8a2c4a294c08b00c2100c1fe80070a4614a48c18a6d054d14a60459189221a14a22d7ce89197604cc72045019f363e543aa8f96871b25cc518894d13fe28bc01a8639196d022e0e7804b00c2082402083f11ede1404045801322fa3da41a9853d1eda12649a087110856015450b8971071a03ec717453d8d6a46a44d1840321ee03bc8d1435387e201047b587451ee21d4c3aa8f6d0d6a40ba045c50107e2012c6a08dc300823dac3a28f71039e018465386d1019224e41a9894d0eaa3db435a86e90dc638bc81692850ca2246c20183fd01f2022c48f435392721d1402083f107a6247c71780fd01f224b448d835323e114061f8804b1a82370c0208f6b0e8a3dc40e780610a16141c7b687750eaa08dc65386d1086703244a6423787e201047b587451ee201842858f6d0eaa141c3ba823707f30fc47b68f6f089e4cec1fc42378026) (ReplayFast.packedGroup 6 0x1d541a742e7859603d4361926f05ce0bac85a8fd3208a245419f41b986720b9c85a8fd3004e006c48a833f01ee06e42324339868e03d404c84af08f211ec265838706ce05ec987833886cf0d1c1c384cb08f611e430384af01ea1b0c937809900a616945e2866309e60d9c7e9801b01b90e1e3038bf5004e14d456e436781ea1b0c937805307e23db47b583390e8a01547b8877500b61d54653834f929a27fc01bc03713810ce602983f11ed635047b68ebf183a306407a86c324de09046fb8339032638bc0c08989131e26144cc85dd0a9e2a3c3ae8876868f133c07a86c324de0b9c85a8fd3004e006c48a833f08ca03dc17581b98a0606e219fc05300821d1403080dd0c010bae12084650b2229c2173c0f50d8649bc029923507f6010423242cb802649120dcc05307e2329c73e8ebf01ea1b0c937824108ca0fb406e8e2f090204cc6a0819303022542026c04d037101ce3618072857f02a4050892285731a9422d40f78d8603d423293e101ee0b9a14bc6c301ea28da139c3f508c9071e4aa809f12c907162678a4482db0084211414787e60fc42ee851c80a71084029412d8a061272093c3d90ef60e8448040df87421dea029c053025a037c233905d08b5037e237847107e60fc47ba8d4301be049c0a3859d0b2a05968968c131619051e1f983f11d82049c2378f7508da11c4029812d08ba051c39a85e70389051e1f883f30aea350c00186191ef241e41bd8b951cfe05b471881811f9a26244c789830f721eec2ee87f3119605943398671075a06741c384b506ce211c245412780a6116a087c50b0d6a13b2029c4a100a501ee00183f307e2032405687bf0f6601ec06fc25304ae18247814053884211c41f883f3025a114c23682a300a6350c0e3827301be39fc7188b911d82064c0c0898f12ee042c087819d12a226046e2834f10d2051a091c1811c61037e1f883f31a86041c14b8f730d1a037c1f983f1085611342b88ca9024e04a401180290612371479880c90422048a06fc3f307e2041c14b8f731a8638c45c88ec1032606044c289950c7218f44cb8979265a15cc06f8126852f0fc41f98d430a9618dc2258e3117223b040c98181131e264c4c285d70a3e22444338435086200c425e84bf132a124448f4273884211bc1f883f3025a114c23682a300a63dd41e382970aae1a3434982731ee6112c329856b0e461c9c3c285771eed09ce14b8557020e108434c86930d1a04b4229846f08da0a8c0298273078e448c3c286210dd60fcc1f88f791846307c7ba86f70d623ddc3ba87551452287c5188a2f0d3e18e429089ff14d6286214bc4530e7109ce22987391251071e2108471025a114c23682a300a60a5c13983c7038d09ce210812d01e20fc41f98e310ada350c7608193030225444c78977021609ca14bc00907e20fcc029854b1526100c7b9844d149a15c46548e310572054414b42b987e60fc4729813312d225b44b389710bae16b42bf88971116223c27d87110a390a5e1f883f31a863b040c9818112a204cc139c0ed1cfd014e281860f09da1aec029423d800603241088816846f251449a8639129108b60039172844303241068816842f109c3f3800b16f206da0fcc19d1355073e1f889c1142227fc24490211f7905de9988a9a82cf25cc08489ee826b0da4021412d88ce11b403083e71002116a08cc47101e62e42074c061100203a423683e708b503a603080e907e20fd440083f3054e3d9a074c06107ea2004153806108260fd48c48563085601543a2804107e603a493d85390d9a0a8c2e78cb51f163e4c7c68e8301fa27043f087551f1d03f610982111e1e264479e40e980c2104c400845b01d2018420984190e8a010487b906281d301842b1847f02ed018603085c90ac205da030c45d0e8a01041f983f1221a07ec088806101d2100c0038017246a460c9e08d411c5e17442e78f671e023dc47b5825701fa0bd43aa8f6c81d3018408881fb221a117402080e9256604649e090f7025a13cc30f8425000e2632096c3f31e1e3e347c58f3d1a9a0bac12b869d202609ec98940e980c207ec0748119802e100a074c3f107e63d9c0208485278249bc17a86bb0931018608c811108b612742b281fb0bc62e4c56184e90b3211c4236812d01d2443422e80550e8a01040c9813507b240bc030413587e204d412693230db63c146a282571ef504d61f889cb135a27344e289d512b225ec25983470c7e00e407c8436825b059c24e8930823311c4088910d08ba01543a2804107e60fc430c81190806001c8c18e311ef23dd47818d4304ae11cc2b2812d1426187c1c48a990eaa3dda08cc4710222443422e847300aa01041f983f10aca10847ba81cf1e05044688683f307e2044408c813508423c0a09ac5eb0546159409a847108ba015402081670842073e1f983f10c32350c7b982570db61a745a08b0f138a18fc4ea41678aca0154311812c826b01041f983f108423dd208cc1110bd6443422e804100060fcc1f88f0f1ece3e3420e841f0232192c8c48017246a35342e78257026a077c40787bb00f62a042ef413585da4eda07ec6191332286407e8a98823304441f883f31ece10740208f8d0e8a3e4c8868f0f0bd601547c7875502320c343ba8565025a27044ff8a310c7e3e2a08cc45d07e6186423f8d4d04ae2a641788e3a8223)) (q (ReplayFast.packedGroup 6 0x2bc4d69013011a09ec04e869b04a2266c25386a50702085a057c263006e014c1f984811f1a005c05f82530cd22adc4e0832f0ab20f4a056c0850902020413186ae810b014c1f98037196a3e2c03083f11ece02fc59a85df008e0824042869d059a475c33c80a90856152419f823e815319043d8803e808f014c1f983f1006e011c7b34085817e2cd4030803700a6177c49e808507ea24e42a683f7085625141f98d4d196a3e2c6e78c2d18520fc47b3845d0006082401f87b50f5a1ebc15a87b7206622fc03c86430b720e3c05485a7090e0f8405680af1282176c1d981570afe226c44b913911161c6427d40a9841200dc02983f3085632d405f85df007e1ebc40d800308ba35343da8253109e3cf2042c0bf166a00dc02985df128a0fcc7c5806107e23d9c2a48935046e18f4492823f06b6006488682430b620b140f5408180c2014c1f983f1006e3d9c261834680c3014c1f983f1006e3d9c05f805500c211ec26684cf273e22ec7c58cb50bbe011e07e8924806f02140408037099610fc07480a8806f00dc04080bf00a6011c020874500aa14cc291806108f61334267939f117605cc6ea8d53268206120b9c60d0a160a2c36b4047806e020404280f3017e014c9878173032637541fd8503008e1b0c12082eb146a11ec26684cf205205b46a98beb030b3e5c65d80c9046d011e07986bb1876130c61a40378d8a020404280f3017e014c01b804b23d205cc05485490326140c0c28607098611e426684cf2052108c61d816d0eea242c0158047071a0d842d7900f04860f7c0de81c70389064e05480f309e2100c30f9226815303cc0b984cb07ea10f430a84ee806f02a404280f3006e05cc36282eb0102014c30884c308f2132c266902918761cb436d8f94806f1b14040805300821d142998061006e132c266939f26821b6c28040a98d8a02040298661032602a43a2853300c2132c266939f2682073a054c081010a03cc02991e902e602a41fd83f504820bac51a84cd205230ec5f881cf8db63e6a0c9c6610d8a020404280f300a61cd43aa803702e61dd405483fb07ea061426184cd099e40a42118c3b02da2fc41c6802b0ec1061604280f302e60baa054c0f302e613bc27885910c3e1b5c1869235275900de362808100a614cc05480610c1a132c26684cf23121dd44ff939f129a00dc1f2406181d210fc03040a9810214d4291853300a617241fa8bd90eea1334267939f11764d043b0838c81030214079805307e202045f18f6d015201043a2805507123dac7b887550d860a9c93783f50eea01845148a11095e13342ec81cf145d02a6120808180a602fc1f88dc3010a170c54285910b363dc40408f6d01520bac232847908f6133c1fd8f6b145a35043aa8a11129a0324050809f194e27949cd89aa8153014c1f880811eda02142cd8f710b86010402a880109c23dac51680610eaa133426789ff145e270419c863d194e45f47b4408180a60fc436185c3017e370c04280f3261e142c1f789a3008201544008d41090a004c0408611194e032449a89250072246c17988d2810b0b9c13982e704820b9c10d836703f2014c1a785e90b1e014c1f88f71017e2a142e18f6d1d7e370c60e8c1907e638bc05484811ed628b43aa89ff143e28444d584b3013e0674204894d030a02144cc40a980a60fc47178ebf017e370c6a081930d0606044c4809f0152247c58f897c86fb139c0fd434f8b860d3c0fd907286cf07e402983f108f6350426784c30c0e183475f80bf1b8638bc0c981811312247c04f80a10d0647fc4be42e780a602fc1f881f91b8601043a2805507123dac7b882e700c21834303847b099e16941be87751eda0ce43aa8ca7129a28448c7809f003a4abc4d542e787ea18020fcc2e703f2132c21f80e883f302fc029836705ce4abc299852d00aa1d1402080610c1a13342d2939f178a4d043ba86db1ba23b3c742850103f10e2605f80530986248403043878c5a487a173c273070d071e1c482e70e22071a173c2e714390e2665b81331c790e1e1c38053098618b42538427069e002c0b99060870f09cc9ca41c7997a04cc72141c5817e25944aa81c70152246c0e2895a86c302fc0298d7518b237446eb8d8306c237521b3c53501de00ac1b390850846187c1fa84f086cf03bc29a8dd307ea31a4277434789964e52088c1c7123502fe1a380bf098604441fd83f50a062e74536824082230d1c05f84c306ce1804088436788ca0d1a1a7c5c914e10d1e05f805307e60fc42558f66867f471c48042e7821626a207bc019096d02fe02983f307e202fc7b3802723063e2c07b842b099611040748cb50b4e10a479e863104223e441738e8323da1d0440d42e7817e014c1f983f11ece009c07b83f71fa503de02983f307e23d9c8c1842300a60fcc1f880f71ecd0a2e30f80df0e620f8c1ab933c81bf187c5e780df0dc506e6011913682e7170c2e484ee81ef2d1c07440d78266255a05fc3470d8606e417384cb01ae2fd49598c27004e411429a80c1017e198c1e181730515035e0dc82e708f20b2c07a805301ae119498791e901ee288406e40d783720b9c23d805307e2350423c8f6b0596329c2658611068e03d4361926f06722f8c28589150fc638bc06080bf1e020f0c0d6817304ae39f40a58b2301ad0ce61f887451ee201547b58f6d0eea) (q (ReplayFast.packedGroup 6 0x3a67f593d101d21a020d9c507036607140968091038f132422b41c58a06141c4988240836716641208bf7275d069e1ce830703170fa413c4173888e0ff20abc4971fd903ee01b89d901f627220a9c4590e92094209ec6810cfa03a61d2813c81af083406b407580de24dc48f8075124d01fe0778531004606cc5134053825a1162025c56900a5011e01b8047009603a4864817314ee01fc1fe8ff70162115c22c8153233a158c24e41538bca054c1f983f11b8a32a47818e311a8603240c5906f061a247c2c58156831724e41f983f11c62182c2b785711426246c49680f905ee247a03fc047009603a40b9827b00fe00dc2028457092a11642f2825100122e4c21c407f806e05cc53b90c904f60fcc1f88dc519523ddc781818b049a4bbc0c9801700fe350c13c8e3101920fa417883071259064e01b8404831700dc0b98a7707e60fc47818f77195243246e2827b032638c40c58d4308ae4f4417880c9125a094401b8a0d05ae04da0c9c01714e5062e07184c92511061630186050a2105ce01b81730307115c22c85e5092a20ca0b9c27b206200dc13d845708b244b424a812d0431055e0c08ec0827f0024200410b806e49da074c04b01d2004c01b840081d3004c01b90c914bd030e86480af94be1002050c0a1011902a62c182aa8143140c582408d88ae116424a849c8097011c13d803707e60fc47b3804b002642dc8d48f691eda023427b85030a0e028478092030152082412485b1018648e47b8833d015e3dac8e18755145e18ec51840c385da0fc47b6862b0c5e3dbc797871122ba07bc46f88e90de102fe1758ebe815300dc901842b07e20fcc7b3801323523db485b8f690152187c315862f1ede3cbc3888643118222f43ce88b903ea47b48ae8309034e39f2054c03724060fc41f98f67247202a4057c3f107e63d9c91c8037015b09ac24740a987e23dac224830d07e63d9c01b801323523db47b887750eaa1e0c1fc40a187e20fcc7b3808d1c5e141c28184f7006e004c8d48f6d216e3da417880a1245e203445c915d0daa3dbc3bf87831ee20c343aa815b1ed502861f88209041e0cd4797408d806e0d92025c04707e209ec01b8ca70096480c780808d1ed20ff410983f307e23d9c27b850b1c5e3db4178922f101e20343ea88b91ff645743698e7d1ede2d5c38786bb0c561c340c1830917da3cba046c3f1006e480c78083f31ece0ff42008bb11c5e13dc28580171ee24c647b68d411ed60bc43aa87e516a5012e023804b07e20fcc1a48f668097011c1f88ca7009600dc2288f690c1a134c268808d00821d1402a928d1ed6028453b8f01042626ec4d986670cd6270458589ac81430fc43a28f7100823dac02a8ca707e63d9c28584eb1eda1dd43aa894d138200cc4b9408d84f6011c1f8804b08a2131426880a107e63d9c01b919d0119028630f869a811b0fc47b684d104f6131426984af1ed20fcc7b38037011a3dbc99d8711140e28ac4a48a0f055e02842468dc310ea030c18b88cf0aba13d435087430cce28c2046c4d1098a09ec0f1404b87e60fc47b385030096014e2b1846480970fcc1f88f670a0600dc1fe404784f600dc1f98061008e020404e8053087a480c86980a908421524787804b15da2a046e986db136e2a24741855712ae042c4cd40538102023413d8061008e02b4316803721a602741f98421196a44d46e780bf1e7a084413e827f0d36105c1c280af01d2172c53b914102a6014a074c037136626ec1f989c10cfa199c7c640af87e638ec2d58037047e17848fe801914ee05c41f085cd0af202ba05fc5a7094e48044d2832b264d02be1f98c2d006e35342ef8937127a251448d8941123e252425c85d703161be2056c0370802001c3168426811b00dc869827b0102011c0548419011902a602a8aeb0e8a0104030809d084200dc1f98f8d1e7a32d410889bb1366199c33589c1135a0d8c1fe409d87e610847c5408d88261a6a025c04b0a9208fa023c081008d021609f812e81031b0c81b404784f6018401b83f308423e2c0408dcf008e001c0158021005a43e465a8f3d0422093412882c9010a2d048338607098e480c543823f057e26d2042c3f31f1609ec04284b71be5011e13d80810c5a0fcc7c5869d006e2d1c02380410d56487c21380e7196a10ac04282091be602a400c893b0bbd02161f98cb504f603f4492921d0bbd011e5a383f304f602043168f8b1682472c3ec82cd059e446445d8f0f15da098c02340818c5a009c2559135230a01048e086ae80c300dc85b843f0c4e0ff42009203000e005c8c19173269201549cf8aeb0922131c5ec842100a70fcc65a8f0f1e7a12ac10680478bbe249201bc3f307e2186422e8053006e3d9c0308081008e10fc8b990290c4e001c55685c9010a09ec12684a704a60c342b584430cb22b9c34e82091f1a121458781711e1d021602983f307e200dc7b3804700c245cc0038aad0b92189c21f87e71d06111465a90290102129c186856d088638ec348813312b5011e030805307e600dc1f88f67070e00dc02983f31f16021423f80ad008e02340b8823e811b018402983f3017e00dc1f8808d1ecd011e01b805307e611fc03083f11ece02fc0238f3d011b15242d384a70701011e02983f307e200dc7b38cb501fa26ec316847f0102018405f8dcf04c6039c023923b1e1e) (ReplayFast.packedGroup 6 0x15407a86c3006e29dc7808035008e26bc02d82ed05d21d244e0807ba3d60d4a02dc003008e0fc40ee88091f820a640f98f2e809301c4030803702f61afc8cd4035800601c41f8805b1e5e018401a852516aa14dc02a80370092142c8d48a77002638bc0a58f0101ae329a024c00300e20fc402d8f2f006a1d147b880411ed6015403080371eda1d5403d89c1009229dc0c98f010026083465340498092018407a80350a5e14dc02a8745008201c4001850701ba0f2c0098824809300d4038800307e201047b587451ee23db43aa806100b63cbc2978537008e00dc00380491f7e204c452819309ee044c06e86d51c5e112417892031e0101ee3ba8a2d05550126038800307e200d40208f6b0e8a3dc47b6875500c203d45aa85370d76011c01b8309106a1fbc1d589e5009225cc0848c03135501260038c17156201241ff405b80e20fc400180350e8a3dc40208f6b00c214945aa852f0a6e01543198189134e0f041a2832b122a007c01283ab1eda2ac4525875502ce26aa01ac06101ea00d403086bb184213c42818120806b018435d807b09e200d427b805a80f71844303807107e2000c7178061006e002c09f80ef01e6131426984491cfa052456e81b7194e04cc0888dc280b701c41f88003006e0184717919d1eda011c22386250802480c00b8f011a820bc402d8209245e20244068fc1117207cc3698f2f0e1e142202dc2f100060fc432c86570e1e1ab43698f6b11ca20445a9403589ee1844257803700c24674038800307e23da401a84c50892329c02d807b00e20fc4001803700c238bc8ce8f6d0dd6307460c80470a123cbc1088af7136626fc4db89b51036204c38b85dd028e1f547ee888d245e214478085bd236a092202dc42b00060fc47b486111c5e01840238209121614247978af710361ebc97b8e7d065a2f2a01ac07100060fc47b484f70c2200dc0308e2f233a3db402392031e020bc403d8035041248bc4048fc124661424797403580e2000c1f8803724063c0402386db09aa00d409881030fa21f4c7e0880d2466303c7978ca70026007c02d403580060fc402f8ca7042624944d8803512ad01ee39985b106a21fba038c08100c3000c1f983f11ece00dc869807b090e0fcc00180711b9e0fc47b38047006e32d40308055013e027405a8f3d047e08f40b88d4c816b000c1f983f10e023d9a04fc22d2355018600183f3196a0fc47b3807b013e03f404e80610d224e7a04fc00307e60fc47b3807b00e2011c4d78691016a0a649cf89251e7a02743c5809f0bbd01ee00183f307e23d9c038803700f6001c05c843b080102e600183f307e23d9c01b807100f6001c8d5809d21a632d40168f3d042218b402380b9049a1a6c4d782c90cee1abc98e823e8173011c00183f307e23d9c01b90d3196a01c403d8007235602740168f3d15ee206c3d782110522039c04f85df007e249421580552729027e0018047006e0fcc049825304d2404c787407b80060fcc1f88f67006e434c65a8dcf008e477c84491830e8a015404e80fd0bda26bc4da82c1161a249493d809f0aae266a038c00307e60fc47b3806f804e04740e884ab053e2a045a38fe7009e0302001c03700e2071c00181531fd5000e0728071046e091c210806f07e20fcc7ba81c7057a350c01b845708b2168424385e50d224cdc781827907b60e8c0918ec10b16000c004801302ea32a40cd80bb1b8a032403d894d0cce2512001c03704be0c340019069027d000e243807100de10841f883f3046e350c0238003001a05d405c8a4b26ee37140148ca904423cc2091c1c7084201bc1f883f31eea01c401b84570d22039415e82370b4209e41d182430246350a121c037130e26543338998838f01c407282bd046e00dc1d281c70b4209e20e3c037038e1d0c22c41c780de071c01b84590e16454a0e3c03701ca01c47e281c70d324a220e3c3a5123a1162072c06f08420fc41f982371a86039403a914500de10841f883f300e200dc3428f7503c6054e348845680eb00dc03a40e580e208dc01b933708ad01c6126803700e242dc023823701ca24ac01b806f07e20fcc210823700e2350c85b8ca9019243246e240e5838e4f5a038c037008e276c037842107e20fcc11b8d4302a63dd41218feb0d02115c8a2897d00e224ac16384c927ae0394139c01317bd090e01b85a11606108403783f307e23c0c0a98f751ee600dc02382371a86404c79890c91b8a0c7449580c91952007c2cb415380de10841f883f3046e350c02380370cc2054c4f082431e06095c4e18fc91681090e8e1920282a7198401b804713b6199c0a989e4846f00dc22c8017006e432491f83e1006e1f0a037c42100dd086635d8b930b1a13ca10bc45503f312547f041ef87360bba085c4c7251101be085803708ae1164037804103de03a4263905c83df00dc22b84590b060712037c03708b2160c22b806f038b142c8ce83e707f901be01b845908ae01bc263849d0d2209345a0844b025a0ff2037c10b04b600dc22c85832482115c1f881c5049a093c53a8097266e078c7628d471c6a01bc3af41e3806e03ec0e786690cda28120e7c037141619ac5174097802e025a0e2c10b04b600dc1f882530b4207147838f811f0a38d483f880b120a00dc22c85750c320a5c1af873e838b00dc0238297048e276c4f2866713c1)))) (q (q (ReplayFast.packedGroup 6 0x9c75f80191c0a016428a8eb109f24fa4821922510fe3f047e980a703e500e60138ebf00b2145410482491c0a0bb427c93e922aa21f401c8aa0804f0064758805917a20c2c08d84f7004e39543f68bc31b2a146405183b0823700ac18540fd803231fc758805900ae4e2c7028c370412035207dceb118fe3b5402c8ea1041a381406e8ed300b21adc9c98ecf100a3afc28a842f22ae042206ec4f905e248bc7eb8b2b101a1bb450140d58a320c3c87f901b23d902d61478250813f06fc1b89052813b14542a8405d80062ce202cc0591d9a027402e80d51daa027c08e8eb0813f02d475f80fb1caa146c04f8ecf061e037207dc05d222a03563ac80591d9a09045dc805d1daa027c76780d51da603ec08d8eb081f702d475f8c7f085e04844fc40d58d860c0c3c483d51cbe0f343a440bb8bd2289a052c01d025501763ac805c813b090423285e70efe481202ec05d1daa3a845dc80d502463b4c766805908ca13dc70282f101fa3b3c4668c0e80bb3a8476a8eb100b23b3423284f702463b4c02e809d1d9d01767508ed51d62048c7698ecd00b211943618bb901f6140c009844f1c0a0bc402e820904722cac184827703fd017676a80fb016a3afc76690a71caa052c187851b00ba029405d41239d9a01645dc930e81f731fc106812103ea204c7ee80591d9a119428580fa824301647668309061e39545dc828508ca07fc9f0812a823b18bc56a405980b2046e76681138d864102088c01301f104262a8898b20b103f676686c3209103568028c7e80b3035404f8ecf016a3afc75885131d9a1b0c07a80dd1daa14dc292852f1caa03f47508019134638140a5811301ca31fc02c80a51b2903f676685131d62027c76780d5016a3afc1078fe9225e204c2178fdd18fe004c07c80fb9da648bc70240f9922a42d206ececd01ea1b0c06e8ea100322ecc7698b2911ce22944d1807b09ee457a06ececd01ea1b0c05a8ebf041e3fa48978819085e23b463f8b290026277c76940d5813e3b3c05a8ebf1d62144c766830917721b0c0ff883507ae035400c82fb13463814283850301ba3b5429b852f1caa052c0728c7f00ea0c4c83d40e5826610b206ec09f1d9e3b345dc830901aa1e2476986c30a2607fc00c89a309ee0bb48ae88df01af23a437740d581aa3b5431580d5204a3b52053c0a71b290356289809f1d9e0c247588bb9016a3afc750820f01aa3b4c46a87111caa15448528c7e81ab3b340ff82ed0d8602d475f850b1346004c0ee905518fd027e311809e817f000c5b740bb8036365205cc13314a902d6316809fa12a3b3204ecaf31c0902263248d9480f707fc1da83d4807b1bac38f80310d6e0c0c03d8bb9186e146430d84c10dca13dc36484db064600f42fb8a7b1d7d01ee18186b70f12397c5d3832906660e6c1744075889a117a038c4f911f501862618bc080b70ae412740558bc60b52024c30f0149011e2f18ace808b000c3c94041a6ca05f201bc5f10e0d00d63cc8003808e01c41f8800300c201242858f6d1c5e140c28384f7006a3dbc01b80451ed6010402d9203080249cc7808007002602246a08ca700ea094c0ef880f101a01543ea88b91d7e040c7fd915d23d204c473e8f69220a17d435681af061901d601b8681092201d202dc07100060fc40228f6b008e01840248e2f0a16141c01b805b00f61a143bc83a70dc20e6c1b6897f224e3afc0c08d4080f701c400183f1006e01147b5805b015a3c0403080490a0e142c88284d10082011c12981df00aa02fa02dc07100060fc40228f6b008201840248503006e016c99c88410d52291a02dc00300e20fc403080451ed601048f48ebf00aa48e402380490a163db401a8f6f006e3c040ef82530d021a14322876f11a23da454a89e880ab01c400183f1008a3dac02380610092142c7b68e2f09ee00dc407880d0faa22e47f186d51a821d4c9264045808e01c41f88003008a3dc41418060808f01c41f8800300c201242858f6d1c5e0bb41788f010d8603d40ff82e900320ed2022c0610092141c330850b0e6a1dd4023807107e2000c7b6875513ca38bc27b8035006e1b544f588e311ca1f544088103020a05fc02a8f010032480c1fc8ca701ba03bc02d89d903c20af44e0800d0066008c022894c80b700dc038800307e2012427b80610a163db43aa86d511ca204471788e30faa04140bf80551e02480c46f88ab0a0e198439a87751416094c7f981cf2232193c7b4405580e20fc400180610092142c7b68e2f006e077c5a98253012e3502024c06100921194153804100aa016c1d0891c80b70154038800307e2018423280411ed601247b8807b00b60f5c1a583bd0ab6078c161894f18560e7c7b68e2f11ee1d544b98a1901f2266203dc0710006018423286c3006a011c03d89e480b701c400183f100c211940208f6b054e178c361804906f2091c2d281e30c1a0b0c8f586ae80ab0154030846500820a9c07a86c300e2000c01a82e90e9201ec4f5405580e2000c1f8806108ca01047b582a70bc603d436180491ee200d402383f305da07fc17487490fd6015442a85a513ba2794083811b0b561d5406a895a80ab0184153846500821b0c07a82ed05d21d240ff805500e2000c1f8803714ee3c040eb8f6b009200d43f58369048e215407d831b129d0156038800307e201842328041054e) (ReplayFast.packedGroup 6 0xbb40b5430789ee250a17bc62f1d7502d604f80b507a90806122820085e70a64938932525610bbe014832921350bae02e81fc85cf0b2426f42d5a3ea2f82167c3b7262d071e28d81c6859b1c4410986428593220c0cd42c784a605d2162d07502f50b0e17881e2857f483c97b42b9910606aa15ac05d10350abe12b81e2855705ec3fd81928007000c5ea428980062682142c00311b909fe001916484fb000c5804277800639e2134c00313cd097e0018a8a8487000c5cb423d80062e3211bc003146507f600181fc812b000c04a415580060552000c003000108b6001883c8457000c4b54227800624fa111c003164d0886001893283c7000c49741e1800623ca0ebc0030511074e001866483a3000c90d41cf80061c6a0e5c0032799071e00188c8837f000c3c741b780061e320d7c003116d06ae00187948353000c458419b800622ba0c9c00311590626001885682fb000c30e417b80062132002c003000905d6001882e82d7000c4034167800621120a9c0f501f5051e10491ce8273142c5e2821b07fa178c0b5412ba73e3fbc22191a6823b145459e40fb8a164c3c5f185ef177d032e240813b04e2449c09c8684813b206c8bc40218026008466d408980062aea013c003116220441069039004d021e00188fe80bb000c3cb40598a2610ac61c402d841e0172013c20d00b90096013862f207e00b401280271dae19748788ed0805b009c016862f00b100b6016832b004d016601380871d9e3b5401681471da63a8402c83291caa42847024087805a00940139049207e3b5c32e8ed1053204aa016c027005a3b3c08e9343010e18bc0134087828e3b4c0168ecf1daa1c44750802700b2021c75f8515013a31fc00f80fa805b051c7698ea1005a032c87d8088805b3a840138629028e00b481f808881f7081410480fa8113009c31480890049051e2a98026825700dc938411d804a009c02c8ed70cba3b4497f92750532426c6ca8d132402007c01480631d7e31fc72a842f11f9022676b865d1da24bfc353829921361a6c0038a010be212b201ec125263604aa012c027011200f43198ad518fe016408e8ebf028e3b4c01283090662395428b8ff91c0900960018059023a3afc0138089007a18cc56a8c7f004a088c767842f0c3a218456b890d1ca900960018059004e022401e863315aa31fc08e8ebf003244640e9820504a6395401285171b2a456422e882f04d2344a08ec027007a0cac08e4147a66a00f676a803d028e3afa0a4c42f14ad051e02c80890032043201ec0031daa022401389910412088c767803d1da62e34215813f970a480a01ec02701120c4463f8991044600f476a4089804e4fb404440cb804e045c63f8059231a30bc2898e551c0a0bc48c884f908c621f2044cea100b23b540448ed301963b3c388813f1d7e027463f80131d7e3b540868058827f000c76a8ea101123b4c0658ecf004e18d408e83091582279c1098513243e31fa08ed09d004d032e75080891da6016476a802d1d7e2f8444293e91c0900b601386291da60164016918d087e144c7028fd704122e2c25d86588113000c02c8ed501963afc28a80891d9e1874430916118fe004c854410d8a2a42a2044c0031daa032c75f80590a2a3a840138629021a3b4445887992152204400b8d13273a018c1048088821b032c75f80271daa016428a810d1a261a9c115811d044e1dcc0d582d2823b009c95f8a511b2a10ac0318b1c821b005c24091588197009c31a8838810f1c04013c027010e0434768865d0d723b5a043c0591c0a009c04380d71d7e032c76b811d1da613e45f38747114a145c72a810d1da21d5436a812385da05e2043c00300b238140138eb118fe021c0868ed101963b5c5f388af00ba229444183090c56047476984f90eaa464436785130e1e408a065c6b9004d021e10481231dae032c0018ed1010e4464129824905da006409f8ed316d2048209fc08706060922091c0271d62084487d8ece8243000c144875508ba45c436a410d81ee021a065c087003208242fd4087823a3b4c7588ea101963b3c1078059010e39547028fd715ea0bc40868b2a823b4cd401340d7802618c4220802101ad021e8528ea100b231fc0438e5501963b3c08e8ed302423afc217851716a21544365905882432084013411d98fe3ac402c8e05100a3afc072c51701c903f631880090016035e2138c1b0a722632065d37b004d028e21f87e8810f3a8463f8eb1041a009c35e817905da200c75f90d91d9e303c21788091f861eac7e092a51fa6423c5a48d94804f028c0138ed51d62016426b80d71caa14641878e05010e3b3c065868f1da5032e009830327164c1c104861b23da130440d84f71205021e93290b722fa072c04383030b921d44308848481473a84013801300b23b5475880a31d9e083c06b8e550a3247b446a881b1da6221440291ef1d7e13dc065881c81f73f5c70240d7a14a009a053c1dd01ae2022051c02700b23b54758844f22fa15ec27b8ebf0a2a46dc43f8fc111d2429472a830f23da1bcc104870f0c461962013ced501f603f47698c7f1d6201640138ecf0422028c4638e548147016463f80fd1da6009c7678eb1042200e475f80ed005642c201cc515085e4bd48b040279d6201640138ebf0a2a00e40518e55061e06a440e887f085620ac26d40a38072)) (q (ReplayFast.packedGroup 6 0x1b0c03282cb030206fc3e983d1191a004c0ad8fcb134636949a984f70a0e140c1df8101061a398c09885311485071610880388367011c0d981c51dea20fc77f865d1df24f4494487590aea121c7ff8efc85fb141417e872b0dcd071607a86c314362e542c18eff0cba3be42378621251207141f041b38366011a12cc38d224d06ce41f81b304b23c841e786b7107e4cd479683330a2a34bc1de8b1b16863ab21a7c887069d0f3e41f8e1d107e3cac79083cf066634ba1e7c83f1e460f3c3ac8f2c879f13e441f9043079e0194031842f1d5a36c464b80f110d109660d982590d6e197441f933506660ef41458ea71e3a3c9c694843b8afa019408e443786122df2216c063208509660d9883f04b203a4944828b0d2244b212cc65d1e3a3c9470c865d09f209649a7888305960ccc69442cb80ca06aa12ccea718260de412c8c051b5506ce21681b30cba03d4285930f17c60b2c054843a886b11a4046442d885a06ce85f883f1d5a0a5c50d835f0aea06cc6978bab1c3910b6361883f0cba0b2c31083e188de115c1d3c68901d1014e237801302b6014c20242cba17e3a9c14b8a1b06be15d40d98d29175638620d9c0f515b611c47f3923f03662cba145c46f27a21c2c2d1860b0c1a02ce46b8ae2808f011c78087590166384c782883f1e1a3c0c0be88851e160b2c78486b70c420ccc69080011b461ce4864857508da11bc45984df09ee144c883828b01be18142b98a210b450b2e5f388a50e22068427c86cf0aea1d549e88f06816742fc74f8ef102fa05541118d2115b6368a023c04701663c3c165817d1de63c442168c8d00262214430834e868b0ef401240b381660b2e3ac8f1681673bcc0be8f11085a323407a80b31b4a4e9c1658d2302aa0092059c7df0d860ef40128155068a348c40a8e62808f02cc0238759070a3bf2059c04701661d641d3425984b23c9a1d3c17d03960e041f0438f8afa2eaa1c6d20b08ee48743518271141a27d2059c0b3070a1d641c68dae84b314541148b1b06c60e3c69441cb82fa221428b8893103d02ce0be81a901320e0400080b3066a34346098d2c8167019c0e54047808e3c6c77b80b31b521ce42ba90bf1d4a03d40be87f5039a0a5c9d3835f1c2e05a469341d186be15d412f40b3a17e088c7524047808e3bd485f817d03a2322407a8b950165074643090bf1d3a10bc8478487247e055468f4111838a4a22023c437107e011c00990a7016604446d38b1710d1044621b883f01663a8c00990a71cca2eec3ee83450eb23c7a059c013214e03d414b8a1b022221a41af8575067205f40cd87f5120e09640598db11b5a2a746d540b383a202cc73382431cd9096675682590e79074675480b31cd1011e0e680471b4e314c361842d206a36ba023c437008e323c19983a71a49011e0e6883f0d860a5c50d835f0aea110c02386c503a228340bd87f10166111421687590869111664b8243088a324221ac83f192a3cb4735842f0422090c9528a731e4d011e2218a1b0b060a5c1b480f50d8620fc3ac84350896142c987902f0162011c48e846f07f9112e2168c92888b11bc09b9288886b0a5c1af80f50869110e63c8759085a3aaa21dc46f0162011c1fe43bf833a0efa21aca1b0aea3ca448a8fe71c362eac21a4437a17e304c8968f1f04f606a4216879d191e45e48518e648433142c0588218886b31042168d2c8867055c2348456886305545f0442d87a205ea214d16110c207f2213c42f16391096031831288473f745f3441f9046094220ec65d1f350b1602e880f21f9051e21581a90f3a0c3c8f681470589106e0328024802b00548324419961a49c220bcd7d04be33b2209c06500690bae03182ea881b3a3432e8e868813355c32e8d5087ff42fc6cf43fb86be0a5a1fcc65d03510fde397865487eb06740b343f3802212da1f8c1e90f3607aa16cc2d922310fbe1bc924705764d921f6c01906150f9e3d981b6874f018c1d341b3802e06ca074c46f01d104ae313812a8163119c058404f89a6013a093c5cf024d04662cc811887cb13e45e943bd91a630c41de912c85eb03cc2c382f487c303b4735411f81e6047a1ecc065188d00ee099803a87af353c9d38cb685ab145416a43d3841a03721bfc05d204d0afe15f8ad6823f166c8f48b7506fe301c08f800c87971a2c53743c78c5a008204ec15d01390f063888550856b0ad48f643bf8a360c3c47843b786be15d411642c18086227c16940938582024a1d9c6270d4e04aa149c2f105250ec61bd92a2875b019c67043ab803607321d3c0c9085e08441d2d33f036d0e8600b83e126990e7e1069218871b21a40e6c1cd00460e321cec681085647421c7c06300090e362528c1121910e262b58510870f10846d1438597c20e0644288610a2a2272199c01706650d9e5708c0886cb11bc9e892890aea121c2064363a7a24a242ba84871ffd0d86484903a86a7164c10b434fa36e459c8e6434b89ee45f21a3c06500ce3392113c51b044d0d161878b36867f11c491f845907c2100219ec42b10910ae615c84dc8673004c539433386660cd69a6801708e2297491f4333a69a3fdc91f80cd1ff9033e0678823113d043e258810e83eb0ad40fa433184ae05aa197c06700b90cae0328312844f0c3c113431d80ce0c4a17bc62b05ed0c5e76186311dcd0c4e02e8b208623) (q (ReplayFast.packedGroup 6 0x66478981a903361e74483821b04f600846468af71e22046c3ac81b51cc5086e8968251056e2af20dad1791e2d03861038d231e3201c4780819f0c5a06d440d81fd1e261d640108c8d01920ecc646801f1e2208fc57b821104f644b493482b7034a038452c4207884201c400f8047066a34840318f0d00ba07f40748f0684031174163407180e2007c0e0c407021f4e4c0234071803e01c42039217008d025e00b8481224e09c420280970d0a17341cc877880e301c400f810e82b7018c230410f880e4dec02340b189421a9c1598a510ade293423490df201901c60cf801f00e23bd477d8efd1de60cd41e890431c2101c600f8407033e01c4023833501d202c478f8f2d1a5a3c9c0318f4e8163067c00f840700e2011c19a80e90162043c1c2815b0cba38742168d2e82b738642168d28821f118c69540b18c463c8478e8d250cba07f40d4811702aa1e745b28ea306f244b4927827b034e3efc18482e280e3007c0cf80b103323c3c78a8f1700e23852058c4071e1e011c78a8f171c2a13240ad405582221ad4285810f0c4202c4054849d01be15bc02a821a81d31a9c07441b58002348a0cfc01f028f02041a48046822f146c0a38bfe822b1a9c893827109060b6a069d1eb008d007e0898759003d00de1c38da4803f00dc00f82ef1b49007e01b801f05de3c3a00fc037003e0bbc78b401f822a067c317801f207e045c380803701a6441c727883b1cd9067e317903f0e0200dc08381c10a8a0bbc01282b7034a06742fc8b30803f007c01b8701036a26f431782791cc603b40148329033e0814103824506b200f20dac01f137a1c040838545006e070431782ef004a0adc0d2819d166206d41ee83df06460802177c9bd0e0209e2150cb33037d00de089803685171844025848508fd08061508200844b286c1db8296844327b40be414fa25a491c2f9845a822b0a648964037803e00dc14584070eb20a644de8279225a00946e789bd0eb218bc08a883905e608844608cb51f223e3c1668f8a822b08847c983f91f19034e194802901da053a01bc0d3003f045c00f909b178e1d641018299137a0c8c112836920d6092c174826f264e00dc3038115272d0b1622d84570bce418a0a9c1bf1f86054c0d540d38eb20a2c2038299137a0bbc13c912d0a8a00941628dd705de26f40698909110e218c65e84d322c24d9c7dc42c585de26f416280d31ba231646ec8d83085e49e2162c515053217e4033811d109615f42438e8d272e067437e82c485bb14648a342c5a2362c1a145c28b0e021d644de8dc304f3034c13c428b8eb21c044de828b01a718bc14c91eb13ae09441b882dd01a6130a145c2ef053244b4257801f25d60944129835f04f20cdc012822d00ce3a041628c7684f30a64128837125d6275c8968335051609e49768aab272d0d4e0338d02837b1abc9cb407586a601d20cccf190cba3c4a08cc0f30b32447492084a1023211b45bc81bd07b6066226dc65d1829135628b936689a7145c28a8e8a89a300141a744cd989a197462744c9802e120498c840480fb145c03e434f90c60d3a263c6a90619130e55182d2897b318c32e8c5e89771c8435a86e30f4e0e2a25ccb71198d026e66c865d19a100fe01f809b211d0abe03182ae859b10bc166421994f2086225acd9700ca338a1b3c7d5110a0d9a0a7c207007a3f540a786050ace2e02258ca4b25d101462cc86b500a24d5a257c29925d6426c5e38ac704a112b623892408957084c1d244a78002311a1d2c0630749128e03182570589127e51e8b888937005c51d4499802e27ca1d2c0c90749125e2378fc4867b082419e449380c6019c688449180c62d72247c57507c9123626587688917066c0d9817a8847108c60741b18bca06c2244c47d07f90fde1fb865688ff14341fe447b8c1a184428844778b46181c25191f888e7180c305853f010910ce110876487d3187c1de42fd802627ca0b4c067030203240b4876300f103161ee80c4816b286c2c6858308660bf405a437d86f21fac9d98a9e84331ad410c413b82761204138912714ea025a10cc3e90a1604440878621015202c410c847706f90fa608883e908e511e6264870488e7101c28586b5021e11cc05481fb0162188423bc58d061a15bc06f44738a161ad45f1930f015218842c685470aca037a1f4c0ef0a162f8c98780a901621634293830c818b0fa418d80c488cf001481d44638a2a018c03e446191d607f222fd12d1bfe493a229c38103f9112e35b83bc8127005c240927304e2024c90e41b98e0a06e2121c24310b6075a222c06311d5109e03284268887019400243d19b42018c68f43cf88ae116c2ca82a280a3014427a40c598564dc2026c00717d2013406243bf899e29b40dc438d80122f7c53941b39f86054e4418364822311bc0548110808f011c0a98f011de220fc786865d03663c1a17ec6c305f906ce782846f27a24a245c790c90aea384c2438d211b460ce40318c8b0422032440b827b04a244b41af825f1d3d054e0d98153107e3c620a9c1b3008e054c787865d1e261d6478b8e150a2a0e34012936710fe220c7e182cb239a19d4691438d877a0de435b8c05224e3c546d2815b885a348a0a9cef305061b0c1de80f51e223c6432e8f130c421d6478b81531e2a056c6918017090248744d1868b2209056e0128e1501ea) (ReplayFast.packedGroup 6 0x209a133c291059d05de304801902ee46fc5d2417784ce187c16284a102ed099e3048267038a0c145d240df9066037a15dc3471a2d09e639c84391809099e3048019046a2e9208dc833089901860b8808100322f4421f811b2356143487b840b0a8601848144261835a1072125c011063208d4125826707dd092e1ce81ea846b08cc8de4231a69e1ef47fa41ef89f20d9a01fc42f10c21ebc01f41e986b207920e1c3ab168906ee00087a282af13dc271412d80ca0f9c7fa40d9839a0044045c08b05dd02a620f805c81233fdc28184ad015211c40ab93af025a0364048415f9ace11fc776400d907e07b400686b70606188415d81bb04d60f340af82350dbd06ee18186b7037608c4004938b03d6191c82b41bb86061adc0e481bb00121e240e181e90e0613040f786e483770c0c35b81ba8463137418186b70f12070c1b8836905a64b7439481ef098107a618181c30f121adc72f81ef0ef6182c5ee41c986061adc1e68011063213bc0f5826720ae0b4c2798371064e1cc20e2c0190377240412483f106b6415a0c8c4f90865003600683f3001a064413590990d4e4ae20c8c1ed04d60b6484c414f8cba33b200ac2bb040e493c896826107860b4c5d68b7d063644fc2ca814e801b003427780150576010a041cedf22f2395a006c0190019005615d84470499003600a808303760aec304826105ae003414e8609001a091c13082bb175a0b4c0f4834d05ca187c35e869905890036304826104a6168422e82bb02e20724128835f06e20b4c17d81e9076a08241ac87590322092c21081ed05de00bc006823104f20bfc0328067068e33a43d181c519d50bfe17f834302ea2b4406a8d6c84f30bbc1a9838709a21e8c0ba8d0704f2352a1c3c46100fa01741d981fd1d350d4e17f834302ea119c3d143439a2234642298d1c85ff346c0ba8d9c84631334118809b070e12f2125c1c90c12098415d825106e20b4c17d81e9076a0d640c8842104950646304861301da3f440c88129151a2d8a125c75902e20bbc01a824b09260efc66f424b839604341a98d8a846332bc6558c77118e32c2041c1710576081c927912d04c20f0c1698bad010506ee0b8801903764464480930905fe11d411882d300860dc412541bb84ce00640dd84ed008600640dd84ed068506ee0e4801903da13a427f419184c2099c00c80ed032200347e9802b0376071c094434384c2099c1a141c7a6ba26e4201401582e2005415d80190c1209840e382d789da2e8a0e3c1c90c26168422e860904a611dc0f6801907e209241a68359038e10847bc8f7503ae3dda0e3c25305ae2df41298759039a0f440e389290251071e0e3803502ea1e82274c26105760bec5d142d7998a330c0eb8cc6802b0b5c00a8171039213ac7b34475839200640f684e908ee13f41f8444784c20d0e99782d2864b1844223907c85af006400a84ed039247ac0b8875905ae0924480823104ce0b4c16d8371064a301423a42d785fe0b5c1a1447588ea0cdc3d2840d044e118a00ac019039207b423b801509ff0fc427484fd87ba1d643c2447785f60bfc021847704a1071e0e38d0a88ef0bec17f804306e2254c16941b98cba04320d1c1b90e72432480f85c3034611da27dc40120da1012279c60b0ad61dec9dc44f18afa0092277c2fb260d13b617d823503d113ae3138245003210fc5e891ab20fa17249968ae7090902160768759083215742f686050109071e6248cfb038e3572274c18521ee10120e4c6c3077a0722273c31b03fd071e18781c68393072400c802509cb1b0c07a84e51345072614186c3003203d44d181c909cb286c066812c89c3006404080530215072600c807b05da2ecc0b881c90d8603d44d184f709cd07260e4801900f60bb436180f5134613dc0b884e109c9072600c807b05f60bfc5d986c304d6188495c81c90d160b4c1b888f489c31b0c07a89a309ee1384271c7550cba138a273ce4108fe354a272ce4508fe355a271c8a7032513866a88e3f08ff11fc16544dd84c208c40af444d880a100c22682a289a703cc17e41b9894a432439c821b0371042e2378c2501d22b4c20284510216441223ec47d0a1e1012264c78119e5130e23785a0896b00644f944a78c461df2248c4a5083111fe3e98fe288f307341944475883e1f32234c65d1f25118e770865d1db50b6e02182da88c33e2432e8f82883f0eb4012441da02a11e487942db85b609321f7caaf083d0f6e20e8f9487a3124425a43bf80ca364a1dbc0650f990ece56883611d2d0e76147824c8733129c62c438780c613421bac5f124e10cde7d3865d1f3d0ca67b5865d1ee10c8e896837904f6093c129919e85e70e7420042dd82f60b740cd42ef839a2c5c7e542dd91063f0c4a541e79a9205d4657412183d2079c176825302410b6e128826106ea0b4a08cc4ad023109e603382dc848b0204389421b8c220efa103c0f107dd032e35a80ca8383402419a41b588ea0cd20cfcef500e317f400f403780e200dc0cf8da6821f0a74137905081c3286c14b8575157900de41f801f01c2070401b40e180e2369400f8037080e03846d580e9008d03860388da5006e36b46b78db10cba06841c2857d1b5e304c6c74037806e01c600f80e100e23bc42108ef281c3007c070810f100a038641f8071033e081c78080e1002e3c6478a862d012e))))) (q (q (q (ReplayFast.packedGroup 6 0x43240858db902ee36f20c7cf3f1e8605de27c839c82eb056c03a80e302d218bc0ba857502ee005c24084fb0eda1a1a0bbcd331a76125c39c93e91a1e2bec66e417582ea34cc69d846f07c905d6199848107ca3d0a0adc0e306ee143c3b3850d099101d607187c70c5e18b46988f2f0066038c09b862f0c5a3bc43118f330c3e01d45698bdf193210ac2558db2826f00245ca40e38c5a18bc0718f2f08de187c22b84590e161a5c09b85c52249038e0b4862b0c5e038c23790c906c60ccc093cd3d1b7e042e031815281c700cc0b4862b0c4618bc30f80e300263d1479f80391de5038e01981690c56188c317861f1de63d1479f803901c634cc93984810856101427b8b511ce21c24138921d0796449a071c515077a0094154818e8073145464d83c122c23d0c42f917f021100ce0b4862b0c5e0064113817500663d147a3803901bf12dc7a04039803206e2019c175044e00640b4862d0c56188c3178a5b02ee042c0c280cd0b42130c0e382a308da049c99680df006600e40718a3f0a2a068c69e8f6502b636fa071c21701c6328c2148f64842f3d547128f590cba3032071c0e3194210a47b140e38e222d7c5b0842f0eaa329201ccc9f1eba3d4c7ad842f0a2a2eda019c62f0216130c3118175030a006406685a108da0a8c99680df02d218ac0bb8a5b044e10ac01985750e72116c24380390a2a49ac10b885f1f8623b40bd80e31ea61bbc7ad40e38cba37040318b9e80733d5c6518f5d09b63d92019c1750216061400c80cd0986168423682a3265a037c22e862b0c5e00cc7ae8f6104863d92019c17502d218ac08581850032033426185a108da0a8c99680df044e10ac58485710c5e188c31681c702ee296c28a821705aa08bc64f8f531eb639d401c871103462a44071803314c908be2d0845d02a2006432e8ca5241a39ec7e88609058e370210bcd37188634fc2148d38821705dc0ba80190c5a188c117846f15a63094085847d042e45dc228422f82ee296c0ba822702d218ac311862f045e0bdc63d8eb51d6e3af428a8428845f08cc11a8ca51eca3d641178d3e846b0f0c32e84131a7908ce64f8f5d1ea634e4117c515084d05de00c8177089a128439241858942165422d41778c5606143178175098605da0c2c185046a08bc315817504921e141ee83df053508be11a822f04660a6c99883c885370e5483d423588f6296c1dc85a1029a094414d82a3053a15b43ab805e82eb18ac0ba85c70d2a16a208dc4950942046a0bac175044e00640b4862b0c4618bc7a28455046a46dc9f484f71e86100c2028377266611242e7875a846b188c315801902ea18bc30f81691e8a3cfc113851508aa0b947a182350c360c0c9c5876b045e0b02172c87d114a21fc47484f91652457418482ed09de0924480837305c911563178e2082eb089c00c81690c5a18ac311862f02ea3d1479f8c9b0a2a458442f8883236e13dc2018405099611443058e210a2a458442f8883003246dc27b84050806132c9f48f4306ee424c2424175844e05a431586230c5e296c0ba8d371a7a310c28a916110be220c315862f14b634f428a84df0aea171a13cc693165905d611381690c5618bc2d0801902ea09e46df8b1909a201946c8417588ba182458c825302ea31ec2348c6a844f18bc3168f2f0c5620fc79d80190c12168425b817704a6117479a81d71e6d01d62378ad3184a01d42c4876d026e11520b4c62f02d2089c0cf801908e612dc7a5862d1e6205c4315847504f23cf223ac32702fa197479e8b191ea111ce31781691d6605a43178227033e388c0b88d351e7a11a630485a104a60bce22e812c844f05a43178f3d0c5e05a41998d350c463d243168f310c3e0ee46db82f3044e094c12b824d08e63d2a179ce230672004c7a580af04ae11741de812d1d65089e64e8aed155105a60b4800d08160bca0b4c16905e60ee4199861f06260ef41e841698c3e188c31582f3066611a43168f731c8e35641de83b91db2376c1e882cb044e06dc3f98e8f16ce1ecc80c8a3719820d7c0b444738d2e4a22234cfa91aba0ef41958ede85e7003478786231f16187c1de82ab05e62c8401281551a990bce41f8469041e005c86188c11f1a120413882f288c3083465544538c5a188c3178046888f0ee41b08de488730da41b8905088170ee401b43f1907e3dfa1f7c4a514810f9e30f83bd05ed0f3604f8c048787197482343bf9e9619747a843b9853e30143a781cd094a1ce480f801b16290ed628c86f48767329c4138e7c86e70dcc30b43ab86be22021cec2f124b64fa21b3c38706ce35fa1c3c2ef002607321b3ce7b1ce639d432e83671ca215f421080671be20e1c73b9335147e2cf21c3c65d03410d9e2108e731826112c51f8e77181a37c21adcaa708b10d4e23f8d32868f004c85182dd1ce10d0e27b83771e8505ce2858155088a00946da82f502e5073e03181ce864f34d42228db686330c646c880631a1d0c660329076860b34440008d9285ff095c0964135a24e04d490e42fb97ce0b667ee802c85af005c23891aa854b1f2483f41f583ea48ac142421ba3d632da0d8d1eb0d6e03a2016c20f207200b2050c471014106b615283b921e5008e01181ad08e62a0c0d8859e8347008c0d141738bc60c342a3821b02e50b3e17884e2858b022482f81f482af0bb40ab429181de) (ReplayFast.packedGroup 6 0x37820bac421107e018c0ba8ee1014234720bac1750e1242fc6af4175a17e3a4c7bc8c131f66012628d8048823320fc08c8c7502ea39340779018823320fc63a883f1bfa00340448d7d01ba062c7268119044a383a0c5c00d107e00141998d0082eb0034044883f18ea037419a8d01000b135c0448421107e01a40ba8d7d1c72018c03e80051bf905d603484d70046022441f8037000a05d40bb806300ca367c0c2912d08be03c42584177907e01f418984671d2a4dec74d41758112108441f80371f0a373412b8063058620e47c34005a14a0224210883f006e318c66984cd1966331c03182af000a0bb481d817919b1050e1dd8174811302240e68089009b049c7e593a70037006c0e183b9053e1ce42528be5009a030494583cd028610d2044c12701120a7c0bb818b274e33e20c5c83f197e311c32e921d197105de044883f02ee060e5b68e3e82ef0224602837106f20a7c038883f02ea00947108e15065638f20bac75900e90226093886902ea1974038883f1936323465c806f180a0a7c90e8ca706be0de41b88c47004a01945d5831309e232dc0448cb482eb20fc65f8169824e21a20a1c31b0285056e9e8846f091d027e04f8251051e0ba2093c0f5180a008c88f411b8e9a1d2c18a40e39eb6095c69d40dd8672014c13940d585e22bfc91787370fc9033e95e87390b1a1242066c74d23d502f698b92b724d9022695e807586ea1e12035c06b00ea0222035c06b001a108478c820f1f3501d605e80750c5a2a042108dd9019a355c031828505e220e47d240cd884202f403a8a811bb202047c983c7197e01ac7cd80170626019c01288e11d1a03544108fa6817b0f1c035800d0856108478c8f9b197e01bc6ec83a51aae005c049902706261ebc03392f7004a238420640a3841e0834666406ba1c201ac044c4211c8901ae035857b084232fa035c0bd014601ac2108fa480d710fc03a820d00d62bd409984211d1901ae040857b087e01d47268fb1198e3a4c178820d026602249178809101e1eac3ea803b1ff603fc27b806b155a005c6af40bd810210847c9843f00ea15ec2108e451f4e32fc1e98fa480eb00345408036804700cc0068453017a01d40198169004618ac311861f107e0ef40128f991f36145480b84f1167a137c41d848700ca21f46e88d4f1fba0a7c5728fdb04a6377205ec075006620fc0b480230c56187c1de83132186221c43180bd069e47340128017002610bc1ec40bd9f4e0094032806709aa35546eb81271d1501d603a833302d200cc011862b0c3e0ee45908381077a02f40aa80011b3902f667589191a3501d6311862b02d2008c199861f00ea35841dc83bd0576119a03ac16900ea188c31580230c3e02f41dc83bd1bc63b9c085890907f23eda05ec1690046119c03280630c46187c1dc83bd1b3101d6311862b02d2008c41f861f1f72111c1de8ee8804700cc011862d0c4638cc0068e131c5e0ccc1dc8cf70625008e01981690c5a18ac0118075017a3dbc009862d0c46187c0668e7d21463da41079251004a20547e983ad03e9033631686231ed2083c1da40bd819e01d6019800d081618b4199883f0046188c03a8f7f1a8a0ee419c8dc705d63dea03ac61f0c5a00cc19983b90199008e3168075194e187c311862d02d200cc03a80cf0c563dbc06e80bd01c6035441f8e7d24a235040fa8023083502f60718ca701aa370c92880bd1a810376311862d01c618ac7b7861f194e3da406a80dd107e3db473e9251018a0bec09a832881c7083c23040cf8c5a00cc0068f0080eb00cc00681690c5a18ac311883f066601d401b8f0b1e0a322c0d1821101aa398203ac62d006620fc19986230c3e01d41dc80cd1b8e32ac6a28f7b041a11bc1f083a503064652066cb210626033466f83bd092503360aa83bd060902f603181f480eb00cc3168333107e188c1dc8075188a352c32e808680eb01d46e38cab00c60dfa03ac66121862c840dd81a8806718b4311862f00ea038c0198333017a3ccc79a8d31019a326425183b91b650336009862d0c5e02f470f80e300ea3cd401983331a62095c0b4862b019a05f40b5888505e23cdc853811b147e45a2066c0130c5a18bc05e8e1f01c601d479a8033066634c412b865d1e760ee40578b1908ba04b475740bd80660ee4315862f019a38ac06680bd006605a4199862f019e119c18c83850cba056a067c62f1ae1033605e80330666038c317862302d218ac06680cf08ce0c641c2865d02b62c646e0415b80c62c6469f40cf9eae36fc69e84a3194503360718169017a00cc00980cf00260ccc3178467021a0c6432e80cd0702061422684f71066074c13c8f62819f0ccc315862f1a7a095c057845d025a0f9a05ec033066618bc03a81690c563d7469c84670073018c1dc8dba806718bc3118f3f0c5e18ac316816901c600cc797861f1e8a00e46da83450026019c26840338c5e18b479780e3006618bc311807502d218ac30f8f451e7e00e4009815b017a3f2c31790c0817b3d0401283c31e8e004c083829f180a2b941b78fcb019e02f40c5415b82a242444344127802e3f4a071c0330c5e3bcc019840a80eb00cc03a80e315b200da03ac62f0c5605a403a80e302ea056c7a2833308de432409341758c5e3884199849719ea3804032815282b718bc0b4815b00ea188c0ba818f08de)) (q (ReplayFast.packedGroup 6 0xda074c43901b102f641f80bd01b203a4137839b262d03a602180e881b3093c0878250817b0034044809b107e0f8c10f823901d20acc3948a7d06ae0d4405e8271048e0b8c004800b26c1026e00280d9004a493c138912d04f6493c129809b001a022401b800518b2311c1cc80631036078c7df82ed086d036609e80230c421adc04d800d0112001462c8067006e0c4c06c8cb7022a311a09ec09b001a022400280810d86003401b8c59194e2c9410d40d9907e001465f86c30d6e32d465d857d052631b204dc011000a326a008ca6700e10016008800500e74a4c03840058022001441f8073013603641df813d0522042a09ec83f000a01cc06c83bf0022026c007810705de2b3414b8a1b217e0d7c2ba822d0119036641f800500e6108405184d707722b3404d801101b2019c04687090216145c114410b9cf6197473a40d980e6135c41f80050842028c008809b001e01f48538366814f389c32e8e2c811b3af432e8eb680e72e3c008c011011a01cc00280a701ba3272053c01101ba00440468073000a310c21083b91932042c62a4011811a01cc002883f0136108405180111a723d2c01c807d214a39d2008c83f000a023403983b9159a197469f80631ea210840518011006e0abc03e846705da39ec0bc8f6480230014046809b002220fc21080a300e60ee430485a104a61174053865d1b8234fc7168f5100c604b403e8ebd255639ea053cd391e9600e4713812d00fa3adc9558e7481473cec32e8f34811b20fc03886ff21e24bac14c808d04a2181c250871d0379026e41f8c9f0cba3292046c07125d60a649988ba506421e12039ca1b0aea0a5c1af90bf000a044c039805f18f6310c12f8c6a80e703640444005801a022404d8333000a017e5f28297143601cc0518611011a0fac267805f02960a349b140a394360534053849c800b04f400680a30666022421080050cba026c01b883f0046050c1af837902a6057c6ad8f7508c62eac2ba816508b6094c34c824c82bf003404480370842001404d80a30cba0ccc09e802302860de40a988390eb205bc17884f902be10cc762842d1a3105be7dd8eeb1aca10ec7c041538cba38d47248cf102a5050e09e80a306661084002865d0136050c71a8cff1c92018c0a9c07d1bf2444c80c4143800a20fc127833301460034128816f1bfe094c04480370cba0a74011809b0286054c0b2416f84a215d417c41659ab6118c0aa8839101e41fc7d6415388422ebc3ac86210d6e2dac7dd84671f01050e0c280f125d2004c9bb413d801a028c19980890842001432e8037107e1e8c6738d79027a008c3d08143049e09441298dff074620e46f382f109f22ebc23f85750dba366a0a1c35f06f20e3c6cd413d852e286c85f835f0aea2eac6cd4119a25a1a4409e40e982860942053c6c300e603d4025838300bd028e06e809b814600340448037107e0464590809b0972316c5c780011891026e0068089006e046410780050cba20fc07492bd00aa31cc04d8ccf05e2029a074c00d17ca022401b81191642218421a80e925123f94237850307f903a60068119171e022401b842101d22c8208cc0a3000a19740068089023211ac13180e702a605941a48cc28253149c18d812882cb120c0b74153971e332208cc0a3001a022401b81ed0232330462e8c4b0d860a5c50d80f5217e018c1af857503ea320c12f83c48233028c41f8349036212e2074cc450002315a051c0a3001a022421080050cba00dc41f80e918be32b46648b21218640ec48c809b18263212074c83f01d204160c2816481d3003404480a3171e00dc0748c5d187a31445598b2081d30034044842101462e3c0748037020a30fc2128c82820b019c0a940e9801a00dc62b8cab09260b7a051c83f0362028c002865d18e5028e0068089107e028c0d884bc8147028c26b802310724dec21080050cba20fc0748cad199e410c66840a3907e018c0d8800d011220fc19a84cc800b20fc0068105011200dc08c8005198e4af402a8cd919ae0bc41a48ccd0146029e579885d014d001641f800d08420414659808918c60ccc627810b000904160828175001a022401b842103160c4c1f88013214e05da0c5c00d0842022441f818b1b9a018c009833f1a95062e0828175001a022401b883f0eb2062c81d90c31bca004c11590a71d29062e0828175001a022401b883f1f72430c00981d9214e3a6a082c00d02ea135c0118089107e068c08288390316018c6f5410582320034044803709f20bc40dc87d5110a07bc0829191181216cc2eb8581113622643ff88a10cc200141c9818d0daa095415241b9801a022401b811905e213e440788e303a648bc83f86d50da6197c104820b07221c3c41682b3000a09720d1c11902ea00340448037035601743e988b9034613e417881d30daa041445089110b75068e0ba80dd001a20fc26b8023000a20e40c5c3331ad105d60068089006e0464210883f02ea062c0118f791bc224644078b211f5620e47d8922f041245f4227865911ae0e220c5c17502320034044883f0d860a5c50d835f0aea097c0d191eb0315068e50d8575052e0d7c00680370626019c0508416831737946b1822505223a520bac00d011200dc41f818b02ea068c77086c323d60c4c77441a3801a022401b8119107e42fc927844b04a60b0c7d8418b87fe) (q (ReplayFast.packedGroup 6 0x101400b83fd009e00f40218025000e10ac813886100fa0194055829f00de030492b8d4080ff20fc03f84f7007a010c04b802500e23d1c0598f3d055202b40548017180a34cc1d58e20816701fc01e809700e23bcc41f8043004a13dc007850b257a04ec71093191e8607842af40ad807a010c0838f3d055202a48608fd0815302ac15c4097907e02b4007407f907e01fc011800f0a164414281850701de020403f861f001e001401886230d52114418684010a62001c05d84f480ff00140068097001e188435f85070a061ad488280b30196409c01e8043001e001401886a9061a01fc05440b3801e0014018803700fe131a04bc6210d82003401e8043004a13dc41c8097016601f478740b3801a0ae403e82b0812f0034007809700ca00f4021800f1aae353457e8d231aa613c41f240ab807a010c00780050062029e049841e8147467c002403d814600f202dc421001e0014018846f2512016c1ad84950d4e182c46b84510911028e007831b01d100f60028031039a003c076803d000e29ca03ec37f0009016e007845921be0d6a01ec00f000a00c40e684210086016c12880d9007a05141ac835d056611bc9448495016607e202dc00f00fa09940028031039a016c2108011014e125405184590d4a049409785bf0ace2314058845107f9029e123845708b619e4808407d80fa093202dc00500620734021800f108217fc135824d049e0a7405580a723ce016a053c125025e029c8f840ab801e09ac002803105a207941a6826726b1029e1aa81e8811300a48a1828105a60c7c3178281043a0812021c0430112003c074831b0119028e237800e811b03ac944846f27a229cc24a858b000e07e494083fd118a420a03bc39f0009010e021808f00ee0232021c077008602360448036808701dc038924f04a603ac007836d04e244b41bc8043053e0c6c6da82e305da078c0318d328113493c0078271000a00c414f826080fb003c23781f080ef003c135924e803b046c310400f907e003c044801d00220414046401d8112003c002803108420734008807701462b3432e801d1df2242403e83bf04324af47ad8f5d11820b3436191eb1ea501f6002800f002201dc32e8089003a3be401881cd159a019c21080a306c201f47ae810b02f24dec176827d1ea500760028089001e004403b865d0062073456681d50b421824100801c80ef0544044800f000a00c40e680111ebe370403380a7017234fc0db80ab019206043d9803704ae01da055c089001e001401881cd1b82296c2d08609040234fa044c00f107e001401881cd01560544044806700ca02e40a78ce681730734235826308e2005c0738194811300141bf80888157003c0028031039a02240478005001e022481380ab0cba366c00083351a3102ae41f8d9f00020cd468e408f86460012044c00d001e01ae0028031039a00da00ecef914b634e2007c83f0022003c002800d03320834813801d04f60a7c0f987a510263f748c08253249e0cbc012401d8022003c002800d0332409c1268253225a00940aa828900ce10243d2801d024e3f9a00ec011001e00340c1800503320934129912d004a0a2403387a5204e1f7c3d78031000e002c7e98fd908f2103405c8c33066e4dec1ed400f9e8e19747a04005811e1974002883f003a3e9435b800f00223d1c00680890f4a02ac012806700d600da00ec83f001e0014008808f0cba3d1c00680890f4a02ac0128067006e007465f818305e20a1448c820f03a60d2c1ed40ab802220fc002808f0cba3d1c0068089006e007400783bd249e112c60986c304a63e9419b8f930306026e83f90d127d1023e002883f011e026c1bc80f118262ad204dc00f000a023c7c680111e820034044883f03061e9400e8fa1004a13c40338433023a13e419b93351f39023e002800f00223d040068089006e20fc3d286c3077a0094033806b862647ac1ed401d907e001400783290c5a007432e80211971007641f800f000a0ca4008806b1e8d003e04d83f3011200dc05e8011000a36d404d800f003a493c22582711e8634cc03182c31c4100760028011013602f40078db5011e34cc0558e7121820074087843902820c6c19d837101b5043e128813d01b102ae0028011107e0094033819d03c60bb405583d5055208dc71040ab802200141af816703023882047c0bd002200146da883f004a019c04d800f1e8e449c90e813506be04f47388829045a078c79e857505da090494681fe801f36d4129824d049e493c13d835f0872009409e80671ce206740df81670f8205fc055887b018e34cc007808e817b00140068089017a043c127825304a209ec89380e9006e20fc8098dd11f36353c031805d03c6206c1768fbf07aa0c247c58b7d04da13c47cb8baf1c79043e087824d04f60d7c07483e3017a003404480370136001441f8379004a04f40a1800f1592031c0a58e85063a360a0a5c00d004a00dc0a5820f2466206c40987c5110a3f740558dd91aea48bc1898dd50d6e40dc6e184d5027643a2055c0670155052e6e88067033a0a820a1c41f001a00dc1898dd11a9e3a1433d83f4827b00740768141063600f2087c35f04a609c41bc800d0112001420f802501d202f401b883f021e37447cd8d4f03c60bb471e867b04be059c278819d1f16139c742410f801a0224002841f0626) (ReplayFast.packedGroup 6 0x1adc032834481ab001447d937b1e8903460b88d33019a092c18192650391033601a8063001d032e27b849b02aa34ca03dc00500263cfc07a86c3134613dc3ac8f4500060bb4178807b1de50306002894280b30a0c7a380f500b2006402b80c11e850166779800505063d1c3308059019a3d0c36180f51c420bc40b584e304ae13dc06540cd800a1b0c07a80811e5e142c5f1930f05fa126417a8513193634cc14581091e7e12ec0b98be080b3001407a828301023cbc0668f43261e016409c40cd9c42001417882831e8e1b0c07a81a909c6204427b8b530197268c00b8d3281830064361807b02ae268a05ec02501770194007406b80d602ec79e406b9a66018c01a8065004a00140408f2f01e642b464d842f023e3d1c00c84b501ee43b47108f431e8239c45dd81fd11721ebc875806a817700146998065004a018c01a801921da39c416e806f1e5d02ce00287cc808b001402240ad84f602ae00281f6814f43a400740a3800a19bc54b81de812b04fc19e8990811300140bd40359b6a001401a8db7011236ec210848b1b6502260518d71003200dc04a8dc1006a36dc0548088814700142108db3014e007c0518dbf006a36dc04a8dc102f63f0c16e8d7f14e636ec055812309c502ae04a8dc1006a36dc27b8403080a10ac22e840f09b2090a054c4f9059d029e05193351b7d028e00280351b6e10840868db2812f0c640074095812a025c8638db2812f001401a8db720f2072c6bf4095800a36fc01a8db70842008c6d990710a2a007c5f08d71110a4642049cfdd011f00140c94089806a007c043c6b7010b008c310407f800a05f203ec005059101de002808680eb00141db406b80320482029c34900a5016e088813880a71b0c07a8113006a014c002800d006e009c0c982d918b9014e0028053022600d400680370d8603d417e801f03263f74917802d1aed014e0028113006a003401b86c301ea083c55f82fd06fa05f46cc815519ca02846e8401f9baa014c00f80371b7a00140148ddf010e318402ac01309c9014e0068a671b7900a60298d8900aa00346de8029001a12bc6de4055800a014c6c48071006e36f404390a518c1014e2108dcb000a05f428b88a91ba9013e21782be808700140b54035808636ec36180f5006a00dc41f8dc1003212d44d1807b02ae36f2021c035006e36d441f805509c100d60028db5107e370401a8dbb0312241402180e11b7900d63618043006a36f2021cdb5107e015201ec005181500d600280811b664af46df8193114636d40298c5523d60b346dc400f806a001641f8005009e003c0028023107211bc9e8805b02324a22002c075001e00140358043007a05c4135924f004a43c47388f471a662b941658065030236d43f98095033a1cec0b14075800a010c00790f11c410016021800500e23882002c043007a003c00280711ce23bcc03a8f2f010218b403788391e7a36d47a184f915f20bc479f8277032e018c08a8d3280eb010c01e8e71000a01d479f83490c463cf441c89751e8501d601e80431ce20014007842f15d21eac3d4880910b2303c56b818705da03a479e82151e8901ae03a807100ea003c38f837b00d501d603a803d008639c40028e210266003c3e38947108234cc01283b105960604176841480eb00f40218e71000a3884099800f1de61f1c4a38d33004a0b2c0c087d301fe0404178834280d71bfc47a8a090529010e021807500d600f46fa800f000a0834018808f0eb20094721830f056a01dc57e825315ca024a03ac06b011e01d4002902710c220fc0079289090e423c215807f009f1b0c0274075800a00c40e6806b00fa1084021800f171e33da035c00d00d6003470a8043801a07b40218147001a010c01b800500620734787800d008600dc14f8c0500de001401881cd007a003c7318f0101ca3c44066927106ea2a9424387911e29010e01e80050062010c21081cd001e2e3c813888510c2021403a807d01120d946c280631a1502266c080631a0d02160218075000a083441f808f204e1ebc97b842b00ff003c9e8870b08de168c46b83fc808701d4002820d107e00f402180851d1a008c03f88391d110216002820d0112026481387af25ee00ec25f8ae504a6028c03b83af055a0a1c41b87cb01a205540424089800a003c018807d011e029a021c075001e01f40218085811e009203fc4f901a901d603a8081000a083401e800f011e00941628065204e1ebc1a4813b1a82353c6198d0880eb1b0c41f804f801e4a2402a83a70c41010e03290e91742353201ec83f000a00c4007804f090200f414f841d0eb2157201ec075001a003c0278481007a010c01b841f00f901d603a800f009e120422e803d1a66388403f803d0086009203fc065000a04b40c081b704a61ecc5728079019236d203ac071001e0064044827503d60e5414c88f4809f013c03f81370809013e03f8a7700e200f4021800f080a005c00383fd08560014018804f169e01d401b80ab012e38846da81ab110602147978081168e10fc21e81a51e7a0aa424f85d518121dc469d8bfd0749021601e807f14ee003c202801707fa013c03a80ab000a01c401b80971b6a001c2158031139e34cc24383a50426021479f4075880a002400383fd180a0a7c0378ae5072e06b40609051098a0c6c3ac928100ea0daa04bc00500fe)))) (q (q (ReplayFast.packedGroup 6 0x93c128825304f6017440d91791c960b0c7d7406d81e2009400180f501e2080c759800d1d4620fc7708e07071a06d476d8d15169e095c03c8edd04b60bc43aa81e30146024434e806d1446069c5654003800601e635b8032809f38e47c282ff1a9500ce07a80848007080c03c8033009e025404e8003040600540608f53018a3bdc27c81b50b42182441f8d3708ba094c1188f58818b13e410182f1005606d469b924b16a5030610180f5071a000a04ec0790066013c1018015012a03d400483250016002418584f904060274060937b1e7102761018009167e0394441802b05964dec0e08d3c812b080c00580091c4a0c2c70f937b01ca38aa027c095009e01e407a883f0eb2008c093862105c2094413d809d1f4e3e8c0c88dd6812b013c03c80f50eb2008c31082e104a209ec04e8e42809f013c0da803300f2025467e8075084238ca04ac00b00120c2c9bd807f017a057471b404f809e01e4076838700fb027c00f404f836a00cc03c8009009e1af486c882100f602f42be83f0809f20fc27c807f00f6013c0aa857d0a3235aa019c07900fa002405e8203000603d4019862105c2093c12981270406002421081b5015e387c1798d3080fb003407a80230c42049c170803704a2083c13d804480f303c4004807d00f2208405e8ec680f301e403e80f11c1600247778519017a006403f804f1d8e1f743d784f703f646242158c8725ee43fc104821106122e2c00a407d80f203c400480bd0eb201f476480c51c0501f603e84f901e2034402788110a32004485d800d16223aaa03ec0f11c1a031c044830f115642ac04a807080f303c403e80cb01c63b9c35e8079062e188203cc0f100f23822071c0cb00fa002c004830b26f627c4910807989f201e2065c07d01e23bbc9bd8ee480fb03c4005800900fa3b9418580e51d8d01f628c807d01e2002c0048e090616039470140c78a32032a062c4f9018101e628b804e80b701946a0404b907e129c99a86b50a16020407a8465054e178c817804b0a8e03141d4816106020e2c08883bd01f5012e285846501ea1ad4025856502c20c041c583bd00b500b6711818100ca0b2c0d781bf025a1f4c3db87ab04a601e406389010fee0bb464e80ff026223e479888eb016e3cc2002c0050059037e00282aa81b7001408b40d9800a052206bc00505cd009e002802681ab001413f40cb800a09a205fc00517cd02de0028be0814b001411e409f800a088a048c005153101ee00281a0809f00143a34019800a066a00ac02b009e3bec0b88d3b003238a42348eb9225a081c00a80b70f3d01661dc8034809f013c2108f36809f00140278f4d077200d41c28f611826088475c404fa17e286c14b80591d7215d41af8e77045a013c035cadb00690166035804fa17e3ae402c8d3b01c6013c714406b852e0da41b88a1b217e1b0c076882708d6098c0e6849d05a64d4c1c1812880d300140e54061800a0e1202cc2591a7642fc50d82971c52074475c404f809e15d41798458809f0fec12f4017866a005c048402b80063cf436183bd00063cf4310802b00b204ec7a0402b800a000c79e80811e5e34cc1f484310049000e00280031de6018479f817d02e201ac02e40039c42000c797802b1e7e013c03d80d51a65013e002802b1e7e000c7978e211e8613e417888fb1e8a189435e80bf0e8e1c3c28985170e1a0cb4738402b800a000c7978e210c6e00ac7a1818f09f20bc47a281a90e8e1f5c40885130a2e040c6078e71218204c464d832d014900ae0018f2f1c4201ec03486b71a66326c0658213085e036402783a51e8239c4860809f0069000e71081d500563cfc00182ed05e23d0c03d80690d6e34cc64d823f0fd6084c0128a690302023c3e78fdd02024e740998f411ce24304066809f818a027a001c00500563cfc0018f4300d2108c64d4003800a00ac79f8e2109f2000c4108f4480573884313843f005645cc28980d710723d0c27c8fd72322082443e88db0cb1035e71082f110723d0a015c57b10423d1464d8e21000e00ac5568e7109ee04cc8f7887d0f9e40dc08186b705e23d0a030c0db1e7a05c469980d700c23cba06dc01900b2037a06bc0d51c4102f600282dc80af006402b407ba7263cfc40280051e5e01ec79e8069193610bc52b80e680f70164285849b1e8101a603480bd00f64374797407b817a01ec93e40bd800a004c03489f31e7a02f479782dd203239c205ec0051a66004c03489f31e7a110486991890b9213dc28687470a2605b425480cc80d3001403480bd1e5e020406b91891e7a3d1427b8943218101a603480db1e5e01ec93f40db81023cf406d90c0817b0014699807b1de603ac79e8347017903ae02c84b510823d0203dc0eb09a601ea075cf3d00260394073d3351e890396002810c80f7009402c8f41002603e436180f51c423d0c4d182f100f613dc5cc835281b7001422080fd03f60c1c7a240d1800a06a2030c08107da17fc0b8806109d501f603e9190807b019401e40cb800a03447a086b702fa032c1a240d1800a13dc35b80690cc203540688ef304ae036c00984050806132c24285cf06221ba206dc0051de63cfc64d823f042629a40b540d18d6e0c0c53b910d2772034424681c481b3001447d8f450e8e145c73890c1065a05e43c482ed06623bca06ac0d91e8613e406a40d9801e) (ReplayFast.packedGroup 6 0xa600180868003000c0058459107e0d6c2e0803922fa01640008015005100e6000801500be00a2000c00b002a20fc6e68333000a352c02b800100c60a245908cb3216e0fc2005c83f08ba11bc238800b0072013c765403988de0054014800b08e2124c007400b88e211bc22e8005002a002400681ed06f2112c927912d08be094c0d385b7053a0f8c01f90cf007615d48518baf03ce007a004c003000a07b400580090412083c1068f731952004c85b844f22fa00d42e48dc5013e3b041f486590ad63d9c0fc83ce8013000c00281ed001638c4011800910723dda015c00501a201446e1822b0eb23dba013cd410002370a00dc0050036005400181691969006e00a8027001a05a46538b8316fe323403f80df0035009e0b480151979006e28a8861110a473420891b709be155425985d90b5a469200ac003077100462108d748007001400680030022005401b401180060a5c1af8a1b0aea1b0c1de8005001a47ac013801101a20074861801a804f028405c401b989631c412f8c828007001400681ed01021b0c06980050d86009c00d80030056083c10d400380060014361800d002600d4029837d013e0092015c00918d9006e00d8004804f1b0c1de8005004a000c361802b004e32ea015c003005601fc48c815500a600e46a94003800a1b0c06888110006009c03f84a70086014c04f83448087011c021815506f20092021c6c307aa01741768301104640ac021402b81021b0c02a83bd004a00ac02d800e8057020402a8005001a3c04361802b004e329a015c055000a1b0c1de802b0049015602a86c3077a0014006808123d60054029805f800a0344861809f1d850166002801d013e31f202ac005001a020402a803680af3e1412b8d4a80ab001400680151e01012e00280d110221e743fe804b187d00a603f8dc900a6371405480290666112c66f81551b2500be00289d106d24bbc017803e809b0c24055404b990e2d4c642403d807a3b6c76e8b59011d00ce00280df00c202cc03b807f0066304c9bd8fb51dc60bc40f7403399a205a46f4402f861202b2016c9ed1af500ae01c809f00a5007603b800480371b0c0134005801e006c00280730bfa275c038841f0e3e0b6a00dc0050055005e049907e802b01340e6401180be006c0324005800a01540088005095a02e2008c011005e007400a8019120e00440028a79002e00b485f80e11d6d00be008801d002a01fc00c89070022001453c8017005a05540708d38803b012c002c01d002200cc0178d348007000c002405180060eca020c0030081011e00183d6804f000c013403b8006416a01cc003274d00d60018fca806700441dc80cc805b0074008802d00f20074008802d016e0ee45c78326805b000c008802d171e014405a8096805b4af4001803300221fe400a84c3006a010c17680d1102241fc0ed825900722f9485f86c3052e03a40ff8621063600b41e28bbd048e0fbc02f4039800600cc00887f901a22044261803503b6082400187f917ca02c420c4035810200dc06780468067094c84a802d8006093c126890f141a1a2c33f401d8022108401980351a62007401684d700fe073c02c4035803a00b401984d70772008c01a80610c42409435b8d3d1c560054178815b055e3d72019c4d7005f48fc238845907720e8200ec4d7003a000c02b401d8986005430482530b4211740b88023003a005c0eb800f007234e2016c4d70815005e0158017005a34fa00bc02f194a00cc716801700d500be00190dd1e764e9c01a8827005e39ea019ca5b1dfd00be0018107080e02640198ca5005e42cc77f803b1c5900ce01980a11ea100b6016800e80db2e1c046406581160ee202ec003276100fe00182e2802f00ac2108f3b002e00ec01f8f51042610bc02e8f65014a012c00a405d81320a3201fc21301b23d940bc82ed050a077401f880e80771084001803b1a7e0264018802f1fcd00ee73d8063019206dc3d4803b0426005e00b8f58806701a40154017805600cc02e8f5101a2005c75e84431a7d017601984d700ba3fdc23888d706b501760198ebd017634fa019c02b0066108479d403380ba00cc69f807f088a016202ed0bf005500ce01984ad005500ce7a8817100663cec16b802a80673bfc71683e926f620e49278f65002a094c04d402d80c6019401a81c31d79002e781800d1e6100260ac808e8007002c00180ed01ea049c016800916b6027c6c2402d801620fc00180ed024e03c472e809f1b19002601982e104a209ec07a80090016000c0768759004600b4805857d01aa035c6328021068100b601986b70012000c07680f101ea00b40128e5b071a02a472c402d801200cc170824f04a61adc00581270afa2ebc03e400b8006080c86080ed0406000c0da8d0501764312004c009001a000c10180ed217a431401581b508d23412004c127006d000e07a805d005a00342058009005a0174036800301ea06d40424009824e0174016806d000603c407a800b001206d418583d10166027c6e24085801e037c0328d58805b01740da820301ea000c02e802d071a3d2a03cc4211e6100b600180f5040634d4016819f1c4601b412b812d00ba002422e80c2805b01740368003040603d40b88d35005a11742d0405d84060174006802a80bb080c015806d000603d43ac8033024e1adc17090e9006e)) (q (ReplayFast.packedGroup 4 0x948ad87591c85004e00180131c76428c05e8df48013000c0008005001a00dc00f82f1001201fc068801704a6493c012809f0e2a07bc6e740098006000400f8005001a00dc41f802b0062316c6318009015200ca018c003000a003401b801704a6493c06890c300460ce485280311bb6361401e875924aa036c675402b800a003401b8001003e00ac19c90a500621d64001800501a2027c00b879d04a6493c126827b010500c6178883f00c213e403487591d36138c74b402b8006001404f801704a6493c05c8c810012012a00fc003003e00ac0188cc500c21d6466a40318006001485280311d2201243ac8fae80634294030875900d23a62015c003000a32ec7c7809f0026009485180bd1d11006e00b8cc480170014006800b002b006c014904f0006001400a883f001a00747878f151c2a0adc03d401b8eb2006a013c0671bb100660018e0700d237b2005c01d006d002600c81b3011100060018005001a00042058f00800300047178001002a0ccc67b800e8003002c009803500620004004807f0056009a005c001000a01dc65340018012002c22c85750052000406e83e5003a32ba000c00300160ccc01484590aea115c0028023002a002400681ed0002304c927912d08be02bc129827b057a1a441f18013175e404c11d83f71ef9) (q (ReplayFast.packedGroup 3 0x460c8148007131a181483e400580de2014005912d04f6493c1298005001a00dc0f680bf003a02247ee8fc1008a48cc1e2907f1995002e0378421107e00940058027001d002e002842109e2009403788050016027c008400b80f601f2004c001000a10840068009004a0fa4010806f100a00dc001924f04a6007400d8c6e801300040378003014d00060148003000a0054000800b001201fc009801f00320ccc01590a5002e31ba015c075000633ec0348cee803f00bc002800d06f2493c0c2912d066609ec6ff8041009a01b4525401998ce429400c401780c21d6401640138006000403f8885107e31b471d8e450026) (ReplayFast.packedGroup 0 0x83c70006000440280230012002c609912d048a001421f812b0d22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36107 : (runProg 6 (evenMask 217) (s36107,get4 s36107 0) p36107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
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
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h85 h89 h98 h114 h117 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36107 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3460,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z984 u81 81),Z4601,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6351,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u48 Z2471 48),(R Z7189 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z286,Z3701,Z286,Z286⟩,⟨(R Z1169 u21 21),Z4946,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u98 Z1969 98),Z6786,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7364,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3866,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1340 89),Z5211,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2162 u34 34),(R Z6916 u74 74),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u127 Z3032 127),(R Z7531 u37 37),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z676,Z4143,Z676,Z676⟩,⟨(R u32 Z1520 32),(R Z5998 u37 37),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2319 u37 37),Z7059,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u127 (R u119 Z3251 119) 127),Z7788,(R u127 (R u119 Z3251 119) 127),(R u127 (R u119 Z3251 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z4693,Z1018,Z1018⟩,⟨(R Z1812 u97 97),Z6574,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z7219 u37 37) u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩⟩,⟨⟨Z310,Z3759,Z310,Z310⟩,⟨(R u119 Z1192 119),Z5064,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2017 119),Z6815,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2864 u55 55),(R Z7403 u37 37),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,⟨Z1395,Z5264,Z1395,Z1395⟩,⟨Z2212,Z6950,Z2212,Z2212⟩,⟨Z3080,Z7551,Z3080,Z3080⟩⟩,⟨⟨Z737,Z4225,Z737,Z737⟩,⟨(R u96 Z1558 96),Z6090,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,Z7082,Z2343,Z2343⟩,⟨Z3333,(R Z7811 u37 37),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3577,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1039,Z4752,Z1039,Z1039⟩,⟨(R u98 Z1848 98),Z6717,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7269 u37 37) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u69 69),Z3800,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1235 96),Z5104,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6863,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7454,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,⟨(R u32 Z1425 32),Z5537,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,(R Z7001 u37 37),Z2237,Z2237⟩,⟨(R u127 Z3132 127),(R Z7607 u37 37),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4307,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6166,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2375 112),Z7106,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3384⟩⟩,⟨⟨⟨Z193,Z3649,Z193,Z193⟩,⟨(R u85 Z1122 85),Z4865,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1946 u34 34) u37 37),Z6745,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2734,Z7311,Z2734,Z2734⟩⟩,⟨⟨Z400,Z3847,Z400,Z400⟩,⟨(R u89 Z1299 89),Z5146,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2110,(R Z6893 u37 37),Z2110,Z2110⟩,⟨Z2991,Z7473,Z2991,Z2991⟩⟩,⟨⟨Z638,Z4083,Z638,Z638⟩,⟨Z1476,Z5860,Z1476,Z1476⟩,⟨(R u112 Z2269 112),Z7025,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,Z7630,Z3181,Z3181⟩⟩,⟨⟨Z920,Z4407,Z920,Z920⟩,⟨(R u96 Z1646 96),Z6274,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z7157,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z4613,Z989,Z989⟩,⟨Z1770,Z6390,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z7196 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z290,Z3708,Z290,Z290⟩,⟨(R Z1173 u55 55),Z5007,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1998 u37 37) u55 55),Z6793,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 Z2819 119),(R Z7374 u37 37),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z518,Z3871,Z518,Z518⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨Z2168,(R Z6924 u37 37),Z2168,Z2168⟩,⟨(R u127 Z3044 127),Z7536,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z680,Z4159,Z680,Z680⟩,⟨(R u32 Z1530 32),Z6018,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,Z7065,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7796,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z4703,Z1023,Z1023⟩,⟨(R Z1817 u97 97),(R Z6601 u37 37),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2605 113),(R Z7224 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3763,Z320,Z320⟩,⟨(R u32 Z1203 32),Z5068,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,Z6849,Z2021,Z2021⟩,⟨(R u119 Z2869 119),Z7408,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z561,Z3993,Z561,Z561⟩,⟨(R u89 Z1400 89),Z5274,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2223,Z6954,Z2223,Z2223⟩,⟨Z3093,Z7564,Z3093,Z3093⟩⟩,⟨⟨Z748,Z4243,Z748,Z748⟩,⟨(R u32 Z1573 32),Z6106,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2347,Z7089,Z2347,Z2347⟩,⟨Z3351,Z7821,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z176,Z3613,Z176,Z176⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4761,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u98 Z1857 98),Z6724,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2664,(R Z7273 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨(R u96 Z1242 96),Z5122,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z6869,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z7459,Z2959,Z2959⟩⟩,⟨⟨(R Z613 u74 74),Z4039,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1432 32),Z5632,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2241,Z7006,Z2241,Z2241⟩,⟨Z3141,Z7612,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4335,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),(R Z6182 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),Z7140,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩⟩,⟨⟨⟨Z247,Z3660,Z247,Z247⟩,⟨(R u85 Z1127 85),Z4905,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1953,(R Z6750 u74 74),Z1953,Z1953⟩,⟨Z2749,Z7317,Z2749,Z2749⟩⟩,⟨⟨Z405,Z3852,Z405,Z405⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5167,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2121,Z6898,Z2121,Z2121⟩,⟨(R Z2997 u114 114),Z7478,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z643 u9 9),Z4099,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5891,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2279 112),Z7035,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,(R Z7770 u37 37),Z3190,Z3190⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4459,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z6294,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z7165,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z4643,Z999,Z999⟩,⟨(R (R Z1791 u3 3) u51 51),Z6426,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7202 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3721,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5044,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z2002 u55 55),Z6801,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2823 119),Z7380,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3877,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1381 u25 25),Z5247,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2185 u74 74),Z6937,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3054,(R Z7540 u37 37),Z3054,Z3054⟩⟩,⟨⟨(R Z718 u74 74),Z4169,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1534 32),(R Z6034 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,Z7069,Z2334,Z2334⟩,⟨Z3320,(R Z7801 u37 37),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3538,Z141,Z141⟩,⟨Z1028,Z4723,Z1028,Z1028⟩,⟨(R Z1839 u34 34),(R Z6622 u37 37),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2615 113),(R Z7258 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3769,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1212 32),Z5077,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z6854,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),(R Z7415 u37 37),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4007,Z565,Z565⟩,⟨Z1406,Z5298,Z1406,Z1406⟩,⟨Z2228,Z6962,Z2228,Z2228⟩,⟨(R Z3103 u128 128),Z7598,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z765,Z4275,Z765,Z765⟩,⟨(R u32 Z1578 32),Z6119,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),Z7094,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,Z7831,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z184,Z3617,Z184,Z184⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4778,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1869,Z6733,Z1869,Z1869⟩,⟨Z2674,Z7294,Z2674,Z2674⟩⟩,⟨⟨Z377,Z3827,Z377,Z377⟩,⟨(R u89 Z1281 89),Z5138,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2073 112),Z6876,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7463 u37 37),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,⟨(R u96 Z1446 96),Z5712,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z7011 u37 37),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3156 u117 117),Z7617,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4353,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1632 32),(R Z6230 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),(R Z7146 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3413⟩⟩,⟨⟨⟨Z262,Z3675,Z262,Z262⟩,⟨(R u85 Z1131 85),Z4921,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u98 Z1957 98),(R Z6758 u74 74),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2757 u50 50),(R Z7324 u37 37),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3857,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1327,Z5183,Z1327,Z1327⟩,⟨(R Z2133 u97 97),(R Z6902 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),Z7492,(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z656,Z4111,Z656,Z656⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5958,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2286 112),(R Z7040 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3201,(R Z7775 u37 37),Z3201,Z3201⟩⟩,⟨⟨(R Z958 u51 51),Z4525,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6322,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7175 u74 74),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3503,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1012,Z4667,Z1012,Z1012⟩,⟨Z1799,(R Z6569 u37 37),Z1799,Z1799⟩,⟨(R u49 Z2500 49),(R Z7210 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5060,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2009 119),Z6809,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u127 (R u119 Z2833 119) 127),Z7395,(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨Z545,Z3973,Z545,Z545⟩,⟨(R u89 Z1388 89),Z5260,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2205,Z6941,Z2205,Z2205⟩,⟨Z3067,(R Z7545 u37 37),Z3067,Z3067⟩⟩,⟨⟨(R Z723 u74 74),Z4183,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1548 96),Z6050,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z7076,Z2339,Z2339⟩,⟨Z3326,(R Z7806 u37 37),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z1035,Z4744,Z1035,Z1035⟩,⟨(R Z1844 u34 34),Z6678,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2645,(R Z7264 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z345,Z3793,Z345,Z345⟩,⟨(R u32 Z1219 32),Z5097,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R Z6858 u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),Z7420,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z586,Z4023,Z586,Z586⟩,⟨(R u32 Z1418 32),Z5357,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2232,Z6966,Z2232,Z2232⟩,⟨Z3115,Z7603,Z3115,Z3115⟩⟩,⟨⟨Z773,Z4293,Z773,Z773⟩,⟨(R u96 Z1601 96),Z6146,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z7101,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3376,Z7842,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z189,Z3642,Z189,Z189⟩,⟨(R Z1116 u21 21),Z4794,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6740 u37 37),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2678 u114 114),Z7302,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z383,Z3831,Z383,Z383⟩,⟨(R u89 Z1290 89),Z5142,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2084,Z6883,Z2084,Z2084⟩,⟨Z2979,Z7468,Z2979,Z2979⟩⟩,⟨⟨Z627,Z4063,Z627,Z627⟩,⟨(R u96 Z1456 96),Z5743,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z7016,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,Z7622,Z3165,Z3165⟩⟩,⟨⟨(R Z905 u50 50),Z4363,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1642 32),Z6258,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R Z7151 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3422⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3686,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1147,Z4931,Z1147,Z1147⟩,⟨(R u98 Z1962 98),Z6779,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2776,Z7330,Z2776,Z2776⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1333,Z5197,Z1333,Z1333⟩,⟨Z2146,(R (R Z6909 u37 37) u74 74),Z2146,Z2146⟩,⟨Z3028,Z7496,Z3028,Z3028⟩⟩,⟨⟨(R Z668 u69 69),Z4127,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5974,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2305,(R Z7048 u74 74),Z2305,Z2305⟩,⟨(R Z3207 u128 128),Z7781,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z967,Z4569,Z967,Z967⟩,⟨(R u98 Z1753 98),Z6342,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u48 Z2458 48),(R Z7183 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3465,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z985 u81 81),Z4605,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z6366,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2472 112),(R Z7193 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z287,Z3703,Z287,Z287⟩,⟨(R (R Z1170 u21 21) u55 55),Z4947,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1970,Z6787,Z1970,Z1970⟩,⟨(R Z2784 u117 117),(R Z7370 u37 37),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3868,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1342 89),Z5217,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u98 Z2164 98),Z6917,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3034,Z7532,Z3034,Z3034⟩⟩,⟨⟨Z677,Z4147,Z677,Z677⟩,⟨(R u32 Z1521 32),(R Z5999 u37 37),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R Z7060 u37 37),Z2326,Z2326⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7789,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3512,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z4697,Z1019,Z1019⟩,⟨(R Z1813 u97 97),Z6575,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7220 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z314,Z3760,Z314,Z314⟩,⟨(R u119 Z1193 119),Z5065,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2018,Z6816,Z2018,Z2018⟩,⟨(R Z2865 u55 55),Z7404,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,⟨(R u89 Z1397 89),Z5265,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2217,(R Z6951 u37 37),Z2217,Z2217⟩,⟨Z3086,Z7556,Z3086,Z3086⟩⟩,⟨⟨Z738,Z4229,Z738,Z738⟩,⟨(R u96 Z1559 96),Z6094,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,Z7086,Z2344,Z2344⟩,⟨Z3335,(R Z7815 u37 37),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z173,Z3589,Z173,Z173⟩,⟨Z1040,Z4754,Z1040,Z1040⟩,⟨Z1852,Z6718,Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7270 u37 37) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z350 u69 69),Z3806,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1236 96),Z5110,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6864,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7455,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z600,Z4033,Z600,Z600⟩,⟨(R u32 Z1426 32),Z5577,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,Z7002,Z2238,Z2238⟩,⟨(R u127 Z3134 127),(R Z7609 u37 37),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4315,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),(R Z6170 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z7137 u37 37),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1124 85),Z4866,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1948 u37 37),Z6747,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2736,(R Z7312 u37 37),Z2736,Z2736⟩⟩,⟨⟨Z401,Z3848,Z401,Z401⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5150,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2112,Z6894,Z2112,Z2112⟩,⟨(R Z2993 u114 114),Z7474,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z639 u9 9),Z4087,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1482,Z5879,Z1482,Z1482⟩,⟨(R u112 Z2273 112),Z7026,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z7631,Z3182,Z3182⟩⟩,⟨⟨Z921,Z4411,Z921,Z921⟩,⟨(R u96 Z1648 96),Z6282,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z7161,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z4615,Z990,Z990⟩,⟨(R Z1787 u3 3),Z6414,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2477 112),(R Z7199 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z291,Z3710,Z291,Z291⟩,⟨(R (R Z1174 u21 21) u55 55),Z5013,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1999 u37 37),Z6797,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u119 Z2820 119),(R Z7375 u37 37),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨Z1377,Z5236,Z1377,Z1377⟩,⟨(R u98 Z2170 98),Z6925,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3045,Z7537,Z3045,Z3045⟩⟩,⟨⟨Z688,Z4161,Z688,Z688⟩,⟨(R u32 Z1531 32),Z6022,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,Z7066,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7797 u37 37),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3533,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,Z4711,Z1024,Z1024⟩,⟨Z1818,(R Z6602 u37 37),Z1818,Z1818⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7225 u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z321 u3 3),Z3764,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1206 32),Z5069,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2022 119),Z6850,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2870 119),Z7409,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z562,Z3995,Z562,Z562⟩,⟨(R u89 Z1401 89),Z5280,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2224,Z6956,Z2224,Z2224⟩,⟨Z3094,Z7565,Z3094,Z3094⟩⟩,⟨⟨Z749,Z4247,Z749,Z749⟩,⟨(R u32 Z1574 32),Z6110,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2348,Z7090,Z2348,Z2348⟩,⟨Z3352,Z7822,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z177,Z3614,Z177,Z177⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4763,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u98 Z1858 98),Z6725,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2671,(R Z7276 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z359,Z3816,Z359,Z359⟩,⟨(R u96 Z1244 96),Z5125,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z6871,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7460,Z2962,Z2962⟩⟩,⟨⟨(R Z614 u74 74),Z4041,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1440 96),Z5634,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z7008,Z2242,Z2242⟩,⟨(R u127 Z3143 127),Z7613,(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4339,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),(R Z6198 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z7142,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3397⟩⟩,⟨⟨⟨Z249,Z3671,Z249,Z249⟩,⟨(R u85 Z1128 85),Z4910,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1954,(R Z6751 u74 74),Z1954,Z1954⟩,⟨Z2750,Z7318,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5172,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2122,Z6899,Z2122,Z2122⟩,⟨Z2999,Z7480,Z2999,Z2999⟩⟩,⟨⟨(R Z644 u9 9),Z4101,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1499 89),Z5943,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2280 112),Z7036,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R Z7771 u37 37),Z3191,Z3191⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4463,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z6298,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z7171,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3498,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1005,Z4653,Z1005,Z1005⟩,⟨Z1796,Z6438,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z7206 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3726,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 Z1181 119),Z5057,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2004,Z6803,Z2004,Z2004⟩,⟨(R u127 (R u119 Z2830 119) 127),Z7382,(R u127 (R u119 Z2830 119) 127),(R u127 (R u119 Z2830 119) 127)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3878,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1382 u25 25),Z5253,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2189,(R Z6938 u37 37),Z2189,Z2189⟩,⟨Z3055,(R Z7541 u37 37),Z3055,Z3055⟩⟩,⟨⟨(R Z719 u74 74),Z4171,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1535 32),Z6038,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z7073,Z2335,Z2335⟩,⟨Z3321,(R Z7802 u37 37),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3539,Z158,Z158⟩,⟨Z1029,Z4733,Z1029,Z1029⟩,⟨(R Z1840 u34 34),(R Z6626 u37 37),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2616 113),(R Z7259 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z3771,Z334,Z334⟩,⟨(R u32 Z1215 32),Z5078,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z6855,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),Z7416,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z567,Z4009,Z567,Z567⟩,⟨Z1411,Z5303,Z1411,Z1411⟩,⟨Z2229,(R Z6963 u37 37),Z2229,Z2229⟩,⟨(R Z3104 u128 128),Z7599,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z768,Z4279,Z768,Z768⟩,⟨(R u32 Z1580 32),Z6134,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z7098,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7832,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z186,Z3618,Z186,Z186⟩,⟨Z1095,Z4779,Z1095,Z1095⟩,⟨Z1899,Z6734,Z1899,Z1899⟩,⟨(R Z2675 u114 114),Z7298,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z378,Z3828,Z378,Z378⟩,⟨(R u89 Z1284 89),Z5139,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2074 112),Z6877,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7465 u37 37),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z620,Z4053,Z620,Z620⟩,⟨(R u96 Z1450 96),Z5720,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R Z7013 u37 37),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,Z7618,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4355,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1633 32),Z6234,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),(R Z7147 u37 37),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3417⟩⟩,⟨⟨⟨Z263,Z3677,Z263,Z263⟩,⟨Z1134,Z4923,Z1134,Z1134⟩,⟨Z1958,(R Z6759 u74 74),Z1958,Z1958⟩,⟨(R Z2759 u50 50),Z7325,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1328 u25 25),Z5184,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2134 u97 97),(R Z6903 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7493 u37 37),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4115,Z660,Z660⟩,⟨(R u89 Z1505 89),(R Z5962 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2287 112),(R Z7044 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3202,Z7776,Z3202,Z3202⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4533,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6326,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2436 112),(R Z7179 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3505,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1015,Z4673,Z1015,Z1015⟩,⟨Z1800,(R Z6570 u37 37),Z1800,Z1800⟩,⟨(R u49 Z2501 49),(R Z7213 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z304,Z3741,Z304,Z304⟩,⟨(R u85 Z1188 85),Z5061,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2010,(R Z6810 u37 37),Z2010,Z2010⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7397,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z548,Z3975,Z548,Z548⟩,⟨(R u89 Z1389 89),Z5261,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2209,Z6944,Z2209,Z2209⟩,⟨Z3075,Z7546,Z3075,Z3075⟩⟩,⟨⟨Z724,Z4191,Z724,Z724⟩,⟨(R u96 Z1549 96),Z6066,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,Z7077,Z2340,Z2340⟩,⟨Z3327,(R Z7807 u37 37),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3566,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1036,Z4745,Z1036,Z1036⟩,⟨(R u98 Z1845 98),Z6686,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2646,(R (R Z7265 u37 37) u74 74),Z2646,Z2646⟩⟩,⟨⟨Z346,Z3794,Z346,Z346⟩,⟨(R u32 Z1221 32),Z5098,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z6860 u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),Z7421,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z588,Z4025,Z588,Z588⟩,⟨(R u32 Z1419 32),Z5368,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2233,Z6968,Z2233,Z2233⟩,⟨Z3125,Z7604,Z3125,Z3125⟩⟩,⟨⟨Z774,Z4299,Z774,Z774⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6150,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2362 48),Z7102,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,Z7846,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z190,Z3644,Z190,Z190⟩,⟨(R Z1117 u21 21),Z4831,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6741,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2680 u114 114),Z7304,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z385,Z3832,Z385,Z385⟩,⟨(R u89 Z1292 89),Z5143,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6884 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,Z7469,Z2984,Z2984⟩⟩,⟨⟨Z628,Z4067,Z628,Z628⟩,⟨(R u96 Z1457 96),Z5744,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z7017,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3166,Z7624,Z3166,Z3166⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4387,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1643 96),(R Z6262 u37 37),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z7152,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3424⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3688,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨(R u98 Z1963 98),Z6780,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2780,Z7331,Z2780,Z2780⟩⟩,⟨⟨Z475,Z3862,Z475,Z475⟩,⟨(R u89 Z1335 89),Z5198,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2157 u34 34),(R Z6910 u74 74),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3029,Z7498,Z3029,Z3029⟩⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5978,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2311,(R Z7051 u74 74),Z2311,Z2311⟩,⟨(R Z3208 u128 128),Z7782,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z969,Z4575,Z969,Z969⟩,⟨(R u98 Z1756 98),Z6346,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u48 Z2461 48),(R Z7186 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3467,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z986 u81 81),Z4607,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),(R Z6370 u37 37),(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),(R (R Z7194 u37 37) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z288,Z3704,Z288,Z288⟩,⟨(R (R Z1171 u21 21) u55 55),Z4971,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z1974,Z6788,Z1974,Z1974⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7371 u37 37),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3869,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1348,Z5224,Z1348,Z1348⟩,⟨Z2165,Z6919,Z2165,Z2165⟩,⟨Z3035,Z7533,Z3035,Z3035⟩⟩,⟨⟨Z678,Z4151,Z678,Z678⟩,⟨(R u32 Z1522 32),Z6002,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z7061,Z2327,Z2327⟩,⟨(R (R u127 Z3260 127) u128 128),Z7790,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3514,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,Z4699,Z1021,Z1021⟩,⟨(R Z1814 u97 97),Z6594,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2603 113),(R Z7221 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,Z3761,Z315,Z315⟩,⟨(R u119 Z1194 119),Z5066,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2019 119),Z6817,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2866,Z7405,Z2866,Z2866⟩⟩,⟨⟨Z559,Z3987,Z559,Z559⟩,⟨(R u89 Z1398 89),Z5266,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2218,Z6952,Z2218,Z2218⟩,⟨Z3087,Z7558,Z3087,Z3087⟩⟩,⟨⟨Z739,Z4233,Z739,Z739⟩,⟨(R u96 Z1560 96),Z6098,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,(R Z7087 u37 37),Z2345,Z2345⟩,⟨Z3337,(R Z7816 u37 37),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z174,Z3591,Z174,Z174⟩,⟨Z1041,Z4757,Z1041,Z1041⟩,⟨Z1854,Z6722,Z1854,Z1854⟩,⟨Z2660,(R (R Z7271 u37 37) u74 74),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u69 69),Z3809,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1238 96),Z5116,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z6866,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,Z7456,Z2946,Z2946⟩⟩,⟨⟨Z601,Z4035,Z601,Z601⟩,⟨(R u32 Z1430 32),Z5603,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2239,Z7003,Z2239,Z2239⟩,⟨Z3137,(R Z7610 u37 37),Z3137,Z3137⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4331,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6174 u74 74),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2377 112),Z7138,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3654,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1125 85),Z4891,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1950 u34 34),(R Z6748 u74 74),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2743,Z7313,Z2743,Z2743⟩⟩,⟨⟨Z403,Z3849,Z403,Z403⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5152,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2113,Z6895,Z2113,Z2113⟩,⟨(R Z2994 u114 114),Z7476,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z640 u9 9),Z4091,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5883,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2274 112),Z7028,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,Z7632,Z3184,Z3184⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4415,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z6286,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z7162,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3493,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z992,Z4629,Z992,Z992⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6418 u37 37),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2478 112),(R Z7200 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,⟨(R u85 Z1175 85),Z5014,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2000 u37 37) u55 55),(R Z6798 u37 37),(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨(R u127 (R u119 Z2821 119) 127),(R Z7376 u37 37),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨Z1379,Z5240,Z1379,Z1379⟩,⟨(R u98 Z2176 98),Z6932,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3049,Z7538,Z3049,Z3049⟩⟩,⟨⟨Z695,Z4165,Z695,Z695⟩,⟨(R u32 Z1532 32),Z6026,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,Z7067,Z2332,Z2332⟩,⟨Z3317,(R Z7798 u37 37),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3534,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z4713,Z1025,Z1025⟩,⟨Z1825,(R Z6603 u37 37),Z1825,Z1825⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7226 u74 74),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z322 u3 3),Z3765,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1209 32),Z5070,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z6851,Z2025,Z2025⟩,⟨Z2878,Z7410,Z2878,Z2878⟩⟩,⟨⟨Z563,Z3999,Z563,Z563⟩,⟨(R u89 Z1402 89),Z5287,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2226,Z6957,Z2226,Z2226⟩,⟨(R Z3099 u128 128),Z7566,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z761,Z4255,Z761,Z761⟩,⟨(R u32 Z1575 32),Z6114,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),Z7092,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3353,Z7824,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z179,Z3615,Z179,Z179⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4768,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1859 98),Z6726,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2672,(R Z7277 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z365,Z3823,Z365,Z365⟩,⟨(R u96 Z1245 96),Z5127,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6873,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R Z7461 u37 37),Z2965,Z2965⟩⟩,⟨⟨Z616,Z4043,Z616,Z616⟩,⟨(R u96 Z1444 96),Z5635,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R Z7009 u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3144 127),Z7615,(R u127 Z3144 127),(R u127 Z3144 127)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4343,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),(R Z6206 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z7144,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3399⟩⟩,⟨⟨⟨Z256,Z3672,Z256,Z256⟩,⟨(R u85 Z1129 85),Z4911,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 Z1955 98),(R (R Z6756 u37 37) u74 74),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2754,Z7319,Z2754,Z2754⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3855,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1307,Z5173,Z1307,Z1307⟩,⟨(R Z2130 u97 97),Z6900,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3009,Z7481,Z3009,Z3009⟩⟩,⟨⟨Z651,Z4103,Z651,Z651⟩,⟨(R u85 Z1500 85),Z5951,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),(R Z7038 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3192,(R Z7773 u37 37),Z3192,Z3192⟩⟩,⟨⟨Z936,Z4493,Z936,Z936⟩,⟨(R u96 Z1655 96),Z6314,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7173 u74 74),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1010,Z4659,Z1010,Z1010⟩,⟨Z1797,Z6442,Z1797,Z1797⟩,⟨(R u112 Z2485 112),(R (R Z7207 u37 37) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3733,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1185 85),Z5058,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2006 119),Z6804,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u127 (R u119 Z2831 119) 127),Z7387,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3879,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1383 u25 25),Z5258,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2203,Z6939,Z2203,Z2203⟩,⟨Z3056,(R Z7543 u37 37),Z3056,Z3056⟩⟩,⟨⟨(R Z720 u74 74),Z4175,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1546 96),Z6042,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2336,(R Z7074 u37 37),Z2336,Z2336⟩,⟨Z3323,(R Z7803 u37 37),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3540,Z159,Z159⟩,⟨Z1030,Z4734,Z1030,Z1030⟩,⟨(R Z1842 u34 34),Z6646,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2617 113),(R Z7260 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z336,Z3773,Z336,Z336⟩,⟨(R u32 Z1216 32),Z5083,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),(R Z6856 u37 37),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),Z7417,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z569,Z4011,Z569,Z569⟩,⟨Z1413,Z5304,Z1413,Z1413⟩,⟨Z2230,Z6964,Z2230,Z2230⟩,⟨Z3105,Z7600,Z3105,Z3105⟩⟩,⟨⟨Z771,Z4283,Z771,Z771⟩,⟨(R u96 Z1599 96),(R Z6138 u37 37),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R Z7099 u37 37),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3373,Z7834,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z1113,Z4788,Z1113,Z1113⟩,⟨(R (R Z1919 u69 69) u97 97),Z6735,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2676 u114 114),(R Z7299 u37 37),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z379,Z3829,Z379,Z379⟩,⟨(R u89 Z1286 89),Z5140,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2076 112),Z6881,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7466 u37 37),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4055,Z621,Z621⟩,⟨(R u96 Z1451 96),Z5727,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R Z7014 u37 37),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,Z7620,Z3163,Z3163⟩⟩,⟨⟨Z883,Z4359,Z883,Z883⟩,⟨(R u32 Z1636 32),Z6238,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2399,(R Z7149 u37 37),Z2399,Z2399⟩,Z3418⟩⟩,⟨⟨⟨Z267,Z3680,Z267,Z267⟩,⟨Z1139,Z4926,Z1139,Z1139⟩,⟨Z1959,(R Z6763 u74 74),Z1959,Z1959⟩,⟨Z2774,Z7327,Z2774,Z2774⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3859,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R Z1329 u25 25),Z5185,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2135 u97 97),(R Z6904 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),Z7494,(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R Z665 u69 69),Z4121,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1506 85),Z5966,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2295,(R (R Z7045 u37 37) u74 74),Z2295,Z2295⟩,⟨(R Z3205 u128 128),Z7777,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4535,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u98 Z1749 98),Z6330,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7180 u37 37) u74 74),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,Z4683,Z1016,Z1016⟩,⟨Z1808,(R Z6571 u37 37),Z1808,Z1808⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7214 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5062,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2015 119),Z6811,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2840,Z7398,Z2840,Z2840⟩⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,⟨(R u89 Z1390 89),Z5262,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2210,Z6945,Z2210,Z2210⟩,⟨Z3077,Z7547,Z3077,Z3077⟩⟩,⟨⟨Z735,Z4199,Z735,Z735⟩,⟨(R u96 Z1556 96),(R Z6070 u37 37),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,Z7080,Z2341,Z2341⟩,⟨Z3328,(R Z7809 u37 37),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3572,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1037,Z4746,Z1037,Z1037⟩,⟨(R u98 Z1846 98),Z6713,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2647,(R (R Z7266 u37 37) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z347 u69 69),Z3797,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1229 96),Z5100,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z6861 u37 37),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7422,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z590,Z4027,Z590,Z590⟩,⟨(R u32 Z1420 32),Z5374,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2235,Z6969,Z2235,Z2235⟩,⟨(R Z3130 u57 57),(R Z7605 u37 37),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z775,Z4301,Z775,Z775⟩,⟨(R u96 Z1603 96),Z6158,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z7104,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3380⟩⟩,⟨⟨⟨Z191,Z3645,Z191,Z191⟩,⟨(R Z1119 u21 21),Z4854,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1924,Z6742,Z1924,Z1924⟩,⟨(R u49 Z2686 49),Z7306,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z386,Z3842,Z386,Z386⟩,⟨(R u89 Z1293 89),Z5144,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6888,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,Z7471,Z2985,Z2985⟩⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,⟨(R u96 Z1458 96),Z5745,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z7020,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,Z7625,Z3175,Z3175⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4395,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1644 96),Z6266,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z7153,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3427⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3697,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1154,Z4940,Z1154,Z1154⟩,⟨(R u98 Z1967 98),Z6784,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7362 u37 37),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,⟨(R u89 Z1337 89),Z5202,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2158 u34 34),(R Z6911 u74 74),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u127 Z3030 127),Z7499,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R Z670 u69 69),Z4135,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u89 Z1511 89),Z5994,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2314,(R Z7052 u74 74),Z2314,Z2314⟩,⟨(R Z3210 u128 128),Z7784,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z980,Z4579,Z980,Z980⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6349,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2462 48),(R Z7187 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),Z4611,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨(R u112 Z2474 112),(R Z7195 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z289,Z3706,Z289,Z289⟩,⟨(R (R Z1172 u21 21) u55 55),Z4984,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1977,Z6790,Z1977,Z1977⟩,⟨(R u127 (R u119 Z2818 119) 127),(R Z7372 u37 37),(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨Z512,Z3870,Z512,Z512⟩,⟨(R Z1359 u74 74),Z5229,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u98 Z2167 98),Z6923,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u127 Z3038 127),Z7534,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z679,Z4155,Z679,Z679⟩,⟨(R u32 Z1523 32),Z6006,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,Z7063,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7795,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,Z4701,Z1022,Z1022⟩,⟨(R Z1815 u97 97),Z6598,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2604 113),(R Z7222 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z316,Z3762,Z316,Z316⟩,⟨Z1201,Z5067,Z1201,Z1201⟩,⟨(R u119 Z2020 119),(R Z6848 u37 37),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2867 119),Z7406,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z560,Z3991,Z560,Z560⟩,⟨(R u89 Z1399 89),Z5272,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2219,Z6953,Z2219,Z2219⟩,⟨Z3092,Z7559,Z3092,Z3092⟩⟩,⟨⟨Z740,Z4235,Z740,Z740⟩,⟨(R u96 Z1561 96),(R Z6102 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,Z7088,Z2346,Z2346⟩,⟨Z3339,(R Z7817 u37 37),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3595,Z175,Z175⟩,⟨(R u85 Z1070 85),Z4758,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1856 98),(R Z6723 u37 37),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2663,(R Z7272 u74 74),Z2663,Z2663⟩⟩,⟨⟨Z353,Z3810,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5120,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6868,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z7458,Z2958,Z2958⟩⟩,⟨⟨(R Z612 u74 74),Z4037,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1431 32),Z5610,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2240,Z7004,Z2240,Z2240⟩,⟨Z3138,(R Z7611 u37 37),Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4333,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6178 u74 74),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2378 112),Z7139,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3656,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1126 85),Z4904,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z1951 98),(R Z6749 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2748,Z7315,Z2748,Z2748⟩⟩,⟨⟨Z404,Z3850,Z404,Z404⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5160,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2116,Z6896,Z2116,Z2116⟩,⟨(R Z2996 u114 114),Z7477,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z642,Z4095,Z642,Z642⟩,⟨(R (R Z1488 u21 21) u25 25),(R Z5887 u74 74),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2275 112),Z7029,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3189,(R Z7769 u37 37),Z3189,Z3189⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4449,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z6290,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7164,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z4639,Z993,Z993⟩,⟨(R (R Z1789 u3 3) u51 51),Z6422,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R Z7201 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3719,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1177 85),Z5030,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6799,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7377,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z531,Z3876,Z531,Z531⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨(R u98 Z2179 98),Z6933,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3052,(R Z7539 u37 37),Z3052,Z3052⟩⟩,⟨⟨Z697,Z4167,Z697,Z697⟩,⟨(R u32 Z1533 32),Z6030,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,Z7068,Z2333,Z2333⟩,⟨Z3319,(R Z7800 u37 37),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z139,Z139⟩,⟨Z1027,Z4715,Z1027,Z1027⟩,⟨Z1828,(R Z6606 u37 37),Z1828,Z1828⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7257 u37 37) u74 74),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z323 u3 3),Z3767,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1210 32),Z5071,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,Z6853,Z2030,Z2030⟩,⟨(R Z2892 u128 128),Z7414,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z564,Z4001,Z564,Z564⟩,⟨Z1403,Z5296,Z1403,Z1403⟩,⟨Z2227,Z6958,Z2227,Z2227⟩,⟨(R Z3101 u128 128),(R Z7597 u37 37),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z763,Z4259,Z763,Z763⟩,⟨(R u32 Z1577 32),Z6118,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),Z7093,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3357,Z7830,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z180,Z3616,Z180,Z180⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4773,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1860 98),Z6730,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2673,Z7293,Z2673,Z2673⟩⟩,⟨⟨Z374,Z3826,Z374,Z374⟩,⟨(R u96 Z1247 96),Z5133,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6875,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7462 u37 37),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4049,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1445 96),Z5658,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R Z7010 u37 37),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3147 127),Z7616,(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4349,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),(R Z6226 u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2388 112),(R Z7145 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3412⟩⟩,⟨⟨⟨Z261,Z3674,Z261,Z261⟩,⟨(R u85 Z1130 85),Z4916,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u98 Z1956 98),(R Z6757 u74 74),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2756 u50 50),Z7323,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u65 Z447 65),Z3856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1324,Z5178,Z1324,Z1324⟩,⟨(R Z2131 u97 97),(R Z6901 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),Z7486,(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z654,Z4107,Z654,Z654⟩,⟨(R u85 Z1501 85),Z5954,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2285 112),(R Z7039 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3193,(R Z7774 u37 37),Z3193,Z3193⟩⟩,⟨⟨Z941,Z4507,Z941,Z941⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6318 u37 37),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2434 112),(R Z7174 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3501,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1011,Z4663,Z1011,Z1011⟩,⟨Z1798,Z6446,Z1798,Z1798⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7209 u74 74),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨(R Z298 u69 69),Z3737,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1186 85),Z5059,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2007,Z6805,Z2007,Z2007⟩,⟨(R u119 Z2832 119),Z7390,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z541,Z3881,Z541,Z541⟩,⟨(R Z1386 u25 25),Z5259,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2204,Z6940,Z2204,Z2204⟩,⟨Z3066,(R Z7544 u37 37),Z3066,Z3066⟩⟩,⟨⟨Z721,Z4179,Z721,Z721⟩,⟨(R u96 Z1547 96),Z6046,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,Z7075,Z2338,Z2338⟩,⟨Z3325,(R Z7805 u37 37),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3542,Z160,Z160⟩,⟨Z1031,Z4740,Z1031,Z1031⟩,⟨Z1843,Z6670,Z1843,Z1843⟩,⟨Z2628,(R Z7263 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨(R u32 Z1218 32),Z5091,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R Z6857 u37 37),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7418,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z580,Z4015,Z580,Z580⟩,⟨(R u32 Z1414 32),Z5305,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2231,Z6965,Z2231,Z2231⟩,⟨Z3113,Z7602,Z3113,Z3113⟩⟩,⟨⟨Z772,Z4291,Z772,Z772⟩,⟨(R u96 Z1600 96),Z6142,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z7100,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z1114,Z4789,Z1114,Z1114⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6739,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2677 u114 114),Z7300,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨(R u89 Z1287 89),Z5141,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2083,Z6882,Z2083,Z2083⟩,⟨Z2978,(R Z7467 u37 37),Z2978,Z2978⟩⟩,⟨⟨Z622,Z4059,Z622,Z622⟩,⟨(R u96 Z1452 96),Z5733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z7015 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3164,Z7621,Z3164,Z3164⟩⟩,⟨⟨Z894,Z4361,Z894,Z894⟩,⟨(R u32 Z1640 32),Z6242,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),(R Z7150 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3420⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3684,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1140,Z4929,Z1140,Z1140⟩,⟨Z1960,Z6770,Z1960,Z1960⟩,⟨Z2775,Z7329,Z2775,Z2775⟩⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,⟨(R Z1331 u25 25),Z5196,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2136,(R Z6908 u74 74),Z2136,Z2136⟩,⟨(R u127 Z3026 127),Z7495,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R Z666 u69 69),Z4123,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1507 85),Z5970,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2302,(R Z7047 u74 74),Z2302,Z2302⟩,⟨(R Z3206 u128 128),Z7779,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4563,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u98 Z1751 98),Z6338,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u48 Z2456 48),(R Z7181 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3508,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z4687,Z1017,Z1017⟩,⟨Z1809,Z6573,Z1809,Z1809⟩,⟨(R u113 Z2512 113),(R Z7218 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3758,Z309,Z309⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5063,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2016,Z6813,Z2016,Z2016⟩,⟨Z2852,Z7402,Z2852,Z2852⟩⟩,⟨⟨Z556,Z3979,Z556,Z556⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨Z2211,Z6946,Z2211,Z2211⟩,⟨Z3078,Z7550,Z3078,Z3078⟩⟩,⟨⟨Z736,Z4223,Z736,Z736⟩,⟨(R u96 Z1557 96),Z6074,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,Z7081,Z2342,Z2342⟩,⟨Z3331,(R Z7810 u37 37),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3575,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1038,Z4751,Z1038,Z1038⟩,⟨(R u98 Z1847 98),Z6716,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2648,(R (R Z7267 u37 37) u74 74),Z2648,Z2648⟩⟩,⟨⟨(R Z348 u69 69),Z3799,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1232 96),Z5103,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R Z6862 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R Z7453 u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z591,Z4029,Z591,Z591⟩,⟨(R u32 Z1424 32),Z5459,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,Z6970,Z2236,Z2236⟩,⟨(R (R Z3131 u57 57) u63 63),(R Z7606 u37 37),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨Z777,Z4303,Z777,Z777⟩,⟨(R u96 Z1604 96),Z6162,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z7105,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3382⟩⟩,⟨⟨⟨Z192,Z3647,Z192,Z192⟩,⟨Z1121,Z4860,Z1121,Z1121⟩,⟨(R (R Z1945 u34 34) u37 37),Z6743,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),Z7307,(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨Z392,Z3843,Z392,Z392⟩,⟨(R u89 Z1296 89),Z5145,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6892,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,Z7472,Z2988,Z2988⟩⟩,⟨⟨Z634,Z4079,Z634,Z634⟩,⟨Z1466,Z5776,Z1466,Z1466⟩,⟨Z2266,Z7021,Z2266,Z2266⟩,⟨Z3176,Z7626,Z3176,Z3176⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4401,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1645 96),Z6270,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z7155,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3428⟩⟩,⟨⟨⟨Z285,Z3699,Z285,Z285⟩,⟨Z1165,Z4941,Z1165,Z1165⟩,⟨(R u98 Z1968 98),(R Z6785 u37 37),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7363,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3864,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1338 89),Z5203,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2159,(R Z6912 u74 74),Z2159,Z2159⟩,⟨(R u127 Z3031 127),Z7500,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,⟨(R u85 Z1512 85),(R Z5997 u37 37),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2317 u37 37),Z7055,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u127 (R u119 Z3248 119) 127),Z7786,(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩,⟨⟨(R Z983 u81 81),Z4583,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6350,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u48 Z2466 48),(R Z7188 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36107 ok36107)
