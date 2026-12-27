import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24671 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 747672307484508168) (lf 1171593) (lf 1171593)) (node (lf 12416639157) (lf 1125984577425588250) (lf 12416639157) (lf 12416639157)) (lf 66527500509225) (lf 3375457)) (node (node (lf 46732801187861) (lf 90169349013516) (lf 46732801187861) (lf 46732801187861)) (node (lf 178125984563269) (lf 7453376409769309945894) (lf 178125984563269) (lf 178125984563269)) (lf 132506990739632) (lf 6420223621556246741008)) (node (node (lf 1351717) (lf 108861181181966) (lf 1351717) (lf 1351717)) (node (lf 13758931085) (lf 137455329034356) (lf 13758931085) (lf 13758931085)) (lf 138555311341786) (lf 7895963155152276619294)) (node (node (lf 1062946280693858444) (lf 747682203089190934) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038389123694614) (lf 3227941) (lf 7600959373956556062766))) (node (node (node (lf 11342651529) (lf 747672307753074696) (lf 11342651529) (lf 11342651529)) (node (lf 137451571470490) (lf 9002902905366661087258) (lf 137451571470490) (lf 137451571470490)) (lf 1925227) (lf 3342697)) (node (node (lf 1253401) (lf 137448349712396) (lf 1253401) (lf 1253401)) (node (lf 1035945575865450695) (lf 1126007667169984554) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 13724936101522781667380) (lf 6198817661073102192664)) (node (node (lf 12282306727) (lf 8560199055398266290190) (lf 12282306727) (lf 12282306727)) (node (lf 1679561) (lf 8707809067571555745862) (lf 1679561) (lf 1679561)) (lf 139105000128748) (lf 9298113863140357341214)) (node (node (lf 3288719377) (lf 891803990382395414) (lf 3288719377) (lf 3288719377)) (lf 51133398278219) (lf 3457325) (lf 9298086864632337252424))) (node (node (node (lf 43432789811215) (lf 129751499767816) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091061) (lf 1098968476816850980) (lf 16980091061) (lf 16980091061)) (lf 62129722712141) (lf 3178869)) (node (node (lf 120409073885339) (lf 78068144324622) (lf 120409073885339) (lf 120409073885339)) (node (lf 15638012041) (lf 115461874925636) (lf 15638012041) (lf 15638012041)) (lf 13798732086666477846614) (lf 8855364980474223640600)) (node (node (lf 128105521160359) (lf 891794094777614356) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972429395) (lf 9003074072938827055186) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 3482023) (lf 9297978760649094119464)) (node (node (lf 11363716799950966136852) (lf 15570108438) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 6241820749) (lf 3522881) (lf 738667307118895116))) (node (node (node (lf 79724190736521) (lf 639588114377064460) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325087) (lf 1044926379994726438) (lf 12819325087) (lf 12819325087)) (lf 1135039063399170220) (lf 3506557)) (node (node (lf 1302559) (lf 90169483231246) (lf 1302559) (lf 1302559)) (node (lf 128657491869899) (lf 134153975529546) (lf 128657491869899) (lf 128657491869899)) (lf 136905708339384) (lf 8855220867485170778140)) (node (node (lf 59926672416811) (lf 9224119715764967358484) (lf 59926672416811) (lf 59926672416811)) (lf 134704470319301) (lf 3490065) (lf 7379508371979579588652)) (node (node (lf 11437512784544570728470) (lf 7305649328194964455450) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 12987084340327049003040) (lf 3244363) (lf 13288128545)))) (node (node (node (node (lf 1630351) (lf 1062924286098063368) (lf 1630351) (lf 1630351)) (node (lf 12416622745) (lf 115459056353306) (lf 12416622745) (lf 12416622745)) (lf 1621361843598065704) (lf 3514795)) (node (node (lf 116558702772373) (lf 91268860657676) (lf 116558702772373) (lf 116558702772373)) (node (lf 13691846853) (lf 8560235097389424853030) (lf 13691846853) (lf 13691846853)) (lf 8255365235) (lf 7822320286348798918672)) (node (node (lf 160532187676709) (lf 129751902421006) (lf 160532187676709) (lf 160532187676709)) (node (lf 5302214727) (lf 9002920942854914785348) (lf 5302214727) (lf 5302214727)) (lf 138004414546106) (lf 7822203200455068467230)) (node (node (lf 3288719403) (lf 945840589646282774) (lf 3288719403) (lf 3288719403)) (lf 16510542034) (lf 3211559) (lf 9298086850338686091310))) (node (node (node (lf 42333143965709) (lf 9127149576) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124077) (lf 8707809043382299934746) (lf 4094124077) (lf 4094124077)) (lf 7315742763) (lf 3342701)) (node (node (lf 10268868744) (lf 8707809035685718540300) (lf 10268868744) (lf 10268868744)) (node (lf 40136939708425) (lf 1098989367538040874) (lf 40136939708425) (lf 40136939708425)) (lf 138555110105300) (lf 7379454317788934766616)) (node (node (lf 1384489) (lf 9224281842053018107918) (lf 1384489) (lf 1384489)) (node (lf 1646737) (lf 8707809069770579001418) (lf 1646737) (lf 1646737)) (lf 8523833463) (lf 1134993975972691998)) (node (node (lf 7583703081) (lf 1125991174495322134) (lf 7583703081) (lf 7583703081)) (lf 67626072629275) (lf 3424567) (lf 9298239987019668127816))) (node (node (node (lf 1216014783430656015) (lf 7453367386077380771848) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1564735) (lf 115459727441956) (lf 1564735) (lf 1564735)) (lf 13429788193594314407980) (lf 3277175)) (node (node (lf 119859250954395) (lf 909805195020648462) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829174317131) (lf 135253084520516) (lf 58829174317131) (lf 58829174317131)) (lf 136905775308983) (lf 6420178592157042720796)) (node (node (lf 128104447385737) (lf 6125012668180596998164) (lf 128104447385737) (lf 128104447385737)) (node (lf 14631469267) (lf 9224480037820018114642) (lf 14631469267) (lf 14631469267)) (lf 3211529) (lf 7822347321140702724136)) (node (node (lf 103915996881045) (lf 16778215446) (lf 103915996881045) (lf 103915996881045)) (lf 8389369885) (lf 3227973) (lf 9529729038))) (node (node (node (lf 221205) (lf 7453124193896525578252) (lf 221205) (lf 221205)) (node (lf 1056829) (lf 107763280150566) (lf 1056829) (lf 1056829)) (lf 8523751471) (lf 3441023)) (node (node (lf 86441664369572614550798358) (lf 7231871352502177021966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 59929625469003) (lf 129756465823826) (lf 59929625469003) (lf 59929625469003)) (lf 68727732068443) (lf 7896026204447548293148)) (node (node (lf 59927477723179) (lf 1125981278890704916) (lf 59927477723179) (lf 59927477723179)) (lf 134154714497220) (lf 3391773) (lf 7896017206044386557996)) (node (node (lf 104465954168998) (lf 747682203357724698) (lf 104465954168998) (lf 104465954168998)) (lf 1917158) (lf 3539277) (lf 76974940848136)))) (node (node (node (node (lf 22541666230281) (lf 7305604282303086018568) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622809) (lf 135250265948186) (lf 16711622809) (lf 16711622809)) (lf 136904835915945) (lf 3228003)) (node (node (lf 5838675991) (lf 107761535320076) (lf 5838675991) (lf 5838675991)) (node (lf 47834058006599) (lf 14093533226) (lf 47834058006599) (lf 47834058006599)) (lf 2007157) (lf 927820696531877904)) (node (node (lf 12080971941) (lf 7305793436785970806798) (lf 12080971941) (lf 12080971941)) (node (lf 5302181903) (lf 9076861041537218084932) (lf 5302181903) (lf 5302181903)) (lf 114852675792889672658419804) (lf 7822239229252087496734)) (node (node (lf 3154468879) (lf 1125984577425457174) (lf 3154468879) (lf 3154468879)) (lf 8120901719) (lf 3326247) (lf 9298122879135705120814))) (node (node (node (lf 112711552966797) (lf 1098953083654062088) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094074909) (lf 9224470999834437779482) (lf 4094074909) (lf 4094074909)) (lf 8255266891) (lf 3309935)) (node (node (lf 1269787) (lf 6124985643284297842702) (lf 1269787) (lf 1269787)) (node (lf 12101532535098123534344) (lf 1126015363751493674) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 138554908508340) (lf 7822194189957278826520)) (node (node (lf 57727112241161) (lf 9076743918260092289038) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 9003056054142271029322) (lf 5839167571) (lf 5839167571)) (lf 1056893) (lf 7527055300772736909352)) (node (node (lf 11879686313) (lf 127550328487958) (lf 11879686313) (lf 11879686313)) (lf 138003407855771) (lf 3440955) (lf 7896161339924160348238))) (node (node (node (lf 113811198828687) (lf 7748542312855034740744) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341883) (lf 135250937036836) (lf 8523341883) (lf 8523341883)) (lf 139104127639757) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 84671925010446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1486246157188972619) (lf 127556637229126) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 135805122822326) (lf 7895918118056491204636)) (node (node (lf 8560118005452542083208) (lf 8559982885914686996500) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734814781461) (lf 3244301) (lf 954855488435683368)) (node (node (lf 1098981675520925860) (lf 1062960569982205974) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6376054863) (lf 3211591) (lf 738675003700289562))) (node (node (node (lf 679963) (lf 81373255860236) (lf 679963) (lf 679963)) (node (lf 1564857) (lf 127554489745446) (lf 1564857) (lf 1564857)) (lf 1648386740367212590) (lf 7600743184681767469072)) (node (node (lf 104464276209806) (lf 9076545759876487626766) (lf 104464276209806) (lf 104464276209806)) (node (lf 12249124504285601103884) (lf 129757942218856) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 69827243696187) (lf 9298086840443081441308)) (node (node (lf 90673421238059478307602444) (lf 115458653700116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1761367) (lf 3522845) (lf 9297969755648862617644)) (node (node (lf 135252682399910) (lf 9224119719063502241818) (lf 135252682399910) (lf 135252682399910)) (lf 16577781959) (lf 3490133) (lf 78074452492296)))) (node (node (node (node (lf 1188989886728896521) (lf 9076491713382424199176) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 138001394393243) (lf 9076680874462378754074) (lf 138001394393243) (lf 138001394393243)) (lf 1117024664621465768) (lf 3178857)) (node (node (lf 3691241495) (lf 127552744914956) (lf 3691241495) (lf 3691241495)) (node (lf 179226167279687) (lf 16509747242) (lf 179226167279687) (lf 179226167279687)) (lf 66528305913909) (lf 9298239956233342550032)) (node (node (lf 161631296618535) (lf 7748524301755060109326) (lf 161631296618535) (lf 161631296618535)) (node (lf 1695949) (lf 9224480030123436720196) (lf 1695949) (lf 1695949)) (lf 139105067245805) (lf 7822347315643144585246)) (node (node (lf 104465417232526) (lf 945846087204503574) (lf 104465417232526) (lf 104465417232526)) (lf 8120901705) (lf 3195179) (lf 9298086854736732602422))) (node (node (node (lf 112161730035853) (lf 108860778528776) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107357) (lf 11006197796) (lf 12685107357) (lf 12685107357)) (lf 15906726091) (lf 3482023)) (node (node (lf 50031738724379) (lf 7453151216593801478158) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638012103) (lf 1108019656671526954) (lf 15638012103) (lf 15638012103)) (lf 69826975260759) (lf 8855256894083166552088)) (node (node (lf 97318121824421) (lf 693635708220522516) (lf 97318121824421) (lf 97318121824421)) (node (lf 63228026216531) (lf 9224434997425697816650) (lf 63228026216531) (lf 63228026216531)) (lf 3219847) (lf 783718702595293224)) (node (node (lf 1482805) (lf 13153894422) (lf 1482805) (lf 1482805)) (lf 137453652033690) (lf 3375425) (lf 9298239994716249522262))) (node (node (node (lf 10035172900632860393480) (lf 8560235080896750436360) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8523341871) (lf 11140415526) (lf 8523341871) (lf 8523341871)) (lf 1135039063399416012) (lf 3391869)) (node (node (lf 103914386186389) (lf 9002704740385986658318) (lf 103914386186389) (lf 103914386186389)) (node (lf 1053962173398221003) (lf 137452242026566) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 136905775554793) (lf 756690507761254428)) (node (node (lf 1342130966965354539) (lf 747678904822841364) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 64327135043605) (lf 3244303) (lf 1134999473530830888)) (node (node (lf 1499191) (lf 1126027458379579414) (lf 1499191) (lf 1499191)) (lf 6375989279) (lf 3490121) (lf 891797397272313882))) (node (node (node (lf 5704687637) (lf 909804095509020684) (lf 5704687637) (lf 5704687637)) (node (lf 1515697) (lf 137450094542886) (lf 1515697) (lf 1515697)) (lf 7584194665) (lf 7600761199080276983824)) (node (node (lf 270367) (lf 1062927584633110542) (lf 270367) (lf 270367)) (node (lf 130305886871749) (lf 134156257230956) (lf 130305886871749) (lf 130305886871749)) (lf 114248065300118170422165562) (lf 9298122869240100470812)) (node (node (lf 130304812884133) (lf 135249863294996) (lf 130304812884133) (lf 130304812884133)) (lf 47834326425623) (lf 3490079) (lf 7600869301964008489006)) (node (node (lf 8120639543) (lf 1044919782924959770) (lf 8120639543) (lf 8120639543)) (lf 1908841) (lf 3359067) (lf 8559928836122088685576))))) (node (node (node (node (node (lf 1368201) (lf 74769609441288) (lf 1368201) (lf 1368201)) (node (lf 12416639145) (lf 107762474844186) (lf 12416639145) (lf 12416639145)) (lf 1621361844068098120) (lf 3408225)) (node (node (lf 117110136316053) (lf 7453223273088327909388) (lf 117110136316053) (lf 117110136316053)) (node (lf 178126521434181) (lf 7748524314949199642662) (lf 178126521434181) (lf 178126521434181)) (lf 7986913395) (lf 6641602564839673528336)) (node (node (lf 29140078370853) (lf 111060204470286) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906480269) (lf 137455463252086) (lf 15906480269) (lf 15906480269)) (lf 138555311341754) (lf 9297915704756752678942)) (node (node (lf 1062952877965025420) (lf 84665214124054) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 135804116164807) (lf 3309861) (lf 9298059828740921819182))) (node (node (node (lf 13490135177) (lf 91268592222216) (lf 13490135177) (lf 13490135177)) (node (lf 137451705688218) (lf 9224263834251578359834) (lf 137451705688218) (lf 137451705688218)) (lf 893035) (lf 3178861)) (node (node (lf 13745439023113) (lf 7453376395475658784780) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 945866977925742634) (lf 1646665) (lf 1646665)) (lf 139104933028053) (lf 6420178589958019465240)) (node (node (lf 127005875314855) (lf 8707773007988211138574) (lf 127005875314855) (lf 127005875314855)) (node (lf 1974477) (lf 9002956972751445442630) (lf 1974477) (lf 1974477)) (lf 1139548161054703804) (lf 8855401012569777553438)) (node (node (lf 3288702993) (lf 945847186716147734) (lf 3288702993) (lf 3288702993)) (lf 52232909905995) (lf 3506477) (lf 8855392028460266979400))) (node (node (node (lf 43433863553039) (lf 134149546344456) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992669) (lf 107763145932836) (lf 12684992669) (lf 12684992669)) (lf 62129722466349) (lf 3277173)) (node (node (lf 120409073901723) (lf 9529638926) (lf 120409073901723) (lf 120409073901723)) (node (lf 1044945627757707400) (lf 127556503011396) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13798705064518622036022) (lf 8855401009271242670104)) (node (node (lf 128104984289445) (lf 909808493555531796) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410953392339) (lf 9224435001823744327762) (lf 120410953392339) (lf 120410953392339)) (lf 3514795) (lf 819747499614322728)) (node (node (lf 101716973625493) (lf 15838576662) (lf 101716973625493) (lf 101716973625493)) (lf 8389369941) (lf 3547567) (lf 9395511308))) (node (node (node (lf 9731956877) (lf 639588115719241740) (lf 9731956877) (lf 9731956877)) (node (lf 12819292335) (lf 1062940778772643878) (lf 12819292335) (lf 12819292335)) (lf 8523751531) (lf 3359103)) (node (node (lf 17044242358287) (lf 7305649321597894688782) (lf 17044242358287) (lf 17044242358287)) (node (lf 1679437) (lf 135253487173706) (lf 1679437) (lf 1679437)) (lf 136905574121656) (lf 9297942725255005323292)) (node (node (lf 33538124898341) (lf 9932455956) (lf 33538124898341) (lf 33538124898341)) (lf 117112149942421) (lf 3522833) (lf 7527082324569524437036)) (node (node (lf 93696104730989123407757334) (lf 7748371185964799000602) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 942187) (lf 3293515) (lf 13288611910)))) (node (node (node (node (lf 1630375) (lf 1125974681820774408) (lf 1630375) (lf 1630375)) (node (lf 16711622837) (lf 127553684439066) (lf 16711622837) (lf 16711622837)) (lf 136905372803303) (lf 3539297)) (node (node (lf 116560313385109) (lf 9395585036) (lf 116560313385109) (lf 116560313385109)) (node (lf 14228717765) (lf 13153894442) (lf 14228717765) (lf 14228717765)) (lf 7986896979) (lf 9298059812248247402512)) (node (node (lf 1315079681447624741) (lf 134149948997646) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 43435743043599) (lf 9224281871739832057924) (lf 43435743043599) (lf 43435743043599)) (lf 2072701) (lf 9297942726354516951070)) (node (node (lf 25841409253391) (lf 1044919782924828694) (lf 25841409253391) (lf 25841409253391)) (lf 16510542022) (lf 3227943) (lf 8855392014166615818286))) (node (node (node (lf 1206988891270283277) (lf 882780298319052808) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4094124061) (lf 9224416956638909235226) (lf 4094124061) (lf 4094124061)) (lf 1007723) (lf 3211631)) (node (node (lf 12349284500) (lf 9224317869750525509644) (lf 12349284500) (lf 12349284500)) (node (lf 57729259986953) (lf 1107996566926999594) (lf 57729259986953) (lf 57729259986953)) (lf 138555110105268) (lf 7895963151853741735960)) (node (node (lf 26940786663461) (lf 8560235084195285319694) (lf 26940786663461) (lf 26940786663461)) (node (lf 1974417) (lf 9076743951245441122378) (lf 1974417) (lf 1974417)) (lf 8523800639) (lf 6641602578033813061672)) (node (node (lf 7583703057) (lf 344086) (lf 7583703057) (lf 7583703057)) (lf 104576584825608357357961242) (lf 3522871) (lf 8855365009061525962828))) (node (node (node (lf 1216014783430770703) (lf 7453376393276635529224) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341815) (lf 127554355527716) (lf 4228341815) (lf 4228341815)) (lf 13429734148749316948012) (lf 3449251)) (node (node (lf 119859250970779) (lf 945833992576483342) (lf 119859250970779) (lf 119859250970779)) (node (lf 12175328519692063703115) (lf 137452107808836) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 136356019618006) (lf 6715326497336932417564)) (node (node (lf 6789194545579406164104) (lf 84672327663636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14631485651) (lf 9224471044914414518380) (lf 14631485651) (lf 14631485651)) (lf 3293449) (lf 7896134297435675148328)) (node (node (lf 134702859460773) (lf 1062958370958917654) (lf 134702859460773) (lf 134702859460773)) (lf 6376087631) (lf 3293509) (lf 9530515470))) (node (node (node (lf 679957) (lf 8559928838321111941132) (lf 679957) (lf 679957)) (node (lf 1056817) (lf 108862791794726) (lf 1056817) (lf 1056817)) (lf 7583948847) (lf 3506559)) (node (node (lf 86441664369572614550798350) (lf 7305658328797149446158) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 59928551710733) (lf 134154512400466) (lf 59928551710733) (lf 59928551710733)) (lf 68727732068411) (lf 8855256896282189807644)) (node (node (lf 59926403964941) (lf 107762072190996) (lf 59926403964941) (lf 59926403964941)) (lf 117112082825364) (lf 3440925) (lf 8043591158634331406380)) (node (node (lf 135252682408119) (lf 91269800181786) (lf 135252682408119) (lf 135252682408119)) (lf 16577798375) (lf 3277139) (lf 7453115184498247565320)))) (node (node (node (node (lf 40133852274697) (lf 7748326140072920563720) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 137449289236506) (lf 1531963) (lf 1531963)) (lf 136905372803241) (lf 3260771)) (node (node (lf 30238650343447) (lf 108861046964236) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468220762757857351) (lf 15570108458) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 66528306159669) (lf 8855391997673941401616)) (node (node (lf 12081004709) (lf 7453367389375915655182) (lf 12081004709) (lf 12081004709)) (node (lf 13893198023) (lf 9224434994127162933316) (lf 13893198023) (lf 13893198023)) (lf 114852675792889672658288700) (lf 9297978755151535980574)) (node (node (lf 3154436111) (lf 11006148630) (lf 3154436111) (lf 3154436111)) (lf 5973385289) (lf 3424553) (lf 9298239972726016966702))) (node (node (node (lf 94568470151309) (lf 1107960283043020808) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107741) (lf 91270471270436) (lf 8389107741) (lf 8389107741)) (lf 8255266859) (lf 3342703)) (node (node (lf 2080612379) (lf 666610812995141646) (lf 2080612379) (lf 2080612379)) (node (lf 13490512069) (lf 1099005860212703274) (lf 13490512069) (lf 13490512069)) (lf 2023543) (lf 7600842268271616311320)) (node (node (lf 57727112224777) (lf 9224317870850037137422) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026200147) (lf 9076843030437243453514) (lf 63228026200147) (lf 63228026200147)) (lf 1056889) (lf 7600842277067709333544)) (node (node (lf 11879686289) (lf 129749620178966) (lf 11879686289) (lf 11879686289)) (lf 138003407790235) (lf 3473723) (lf 9298239990318203011150))) (node (node (node (lf 927837191354318991) (lf 8560199052099731406856) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228309039) (lf 137449960325156) (lf 4228309039) (lf 4228309039)) (lf 139104127639725) (lf 3244411)) (node (node (lf 85837127663781805736280076) (lf 7305604285601620901902) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 129755660517446) (lf 120410416455883) (lf 120410416455883)) (lf 2039929) (lf 711654511487467548)) (node (node (lf 8560118009301034123400) (lf 9002704743684521541652) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 64327135158293) (lf 3293453) (lf 8855401018067335692328)) (node (node (lf 1098981675520925844) (lf 1107996566926999574) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 8523604055) (lf 3227975) (lf 10335035418))) (node (node (node (lf 1220629) (lf 747674506507763724) (lf 1220629) (lf 1220629)) (node (lf 1564849) (lf 129753513033766) (lf 1564849) (lf 1564849)) (lf 1648379043382935598) (lf 7822104113566684741648)) (node (node (lf 12751986842) (lf 9529802766) (lf 12751986842) (lf 12751986842)) (node (lf 13758980293) (lf 134155988795496) (lf 13758980293) (lf 13758980293)) (lf 69827243499579) (lf 7896161312436369653788)) (node (node (lf 97318390243469) (lf 127553281785876) (lf 97318390243469) (lf 97318390243469)) (lf 65426915254355) (lf 3359007) (lf 810742499382820908)) (node (node (lf 3825655861) (lf 10335109146) (lf 3825655861) (lf 3825655861)) (lf 16577781927) (lf 3539285) (lf 7231763262812585050120)))) (node (node (node (node (lf 1188989886728962057) (lf 9224065665972369047560) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 138001528610971) (lf 7748524308352129875994) (lf 138001528610971) (lf 138001528610971)) (lf 1080992019110232232) (lf 3211625)) (node (node (lf 5838725143) (lf 129751768203276) (lf 5838725143) (lf 5838725143)) (node (lf 179226167328839) (lf 16778215466) (lf 179226167328839) (lf 179226167328839)) (lf 13724936103172250681428) (lf 5829873772398985314328)) (node (node (lf 161631833489447) (lf 8560181040999756775438) (lf 161631833489447) (lf 161631833489447)) (node (lf 1695945) (lf 8560199086184591867974) (lf 1695945) (lf 1695945)) (lf 139105067245757) (lf 7896134291938117009438)) (node (node (lf 104465350049934) (lf 91262283989014) (lf 104465350049934) (lf 104465350049934)) (lf 5973286937) (lf 3244331) (lf 8855392018564662329398))) (node (node (node (lf 918828892453732493) (lf 111059801817096) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091067) (lf 909817289648717860) (lf 16980091067) (lf 16980091067)) (lf 16846250187) (lf 3506545)) (node (node (lf 3959676955) (lf 693632409685639182) (lf 3959676955) (lf 3959676955)) (node (lf 15638012101) (lf 1126035154961088554) (lf 15638012101) (lf 15638012101)) (lf 69826975260727) (lf 7822320290746845429784)) (node (node (lf 101716168335525) (lf 747678904554274836) (lf 101716168335525) (lf 101716168335525)) (node (lf 6107619411) (lf 9076897073632771997770) (lf 6107619411) (lf 6107619411)) (lf 3252619) (lf 7379517376979811090472)) (node (node (lf 64325524299813) (lf 13288128534) (lf 64325524299813) (lf 64325524299813)) (lf 137453651968154) (lf 3408193) (lf 1135024762298269782))) (node (node (node (lf 10035244966473436872716) (lf 8707809033486695284744) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8523341855) (lf 882796790993469478) (lf 8523341855) (lf 8523341855)) (lf 1135039063399415980) (lf 3416479)) (node (node (lf 103364630364308) (lf 9076491716680959082510) (lf 103364630364308) (lf 103364630364308)) (node (lf 119860593524939) (lf 115462277578826) (lf 119860593524939) (lf 119860593524939)) (lf 136905775456441) (lf 6641602571436743295004)) (node (node (lf 1342130966965370923) (lf 91269397528596) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 102762089264516544363790356) (lf 3293455) (lf 6641611587432091074604)) (node (node (lf 65424767508519) (lf 738675004102967322) (lf 65424767508519) (lf 65424767508519)) (lf 8523603999) (lf 3539273) (lf 1107970178647597082))) (node (node (node (lf 29139004497941) (lf 1044912086343401484) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222612656) (lf 7305793449980110340134) (lf 104466222612656) (lf 104466222612656)) (lf 13577380161132188991536) (lf 7822122127965194256400)) (node (node (lf 270365) (lf 1107963581577904142) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 135255768875116) (lf 112713566560397) (lf 112713566560397)) (lf 139105067163867) (lf 1080949680932519964)) (node (node (lf 130303739076749) (lf 137448886583316) (lf 130303739076749) (lf 130303739076749)) (lf 65426781003799) (lf 3522847) (lf 9297978763947629002798)) (node (node (lf 3825639465) (lf 1062934181702877210) (lf 3825639465) (lf 3825639465)) (lf 66528037642313) (lf 3391835) (lf 5682263782215928414216))))) (node (node (node (node (node (lf 1630345) (lf 9126985736) (lf 1630345) (lf 1630345)) (node (lf 16711622839) (lf 108861986488346) (lf 16711622839) (lf 16711622839)) (lf 1621361844068098088) (lf 3440993)) (node (node (lf 117110136348821) (lf 7748371178268217606156) (lf 117110136348821) (lf 117110136348821)) (node (lf 178126521466949) (lf 8560181054193896308774) (lf 178126521466949) (lf 178126521466949)) (lf 8255348851) (lf 7822203192758487072784)) (node (node (lf 160531650773029) (lf 115458251046926) (lf 160531650773029) (lf 160531650773029)) (node (lf 130305886822541) (lf 8560199085085080240196) (lf 130305886822541) (lf 130305886822541)) (lf 138555311210682) (lf 6641602572536254922782)) (node (node (lf 1062952877763625100) (lf 10334978070) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 135254360342726) (lf 3326245) (lf 7822347324439237607470))) (node (node (node (lf 110512261243017) (lf 7305658325498614562824) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548349) (lf 9224281848650087874586) (lf 1548349) (lf 1548349)) (lf 8255283307) (lf 3244397)) (node (node (lf 84628054252200188107210772) (lf 9224263826554996965388) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 48933166964805) (lf 1044946171204288554) (lf 48933166964805) (lf 48933166964805)) (lf 136905641074869) (lf 7600770210677578252312)) (node (node (lf 15503646887) (lf 9002920913168100835342) (lf 15503646887) (lf 15503646887)) (node (lf 1679505) (lf 9224317901636362715206) (lf 1679505) (lf 1679505)) (lf 139105000128700) (lf 9298122870339612098590)) (node (node (lf 7583703085) (lf 1044926379994693654) (lf 7583703085) (lf 7583703085)) (lf 67626072694859) (lf 3424565) (lf 9298113886230101524552))) (node (node (node (lf 43433863667727) (lf 135249057988616) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091053) (lf 108862657576996) (lf 16980091053) (lf 16980091053)) (lf 68726792233005) (lf 3211639)) (node (node (lf 102265185861787) (lf 882783596853772302) (lf 102265185861787) (lf 102265185861787)) (node (lf 1663051) (lf 129755526299716) (lf 1663051) (lf 1663051)) (lf 13798732086116386258998) (lf 9298239960631389061144)) (node (node (lf 101716168319113) (lf 945837291111366676) (lf 101716168319113) (lf 101716168319113)) (node (lf 119861130461395) (lf 9076897078030818508882) (lf 119861130461395) (lf 119861130461395)) (lf 3547567) (lf 7600959370658021179432)) (node (node (lf 134702591025317) (lf 16375513110) (lf 134702591025317) (lf 134702591025317)) (lf 6241820701) (lf 3178821) (lf 9396297740))) (node (node (node (lf 9731940489) (lf 78074720927756) (lf 9731940489) (lf 9731940489)) (node (lf 12819292319) (lf 1107976775717437478) (lf 12819292319) (lf 12819292319)) (lf 7584178223) (lf 3383707)) (node (node (lf 34636696870927) (lf 7453223274187839537166) (lf 34636696870927) (lf 34636696870927)) (node (lf 59928551710789) (lf 137452510462026) (lf 59928551710789) (lf 59928551710789)) (lf 2056315) (lf 7600878299267658596380)) (node (node (lf 24741897609229) (lf 945837291111530516) (lf 24741897609229) (lf 24741897609229)) (lf 134704470319253) (lf 3424537) (lf 7600869300864496861228)) (node (node (lf 135802102669479) (lf 8707601877799440515098) (lf 135802102669479) (lf 135802102669479)) (lf 23757471850) (lf 3342667) (lf 5239505895649074839560)))) (node (node (node (node (lf 108862792384648) (lf 693629112224530440) (lf 108862792384648) (lf 108862792384648)) (node (lf 12416524441) (lf 129752707727386) (lf 12416524441) (lf 12416524441)) (lf 132506789404873) (lf 3162467)) (node (node (lf 116560313417877) (lf 909804095509184524) (lf 116560313417877) (lf 116560313417877)) (node (lf 14228750533) (lf 13288128554) (lf 14228750533) (lf 14228750533)) (lf 8255332435) (lf 7822347307946563190800)) (node (node (lf 99517413531813) (lf 135249460641806) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989323) (lf 9076843027138708570180) (lf 6375989323) (lf 6375989323)) (lf 68727732084845) (lf 7379517371482252951582)) (node (node (lf 3154468903) (lf 1062934181702746134) (lf 3154468903) (lf 3154468903)) (lf 5973401685) (lf 3260711) (lf 9298113871936450363438))) (node (node (node (lf 1207006484530069517) (lf 909801896485928968) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107771) (lf 9076861018447473901594) (lf 8389107771) (lf 8389107771)) (lf 876619) (lf 3244399)) (node (node (lf 12349284488) (lf 8707908114877520871436) (lf 12349284488) (lf 12349284488)) (node (lf 57729259970569) (lf 1126010965704917034) (lf 57729259970569) (lf 57729259970569)) (lf 1135043461982617780) (lf 9297915701458217795608)) (node (node (lf 22542605918217) (lf 8707809036785230168078) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080977173958426768) (lf 9224317903835385970762) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 115457138711704186634616894) (lf 7822194198753371848744)) (node (node (lf 11879702701) (lf 111055640805398) (lf 11879702701) (lf 11879702701)) (lf 138003407855819) (lf 3359035) (lf 9150512914241415659596))) (node (node (node (lf 10671497359) (lf 7748524298456525225992) (lf 10671497359) (lf 10671497359)) (node (lf 4228341807) (lf 129753378816036) (lf 4228341807) (lf 4228341807)) (lf 13429788191944845393964) (lf 3506553)) (node (node (lf 1286173) (lf 1062927584632946702) (lf 1286173) (lf 1286173)) (node (lf 1486246156383649867) (lf 111063962566726) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 136356019617974) (lf 7600770212876601507868)) (node (node (lf 8560118009301034123428) (lf 7231817312605183361044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 9224480056511715786868) (lf 1744981) (lf 1744981)) (lf 3326217) (lf 9298086847040151207976)) (node (node (lf 134702322458773) (lf 945866977925742614) (lf 134702322458773) (lf 134702322458773)) (lf 8523604059) (lf 3342661) (lf 738671705165406228))) (node (node (node (lf 221207) (lf 8707502790911056789516) (lf 221207) (lf 221207)) (node (lf 96718788214909369626001440) (lf 111061815083046) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523472943) (lf 5829855753602429288464)) (node (node (lf 86441664369572614550765582) (lf 7453232281387094294542) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59928551661581) (lf 135254024044626) (lf 59928551661581) (lf 59928551661581)) (lf 68727731871803) (lf 7896134290838605381660)) (node (node (lf 59926403915789) (lf 108861583835156) (lf 59926403915789) (lf 59926403915789)) (lf 134154714497172) (lf 3473693) (lf 8855247897879028072492)) (node (node (lf 135252279746726) (lf 7748380193164053757978) (lf 135252279746726) (lf 135252279746726)) (lf 15638257863) (lf 3293523) (lf 7748263089678137262088)))) (node (node (node (node (lf 40134926016521) (lf 8559982879317617229832) (lf 40134926016521) (lf 40134926016521)) (node (lf 67623924883483) (lf 7305793443383040573466) (lf 67623924883483) (lf 67623924883483)) (lf 136904835670185) (lf 3309923)) (node (node (lf 47830836387863) (lf 111060070252556) (lf 47830836387863) (lf 47830836387863)) (node (lf 1468220762757857351) (lf 15838576682) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 68727329415253) (lf 9298113855443775946768)) (node (node (lf 1368103) (lf 7748515294555805351950) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 9076897070334237114436) (lf 13893197967) (lf 13893197967)) (lf 114852675792889672121417788) (lf 7896107270340352737310)) (node (node (lf 104465417232550) (lf 882795691481792534) (lf 104465417232550) (lf 104465417232550)) (lf 8120901717) (lf 3522857) (lf 7896107283534492270646))) (node (node (node (lf 112160656195725) (lf 1125974681820938248) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107381) (lf 7231871364596804927524) (lf 12685107381) (lf 12685107381)) (lf 7181262891) (lf 3408241)) (node (node (lf 32437673631771) (lf 81373390077966) (lf 32437673631771) (lf 32437673631771)) (node (lf 128106595147973) (lf 1108015258624950314) (lf 128106595147973) (lf 128106595147973)) (lf 69827109511255) (lf 8855220865286147522584)) (node (node (lf 89464347826477860678582280) (lf 9224416950041839468558) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6107603027) (lf 9224416983027188301898) (lf 6107603027) (lf 6107603027)) (lf 1056881) (lf 7822203205952626606120)) (node (node (lf 16174686381) (lf 134148203560982) (lf 16174686381) (lf 16174686381)) (lf 137453652033738) (lf 3506491) (lf 9298122900026426048596))) (node (node (node (lf 1187857) (lf 8707773004689676255240) (lf 1187857) (lf 1187857)) (node (lf 4228309023) (lf 7305793448880598712356) (lf 4228309023) (lf 4228309023)) (lf 132507057627309) (lf 3277179)) (node (node (lf 85837127663781805736230924) (lf 7453178238191565750286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314784459) (lf 134153707094086) (lf 129207314784459) (lf 129207314784459)) (lf 66528440393833) (lf 6420223628153316507676)) (node (node (lf 8560118009301034107016) (lf 90169885884436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 64327403610181) (lf 3326221) (lf 9298122875837170237480)) (node (node (lf 1098979476296204436) (lf 1126010965704917014) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6376054815) (lf 3293511) (lf 10335821850))) (node (node (node (lf 3557007381) (lf 76968632696844) (lf 3557007381) (lf 3557007381)) (node (lf 1548473) (lf 134151559610406) (lf 1548473) (lf 1548473)) (lf 1648386739964330030) (lf 5829873768000938803216)) (node (node (lf 104464276209806) (lf 882783596853936142) (lf 104464276209806) (lf 104464276209806)) (node (lf 15906480331) (lf 135255500439656) (lf 15906480331) (lf 15906480331)) (lf 67627683373115) (lf 954848891365916700)) (node (node (lf 130304007577765) (lf 129752305074196) (lf 130304007577765) (lf 130304007577765)) (lf 65427317907539) (lf 3408159) (lf 918828890439909420)) (node (node (lf 3825655849) (lf 891797393312661530) (lf 3825655849) (lf 3825655849)) (lf 15503777959) (lf 3424599) (lf 7305550239107557474312)))) (node (node (node (node (lf 10268844169) (lf 90169080578056) (lf 10268844169) (lf 10268844169)) (node (lf 104466222637210) (lf 8560181047596826542106) (lf 104466222637210) (lf 104466222637210)) (lf 1117020816129196200) (lf 3228009)) (node (node (lf 5838921751) (lf 134149814779916) (lf 5838921751) (lf 5838921751)) (node (lf 127008023060679) (lf 1062957271447273514) (lf 127008023060679) (lf 127008023060679)) (lf 13724936103172250681396) (lf 6715317487938654404632)) (node (node (lf 161631833538599) (lf 9076689875064563744782) (lf 161631833538599) (lf 161631833538599)) (node (lf 1974479) (lf 9002920943954426413126) (lf 1974479) (lf 1974479)) (lf 139105067180221) (lf 9298086841542593069086)) (node (node (lf 1450033) (lf 11140382742) (lf 1450033) (lf 1450033)) (lf 8120901657) (lf 3309867) (lf 9298113876334496874550))) (node (node (node (lf 1171471) (lf 115457848393736) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1044925280483098660) (lf 12685058221) (lf 12685058221)) (lf 137454793089226) (lf 3539313)) (node (node (lf 6107160603) (lf 738668406630432782) (lf 6107160603) (lf 6107160603)) (node (lf 13490495625) (lf 108864805060676) (lf 13490495625) (lf 13490495625)) (lf 65428660084791) (lf 9298059816646293913624)) (node (node (lf 92919941079177) (lf 81366679207956) (lf 92919941079177) (lf 92919941079177)) (node (lf 7718232147) (lf 9224480033421971603530) (lf 7718232147) (lf 7718232147)) (lf 3318163) (lf 7822239234749645635624)) (node (node (lf 64324987297813) (lf 13556596758) (lf 64324987297813) (lf 64324987297813)) (lf 6241869901) (lf 3473729) (lf 9127075848))) (node (node (node (lf 10035244966473436872712) (lf 9002956938666584981512) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12819325111) (lf 891803990382428198) (lf 12819325111) (lf 12819325111)) (lf 1080994218401956012) (lf 3441021)) (node (node (lf 103364630364300) (lf 9224065669270903930894) (lf 103364630364300) (lf 103364630364300)) (node (lf 128656686547147) (lf 127556905664586) (lf 128656686547147) (lf 128656686547147)) (lf 136905708437736) (lf 7600842270470639566876)) (node (node (lf 1417261) (lf 7305658332095684329492) (lf 1417261) (lf 1417261)) (lf 102762974726248130400632852) (lf 3326223) (lf 6715425585324827770924)) (node (node (lf 65425170161703) (lf 90170288537626) (lf 65425170161703) (lf 65425170161703)) (lf 1056857) (lf 3162443) (lf 1107970179386490906))) (node (node (node (lf 46731190542357) (lf 1062926485121318924) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 8560172046994641551398) (lf 1613893) (lf 1613893)) (lf 16175177961) (lf 8855139796094808195088)) (node (node (lf 270361) (lf 1125977980355821582) (lf 270361) (lf 270361)) (node (lf 130305886871693) (lf 137454792163436) (lf 130305886871693) (lf 130305886871693)) (lf 139105067032763) (lf 1134992876461064220)) (node (node (lf 846773498580074636) (lf 7748542319452104507412) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426780905495) (lf 3178789) (lf 819750798149206062)) (node (node (lf 3825639449) (lf 1098962979258712090) (lf 3825639449) (lf 3825639449)) (lf 66528037642281) (lf 3539291) (lf 81372987424776))))) (node (node (node (node (node (lf 1368207) (lf 909801896485765128) (lf 1368207) (lf 1368207)) (node (lf 12416622761) (lf 111061009776666) (lf 12416622761) (lf 12416622761)) (lf 1621357445551554600) (lf 3490145)) (node (node (lf 98966516727957) (lf 747674506776330252) (lf 98966516727957) (lf 98966516727957)) (node (lf 116561924391109) (lf 9076707902657212792870) (lf 116561924391109) (lf 116561924391109)) (lf 7852679251) (lf 9297942718657935556624)) (node (node (lf 160532187643941) (lf 127552879132686) (lf 160532187643941) (lf 160532187643941)) (node (lf 1695823) (lf 8707773037675025088580) (lf 1695823) (lf 1695823)) (lf 1135045110511911098) (lf 6862972508620426952734)) (node (node (lf 1433647) (lf 891797393312530454) (lf 1433647) (lf 1433647)) (lf 14430126278) (lf 3162407) (lf 9150512897748741242926))) (node (node (node (lf 900812294652559497) (lf 7748380183268449107976) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094124085) (lf 8560235090792355086362) (lf 4094124085) (lf 4094124085)) (lf 7315742795) (lf 3309933)) (node (node (lf 101165338624136) (lf 8707773006888699510796) (lf 101165338624136) (lf 101165338624136)) (node (lf 57729259987013) (lf 1062960569982205994) (lf 57729259987013) (lf 57729259987013)) (lf 139104664330421) (lf 6715371531134182948888)) (node (node (lf 1035927981531660455) (lf 9076707889463073259534) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1974473) (lf 9224434995226674561094) (lf 1974473) (lf 1974473)) (lf 139105000063164) (lf 963857190132301854)) (node (node (lf 3288670225) (lf 1107976775717404694) (lf 3288670225) (lf 3288670225)) (lf 50033349713947) (lf 3506485) (lf 9298122893429356281928))) (node (node (node (lf 1215997190170869775) (lf 137448081276936) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16980091037) (lf 111061680865316) (lf 16980091037) (lf 16980091037)) (lf 13429788193594314408012) (lf 3252619)) (node (node (lf 119857371906203) (lf 891790796242731022) (lf 119857371906203) (lf 119857371906203)) (node (lf 50033081294923) (lf 134153572876356) (lf 50033081294923) (lf 50033081294923)) (lf 136905775440087) (lf 1134990677437808664)) (node (node (lf 128105521160357) (lf 6051225691885624573972) (lf 128105521160357) (lf 128105521160357)) (node (lf 14363033811) (lf 9224471030620763357266) (lf 14363033811) (lf 14363033811)) (lf 3178761) (lf 7600977385056530694184)) (node (node (lf 134702591025301) (lf 16509747222) (lf 134702591025301) (lf 134702591025301)) (lf 6241755165) (lf 3195205) (lf 882782501436162060))) (node (node (node (lf 188437) (lf 7305550241306580729868) (lf 188437) (lf 188437)) (node (lf 12819226783) (lf 1125991174495354918) (lf 12819226783) (lf 12819226783)) (lf 8523751503) (lf 3408255)) (node (node (lf 52228882915343) (lf 91268994875406) (lf 52228882915343) (lf 52228882915343)) (node (lf 42336231399437) (lf 127557442535506) (lf 42336231399437) (lf 42336231399437)) (lf 69827377979507) (lf 7822239228152575868956)) (node (node (lf 59926403964965) (lf 1098959680723828756) (lf 59926403964965) (lf 59926403964965)) (lf 134704470204565) (lf 3375389) (lf 7822230229749414133804)) (node (node (lf 135802505322663) (lf 9076536759274302636058) (lf 135802505322663) (lf 135802505322663)) (lf 1925351) (lf 3457357) (lf 630578716099051528)))) (node (node (node (node (lf 1122313) (lf 84671522357256) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 134150754304026) (lf 16711622825) (lf 16711622825)) (lf 136904835915977) (lf 3195235)) (node (node (lf 3691192343) (lf 945832893065019404) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 13556596778) (lf 1630279) (lf 1630279)) (lf 13651140118578579005522) (lf 9298086833846011674640)) (node (node (lf 11544101029) (lf 137448483930126) (lf 11544101029) (lf 11544101029)) (node (lf 5302214671) (lf 9224416979728653418564) (lf 5302214671) (lf 5302214671)) (lf 68727329366077) (lf 7600878300367170224158)) (node (node (lf 4228243499) (lf 1098962979258581014) (lf 4228243499) (lf 4228243499)) (lf 5973401673) (lf 3309863) (lf 954858786970566702))) (node (node (node (lf 1207006484530167821) (lf 1044909887320309768) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4094074925) (lf 9076897047244492931098) (lf 4094074925) (lf 4094074925)) (lf 876587) (lf 3285391)) (node (node (lf 101165338624136) (lf 5682263785514463297550) (lf 101165338624136) (lf 101165338624136)) (node (lf 12101460469257547055112) (lf 1062964968028782634) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136355885252788) (lf 6641602569237720039448)) (node (node (lf 57727112241189) (lf 9002956941965119864846) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 8707908148962381332554) (lf 1728595) (lf 1728595)) (lf 1056895) (lf 6715398561528040243240)) (node (node (lf 11879702697) (lf 115454224187414) (lf 11879702697) (lf 11879702697)) (lf 120410684874907) (lf 3391803) (lf 9298086866831360507980))) (node (node (node (lf 13892837519) (lf 8707754990291166740488) (lf 13892837519) (lf 13892837519)) (node (lf 4228341791) (lf 134151425392676) (lf 4228341791) (lf 4228341791)) (lf 132507057873069) (lf 3187075)) (node (node (lf 15944730714125) (lf 1107963581577740302) (lf 15944730714125) (lf 15944730714125)) (node (lf 1486246157188956235) (lf 115462009143366) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1117028512710705334) (lf 7822131141761518780444)) (node (node (lf 8560081976655523119240) (lf 7305604288900155785236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 64327135158341) (lf 3178765) (lf 927833890671411240)) (node (node (lf 846777897163456660) (lf 1044946171204288534) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376087583) (lf 3162439) (lf 108856349040662))) (node (node (node (lf 679959) (lf 9224011624975863758860) (lf 679959) (lf 679959)) (node (lf 1564861) (lf 115459861659686) (lf 1564861) (lf 1564861)) (lf 1648386740367212622) (lf 6420151563962208682000)) (node (node (lf 105014032031887) (lf 7748380186566983991310) (lf 105014032031887) (lf 105014032031887)) (node (lf 12249052438445024641036) (lf 137453047332946) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 69827243696219) (lf 8855364982673246896156)) (node (node (lf 90673421238059478307651596) (lf 111060607123476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 134154714382484) (lf 3490077) (lf 9150395803058917769260)) (node (node (lf 1107989974287311014) (lf 9076545766473557393434) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 15638257831) (lf 3424597) (lf 9224002615577585745928)))) (node (node (node (node (lf 40134926082057) (lf 9002704737087451774984) (lf 40134926082057) (lf 40134926082057)) (node (lf 11585104751533025091610) (lf 8560172040397571784730) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1117024664621465800) (lf 3342691)) (node (node (lf 47832447000599) (lf 115458116829196) (lf 47832447000599) (lf 47832447000599)) (node (lf 179225630408775) (lf 16375513130) (lf 179225630408775) (lf 179225630408775)) (lf 64329148440629) (lf 954842294296150032)) (node (node (lf 30239724216359) (lf 8707745986390446866446) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813011087502) (lf 9224471022924181962820) (lf 113813011087502) (lf 113813011087502)) (lf 114852675792886373586534460) (lf 9298059819944828796958)) (node (node (lf 96768768655502) (lf 891802890870751254) (lf 96768768655502) (lf 96768768655502)) (lf 5973385241) (lf 3162411) (lf 9150512902146787754038))) (node (node (node (lf 112161729937549) (lf 107761266884616) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107373) (lf 7305658340891777351716) (lf 12685107373) (lf 12685107373)) (lf 16846266603) (lf 3457393)) (node (node (lf 3959660571) (lf 7305577264003856629774) (lf 3959660571) (lf 3959660571)) (node (lf 110514274869385) (lf 1126029657402867754) (lf 110514274869385) (lf 110514274869385)) (lf 69827109511223) (lf 7600878297068635340824)) (node (node (lf 89464347826477860678565896) (lf 9224434964440348983310) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7718215763) (lf 9076861044835752968266) (lf 7718215763) (lf 7718215763)) (lf 3187075) (lf 9297942731852075089960)) (node (node (lf 16174686377) (lf 137447141097494) (lf 16174686377) (lf 16174686377)) (lf 120410617757850) (lf 3350935) (lf 9298239993616737894484))) (node (node (node (lf 9346855575561) (lf 9224281838754483224584) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341879) (lf 8707809048879858073636) (lf 8523341879) (lf 8523341879)) (lf 139104127393965) (lf 3375485)) (node (node (lf 86322065875085) (lf 8559982882616152113166) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 135253218738246) (lf 129207314800843) (lf 129207314800843)) (lf 113643749955258445950943320) (lf 6715371533333206204444)) (node (node (lf 1342130966160048171) (lf 7305649324896429572116) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 64327672045637) (lf 3211535) (lf 963862687690440744)) (node (node (lf 1098981675319459988) (lf 1062977062656868374) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 8523604047) (lf 3342663) (lf 891797393312587802))) (node (node (node (lf 5704491029) (lf 9395421196) (lf 5704491029) (lf 5704491029)) (node (lf 1548465) (lf 135251071254566) (lf 1548465) (lf 1548465)) (lf 1974385) (lf 6420169578360718196752)) (node (node (lf 12751986830) (lf 945833992576647182) (lf 12751986830) (lf 12751986830)) (node (lf 13758980237) (lf 137454523727976) (lf 13758980237) (lf 13758980237)) (lf 114248139091603013227069530) (lf 8855401011470265925660)) (node (node (lf 103915460010125) (lf 134150351650836) (lf 103915460010125) (lf 103915460010125)) (lf 65426781003847) (lf 3440927) (lf 981879285223211052)) (node (node (lf 3825655833) (lf 945840589646413850) (lf 3825655833) (lf 3825655833)) (lf 1108013067185733798) (lf 3539287) (lf 7453124191697502322696)))) (node (node (node (node (lf 11342585993) (lf 7748371176069194350600) (lf 11342585993) (lf 11342585993)) (node (lf 137451705696443) (lf 8707755000186771390490) (lf 137451705696443) (lf 137451705696443)) (lf 1117024664621220008) (lf 3309929)) (node (node (lf 47832447049751) (lf 135249326424076) (lf 47832447049751) (lf 47832447049751)) (node (lf 127008023109831) (lf 1098986069003108394) (lf 127008023109831) (lf 127008023109831)) (lf 13724918087124272185396) (lf 7895909108658213191704)) (node (node (lf 100617059377319) (lf 7748542316153569624078) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695889) (lf 9076707920249398837318) (lf 1695889) (lf 1695889)) (lf 139104664527037) (lf 7896161313535881281566)) (node (node (lf 3288719401) (lf 882796790993436694) (lf 3288719401) (lf 3288719401)) (lf 1794139) (lf 3326251) (lf 1135007170112225334))) (node (node (node (lf 25840603766799) (lf 127552476479496) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058205) (lf 1062939679261016100) (lf 12685058205) (lf 12685058205)) (lf 1941613) (lf 3473779)) (node (node (lf 6107389979) (lf 747675606019391502) (lf 6107389979) (lf 6107389979)) (node (lf 128106595131529) (lf 111063828348996) (lf 128106595131529) (lf 128106595131529)) (lf 69826975031351) (lf 7896134288639582126104)) (node (node (lf 128104447402149) (lf 9932292116) (lf 128104447402149) (lf 128104447402149)) (node (lf 7718264915) (lf 8707908153360427843666) (lf 7718264915) (lf 7718264915)) (lf 3350935) (lf 7896026211044618059816)) (node (node (lf 11363464596172608667668) (lf 14093533206) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241869853) (lf 3506497) (lf 9127862280))) (node (node (node (lf 10035244966473436856328) (lf 9224317867551502254088) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12819325103) (lf 945847186716180518) (lf 12819325103) (lf 12819325103)) (lf 1135037413930401964) (lf 3473789)) (node (node (lf 103364630315148) (lf 6125057700878335901710) (lf 103364630315148) (lf 103364630315148)) (node (lf 128657491853515) (lf 129755928952906) (lf 128657491853515) (lf 128657491853515)) (lf 136905708437688) (lf 7895990175650529263644)) (node (node (lf 26941055131685) (lf 7748380189865518874644) (lf 26941055131685) (lf 26941055131685)) (lf 102762974726248130400518164) (lf 3457297) (lf 6862999537914772619308)) (node (node (lf 65424633159703) (lf 7231862351899992031258) (lf 65424633159703) (lf 65424633159703)) (lf 729121) (lf 3195211) (lf 1044925280483049505))) (node (node (node (lf 46732801155093) (lf 84671790792716) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734412161093) (lf 8707745999584586399782) (lf 46734412161093) (lf 46734412161093)) (lf 16175145137) (lf 6198817656675055681552)) (node (node (lf 270353) (lf 107761669537806) (lf 270353) (lf 270353)) (node (lf 15906480325) (lf 135256305746036) (lf 15906480325) (lf 15906480325)) (lf 138004481663163) (lf 6715371534432717832222)) (node (node (lf 1062952877965025444) (lf 738675003700232214) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 103367511432038939215052822) (lf 3195173) (lf 7896044228741662457902)) (node (node (lf 3825541145) (lf 1107970178647670810) (lf 3825541145) (lf 3825541145)) (lf 62129453998121) (lf 3318163) (lf 693629111150755848))))))
set_option maxRecDepth 524288 in
private def p24671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17122ecc6a30d65170e1068c2285e30f0417845158a62145226bc53309ad034e07d80d281a303ec068452d8a5e14b202cc0ff00b1017e07f805e88f714d423d40a581fa0292289c5310a25145e29885168a2314c428845718b8615c22dbc6090bb115e630485788aab16dc2aa454d8b6e15322a9c5ff0aa5152e2ff854a8bcf18e42f345a18c7216822fac64b0be917be32585ee8b53192c2d445fb8cb617ea2d7c65b0b5d186e31786428c33191c31245518c8e154230ac6510c35152632885488c17193c32046058c9e1862247c63f091d0f9630a83e487c3182c1f046038c0a0f82300c60307c116f630083e084db16f41364c818a5210ac23a40e981f203a2075c0f901d5017607f805c81db03e40764b5788562d5a02dc0ff00b515ee1df857a980b14d46024bf5840e2fd25f2c20717c92fb621a82ce8e5f090c5f645938c96164a2e0c26d07c21cbc2e04c7f82ce15f22dcc26d042e16b42dc4c7d80de264a63dc5b904d931e6030803698ef04bc08d4c75886210cc2128aa696af10bc2118ab68c5b18b4581848d15d918b6245848915dd066e1f28b570c59065e0cb8273033531ce172828098e310b41664c6998d20d2a637c29718db2d8c2bf457d8afa0412306c60d07c92d9e29e82d1073e2d9c1a54c6b885a2e1a634c39f170d2d9e1b88b6696f32de416845658c9e1592604cc09052d319e603828098cb0a9c631c34f05053186070804a98bf07641b88c348abb16dc2ae4c5d97a204722adc5ff0ab5316e1be829a8f2f12d425f879698b313542614c578262046a62ac3af05c1314e21682d08c9318bc32446558c5e1952628c29b189f2d8c2cc4b8d85ca2e325d7c1090afb0f945d7857c989b108c3094c4b853611cc5d3cc470ba51846242842b0a1a2e9c27c86530c21174632885d0989330f42e94c478c8e18b2622c64f0afa0412621cb530b8d31065fc8284987f10ac5b3410b825e042a61ec6470c5a11d261dc42f16c12da62cd829a8c1f183c5b446138c260f9261ccb9b023530de2ef84750c5719443154c359762047230bc61707c930ce30783e498630b8c5c545d18ba20a5a617c19102ad30b60c8815a98570a9c1404b6587ca2d9414b4c298a6a06a41ff847a984f10b423982cd184b178c3184c23804202b2253c4a70a491456119851498430fac5f042f184fe0bc22bdc0fb045602e4068457381d20eac2b9857a983f115c14640d581fe00a41e380d4983b06f44b64bff86ca0d222c8c59102352f3e15a84168ccb2ffc141466185f600d22b1c5630b86176a2b0c6090ac1016e0d5805a8bfb0ef45e745f187d60fa22e2c3c90466145c068856f8cc218242b745ab842a05622b2c5c50509157e32585648a87150c2f845458a8a16aa2a0c5410abd15ce2a285fc8a9f19942b945378bba14dc2a7802e8c8b19443224c1b827a044260cc0550031305e0e680870042044260ac2bf0511304e2a2856298232d941f24b8987ca2e241664c0f85022ffe5ff81048c6f150431b45958a8a1652606c149021d302e14c8c098506301e5b885ce980b06ac23d46598cb619625adcb5b02b1300e14285cd0b0a0422600c59f02352ffe2c185cb8bfe172a5fec3f507d10536086814c97f70a045fcc3e50b8a2ebe327860c97070b9c5c145478c9e151a2c8c591175e0a625fbc1bd0211104e20984e297eb06c4086814a8ad315a406a466387c214b4331860097e70d1c1db46a3808601043514bf1835a060a359c6a5007e1aca2ddc5bb04d92d661f28b5902ad2fbe23c84728d6f027c35b47438ade085c2a185b48e5f1514305456987c215a432d860284b31d0c12c872e97db00c406e46078a86181c1f046638cca198a5f5c43708bd2fa620a84e297cf10dc22e45a58c9616925f2c10d047a07425f1c3ef07d12f8621b83e88b7f15bc13685430b7d2f7e0e18bdd827604425edc0ad010d2f6610680ac97af2dfc0ac45578aae19442ef458987ca162408c4bd5809615642e94bd396a6177a5e8c04b0b16156632385588b5b19942d64bcf858e0bba5e6c65b0ad12f2e298853508912f261b183488ca7191c32945f987c217e43328600978f165c311c64f0c452f165bf82ce978714dc31184469783073408945d597560a5a2cdc5ff0ba914ee29d859a977f062c0ad4bbd8232041c2cfcb930b0d14fe29f859e9777167c140853f0b992ee621a82d116fe056a5dbcb79052d2ed608e8bb38a7e16425d8c59105362ebe29f85d6975b19442ab4ba986162ea25d5c5d50bfe163a5d4c427170f2e1c1f245e18c8e17825d3c42307c9161629f8584974b0bec1464ba382ce2e860848b9f9726165a2f6c5ff0bd917ae31785ea973b06340ab4b9b87ca16262c486510c1d2e660978106972f064c08e4b95854e0a5a5c9c64f0af92e46327854e971f0d8c0464b8d884e2e2e29e82ce97132d5c2f04b878c2a2e162f182d097070b3c5c0cb7305012dfe2ce85e38bfe178a29ec5e307ca14f430a4b7d85a22dee14d8b7996c6177a5bbc2e516eb0b3c1428b738bba2dc632785c496df04a408c45398b3214e42c4811896db077c08d4b6b85ca0a125b4c48307c92d9e1f2829b16cb183c5b1c6510ba1166e2cd815896c30f945ac815a96bf191c2cd4b5d8c220f925adc3e516b3166c5abc6470c212d562cc8b538ca216225a8c18d085e056a5a7c18d0239) (q (ReplayFast.packedGroup 6 0x347621583e49a3710bc0ab4d198b360a5a62cc48318b1345e0c981189a2b121c1a783409847308c0ac4d138cb21802688cbf905052e165c2859c88c7118c1f24d0f986618542044d0d861210b45dbcbb70599342e21c82fd05b915f60b2857c996b32d408c4c67854e319a684cc07052d319e63382969a0f10e416e4d058486060a681c4790896340630c8b5c99ff0c3c0c88cee99fb13542024cfb8546106a677cb5d16be17846238cee96df06345b74cf986120b32131c26303d533de4688cf580e22412679c6590b7533c662385e116be0c3c0c88cef904a055a321c34d0c8533b60c58b6e99d710542574ce986e2339e1a6834699cb057408981b905c61114671c28d19bf0d342504345869a0d1266dc3b10695325e0ae8c9699a30c1c14d499f80da267a662c2e5198932f611e81ad04f52dbe5ae8c3316be2d4c5acc15702ba2dbc0874a8396ba0f942f0859b0a751636324858c946f23fc15487f092bb0ab420345f98bf20eaa471c30b059920561548814858f0e7c16348df86ee0a6245ec1c3022107160a381c5022122de2ee8b7116d51f46035895a88e305ac01641618fa205845ae83e518662d7c2f08c470b362d4c5248cdb11be055c412830f116e238c0038470916f22dc65b88bc91bf06340c888b711c6001c51b48b78016002446f43a7874e1792412c2cd088611ca238c471146d1f7e29f86328fa30584259816716ba0f943068b5f0bc218642cd8b9302ae06340c88cbd05c60b9454187df19b61f44003891119aa231c0338363116d1f4653d882519a20d8c3e847df801600244748b5912ba1f7a541ccdf1506001c48c8ce199ba232a541ca8319bf002c00488ee99bb0c2462d4cdb86120b441cf834b06e22a12541ca830612316c4d14cd18576334266cc20509bd335e32182d099ab0e2c1a34643873e0d2229dc30b0c8507c629d858083db07c413881ec8c87190c14b4cd387ca32762e58c9c99a30d241438ccf873e0b8c5f6449b8a16126a666cb5d07ca17842e58cc5859e32ee1cf8c9c995b0dc414c4c9d8692321e1a6828498f70d841454573879e15ca5e5c3b1069126561b0828c92bb0d8c15982869163077c46147df80ce22c23e8c9a100ce25723e7c371069516c61b885b08f9b083c26f47c1856a0a22322c361068d16c61cf834a8b4b2d741f285e10b96327219ac335050914ae037897e86e70f941858b6883130c245c441618312058464383e50b362a14522416180160582186c1eb024d063e2cd8298831305840b383e50bc62d7430c8b5f02ae32f40ac81890322063c5e5830d0c1a2e4c6198b630016041408481fb044e0dcc0038a850a0b01bc463437385d20ddc1b9837b0f9e1702262c479080d0dd603789b8858f084c31f41dd8ab616720edc2bf051506fe03789ba82d301c45024161837e0dd4282852b09ca06342d2807118660f945ae86450bc62d7c30c82cf059a055c0ad839f02c205ac0b48213058e14d423384c503ba076c10b85ad18f601ac3e887c10c7e1f322d2c37b19760f920dfc50509ca0dd429582e5037e0b941bd89948a57059c665850594660dd40b383e516ba178c5af861902ae32f41728a68888f0a0401683df8aaa17321bac4e5198a33341ba83df088e063461983e516a6178c166830908e332dc4cb444784fa06fa1efc375190d0e9e29f815686eb0dd40c6827d09ca30cc1f28b5d0c8a178c5af861902b6084c0df82cd059e0c3c1cf82c708ce13140ef88bc858f111c2858504837f06345ae8b5f02ae05a40b0815b07ca17b4038860d0c1630cc3158b5305d2110c22284730a5611c4163852f068201ac2c4811d042e07d425b85b50b6216b42a185a518f606fc1ef849d06bd0dd6272837b06e2063461983e516ba2d4c31585e316be055c0ad816102d20dd41f682b5054222f418383a686eb0dd41b98ccf0a6a11e422187df195a0b3a667c471097e0472666c16719972d745af8b9c999304b40824cc5998a28ca663cc11150933160b38cc518662d8c6638a8514d5209647580011049331e1bb837b13413316004806f16b322fc0c88b5899870c64144430d87460c34168452b831e14ac2384cc185460a4a542c309053520965428c89104932fe1848292997b0b34235844a917b002445e4cad874232b408e4cbb8bc62654172833b059d32e60c58cb783be0472659c06f13390e9e1f285e305a20e9c6594cb596aa055a659cc3307ca2eb45a985e300960474168825503be0e8c658c21701d215e42da4caf83160472656c1dd03b61702655cc11053132a61a6828c994f0b945c44c7397f231ca652cb9f02ad2dce5b982cc99470a8c1a6828a99432d740c58b5f02ad327e0968588993b0a1419a82ce9937062c0ab4c9985560a6264ac15d192a325e094810e992b0b8c22182890546101a649c2ad1021324626a849e96f70c2c5bd82cc843308646484bdd838a2f72648c21b04f5323e0e48112991b091c06f4c8b80de262a644c1671905321e1bb837b132d32160358954990704cc0824c23973e0412359c2e517020b32351c5c90c32113232dc4d518661914261465180de2602327c2370305192e2858477088d191e0b582eb0899190e166864185460b8c144463f81ae032231cc2eb059918be03789a48c4b0c2c14d460981ae02322ffc367051915ce07c85728ad303ec2b445c581f6) (ReplayFast.packedGroup 6 0x2de61858b790c493a2e23c8e0293a301bc4e84e598b363962744c16b1cf93a1e0978de69d0b04bc6dfcdbf1a4d39e673c860c9d0704d42ca863c9d030bb46154e7f97aa0a5a73ec42902b139ee1a68e5e9cf32dc4615444586b206f4242844485c30ecc1704d0985523422724c50b1c9139de15385d70b9a0a5c6ae8c2a9ceb134c2044e73890e2bca738c48712ed39be211842f152934266848d829cdb292c0988a329cd704bc6914e238266388a734c2a9052d399e246890e9ccb121c5274e63890e242a730c2a91ae539760998e4b9cba392c6914d399a72172272fc2a91811380e2398e031a4d397615581331b01396e1bc829a88870a9c5c98b710c0a04146158443080d39661bc829881b7036c0194e5785c6310272ac42d0c2d1fe6097812d0ff1022606b80889c9f393c0e84e53847a05fa663c42d198d39465fc8e0a9c9f08fc11e80389c9b0dbc1a44e4b8a96160a27cc50d09f13926084844d0c32160224ec1030939391e03280369c8b10bc30b4e3f818238fa01cc039064a00ca721c25d04f5390615482989c7f08e406d4c73884e0aa4639418988460b940c448d591aa0c244694445884a111271ec42307c938de71b890a9c77230c71cc06d11a138de0de88b49c6b06346934e33885a240a634c37118d12d4610a8b5092330aa414148cb9c66385446545058a0a2462719c06f120938c6269849e9c5f0b941654e2d825e163262cc43505a116360ef811b0b1a3162715c2a7053138a61d8863e9bb70aa460548cf80de233a6b4c3ad1bb635a2713c06f119938961c183469c47041c24c840899570d341a38371195533162138cc4888b184c30b8c410c36161425084450211388603788c886630cc41414e1f86f232aa70ec42705ca310246bc07111ad386e1538d109c33240c17289089c2f01c44684e1580de230a709c6190b91384621a8cec904b109c4124dcb8846372a6bbc42d1aed340e2118d0284b703e412d4d31884634c2677c42719dd329e2138ca683e7089c0f94c9189063242678c42719e1058621381608c8f109c3234dfb846e37ea6dac2031b6933662138cd88b8b14c42e24413841e104a6f7c3eb1bdd37b61f58dec9b730f246dc4ddf8872377a0a8c3670515053e0a88279029d35a621d8d689c1f05ac6b34515886a0b32121c3c90a2900c612180309c1b08440554e0b855a0a0a704c2450a4d381e1888193186907a6139827903d138161be82989c07311c2c54e0182f6043a48dc91b061224826ffc2f31bfb0a2418d82dc9bf713fc10f45178792145a6fcc60d0c1612825d7c165175d332e2178cca9bef0e0c1a54df58fbe11d26f9c43905fa0b7a6f8c361069137be26c84169bdb136420c4deb874a2e2a6ddc4251b7537a61878191074d379e0b2810499570a9c6554de5832210bc2394de3871e0f441f040318062037a6f0c20b094a138a6efc2f905bd35de18781931aed377616f8ddb86320b826ecc4370a32141a6ebc6150afd37561b1828c9ba70d340464dd1885e0f926e7c2fb05b50b4e1698d9685930a0416482969b9b108c3064dcb96ba311c5f74dc987da0ad420d4dc7827e106a6e2c16d0209370e21585889b83166c15182969b7f167c0824c0f855204b46074dbd89b212aa6ddc50d090a3406680844c97af2fb421a8bd68acf0344074854f0acd36e611985129b6f136420e407f96e22e4c141807f020d36a615684d5050636a4204418582f6044a0c0c18104ee0612223c2e7088d36d61008110972b0c445ca4cf9885a33e26d9c2fb051136c60bc817504f536be0b9817704f536b61728c26894f09042534dab88720fa26d4c5cb0c3d369e28c85029b4b0fbc20d4c1f983e12b26d1c3f307d13686173888a9b3f0bf40bd80369b37366c6cec30f06222b326cdc9010612240a6ccc13f041604426cbc31b0511365623c844a9b270b9c1404b7385ce2dcc14242078226081c0874145828a04426c8c2ad0501363e56882a9158536360878d8b847a04426c4c13f021d361e27184cc9b0b15342e64d8385520a026c0c0a3003535fe1d6834a9afb0c3c1684d7b84ca03da6bcc30f1aef0b442ab804a9aeb098407b4d7386b20a0a6b8c13f07de10726b7c2a7080e35b614b859b0c3d35ae22f832308b535a61d682de99b30b941664be98486036a264c4c919b116ee1078be883e7092c0f985ba9acf10a40ab4d0785f2341a22bc24508ae149a6b2c3ad0691358e1828288844702340448221841202b20ebc22104de088a0eac1d704ea07526b0c4bf08e9357e62782969abb0b8c18382dc992f066c23a466388f2101c64b844a87b70bec60a425b87b6096c3314d319a6230ca34fc6d101261a7a34ec6cb012a1a726adc3b1018d356603380d080b7016c6abc5410ad9355609881189aa708540ad4d5186122eda2c8c37d03be16426a7cb53172d353624483e49a970ea410a8bb89a93188c2ee4d4782ce0b946074d458bc6160a6a1c2e7171135066408489033534fe302860c9a7b035c01c4d3b854e2d9269cc619089534de5cd8b969a6b0ebc16f4d3385f60b72698c615098933fe2138cfe9a5f0c2c5db4d2d85c62eda695c363068d0e261a183889a53182c3064d27825e0462692c13d021d348e0de810697ef05945fb43a7886a0e9a310cbb30c4134862168b8a874f0e9c16644c189aa130268fc0e30095))) (q (ReplayFast.packedGroup 6 0x14b426b84e509221482040c0b1010102d606880b1016a03cc38240eb848a090412386db01d60f1c3b18323063215d63b6839d8eca119c3b940eb848a08ec120875f048e1b6c05a853301f609d411280eb0aea153c5e685bd01a20e7403986fe81d71d7c12780b50a6603ec0758701179a18041cc876106360ca43b280410d051c063af824f016a03a41128d588dff02ac35746b18946137a040c0b501ea1c1203dc07b0d5e01f43b3407b810201ec3584211842202b2355c02301591a9e0da84550306362c0c046a1897e14b2049c6a101261aac04f86a68127024c04a873e8d431c0435080970dfd03f607e839d0c0d159e1ea809f0acd16ee25885ba94bf138c0a7815303622f02477c8ef0322297a7c1c193031a23f27c0c23504be09ea6f5c48d1bd53dfe24683a5170d18760388a06889711e421184c50896186430e4f27820e0a0c0dc8f269efb341c18d8f3e9ef705ac3238f7989da05626ebc1331bae32227bbc309031a2ee27bac48b1822237a7b9c11d16aa055a7b8c1df108939b6736812d026629c27b7c7fd00d620f27b6c837054e20e27b5cd8f106e20e4153883e9b1f363c7b4c2ab055a2af21d3c167074d32166428a488adf15bc0684f67869e2bba7b2c973037a2bca44dc16511353d8e6598a6e9ec32b141738ade9ebf09dc13c81d2814f08240534bd186c63c3a071ccb701c62f42661c31b198508e60638239043d34de2158d369ebb210c0de87fc9eb70aec1444f5987760d2a76ac3611e1d3b4e180828898eb3b4c63a8ed5084e2ab25d8cbb102313d5e15982f305112dce1f18b729eab10dc6d146e98706336a34fc69f0dd13d4e21283e49db7108c76d4e5b9822396a7a8c2f90872116227cc48509f12e862f18cf883e305940f88de68eef0b9c5f647759742326a274c34d16e9139e27484e70eee0b543ba4f4f8b3a189c0ac844d09d637427a6c3af018d3d2e2c18cc8974f108c5d34639884e18e27a4c1931a813d1e5c98d229e8b04b408347378e6e1d3402287029e87059c6804f379e6e2efa7a0c16519913cfe17c82889e7b04c46984795873e031a27fc4ff07d11c3679e8795012a1c3279ec09701261c5279dc1911a813ce609f83ef024d055e21a81569e6f2d546574f3584262f5a617c42f185d2e165c281569e67062c7424f3186220a6a2e8cd830b8e0c442e84673802e19ca797c42f02b135be20884aa9a0b062c08c4ca5885a2dd25dbc2a9176d23ae0c68ca51991195e0c68309074d16b610781b102a5169e1538c0a8b430b9c5ba4543862211d224cc8ed061223aa232c10d09610f06144836a85630a44158439587ce11620fcc6570b5a085a0f7c25d03dd07060d88d04834b08fc06f411b825e0a9c6338d6f052e30242e785d716c60f045c986051766041c204811b023208bc0fc8395093201e40e085a70a860d742328337186505be0d285a1031a05ba796c13105561642721c2011c853cae0c681189d473a8c0ab4f298a96172c00d828301423c9e1a6808a9e4b0fb41f44bbd825a2ef22cfc59f02313c8e3158c808b6718dc2d94f21860e341a03fc547025a01fc00d4f1f863e00d278ec45d08b23c6e12285249e330f9c6ee4f0f9e1e0a2a78bc2e7059d3c5619384589e27098410f44f7874a10c427b4f11843e09840634f0f86420a32786c19314b52ed60c68bb51c8914be0e681108073035c01c425b8a5e096a76dc42d1db528961628a249ad310ec6b444c1890613022d5c4330b553b4e2148ed29aa710cc6a94f0b815a022a784c21301953c1e06b80c49e0b012c1cf821301c2032a781c3b30c7d3c0621b8bfc9dff06c41228182843b08dc10e4efd85c60b6277dc1b90142022a771c3ef1d753b860a4811097df3b847714beb8a322faa5d3cbef174e0a5a5d7c42f175d3be61538a929dc72d8c5a982971dc6046216fc43b05bd0b8621d82e08987130c1518ef789a6107277ac43915293bce16d83231bdd3bc6094841a9ddf10e42f84eed89b212a227cc42509f13bae0a48e009dd310ac529458d86f61632773cee7086e10e45724ee795fa10ec56f4ee596a2211a0a2c4ab028a1382771c12919f53b1e2178ec69dc311dc2394edf8a32140276ec51909613b6e2178aa69db310bc2158ab095473b64551843115613b66219843516593b5e2158aac9dab10b42158b389da710cc21a8b38944b10b42158a249da30b9c0b28bd69ceb06e473a84ae9d9f04a47004ecd85c61172724c1b91c913b2e18e8dee9d8f30cc5a98ec69d93188c22446638846198a763c18d196d3b1626c84ae9d87234450881df172d36160e68ec31781360615681311c1636146c04ec3822205740948cb496b306345ac4ec189b2132a704c4d9022638242554ebf9532122454d4ebd921e12144854ebb88760fa275cc97b091225e275bc32900693ad6576848315d53ace4868489121d3ac653c848914ed3abe5088ead8912284a5bbc42716ed3aae0de8c909d53064c0254ea7846a074a752c1df12f13a8e5e3844a9d43108c5f74e9f82ce055a745c4231d1522de45b8cd89d3b059c6644dd79bae13122f9c5710be53a6e09984c49d3309cc0bf4e978316349a74ac42d061e2e1a749c42d07c90b7e1d982de9a8310ac6a04e91891a2b62747cd3905093a361878c2680c3018401a4dbf825e06346df45bf8b7e0352102c20509c5) (q (ReplayFast.packedGroup 6 0xf9c6f7841d036e052a3adc4371dbd1cfe18a8d068b5b07345e0852f0b5a12ba043c0d7010d1cae176816d0d460a12382c4831a523242380c03517d200da37fce3d06222da236dc1df18711ac61848b7c87370e6c7154345862a0b72164c2a905920a541688371073e0d1414146af875e37721efc3df05091a862188f7e8d0712147a9464d87522e32303c2e51bd1097612e82650189099e7c0826701890e1621383848c070c445d345fd8286043a0f5c1eb04de074a2fdc5ef168e12245a245ef891a122c5a645e980de01ac49c45e780e201a403689448bb7261c033894e8b7f10b461b85af885a35f2113c42d1af107de2448d1c83e7089c0f985af042d02960fb8097014915ee11a8e428aeb0ad41f6838319860a822b8c3eb1d8115b61828c148ad7120c1f2456985da05ac226454186160a5a299cc2f0622357a28fc2ed1b05146e24184d51a1d145e0b2815689d3063468d42cd861e10b417382cc899308340a944a385560d6a220c2e708270c2463343ff855631bc64140d984f6072406c8bda87c30f84153881487c3324c50e43dd85da31021ecc3ad17910f366008106878f0d2c1a3839f069a2dda1e0c0c71aea03221dcc0d70c7e00246ba80c687470e8c1f243ab86162d9a1d1c59b0b960e7614c839b86e2339c1414399868e0e7c274439184ee09e40e84389884e0b9473c438585ca34ba1afc30905ca319a1adc3091a323a4a178c2e105be0c1c1718c6685df0b8c16f42d78b36172c14b8d5d05010abe0c88b60823f15245b182ab023e0a5a143c34d1c6109fe031803484d72d8c54242479a52127a122c3631c4908ee1b18bca844b0b8c69e4195854e065461541e386ca2f2a0cacc070531047e021801881fb035c78f40f385d636ea076c3d30d4103ae5f0818281ab07d408b81e281a730a400a83ff1d0502e612a83d901d902d65f881ad04de0662057c48d142502ae1f18b7a8103121c421407b86ca0d1a02dc2330a2d01661eb860680a303ec1e48d13048500ee25184e280270914120824704ea1b6c0098059048a090401d868306521d840098767064a1d8c13f832b0eda14d418f822504761d7c12386db00a20f1407d805b07c2180c2b885ef01a215ec1ad80b10ed60cbc1db83b909f60b7202dc245048200ec341831f015500ee0098241048a091c11d875f044a09bc03d803b00b61d8418d80aa80b709bc11282470482091411d875f002601ec01d86db00a21d9c1e2805b010203442b5856d0bde179c05a876d015e1d9418c8763005209fc178835b06be0bbc220848707460b442f184630ee502be1208245015d02d61128247048a0904009823b00f609bc3af803b063a02aa02dc26f044a091c120824504761d7c009807b00761b6c01e805b015702bc3b2405b86320c743b1876d0052016c06a403b8db601443b383c501f600ec3b68535016900ee02a86db0ece0f1419383230ec21d8c01d827f005215a414387c680f709d436d805980e602ac03d40518ece0e4c3b0831b064e15d2009c247048a090436d80fb04761d7c13a822500a21db4193832b06461d84341876300260f741cc838f07361dbc3b486af0946132420980ab0eba1cac039824b034e07d42df4013848e091412086db00a21db41918763078e0c743b2832b0d0603ec112801300e603542b685710a8201641f080af87ae1dca02cc247048a090436d80510eda0c8c3b1832b0d0600a419387610a6609ac3b7805f0946104c00a872a8027091c12282410db601443b683230ec60f1c195868300520c743b283270ec208ec3af8275044a09bc00980590bd202bc2ed827d055e17f4148876b0ed20d0c1e040af84de0894120824504761d7c12386db00a21db4195868306461d8c01483c704ea0c9c3b0801300b20c743b280fb06de0dac251876f0a660f846f183cb0ed20d0c3b540598ae2304c0698059007a0202009c00f002602bc3574051848a090416b824504821d8c3b98245047609043af82470db603cc3b580b9077e09d412884f3079a01443b784a30d6212cc2968667179a17ec2bd83ab00e60cbc1b64051879a091411d82410ebe13cc12882470db60efc29a8275044a09bc0758705023e01cc028866b01fa1bfa028c52d096e119c234875d0eca1d6c0288d7a823f0f342798251072214b425984b703d61d72079c535048e091412086db023e1dbc0ca84e50a3a146c3b983850ec60f1c079876906860da41b6807307120f5c6cb87648713091411d82410ebe094412386db044a0e4429684b307110e461e380fb0cce19ac5e6860701aa0e6434183290ec10e1618c851e832b0914120819505af0c641ce4195848a090408f82470db61d8c1e3864d07220d0c1da8773068609141208195070a0c4c28f4195848a09040ca82d70a3f119c3b24195848a090413b826f1b460654234875a8723147c12282410ede1da43b980f3872214d4123824504821b6c07d823b0ebe094407983fb08ce1d8418d87648c9b0914120811f0ede11dc13b826f0a421dcc22e8439076a0d0c3b483d301d61c1423384690eca1d6c0288198823f11dc120824504ea09dc13784a30d62138c1f5864d0a421c0422e8439076a1dcc1a184d108ce11a43b2875b0636065408f841a8e0311441f4464d84ea1ac425184e309af13ec2f840b587c215c405a40f387a612d4303866b0c9a) (ReplayFast.packedGroup 6 0x7a61cb83930d7902963d287b70f3a1a54052878c833b11ec31d86350ac219640f48511033a03fa0f4c67b0ce601720cec4670df9010e0d4847a808314642548edd04161c4c21b8459007e3bb4075832507d20fbc0d583f9087e1244272804305ea3b7c02081e903de1bcc288865f0c6e2fcc10c819d08f61bec37584bf0ded07be28c843708b20c9417a8edf008610fc248824283d3146421b8459095200fc77683191dba082c389832503d2014c76f83e907de06ac79280f9012e0b8c0ae843f092208740f782438b8a02c45f9421d950e23c46f48a6483df014c0f7891d163e064c18786dc83df014c0f78927085a0c246a886790dde1b9405286dc83df064c18886dc80a303ec298805101da0e3c3d140439dba1464254820b0e2603ac21b803f1dda0fa41f781ab081e116418c80f9012e10fc02180ff8f421e643c4868f014a1eca021c03f0a3212a421b83e9081e116418c80f9012e0fe407f87a90d321ee43db8793072600540d380430562158c02e40ff8a3210dc254803f07d2103c22c831901f2025c1fc843f01fe11ac34340ff835211ec31d85b708d61e343c88783071a005415840f9886e03a620883e8812f146401f8eed086e025c06acf250715025e01f8519095210dc04b840f07d1025e06a8096813f03e407f867e812f1d6c01f81e90a323b7421b84a904163bb46d281ab08b21c4c21f849109ca140c075804104b20874344809f03de14c404b84bf0dae1cec074873c812f025c3a8421d8e961d5c233875283df1d6425f874083d30d1c33841ab83de140a075c25f1979035628c843705ea1162069c67d00fa1a4a060c24300fa1eda01fcedd0a3212a4105803f09c102e605c806d0181033e4328007111103062f48a088173179c4c2404181821cba01fc519086e11641718edd0e2608f4254820b1b460bd406a827b0a061d6c109821b0af63e04130839f06321cbc0a683b706420c0c150828b02fa03ac19281cd098e3834013803f00821bc42ec806d0e1a0f844a640a58356034a04fc045012e14b4333866b0cb215e428887550e821c0c39b874d013e02e204bc7570eb21b641c68c6e812b199c33486590abe14443aa86e30d5a02943a040458ea21cd423687488083014c109815d0d2e00fc45c8bd7116500fe02980950d361764336803f00fa0114020409580a6025c04a81e911aa1264067886910ce3ddc4314095812a1afc35b86a4812b025403e87b0807f1764336807d0d9a19e401f86dc80831b24020867683d3176403e866c808b17643368045008601f433a40d58a3210dc06a850281db0e3430040d5886e0fa407680d50e2606b40ba8519095212cc21b84591dba08f4105843f09221394263875b0d3a087406083190162073c03981e90f6a1e9c3dd86f90726096a0f4c5c50dda1bdc23586de81db035428c84a9086e116421f84e517c2131c3ad869d043a030c06083190e461c6c36887270e2a1c9438f853507ae03a61c9805081ab087476e8713047a1464254820b02ea073c0398bcb016206c40d684371b4612cc22c843f092213943ad867101820c6419081e901aa0e3407483d304d20dfc12b80ed0cce1964288870b08da1c721e9c38d01f20f5404f83d281d30e34074837f01f20f541e9c6010f321dec236879e86ff1c3c36540e981d209a412b80ed07a60e3433386690cb217d41bf85110e2e0a4438e451187861442134c7290b8a1b4a074c38d01f20f5412a860101d21b8c2a783c50ace09a42de40d58d3e0f54367809f04aa03a42bb85790b5219ac076875101aa1e3a367c6e70b8a1e7234fc6cf0b8a1c82300c5310786180210ec71304e6087234ec3211e291a5e11e817b039d180630086590a2102961c680a481a707d408b80d28d1b10dc28c81b50d0b08642814671886e1464281875b01860eda336c66d0ce21c6401f87848ce3010402187088cdb1a3434b86848bb31764338866d008a19ba34dc8c9117e231c7bb88c0812f1a7c34e809f012e1a6a378c93d127625047bb89428dc71bc437e846d0dc51c4e28c843708b60c8c5f5409580fa0252387c70f0e260f44637c53100a11be61e283c30df130fe1888f3a986f0c4461f464b9dda192c6f742a187e20e0c1504c2988463652609c2bf03b63b840a48083004d301e0f381e504f5038e0c980e285b310ec1d682d8980310ac61681911e4616625e1c4231b9a11e45e14be98322180a5e6c15d18192e4629f8c2e930301a44c04b7d839a02325a6c63905d6015c2ee8b9108e12d1e15384c48a73062c29c8c9a968b035c0194a1d875e0c4c16d49879a2e2d5461749459e562d54274493986fa077c70345478622345c0c9858b188e11ca050c54717262dc400d80a11e4d229e28c8f150511223628c845a910713bc23a481589e611d23efc89700de21da3e3c8710ee701a443f476f90e2019c43b474f832230bc3ef8ea08e732e445b8802f050a03346e9471182ce055a37ac1331ec9025604a80970e211bce37386f3097e1bd235dc06d14151a261e883d30e9d096612c825704a61ce2339c6bb0ce61a2235dc01500221aea3b6c80100de209a34bc46d0d2d1dae096812f105d1da64b88977069e25aa052c07d01491d9e1e9874a8ecb223445381671105114622885268ec710ec16c426b84d6177a3b0c2a71ae51d7e21d8d330ebb0c6c6d9414b89b2)))) (q (q (ReplayFast.packedGroup 6 0x1bae0c986028b4f0dc42d346e7854e0e12372c2a3032215e2371c30f194d1b860c98dc28733109c17283988dbf109c30946dd885232822d3c34d0b4d1b661b886448a5714ac4f146d780ce251a36ac309031a1a5a369c94700ce25fa368c34306d51b3e48d8311061e2c6a366c30b17711b2e03589788d930c246a142398472032a363cae90d8b01bc4e146c39d4a24fa360c9f30d7f01b44d546bd942201b44e346b982ce226a35bc37913551ad650386b180da26f2356ca090d4b01bc4c246a3874a0ea4504469f93e601a44b1469d80d225ea34dca130d3301b44e44697855617546aa4695952a2bf410a8a0c8cdb059429c42058996081426843fd87fa19b2349c15d021d1a360e78b9f19111a2e4138859025e207a344c3271e7d1a1e21c8f511e361172340c329051119fe21c8f1c8cfb3cfc240456f88f215ba33dc479031a0f4a120c4570a4e09040894679926614344974677951a281410a8ad88ceb3d7c339c23d030519c608982071d4d19be33788a902ca295a337c16b0b7e2212327c1b10c9d19b659a8b2f0a1a2cc2335c271033119a60b385388adf3554310856e8ccf0acc14542d985e6365c16c465f85ea10e418982dc8cbb14a4565465b87da2f8232cc2ff057918f61518d628be717cc068463b85c607ba31bc36100210af615e82888c6b0d646fc4601869a3c3a135c26b19f110462f2841087330e0c1cc8df68bfb38f42fac3111a31093e21a818b1ee632bc79b8c5d0452163c12785e318b20f3c65845ef875e3c6215bc2b702a1179e42384251081176603789908b8b01b44df457985da15e22dfc16d02ce223a2dec42508522ac22dccd39050116de28681ba8b532b2c54582151405165637a8f5c8b2701ac4ba45799776383a2bbc9bf00da28222b7c131080d15a641487f10316208a2b3c83d0ac701bc402455f933a01b44f5454f827204ec13d4535839609ea298cec51c923bb2296c301006d148e2168c968a23120c2fd41ab85ca2e040d544ff825e30e227bc42902ce308a26dc60517260ab40998e231b51131e24484310c2d129e097818b0b111266217858888f7095c6368c988123024400d426d810a037a129c87700da21fa117c3711afd07f624284330c19006615681330b12185c619854d0b0a2ecc30a80190036332462b8407034607f4117816f04a609b21e6c1df079911b62138b6b05ca1a8a230c31118a2067222dc6451be211561b8839f16f1105e1548c6288231734662440f926e2c9c1858b3882830f9c0a084db081710641f0c3271ae10f5e5cd8cae87ab0c3c0c88bb887a705ac12143d186ce022a1e4c51d08b50ede1888c5a87430854600439782623caa009c0130a4507760ee804886f70dec10e4393890e1234580438f85f60b7a1c6c1670e9d0dfe187874e86a7064c6e542b196be0672056c2130a11029e05381c3015909a619184168187030c0c88f0c84cf064c746425b89b20fac6f68327083909661b1828a84af04cc083424984e6099a121c4291d450876241865a813f124404f41ff885a1ac20f5c20103d507ee18785be83e7083c52f41ef886237aa0f4cf691ed9045e08b8112807f08cc01f41cf88523a7a0ddc4290ad106ae2138e2e8353123427b41a787de371a0cfc4870bdd06762178c2c82fb10bc5ac414d89b212a41208ec4826f358c182817b030a0c9c5f38116826b2e447224117851a0a24253832708c103fe13d8daf0bf903ee0b385830b3a041408481591ace07ec0cf81bb049a16e207cc2e502ce2dd45b583a10b9217345af86190b0a05646b3844d020a0424126819f045a144c0fd8cf281eb05b466440ed80da270a075c06d118503560b2816d11f1034e0b38cca818723a40c688f4818301bc47740a5885a2e1204fc76906a60d64560409795aa307452240958a3212aa049c16705ca195a03ec12f00b1016e096805982ca2512028cc6d02090116491891705ce21b2020c24b03e500fe6dc83c90add00a617f8288802f2a4403889f28023004418e8edd0e2600440da85190952082c11e827b008615ec13080290656005a014c3270021005e28c84371dba1c4c11e84a9041600440da827b0082005c028805300861d6c124868d08aa057421f849109ca13842598da3029a027c1f484c7007e1a5c71f8e0d0126011404a80590052016c296846d0ecd016e3ab87590d1203b2014c7310daa00a4340405990ea21844c3887280a31464254801100861d6c20584fe808710dc6d3404184be140a00bc71300223b7428c84a9041606d4346843707d2102c2708da307e2131c3ad803f1c1a014c0948016807f08f40e6834702fa342c1db4031855214ca008c519086e00442814017804e0032008c0d51dba1464254820b0e260104039843708b200fc7768319064a0fa41f781ab081e03e404b83f909221d6c70680730062082c075823d087e139402881a90086016431e8635007a165432c805b0bb207fc0e78101026e19cc00b80110a221a2a028c051034e067c069866e80b7098406180f480a3030402880a50dc101460fa811700a21bbc23686fa80a3016c32e8593026a19cc03e86c30d8a1b041e8805081831ae43cd807d0dd502963c5807d0d69016e060805b0d89016629a819d008603ec31d86350cb2016c07f80a503d201f41e280590d8d010602080d58a3210dc01f8eed01a9) (q (ReplayFast.packedGroup 6 0x236a12bc1330b06187c37882568e83280c3a08759003628445038a25142628146a6859b0006001c3bd837d1c82203a3bdc7ff11761d9e1858e688eb327745018a0717c2006c4f98a0d05ca059c6f4800711a11d06005801a8d430c24350472186122d9a00dc01b13d50a461b187411791047614b8c090ba60d342f08cd680371a94504801b023a0a443b387210eb22774502800f140e289432c8a0f141a1d343068b930a9a2f24199839f17511d665038a2513ba282c5028a0f101e1d34619860d16c62e4c64c854d06e234aa390c01b0522281c3ac8be1140a1c843a9800f06c62f241a3839f06e22de41994759803604745f08a0713ba282c502812f101e1d6450647679daa0a4200dca090522006c08e86f5070608123acc2ab0ead0f2e21683ca8eaf0c246b684c4823b1a9408e471d941a3a7440746d38a7e39f2228c5f10bfe0d9c0a684511dd91076246848714610d561848e5a850f121c67f411d8522006c08e8a088297001415a814a823b0d5408e8a0717a22894369871d0e9a18345c9860b129606f46918129025a203c15f81db050e1072369c2bb18f518c646e800110350d5636989e2823b281c5f083550c6204743aacbd10ea7252c354c0671309047639089f71452047450d46318e4200142ba881313ee28a40968167031a32d21aacbe10e42278c4ed89e50aea06344f085f9061216642ef8c71173a0b8c41282891b8218c2148c6a506a902a61d283e50b9617b46318b8705223452051c0a301521aa23a8ca0f0e9b12145094737855201fa028c12f00a11c9e39384ff14091c9e09789f500a30a9c1848297023601421aac01b06aa1c9c50389f3140a13bc50947278e4e2822397c3830ae11c9e1c18f5885070cdc14143558d4a0d5231dc487141d11b60b3846c8bf30634184809289ff0c240c6811b1d090f2e0b383999c6a2d545ce43558732282207dc2e501f6172c2f18b6b19b22fb41aa8357079617e21cccbe113ba0e6427f8a0c8a630c2468444ff940e280c17289f302ce195c5024399803613fc5018399140d131e0b3818b098e073a27fcbe1141911b617284270a620d342368c030a1606e46de44c7973e332224fc5f106ca2ffc27d8eec823b063418487110b32024e3158bee803727ac508811d0126281c4ee801b09fe289424f848b18662d4c645812f16da261224fca070bb2127c4078727098d13fe50385d90bd20d9c31d828c893f18ec60a401b93ba0474049801b093e13fc503454d9416283c735894a89ff289439784fe898f1cbc50984310e35127e504811d0db6024a00dc7371412281c00d849f057e203a24fca1308623ab4309861b098e161412c874d03b60d34507894b037a348c24f81291ded006e007812d0e9a09641b182a31426131c2a6858500363bec083474f8a96006a39bca0906c20fa40ed8421101e3ab439b45d5940a27cc18485d51e551d36509880f025a283c26385851a46252a39dc43107ca178c39d8bec8e2b37243e68bce8db70eec6f846d397a21b4a08eca11023a2774503871509162f8436d474b9ac621fa38ac11d13ba281c38a8be10e321b6a38ac11d13ba024c5038be1141a3b54513812f0e290476508809313ba1a9408e8a088e2b27dc0c68f2b16aa1c4208eca070e2a047438c8a0717c210b41b081db141a1d2c0b388eb101d1d2e1b089f50e930d243a0c3470e7b0e7c1b881fe823b2f842168c3316c604740b089f519ba260a08ec42d18662d8c50f89fb150a0c240c6811d097e148a38acbd117c2001438a84830cce0d8438ec95300ce263a38ac42d0e3a058438a871b10191cee0b38f791a011cde0968589031a27ca049c093142113be218818d061213cc27784f109ea11d46128c5889df0c240c684311eee056c2778df489e706342188b61170e13cc291473585ca238a398c12f0e4e30e227fc72709fe282a394c1b91e51024e049872913d51cbe241848914611ca63938ead07d210846198b53169e27ca393c1df13091c961738ccc8e47234c000881089730ddc542411d943e0c245da818d023a30d42c584b918791c7638e89fa81f31c5c65b409381f2024c4f546518ca227b2049ca03140e27745f080928e43109c506409393e628140498a0c8e3f002446846db941628344c2812f084e1b6a199c8d10002203a07cca0701f20ccc38f8a190e4228ba07dc42701f51c861a784871c3a2f84516471f866603e45038a0317c21c7c1a78a0e8e3f10b4245860d16e22dac5064333942203e4503833314051c76763898c86672f8450683330e33120c5074333885a37341f28b710bc6331450440f989ca281c24883e917c2108438c871d0fb61f744f389ff13de2864516816701f20b946658b9d06662f1238ec48b13e605845064719940e001438c471b825a30e238cca0317c228344f589dd141227cc407812d1e561c5e5d984108e2b27a40ef89828e2707345e08367183d1c3e72c8e3c8e1b185c3068d110b0a18141a68e75020d1c2e30b8d110b0a0d34384c10703723b12012c1cd02a200941e847039b7614341718ce2840707341b38ec50b59052e1f584d90be2052c20e820309991bf6188819317611bee13a8bda82830fcc1f48bd1027e05040888d8d1daa074a37ccbf91cc11bde09f825a8deb0d8433346f39c16310c6aa46f189261022377c2ad0add1bb654283091891) (ReplayFast.packedGroup 6 0x234e3a6882591822b6a2d9c3eb1049073e0c586dd039e0cf462842518ba615645af8c47062210bc0ce8c2f1bca012423a825102c630142d98216918f2d5438e48c180de26f245fc06b12dd22ee1878c70915f0dc4673891891530aa444dc309085a0472447cce91c55216642c80ea902f2eac734460f885a205c30744278bc616ba1e3c427078d221668b86fd0b1e0dc42f1834b10eb0e7c2d7466787da15d433383610e2a0c8c3e04873902e177a1e3c2e516f60dc41e348598e9a1ac442c86be90c301a44b64859861e02fa413c193085a1622412c4d90ae2317c266481f8ba62d7c617481b8916121c57f4819890e2b520b0c48b02c102fe0c580bf175a012c05d80bd177102fe21a85990bbe02fc5df481783260c2c5b18b530c5618946b08b968e6b109c39a481587d636da409cadd1d2e2a3a408c3110326024a3a9c18b0b1e16743a9480d8906180205fc0bf18b11ffe0ec8b968ff7121c44e47dd832610b464f468b822a04b434547db87e22f823ecc4830dc51f5e5e98d168a7b0b34216853c8fab10d40b28ca08f6301b44c9474d8f6a35a43a687b1141118c6569883902ce18c23e9c16b09d11f3621486168f7701ac3dcc06f127d1ede2c28e768f631ec43dac2e106320b7a3d9c06f13551ec63a686a48f530fc475d47a785520b5a3d2c48709311e8e21d831505ee0b722cfc12d0b3e33223d0c487158d1e362458ec68ea7349c0e78af08e9b35a4390435386220d4a3a5c06911691cc603689b88e4f0c4462884e88dbb059c36e472380da2012390c0710b891c7e1a683488e3b062c0e7470d825e1bc621486688ddb108c30b4499831a126236dc18d18751b5e2458ad68caf04bc328c42918fd18ee5738897120a11b45484631825a2512300c42f031a327a2f4c06900da24fa2edcae9107a04b4334454d80da26ea236c1651e650f9e1848c6a80b30b8c67c401b80b20e6400d8a0907ce122c29543e780b2281c2a5839907ce28242368309051e0f8c31d8a0b0e4e280c3aa85e887cf016400d854d07ce1d322a6c3990036286c1f880590732195a295c9eb07e628421fac367002101665038e930b3601641fa8399003628244f58a0507e61bb21fac01b07ea0e64328805988da281c02c8e55176638d44f944db85ce31021aac42d06a911b6295839980360e641f989eb003211b43a8801b07320fc45028a0713ba0164028870c88db006c1cc83f313d6006c5038059073211b400c8a2507e218345c9872714062f442a58ed50a9911b61cc8019140e006c51283f100b227844bf85db13be2f4436b43999422281c00d854b003201644ee863107321c745128eaf18662d8c5ae85e10c1a182c50186db09b61bc45e8860108d9136e2518a0487331c745128eaf073111b64a78a21037a1c121ccc60d0e4211b438f82ad0266136c1cc471f8e461dec4fa4631803228447568a1113ba016400c8a07144a1cc22edc3091a7517561b2801080b3152c50540198a96006c50389dd003218c42ed80590baa0fcc4f545d5803218c42ea870d0f1917564f9843507ca178c2cd860d0c16128c501870d0de10166147812f13e6280c2ea83cb00b20a8c3a58a0c8e1b3b5450145db940e006c2a589dd0032176c503801b13ba152c00c863113e61c3438ec3f513d51c361f3870d0f1a124450183cb0ea51c3621a84a70e3e2812318c7a1142d0066505801913e610d4318401980320f9e1f88a048033282c4f9801913d60fd450243998e1a288200cc0190f1a10d41f3818d07320f2c38e815d06660c3c7018477111a283238ec00f031a0e5c3798587069a2e4c008871c803304bc21a84a70c1a0f942be8b9316e2178c5cc8cc50f461f643eb80190e451e8e21a84a70e3d1bc65e887a31e1e14ec1a686f1000222bc75588d88f472f4440b88190ff606f430087048f432f444a8806713151e7e1758bec8e430a9c1f28e1b0b360d341a38371197d1c6621a87208a97006c38c83eb14220fac1f68a05140e195c216854a8e930c243a4479b8326320238cc01b0e320fac508473d8c8a1cf46f84753941e18dc5064719940e006c1f68a050e321e6a03fc2a91cd201fc2e747198e321d4c3cecbff0e7a01ea3cdca0700360fb4502878b885a1c822edca1517a2176a25fc18d06122ed41f285230b3612fc54246ed8972284232bc74d1411118e184818d09160ddc5428c4b0dda166c23144bd89161e2a25dc4bd09761bb22b9c2e702ca195a12ac2550ae51d265b9834d0e911e660b28cca8f270aa408e479185563a6a057c0af1411152e6198b6306122a1462d8377131102462a5859b055604cc0488c988eab0d9c0a8828d054634b200dc6a514121d5400d478f861233ba3c6c71914211e2e1f2859b09711d362458a1080371a94504801b14051d0624287408c630a9c184811c88db18c451542c99956386a00dc46d00361d34507875307762ffa00dc01b140e1e2c5128a13059223443a0c30b18d230da164c9f3007a0c243068c331ba22dc41998b630bc60b22236c7411406006c236878b1eaa282c5038a0d05ca319c1848a068f17002c502446d93ba281c5f084e5141a27cc23687d50fa603ec507478986122a143c1c5b118b11dee21886170a7e30cc3158191033a3a5418788148eb30c2462c463187ca166c51182a71c3615041a68631068e0dc464c46f18002))) (q (q (ReplayFast.packedGroup 6 0x376c566460f839e26f22edcddb1051148e01d85db00021d3424b80090a462a4456d8acf107a10d4096818d061212642cf87551d6a059c1f58be115d1148e2ed84970f66148c01d80010012158c09681bf086a183c03787a51389183e18487548bb712fc1eb803b0e9a176c303883d15222b6c1d3c12d074d181e0048ace8bb7158c09685230bb60e9c3d945db807617160378593801226ea291c74d1181141e0378806897f0dd4560406181ae018225ec309031a30d225bc7b31521125e3dd897100ce26fa19dcc33170e2d8c19d829a88c722fc231449392ca019c4d74463939a019c4be425582ba2d12107c2550e9a006c107828797a217a212ac2550e9a1cc400d4255841e0a1c3a6801b04aa01b41eb83f991360aa440243d7800200ea1e5c89517ee2b821dcc59b0b9622bc72043a78612205c79542e9855204b45de811903723ca42c7428780760024143420f841e1d342e2801a850f1d342a6801a84ab1d34358801a84a30004414420f8e9a06ae038801a8337122c54c415b800220ea07cc7f90afa1f92056c0d70762356c6ba863e807703e4479874d015a00ec07c890312120f2c48340f9815a00ec3a688590036056c0cd820f03563ccc38686b915d203e41d88ad313860ee40338974844b258c03389aa841f04bc0d5818b086a3ccc3a9870d0b12057435c85e300d60cfc4ba822517d906ae54a8193061e3a2a0cdcadf0e1a2a3a0adc0ad00761d3442c801b15ba09445738bcb15260d34578818b0ea623542e58b6b15860d841b18f64808301ac4b9403b815a1d3442c801b0076241c70a890517960d3466d83b111e638cc1b8812f1b7e06340af8041070624046cd8bb080830dc43e587c909ca24343ad890b0906087438280410db5041e304830506d100ee0cd80ad0e9a216400d81ab04aa04bc21b8115032e10b40c98d271d0a16242c785870b1605742f18b9316be041c14383a702b6084c1eb82e9092e348c24988750a0e00ec374863b0c7e25c201dcd9b062e1ccc3c28787041e00ea1ebcdd9199e2faa1d3ca910dd2221454642878326349c2c58b5f0b0e2e4c216812f0b1210dc143846d02b6084c02182e90906348c576889f1c5225e2174caeb07621422143ca9115320ec4241875b152d09565738a930316336c1b883b1061e09543748ad11382381c542809917a9095657a875b15e6120c76389c08357066c128812f085a064c2c48d270356163a128c0ad049f01bc4e0419b815a1d3442c801b12062b744098a8f0336163c2368adb0b3622541d88cdb06e2093c5668e2b053218f455f424f937a0ee40e7c06712dd066e56e812f10262a3c2c785871e6611b42e58b9302ba2254035810712de06e469e860905c60c141a68285157d05861728335171903e618584e515d22a5466d818b086a0dc43128b7916f630d42e983bd0ab2012c04c8254815b02b4469874d10b2006c07c828f1b3605844798909031a059c1d3859f05c60b943f88c1511fd05861fc84e5032605840cd81cf0e3a059c1d385991ee602941748b63175a1894025809d04a9073e2728ae919b60dc41288624833710b454a8a9119b622141b8812d16f620a417182e5182a2a2a0b0c16107d6064c21680930bbe30cc19f85ae82c310b41eb81cf08c62bea07cc0ad11a603e448088f3121206340b387110b2e2e4c664814b800a1fc207cc8d3085a02b43a688590036064c0a580f902c21ba41278a9082c32b4c6cd8a8d074e18c417182e5182a2af207cc193085a058407c819b0cce093e00285da8337066c38e81670b2e14fc5c98cc9000a20f42088836848f0fb415c841a83372ba457d89c31d8e019c241897503c62be207cca91152a2a643338a8b01f226aa0b0cad3151a2b5c46389ba82971d340b0819b029611dc1238a9504ce0b8c17287c11515052e0a582478d8a1c7436e859d03570cfc213414b82962a5c24387dd000a20a20a5ca95061e10b408a8def1bda052c1518129151606ac19f870a8337064c5698d9b151a059c67f833f014905860c9842d048e12f41278477033600140b08afb050e2bfa0b0c48b02c2327c420424f897a0fb41278715096d12f625f8477033612dc15a8151097a1b2a0cdc193085a2a6418784730916066a25fc42d049e12dc15a8dc902a204a425e866915f512f60b08592896f12dc57d8ac90977059c30344b782c21b12127ca951532122c41386e302523724545424795a62a340b08ad6815b234c3a68859003602b4216865b120230844868247120a0ec466d83710eb62a14127890a848f10b425e890c815b10dc12384b70be202b2127c59b0ad502b621b860f0a46093c5768cdb06e202b4230424f832610b418584e51272093c25d84be8c1f10b41cf83b10b5e21cc576452395222a641d8875b0c1e2a5a25bcc2107ae01bc21a84bd138d0f5e21684bd1531091e21b87d51842236c7928193061e10b45678ad707622f2c1a6875b15aa120c1eb8ccb0932148c25b8103048d1f5621b85f111b601ac21b8f250fa9236623b8de48fab10d40c586d711b225b45b087d5073e084c31f889291b710dc7928a8c91b3366c36b8c6a91ab2e8c38848d38e9a216400d88d30762336c1b88a8f120613940c588d5159a236456f871d0b322d8c6ce829a91b32b3448183f9087e366c128829a91ab196c6fb8adf137a2b8c463c8c71971) (ReplayFast.packedGroup 6 0x18ce58a84851631038e07183f10706136c6fb839f0b5e0ba62ef8b530ffe1342071c0e3101a136a08cce11135502360e0808c81c7136c0718df7073e21d2071c01909b610b4071806703260ba408c8b97025214bc36142e9861e163c2c585e3188e16bc23a839f17fe101c29483a681c7136c38a842d10b1026604c80e2838304440e081128033136c174808f11c2136c174808f0032264c16286e90c65038e1878ea88033136c174808f0d56264c04782c514a2290c187806701c6255411d80188d57136c17486ab011e264a355c4db05d2023c1628a5103be1f74525842d0faa01b43de84830d560062409c06d13b91f760478a510cb628e45268717197118ce03680188abb1214300442783be122469b42e989b61f74213838300f6191439782e9118623fc48388b507060d1c002834d1b021fc2174c38300f60ba43de842d070601ec09781931a4e16245d98633074d0ba617489c0884f109c486890f11c210c426d88c3029712240a544278fba136c216880d10b20c3c0c98427160618cc2ae8bb3102d109e0c98489196e0e9c2c7842717fd1f7626d80050fba23843f888f31d7a18023eec813000a136c44189931392271440284850fb9220e6fb839f09b621d62d78d770bbe02646a7487385720a82409c4db10261c5426d842d10e62434470814b83be1c6c0a5487389b6216630b855d17660c3c0c98817972e02640254813918620364e489c7061e3d223f2caf7090a2bca3f1ca97090a2a6a3f0ca4f090a294a3eac61718722ecc0978caf1471131e528884515f6131c54c4633861e179431988830b5d0dfe0b3837e89370d3424d42278322089a25ec4bd13e11f2e4f7806d134d1f2603689c481db03b450647bf861e22d23dec95500ce264a3d2c97500ce270a3c2c5e912951da64dc806d14051d4e0368a108e9f271403389768cd319a44b546cb9592122456544db80161b2c26d8a770dd2157a26dc6cb01f6267403689eb1796078c11d80ad069a296453a8a69111210d424184da8d971b2c1c18df7073e03ec03d88e714f229d42428e948e672f4407d47258e4a2192398c43510691c5638a848509062c0a38acaff09122c02388cafd090a2be2213c39f084d1b8e371898112751b8e033806d12911b560e681c506ca3c2a365c8e714ee29e40b78a588d63137c13446ab83c6293a04fc27d013d1a2e080868a8d0f0be4343424984e20922354c4e51d7d1a961f6871484070094101467d864e19f231dc0690d51188603886a4804b0094297451189661442136c437111908fe11f826c811f0404047459188623dea2c6c4251e9d148e21b88a689ff266c0338958897b01b44d443a9886a0ea45c3448f9186019c45a4407938e0f5e0338978874f2724033897a82df0c3c79d40fb933a019c4ad40f5854e2e9a051c1310b1902867958621098902460e386aa811f1ac404784bd0a461d3427280f5014603ec1d3812f07ae0aac79684070142128c04885830b1e187c12b8c8902dd028676a8ae11c9602844b744078daa2afa1ebc0a30d6212f401d874d07ae028400080670ff90f5e0008836874f028c1eb42e980ce25ca07dc0a30d62023c25e874d0d9604bc07d8a8b1daa2a5c72580a112c503ee128803a814703d4047828f097a148c07d803b0e9a139408a827d0dc60e9c09782a70b2200040a782c309fe028c6a384a30122095c2c1858f0c3e05be24781051a4e101c0b1816e8147028c0c682e88147028c4b744ff89fe20ea1d3c593074e2b7207ac6b1011e12f401d874d0c7603d43888e870b0601b403380910036000441b823b0ff91c4631d83d78d6212f407d874d1586019c050897281eb18ec358808f097a1b2c0978a8b07ae20a4048858301ea2a5431b8a9717a2348c4b1463b8d62023c37181650e223a1c636863a8e231b8c0b2808f01f600ec3a68add05ce303c2c946e3811e1d343658051151d1b2e07d8a928d6303ec2918ae70e9a2b6c047803b1522000436a883c8c0f0b8c79a4587800220aa047c03b00121b8c30386cb097a00ec3a68acd0c621c440478abd014308ec358408f886a04bc1568d4701422b4c2c3860d0baa31dc56a808f0e9e095a388c06712d91b8e54686070d9612f43a6806712c61ac466d86e903c60dc454c8e2d152d181e291860700751b2e07d803b00122b42358c06d00351996034896a8c7704bc153888f0cc90e6e2e5839a8c63000441c45db80d225ca2c9c001107d148e03784bd897a00ec29185931356000436a88048507171c1418c328b2703ec4e045238e9a26f225ec59300750d46097857c81270fac049409f8ed2027c1a88aea841f06fc56740fb8e9a00ec291820f19b62f2c1a6863b000208ec0f1863100120dc405886cb0bb61ac419784e5106e1efc3de884301f6210421b84bd07f217c47b845db8bb62a2a365c32f09ca2a3455e883915aa1f843f180fb15a630844068ad68c6300241b88abf0c6220ea31dc20f0a460ec401d82250d96199c0008df10e9a083c3718cdb06e200ec31d87110d621c2a388c7fd0d6304b40c68309176118ee31d86b08dc725bc41d8ae1037a06345de46cb8076083c2918bcb069a336c1b880010d961b8c3348cdb06e22f2c1a686e31bb61c2e03388048dc725ac6ed87fc8d9700ec35880090c751ac6004896c8cd3019c4dc463d92da18ee03389ba8c63)) (q (ReplayFast.packedGroup 6 0x16961d78df080d701ac2d246d989b213321d0c31107411b0e188879a8cc30bec06b86810cc11af61838dce8d570aac2fe4353948e199c1a9469798fa2922333c74d1dd1163e5df8b551a090d4e1a98a468adf0aac5b2435394661d342c78a451496294c2468a39031a0d4c5218e1f13250d4e3a68a53091a0d4c155856f0d2e3c84526465f854e196e16b83e486a7207400088e11efa0d4c526458f948e15d45198a490bde2914525858f11c228e41d7865b1486063432f80011039197e38f86f28cb71d340008df11bbe20743f08a4d0c8b0aac79e458f9496163c52182a70dd60fa421c8a4c8bef0c1c16d44db875e0bcc26d45a580ce26622c7c3111496064c34b881d0e9a163c32c8a4c8b1f064c188847906a6312c36c87e08aeb1ec44ee455788720c5417a82dc8a8b2d7c5a8453d8622064c34b44db862a0b6a263c0e1008d12ce23b8cfa88e716bc18781911e0a0672208c5570091101e21a8b6e87af0b9c2d243d385ce0f360b28de8811b073404643cb82ca05621c1ca3f011e2ada1c0c8bb0bc60462196c42d17110c4e23c83d285d3062c6a942d190363ad215cc18d0ddd00660048018855f121424c42a189122c5a132c16b1995087653a888912b62fdc51941e186de2f2a0efc0ef0195075e1568dd681e310b40f140b189062a5a01dc48310850066058801900762342073c483121502c6075801980323d5c05840e581ca35045868dcb162103965878dcb162502c60ef82650016065c0ef82af065e0a3c05881d7043a12cc1f8838301e226744d589c9032610bc5a882150efe1c1c79b859901ce03945a983811a2e17dc0fa854503c10876157821c84cb00ec4c2421d83be26ac4e3821d1391077e00c803b03be12cc005806d140627ac0c982a081e303c413284d083bf00ec3a982af0076002c0f6819700da284c4f581df032614a43be403b803228741d7803b0cbe0bdc1e08349047e0702157cd690031038e21183dc803300640718902853b0ec43ad40e3803226f400c80e317a2073a071c0e3003226f2071c019055e038c14e83ed151e2b942138ae30e5e3c94570843d090a0ae424c847d1de1038e00c89bd0032038c00c8ae3053a0abc32d801903be2e5c2c58b5f151e064c56f80671c1e01b44b78895015a281a157c019053a0abc55f8ae315ba064c1c18347069a0014379883a81c71ba407142cd89122b92157c019137a0a7401d8019151e064c0ef842f176a0a7c6c281ce83c710bc76b40e380da281a01dc03b1eae0abc01d801911ca038c2ba8005056a3b5449387f704b2249446488b9037a002c476812d0799038e00c82af0016078c494803b01c6249c24488e5124223b4097842b0c2e2ecc5b688c8855f00ec7ab8019148e00ec7ab82af0076006407182cd0cce023c59e8b330dea04bc59d84850dc10b361578019137a109c0478ae4855f00ec7ab829c853f120c570429d8032002c5364267842a067210ec42f042a1224157414b879625ba01dc00b043a00ec133890f11c2239c461814b121a37dc1d78e38829710ac0a542678016087401d829d053e0b344dc819308560b441338489138e0a841d78df684cf099c4c242d185a2121424489c707060d1c4e283650bd10b462158b5d16be2d4435f42cd884e0b34213819300da0a841d78a1d1bee001417a84c6854328441c18347000a0d3440783130de60a8415c8a0a859b2b240368df7075e280a14fc29d14d22674215806d13d60ebc6fb8eb104cd0a7653c8acb1392064c0368a13143a0b8c1d78df7160632dc64e858e84cf0ebc50e82e319a5091e26f8418848b064461d421d8032291c005803b00322afc5368ae5120610ac0c9821d15c6109c4de421d803229b45728383068e00141a6883b025a1bcc2c48add090a1cbc570403b8e9a002c00c8a47007629b20f1c8ed00762392071c3f1070619142ba820481330d942d640198132230c04c80e30706136c00c88f30232172c2f180671bee0d1c45a8005073e0d3412287f118b223fc705830710e6241a08cc58f0b3a05f2071c4db0132038c08c865b121a241c0ef842d01d6019c46888b519b6078c1b8821d1215046607184db013210b40758067121a234445a81df0476078c47986ab169d038e26d811503da0264487890d0a52077c0cb88f3031a1df204cc42d01320fc41c184db061e37dc1cf82e905a10266216811901322f4420340998232136c071824717c22b244e386bd04ce101c04c80ad175a227c2ef82cc8233136c071824700320a7431b829f138a120c08c429f97c2077c133429d89b6038c123843700320a744dc829f0baa146449f863b0762140214fc9c5090614f44138ecf10ed0a7626d81df01c6091c5f08267861e064c43a8b97073e163c2c5834b0ab6178c623829f053a012445d847300aa0b8c23b832c848f10b412389c7048e099c5e883d684cf038c26d840715f62b2435e80ad0326104444f853f1c1e2a62123c4db0d863b5438b89c3137210441728bb304ce345c23b84790252091c4e0471781c6136c03680670faa1efc3b487171d851efe5e581e3069a19a43df88b68fab03b40f189748d87136c36187d90cce270c4e289c1061e1f523ecc6c3138a270c3ec89b88d87136c03386c30cce2f444ba897712e61efc3eac1930906372a361c193196e1aae5a98bb31866120c57c8411158d) (ReplayFast.packedGroup 6 0x147c70981ba817b03ac05e86c100561c840368287100a01a418880bb06e201ec1a38e7b12d502f6075811f005602f437d87208a9b0c2c15486b2844f2b8456d8417157d02f608f86c100561c8403480bb06e20d1c1a58363073e25bc05e822685630054015411f81d600ac3608721023e1c8c2a680bb06e235fc346843917c60644188828f1b1e0ac448d468d958a1c4436b40bb83220c44230829b01762f522f4c47d08b9153601586c1002a1c8a08fc02b0e421b042a6811f1efa03b212cc2f91ba9077635c83fe823f01b408f89c104b217a208fc13319121a3408f857e802b059c617853303ba165c00a8c448a9b210c3ae854d0e8a0f645af8847086612145ae475d82ce3df442047458a9a16ac1ec884683bb0c440c881dd185d1bee036893913791b5e154831107a630245b1834d18663594447469b8842032a335caf50fc22bda31bc4850d35153603487fc87a70c4473442098f4e38f204bc2ab026634c2015c0970056291204bc0190d2e00ae001800b012e19ac37d802b07a62b34546890115b236740c88d4b140a035c1048abd0a9a0b8c69e815d0c6e0e7c1e043d3800626ec0368a0504c3035c1d780c9018e02ce13082348057002c546889302ca1bec335890100562b3431b83d30dad00ae0058a8d112605944808c2f0b3a154c2cc8bad032219ac0158057008f000c41c402b8056011c06680e101663d3450246fb801618f236bc39f17922af2335c00b041d18de5668d9d03220292048c36702a2182404880888a9b22ec2ee8b71190e088a25dc3650445082606b8ed504110d861b08ba487230ebc3ae8dce86ff00e4161c17f1ca61bea0d7c27907222f6a0aac0050ac5025e04b89471489025e4a1800b1202025c55e8155035e2b3438384bb15a506be0df895282ab002c4a18901012e0dfc6ce83170322000c5688839058607a409987450f0206bc335815486ff002c36b895282d315345024097801624044a1816906fe025c3838ad2812f2b340b381bf159e2f446ce8191014a23541cf8df1012d0dfe77181698016250c5688169159a10d436b8acf06fe2b4c31b8ad517a23d5404b88ed15ae1c141828ca886ff002c0b48acd15a2250c1bf89008daf002c0df41698016250c48086d715a60b6417c8acf05be05a236bc6d712a735a4567486190c2281236bc1670876368c36b813492a3001441e431385da0c4a4a7c06f138925365628167185d0c4e0c8831292930be416f494780321a5a4a1ca8d003212da4a0c019119524fe56e8adf157e20ec23c813312b915de3108576927b2f44112480d952e203454d493b80ce19a445487fc92730fe44dc47198e7a019c1d38977090a1c6249bc485111921f60b2816710f9249e1d7831505ee0b6a48ec89f0906227248dcd8f052d245e42088a9158923c656c848915ad23be38a88ef09122114454873d159123be39e884711522b2a476cad712da224c241888c8f370aa466d879b17950b361668ae291d70064474c06b1489071e5fc8d90812b071c04a48e580e2322a12bc59b04ad238603789ca91b7059c22648d39852352467c48c9885a2bb41f2859b19ba26fa31cc3090c711dfe216877f067b0cf419f81fe915b05944564595820a165408447b78f6e320a463c42f151522fe18285fe8cbb197456446d382ce1b4c3e648b996be39f22ecc0710bb122de10a8c22914f10bc5ad488f885610bc54d4235843e08d437d488d837a2eba249c7bb0925220e4ec84a3101517ee2468a9a89870df42618e048a2314442fd848516911b463688570910301bc4e44875885610bc4db487395de1214575485995ce2b045748e81112d209e1558dd6903b0a9c15488529037019c4b8481792ae019c4cb48139902309428a480d890a0f9a1cec2a7073908261b18209171d190e153842d1a22190c1f347ff875e37ca3f0c2d703ed0aee15d8ed28cb70aa432d47dd869e0f723dec377186d1dfe184833a87ab0fac40841e1853a0782035c06b1471032e15483a280d70f543f080cb085e1a5c03588e11486264c3de881319b602b41b8888105ce2dea1eac0cb0efe032c34b806b1486000c3ee40bd817a02ec1ea47e181961a5c035800114861f76454881c8eff294c2778a328aeb0d241b7c75b06dd032e52386970efe15d41d788e1062206441a5837108c20a6c10985d30196156463047d9850a17de14d82e30bed1dfe2ba80010efd1f561d7838b06951dfe34b83af0efe20743dfc2a90f630d2c1a4879b86e20d34605477f80d6290a177c2ef05010ac673f85d301760ac23bec2e105be1da618382e31a111d4e15485fc8e5f3044734471786e23302035c06b0d2e0a443de406b80d6291a387cb5f0bc211ca383c3ef17c1082604482091c9d1bd62ac8bad0ba6177c29d406b9efa01aa379ced50ddf1a24343425985760962035c06b147229343de86ef11020bec6d98ba50bfe0a8c1b18a491cca1c3c4c946ef82d61bcc3778e6517a22922377c42f0c2e14fc61786ee8de7054415185330ddf001c47046e983fa1434764406b94661bbc03582f91daa17fc642406b8dd228e4377818d0e9a293403585ff08a205445e882fb14a20a8c524888111be313c707406b92aa1bcc2d2806a8ddf28cc7be8a390dd21d343f086ef14991bce03489dc8ddf063421786170a7e383c44082bb1b651ba614782c506a5))))) (q (q (q (ReplayFast.packedGroup 6 0xde61bc837713a50e365ca8a9285df199450140e781ce243216ec89d090a228214ac7510c6e1f22143c63b0f090a0e548843515b5095e216842f151d08ee30e8ada841338dc084418982ca1d9205ec5bf0cde2aba055c3051ac6010606b8eb6802702ac162802b00261fc41478d9b085a010405e879311fd02f605e80410156004c01581890e7a3af43c541898476123a055c013120602f401580130fe201041d780ab146e23fc14385c716c632b41a540ab9ad216945e8839112163af445a8865111a23ca020c01311950056548834f152d004e01580410616005400980bd015608240c48227885a1e4a0c4c30b044e0624565842d0e822b1a113c28f053a1c1c563878b1586363c12b891a841300ac05e8013002a01040558209085a0aa41858e6918121cbc2e983370ab22d7c2f0847315210826185820881570a3c41b842d0efe20f444d880503d224ec41f879d0e0e210c3a08846808302f40208015002600ac14780ab044e0aa42958d9d07a630242e9859b069a311c5e581e315ca0f941a38a8f06e2064423084f108e9089e2958abe83bb0df44dc40ab817a14ac41d4041802a004c05e802b0ace02ac25f82a90082077411383f31b561a4434642278c5a1a32020c0410bce1a32055c02b0842231c15480ab03ba078c3d38da30b06089c17185d0844f0aa416e831b063a11740ae87b7020a04a46d2866a83bb0a3c0088719069a3022055c2a900820c442158c091ece2c02020c2a9051e1c6473485cf16e20bbc1134015805602f40098041085a077400a8917015615340c4c79d0cd102ae41b86e705ca062441f80ab06e2336c2b888ee802b07742168283122e153400a8a8a850720dc421884105ca0624055848506e2336c42341dd885a0c2c1ff828303ba2ba2141c30b0a9a08260ee8ac08083004c01580bd051e01041418209071a11ec2628abf1b3a0b3415482951812187c1a6814d127d13161d7834b06e23cc42e785d316e22d7c143852888f71d4c1c6c83b10820ebc188834b10520dc40b3881f053508261048d690e3d0a0e020801300560e3423d84c509960c44141469195b612345724283855239a45b1875d07c60a0a265cacb091a2b02262c3110d2211ee14788410e9e1e0471e85fd06220fcc2cd81e9099620fa1c6c013017a00ac104802b071a11ec56f438d851e1c6477182df1b1e246c37d82e30b9e04cc6338605098a2b12104c28f0e3220ec4208ee3107e0e344144041802602f4015804104121d1435c87528eab2b842428ae48ea70c443484745908620ec4208847075e12143e786fe841308242f3c39310e508262f3820915821d4c57442098622179c10483e51cb6166c73489b88413108463a842b1596082457e45e7907a179c3c083111cb62012020c0411ad220ec38fc79b157d0106147871900821d74348848715f2005454b46919cde0f945ae859b16be39a4294c94d1515010641b8843107a20ec420834f090e0b7c2118e56802700ac02080130e7a00ac020830b002610b438f89bf0eaa206a1ffc83d03bb0cf43a2404180263b543b8804107e636ac4124041805602f4009877103ba0a3c02081510bfe22fc19482f9112a20ec6ce831715c62b9402b85290d2101067b7846305f210e468383070d1211740ae8be307fe010457341dd87ea07723b8c01300561c8c3b84781907a123442347719ede1eec3aecae9002a2a423a7c62d107a211c3de88448e47054419085fe8e330c1c1708d9c88f7005454741dd8f6a118a009c1dd17a200ac0ee801308f61c8c3f183a7090a1c644e24723802600ac3c581dc8e17019c4e04595874e12143a7447b8026077405e802b19b608ec1b8847b086e3d54383842d0c4a0dcc5bd85cf044a0b8c5c9859502ba059422e891d065600da23dccdb06e208ec31285d3044a33c43d242b199e22be204dc70b0ff9004e05e81dd00560ac400986ef15c22b942428a8f051e367461b8dd10322156c025809b1379004e05e81dd00560ac400982b10d720c4423d46b98e2200543f1447b856239bc2b786fb127a11ec00a89c288f739bc23d85f1087a0ebc35c834a8df72a4c00a8af088f70f942cd806718b62f444bc4013817a210c41d884717a20e4437781d51eba06043f4884102da004a158cd6919b608ec570883b151e0dc44b781bd08f62b74383801515bd07760ee82b10e462bbc2188873150600aa158c02b03ba0ac47aa82d111920ac47aa82d100561bec0ee4745885a0cea158c723107a2ba41588a908e4700ac0ee871f867a1bee21684a986160cea0eec0bd03ba12a437788248d6f059444a44a9929220920eec1dd005612a435b801515d22bf438886fa8d6f1adc54846fb986e0de44e146b783ba0e4c0158a9b0d6e30da254c843107a210424386ff06f220120eec0bd005612a437d81dd002a2b7c7718af083bb0aac38f82e105be0c1c17d81dc8df71bec1558a8f1dc62a4a37dca9715221bec54a471f95c22b6c56f86fb890e17f2254c843107a20ec42084870dda20a429f875d185d115603d845517fd053626c84a9029a149a14ac2a90b36172c45782948daf10a446d44cb89b20a6c1b884ca8d730dc4359c31116d23742346cc1107a514ae21c86ae850f0ebc38f89188027004c2868770817b00ac08a86c1017a2344407801b0d5a35a45098015187e28342958daa823f) (q (ReplayFast.packedGroup 6 0x1fc2048cc75002e19ac2f3809105d602f43068b93199203cc42d40918122179c07c815915d103e62f3860d1726059c07c8cc9107902462f382af01222b4c4e883e50bc630cc5b1853b1c4d034e60a82e301a631d430b82b70a7e248c0c48c9a81e71fb442e885f01e62142175cc7505d6152419bc06f101218345c9887d19910bae1c981670f9a161466485070f9a14fc037880b0e760bac3f340ff982a0b8c306862301fe0b1c5948b4316822c842ed892c858f1b7433c86d681ff305417180ff13a20ade1f285e30b7a103c5c440ff8c1a188c36e86d701fe2494286892881ff0f942f185bd17161b4c16380fe855f0244594892d15062c820acc0f913a2053e1f285e30c2e14fc262810581ae0354109815902ba34f45a282e3009a1e545f640f982ce185c29f8e7d0426131406ac3b50c7d02463068b9302ce1b74664818d0fea1e3c3fb40178cd6145404880f90a22002400b80050ed6035200bc661002d03e60488b57001214543358105029e0adc07c80bd0d1614e448240f981f204543c086a51cce39b4378414f8bce19ac28a809116ae0414004800501f1041617d85ff029d03565ab860d0b122e4c1578dc5020a03543708ab6855f064c431414f80120014330814f0d1619fc5a182af1681053e19b814f09910cde038841c829f1b7470b40918a2a19ac63a8005029e1444048876b0c1a2e4c4458dc5152902460a785fb066e17fc04882e30bb207bc30e43378bf600141bf81aa829f001428a866b0d2a053c34480bd0d162ba408285830b02178c5af861915b6225c2c8879e829f1a5428a866b029e0cdc352c48d15f90cde00286a4829f1a540c081150a2a00140a7866b02ce1a942f3878106ce39b419b872c8d4b31d4352469598ea1454335869515d2059c002868b0d121b6c04888b700351b6e00280090cfd1a5633586db01221a5424685d88d2b001463a860d17261b7c34a46db98ea145433585e70e1e002438946958d2a1b6a389caf1094e389a387cc750c1a2e4c00286df82ce1b7466480090fe11a9600480f981f21a943fc857d10d91a9665084a7115903e63068b9302ce1b7466480f88cff1a2c3788651125e12144994549890e12345a545159eae0ad40a887c106461524352440d87da145421c82f91e7e19fc20683e88a2b145454887b30a2b0fb42f3820f06aa2b6c1d2c1190612166c2f185150c820a5a1aac8c106aa04642f183a486ab0d544e446a3950623ca329cced120516ee676890088af0bfc7ad43a5874a1d621f6c3671782054429785ff039a1c4c22b85ba84ef0bcc7ad41a987da06a417c85ff04ed06a608a800903522d5c2f3819f15290fb61f68115000a06c400485e701e212dc329865599da2412329c06f0c8f33b446143ed8f820bfc1f64611920a0e0456d45bd874a2fb21f6c3ed0a9310f42f84545941215145ae44f9986633b45a987f1072e241a264c0711419067e6768908814f067c053869689432d44502446995a20e5c41c43d196de23ca053c115087e06a405385e707a216f45778a910c2e14fc23487d3112d11a63308b5114110f4608a843f0352179c44084250c2e14fc03789ab07a21f4c43b43d18cc22d444c24241822604440e0864f019106a60128241036103fe03888dc814f03fc57785e7035210fc63a80ff0bce2d7430c8a9115de2bac56d850d014e191c0e18897028f0444106808681ff03fc264843f18ea179c0a38e150c4200040378c3316a606fc1e889ad139e0e5c40343d187a226c4251880287a30e945ae85e1186615242348bed01ae0b8c4e08805006a04c41558c18828f243c0008ad900de220c4ea40ff81fe2bbc2f38a91028e06a656d83d10caa1b7a0a3c0ff15de179c0a38adb014f241457580010a1a1b7c0fe861b0c46191c44b80d717b606e405381a9094103fe07f888083530d3404440ff8352188407f88c108d301bc0f782eb10ed03fe000814701ae2f6c0e480ff01de3c1c0638213073e18444a741a9887e31d44798e21091a18343058b5d0ca618645af81ef121614346728449035211a40ab44c98992002448244c9801238521e8ca9115d62b6c50482150d4613e20cfc66b033e12da0d8cbc10a5e0f440d884c8857b0bcc15e470383822f6a37dcc4d0dc2186c094866f8222043c0dc815d0cdd10564088c32840730541928c12833f10a40c582031b0a067c676424186ce054429785ff039a105412084ac8407045410185e70d6310a46764431822604440ae81290a710fb60a383ed056a1f040a886b0815310c405446b9890e1f72346c42d0d911a2600c8aee8bf70064548429f853e2b8a288c5fb1521067e0cf85108d0f01ac40b43d1839a0f420a3c147117919f600380128cdf121438145f9885a17e22c6c16b0b1902a624680a88cd723ac34b44f3861e13ca1bfc0d7035e02ac1bf441188223162292ce0f178e06ea1eec42507b909de17c86870f8219f423d82770a4919961858b86866b34541cf8efd06690df65d9839c831f15ac1be82ab031d18de24183aa8bb7121454145d18b363382099c2ab02661d5a2dfc5bf08621cc22dfc857086620b2294c06f11891316038854a88f71a247a8411d854e04721cec5cd0bae0e7206fc30b169900ae13780de802700ac0358003002511d63a588d088c325ec21989628857176c50543ff8ab21c3a1e9c4771bdd) (ReplayFast.packedGroup 6 0x3cc1c080a68313206456740a38146005c0acc08f0cd505460478a448147028c7ab8027041d028e05180270012083a051c115002e00940a8800502b206243ed819f050606a421a8a9710522a4c54c80a3135506a65718ae1137a2b74051883a833f12dc676890b121a2414461890711620dea0c4c15902a2001476d84f9096d056622b81510f820b8c048815900de1b144d58cff118505663088a90812302444814151804e2a345668e111201009e00b808f00d6009c08a8025013a005c0138115004a0e94053843b1bfd03fe57c80bd890e2ba2013c017011e01ac01380ff017a15da07fc02701fe0544574873f15b60e9454841518dda2a44085c53f176605f207fc0ff004e1cfc3d9806f074a26f207fc7b30d8e01bc1328876817b035c041c30104fd009e1478017011e04543358025010603cc07f8105004e14f40404027802e023c3358083022a0094101810507c602740cb8026814f2b842438ada8107005c041810b01560e3c73780bd014e232a085c10b10ca23cc0a88f7d04ca24220a8c017011e19ac47983a51205042e085808281233b6c048410b802e042c00b808f0cd6095c0a78e110d45053e3298a8e812333b4547402581220092085c2f305bd03fe101800c804b0d9c01285ac814f005c047866b0d6204dc737819e81230d9c0a8852f039a33aa041c0a707c6024400b808f0cd6045407f8025013a065c08280f3004f005c047866b0232178c2ad859b031a0a3c2728431062214ec14b8049054601541458de10106009c094858f0a8e084c23c83fb1dce1e1c28482d3062d04167398ae681ff029c0488017011e19ac08a81b101fe020429e80f39cc62412040c0811079029e05382bd002e0244047866b19ee03fc079842f09f103ce29e8828814f03cc05340ff91ca2b9a079c42d0475029e11d8a8319ed02765488487152d024600b808f0cd6080c147807d822a0032030cad9090a2b5200bcbd1002d01065d58d16802f005c02083ed0dde12dc0308041002e10fc0d4820f07da179c1aa40619546010400b843f0352083c1f685e7081a2b9c4df865507ca185c2cd8bb3000220f464c809d18ad01060308041152101863d9804180823df400b40418cd6005c0208aa300fa03cc03088bf01fe002457780a70d21018607985e7020a358c18282a302161514030809082171a24596835b164903ce0798ae7025e225c3368904820b179c07fc89706a22b9a079c8bf0bce24142538ae680fb010403e800901e503e61f585f881e72b6c57780a789de2b3a048c601107901f6020866b00fa2b6c07f809109e62412048c799115501f6020866b002e15b445f80ab01f2152c0c68adb0612352c57740418cd6005c04880f301e20104053848d114201f457b40a7814e042c00486a1037d01066b18305117e04140388041140d04162f383e50c2e178c29f81050c41042e21a88a106a22bda079c0910cd6005c07985ff117e0b8c078810b1cce123457283cd1141042e0ac818881e7024433580170bce03c40f780ab0355029e56e83511129024600b866b012203c405380ff0216171404840a781fe15b4053806f0c02201a053c0ff029d0246335801701e203fc04880a7021603ca053c005014d07be30b8bb31c6a05643cc886a831306241a8886903de21ba0c4c92103de24d20acc4a7194201bc0b2887a821701bc0858c1505c62d742f0879919f221e2085c6010f321fac35087ee81f3358c15a8b251646157442640f38f32229445184f310cd029e3e082e30c1a185c5c98bb3014e07bc03788071e8221e2053c0a70f321fba053c12d1e55024605584c4802f005c08080a70d8d005e25b80170122034e3528ae8812319ac048801716ae185c5d98e3515e1005e04880170cd6059c06980f902b2179c573815101e617fa07cc66b002e024406981670312179c24681510bfe2bdc079c2a305c604bc22540d382ce034c34586510bce2b9c0a885ff05460b8c22540d381f23a442468781104e2bda048c10b01220f6c06980ff0cd62ba45ab800101e5042e06980ff0cd61b14300885a81a703fc33584290c1a188c08582bf182a054417180d303131b7403780011185042e0b380ff0f9a161466480f9107903fe2f384510c5903e60b387cd0b0a03e2079c06f119a21f4650409181222a443d980918cd6005c63a809101e61b1c07f8ae7025e1bc408541598dba042e000890481ff05640a885ff05460b8c07f8e910d2234bc0008e6681ff17fc171815105460d9c0b3860d1e862e4c302850b01fe04bc08584090372134c25641598bce195c07fc6dd0002241a079c091002e19ac07987230bce03fc59f885b1642128c59440ff8bce1a2c32840f38e46024400b866b0bce03fc47080f315bd03fe63a860d1726059c07cccc90ac503ce2a4806f1012128c4eb4091812212da05ec8f315062a3a048c091017a2ba2048c091057e05442f38c1505c631d4335860d0c4602f4069c001058d02f604880010cd631d404882bf02a2179c00b80ff01a50246335801718ea02442288151054617fc17180f315d219ac00b8c75012211440a882a30bfe0b8c05e80f30c5a056419b40f38c5a185c29f860d1726059c66480f310be1cec42840f38c5a18345c98167199220e47ba8844817b18b405e8ad315d230cc5b182b711be2cda05ec62d0c1a2e4c0b386dd1992))) (q (ReplayFast.packedGroup 6 0xce40458061067200940008331002a0b1c3f182b705b90ce600a833101e200940e4800100320a2c01281c900020cc404582c7002a03c41f285cb0bc60ce4479816110c90ce61f285e31c2236844714331839214ac198433798662d8c62d8a9919da2432198c01503920094000823904e609bc0c18113075e0d2404283c084730ebc07b82388507191c4d5409981f2073404c81850a4d022e1b281cd0a5e170c045409986ca07342584025804a00ee00a888e804b005c08a81c9013200945638015159612141414025822a072404c8019002a009456a8ad9151a12145b74025822a072404c8015007600943aa88a905a5009601d8331004a20ea198c0cb039100ee08a81c90132005401d80f904860a541984335890a2712198c61707ca14fc1828829108e2d444074243875e054a01dc1c9022a026400a83310e2a1f8c16e818d048600ec7778710848705ac1768715031a251401d8579048604a41f584b2866300540e4811501320cc421c86170cb6042c414433187ca2d7430c83051052210c42388410b6e1fa2012c331004a20a2198c3090e5d080e21081c198aa1da469a40998daa026206ecbc1040607040bc80dc863f3af4065403b8fca00ec16943058d361e9a0d4c01502a60e7c5c68435002a33b40d4817b1211024600a875501210bae480848519d90b4e4218485108d0b1e00a80f10eaa053a0e0c1cd0382080a15ec0190019072600a81c90bce0f8c15e85108393072400a8a9115de10cc5b742b5886633b2158cb0112160ba450741c98f6600540e48433110107265b787b2836f10d417385371e2d06a60a98d3d073e30c20cdc1290931054e06b8f110c7d03e60e481770225028e4a78aea81270bb433d403b86fa3552013c03b108900560138d69022a005401380a30032005c0498abd151a2b54566848315ae03e44498153000202b46cd8901017e28120a9c019022a20e408c85cb0bc63314569843702f638042f8820702a62b440db8ecd1b2103e608c80b18b96178c0b04093822a005401380a301260a7c0cf80b11531024e00b8027022a005405180f90126067c0d48ae1033622520d4c18d004e067c00c81a9107600040568d9b1206281c08c855b1a3e26f20d4c027033e1e6c35a419b831a067c272810b0b9a0e7456e85f11dce0bb429284950509024e1f18a8f0612066c44581a9105200044798193110a04a47008a9503561b9c2ef8093152506a654783e30f25066e5b986bf03130d34082cbcb13e503e655f819f1515028e1b2852f039a028c2d6802101150276085839c804f005404e83e3033602740e6852f1782009c00a83e30f520414546843101f22402082c027013a14bc5e0801507c60af421d85f10252005c5458a93008223cc07cc7a30aae03e204ec0270876005400b82d1056202740c485f1020a0a9c16b811883130b443d4818881f310ec77f864f0a05009e07c801507c6066c01380f903520054175852f02520f8c15a87db00120af454a88f305ca1f5c45d42b587c60af454641a981f200541f182bd151d03e60138015002e0b440c482b10fb6027405381190bc606a41c085af05ca0cfc5744027802a0ad407c8bc10a5e05ec0948027060a0b4c297812907c60af454a82c715250b4e56e8a8f05a62b7a182c01505d70f8c00b82bd15150b4e15380a0804f03e4147801507c6009c0cdc2bd033503e600a8017013a0ac407c80a7020a0a9c08c83091a3103e600b80150562027405382d101f2046418485990b3613a4734815d181a0202163c2a70ead0afe3fd8896856b005415a8bc10a5e05740948945151e0cf454842bd831a361215ac015002e027415a82b08337066c54842b5814e0c2408c82b50b36178c173829b18b20ce444b42b785ce0ad65d0811885631e8456042af80322a32074c42f1519005600a8d6901d10a2e2dd8a8c8507185c29f8c3316a605f4545423b8f162afa101c36516f907ce5e585a719b507be2c9890682c30b9c65d877681d303a42178160833f04642cd85e30f1105865b780e9802a006454680150f162a3a051c36517fe2f0429781cd08ca12bc27d80e8802b00540128a90802b00540cf87b30012058421787db022a028c03883e519da172c468890b069e0a1417181ef05be0b9c4814161801239bc1f285cb19da24240b089030f52243476388c2802b005420387b283df234443281b182f600e20d5c8f30e6a2a5200ac19f036210dc00a81ab0f662304000842f03dd06ae21b81f3000217c43d981ab13761e3456b41ab885e06aa0f9ca8f04ae2dba00ac19f03e600540df842f18660f946768b630b96241c71582a7066100564798a8f15262a3415380150a5e04a40204015802a3024038830705c227ca0f9c1b1033e1ecc41281f3120210bc67641f383e610dc2f8842f18660f946768b630b9617b4486890b06ee334419a41f38a5e073428c8d6f17c107be30b81ab176611a20d8c7b31cde2dba0d5c3e500de1e9c402419f802e0dd2051c4371e4a028a0a2cdaf021d02f6685831f1b3d01060208b94814714bc0e68519095605140f94027870e15c2012c42f16dd005e5e88017011e19ac0518027002e045401282d10312067c3d480050fb6027408280a701020e5c2c580bd0353002407940bd856233c405e419f804e028c00b8115004a062416885f1087602743e0800905c6) (q (ReplayFast.packedGroup 6 0x5424b819f01261f540e4819f01e2024c3ea801500ce01a40008eaf10ea090a049c17d033e00ac21c86af01263bbc00a806910c210ac1ce810b13e5024e00a849700c2005476a866880570ac400a8497002a00ac049819f0faa1e12049c1c500c203c41208092847325d4438896d12e60bb41538479084616e2049c02b002a258c4ba8871012625ca0e2c0150056067c030896b038a125a015c2b1002a125c0cf8d69005601840cf80f104821f540e48069141a21fc75782648057067c6b48061033e0714163802b151a2a4c4458a95054e0bb474085c70b92185430c86628057067c03080f1038a0b1c00a8069000200ac468842b141a0c4c43f402b80020ebc11c802b0781080e0348eae838b0bcc4ca41a587d615ec36c4143838a36bc0a28113028614d20cdc30b0bae17943c18624826325445674061802a01841018061026200544b1413180c2067c00a8a8d026202f4737825700c2067c05e8a95152e00543f18a9b1c7a14342cd85cb05aa069454582eb0335069631a876103490bae0308a9b0fc6067c05e8a95152e005454583750df623ca16ac061033e02f454a8a971052191437c8a9305762a2a098c061033e005409882579ad2124a098c061152e067c00a87e3111e124c54d888b02622a2c1ac83dd18823bd417180691a6a27ca0d2c1b91dc22a4a098c0150262072208cc0011169018600a8497033e00540308977085e042c30b8d69090a25ea030c19f1ad2067c03080690872223c5b786af0ea1018608c801512ea10a403081a512da00641c6800905d5069600a819f034a25ec6b48256834b00544bb8429090a069412bc7b912e1069600a8ced116a25ac0d480010ff9018608c801500c2095c4b64061802a067c03082d9092d018608c801512ee25d40cf897b0d06166c0d280610335069600a842912ee25ec2428ced116a0004078419b85f636cc6fe82a305aa1af414b4119802a125c0cf8d69003204645ab81a515a62b5456c850d090a18d40dc819b022106965ab819f023209f400a837d19da01a40d481a506650df613e8015041701a43a881a5875e393208cc17d033e00540d28061158a10a408c8c3316a626e424c8ec7169e04a4564806903b204446c68a0303a617bc10584cc823335a40a74061833e006400a875f1cde36cc151837506fa0464030437d99da0f4208ccebd0bea04621bac39105f6018c38041a5802a19a40d2819f86ea067c1be4037886a2d742f08c33175a0c2c471804905c6015401b438d9ce225c20cfc19f02f90e1e47f85a90b1d0e0600f8032833f005400c819f0c790dfe42384ef10710df600a860e86f713bc4504375802a08921b6c2f908f63c6c08b42d585aa0db4146411f82d6147c08f85c909d622e21adcaa9155a0d44553435580ce26d2198c49106610d46242850d084a37e219fc2a711350ce63a4878a866f0dc47984335886608542428b5a8663120c319430585320a6c36782a719321fcc187884885d733b445a42418292096a098cf7d0b4a0322050c13105560282078c2b105d603c400a83050cd2069600a84971efa0a1c064c3af048219d40d2867101910c1600a822501e20b1c00a860f002a0e9431e42eb85d63b540be42eb81e20b1e00a8668856f005431e42b59142123444b42b1803205f2078c0f1002a18f412bc019092d080e00c849281e3080c0be801501e2095c158879b0f8d0ac6445828b914213bc44a4257855221c40d5877281e30aa407883e302fa005412b87b1073e2e0c3074257855200543d883af050d06ae1d787b081e306ac3f481ab01e205f412b8d69107610d4364428385061ff212bc829035703c40be8d6904ae032a078c015035603c43f485bf1052211c3fe883b05ce39e441f828b108606341848d0d1026309c15183d310890a2e0fe83590ac903c60d580f1019605f20d5c1ab04050a0e034880e8407005404d41ab835605f400a8283040610cc230806914250a0e0d4817c848733b423a41ab911620a40be80150356080c34f41c980d227ca0d5c03b12c63bd403486af13e506a618283e482fb005424b403b97f2147a012caa1090a2a7a00ac0150392022c00b803b004a053e5658485158d009600b803b004a000447f801515960ad4545409985ee391a048c8a110ca0ba443f403b804a072400c80150076000404c80f90486024475e875500c202963f1818b0616029405f8750814b054c1cf8411014a015412a4091802a0724012824301e2000400c828b002a009401d824301e2000430b8c3316c602447008149029e05f47088ef90a81024600a81c9004a00ec12180f107ca178c0d48099000202440d58ced11a2243c3268908835300ec01281a91c0205ec00f8b44835300540e480250076090c07883e50bc603e404c8001012206a40d54243802a0724012803b0132000400c80bd16ae090c56c8a8d05d62b52121c1c90076009400a80f90486026400082830ea21f8c75e818b062204642ad8d1f066a2722141c015004a00ec05e8b5700020a0c15883370c2e0c440be42b1802a0724012803b017a2d5c30b80f9048600040be8ced056e0ac454d417d8a7e2ecc0be88f2856f30cc5b18ced07190ac630b853f181a0fac0ae841511a216ac47940dd85622a5a01dc03b0002009201dc1c9056e037400a8295056e00ec3608ced1c750ade0e48019002a) (ReplayFast.packedGroup 6 0x3761dc8f4a816f05941978b83036e3b442d082a5078a08ac05b809f8be60d7201bc03700e901e6047828a80eb023c34885730569016e573848d15ed00de02d808f006e026c09687370ede07c42ee860f074e13d43bb405b811e25bc277897a806f1dbc01b85830b96178c0338161137900de0b2808f1bce3a1c0848129006e0b9c03a807907bd00de1668add05822052016c0610142023c016803707ca18345c980dd00b6030c04f812b119601542bb412b96ba2d7c0478115015204ac71d8ca102ba0262095c569108e354c407409f80022014037806d107a0984407405b892e02840308037005a027c02d816702ba03743d2843905fa197c69a85e90855027e1f285cb0256027c48c80011edd04ae06e808f025606a4000828282570ebc00081a91be6211c42187fd088a210206ec12b01ba050c0a5c7df02ca328446540dd96ba2d7c04780dd01220594650890f066a23420a1c5ef0f3230cc43284a710222262095c60d17260f942e580a5000204640b28cc90acd046644e8897082e1fa2052c00103521e643f4405b8c1a2e4c6508208806f00b403080a1011e179c01b80a500b60a54054c3af01ae0f0202dc08f00b60a52052c08f0bce09f4105897b090a25da02dc5e70356000415482d2806f02840478715005a018416e816500b600dc75e846d19361dd43f2859703720fac39c82ed1b561c4201bc08f000200dc169405b8142023c052805b0ea1029634e848500d225da02dc0a1011e0b740b285e7005a018400a83af0d5e0d2421c834d0e2206041d382ed09ce1caa01bc08f00b60b72016c0610142023c05283e50c1a2e4c01b802d01522b9408689030002030c41d410d96ba2d7c1748055140d02a601b806101420294016860d17260f9404780c3021a04640548001025612a405f8a08825733d419940a9811e18345c983e50186046402a8001120a243c054890a823320f442380a910850436050808f002a04641cc80bf0219046603080a1006e0294016808f00aa043608684ef121d043603080a1006e02943068b9307ca030c047800106fd00b63068b93005a22540b28ca11992056c481402d80e6023c08c802d06f500de03080a1014a005408a81d5006e25bc57086f9037a20ec0008d9b062e065c0c68778806f125c03080a501420434095848f031632840ae80368257018400080cb0142023c1bf410d8c1a2e4c0a5810d023330cc5a98b5d16be0f942f1855b0b36062c650830b0cca15044718bbf195e341428b816302be012c1de83cf054a092c0fa87c50f861702086c60d17260f942a9810d00ea00b2086c08f06f5029603080a1011e1d54086811905a60a54047857305ba035c00083c11d7a0e7c0c580a50d9a09bc10980f71e0d046604788a90bcd02fe18580be821b0284047859481e3035c00084ba80ab035c5ae8b5f07ca156c0c58ca1177e057410980331e0e015426340c3825a0aa43948f44805b18345c98b5d16be0f942f1855302ca15f4173802d005e3c5c1e58cc9021204ac02e80b7077e08c46ab80d080eb0594173802f00ea0422050c01500d5018600a811500c219ac07888ff157a030c050810d158a046425f810d158a023c6508b6102ca16a43ff8890823310e400a866b011e132c3658eef0d5e2b0c0978386821b023c36e86f10e3a1b2c097859907aa2b0a050c0f1002a19ac04780a081e303c400b863c81e3005408c866b021a03c436e8f7d002e1e9208cc0150cd603c40868017011e046476a8463061613bc19d8aee82330184078810d002a19ac081818b002e04540ea8197062e366c3bc4103831632840818588821b03c400b810d092e0054335808f0de600543358ed5011e1c4438a871d0e1a16641ea87e4821b005c08c849682170434085411981e2005c030811903160054335808f022a07543aa830b09de065c18b897b160206f43bc411988b6183a078c061002e123a030c06101e212fa086c33d0d21042e2778aee81e3005c24b40db802a23a2049c63306620a82030c09300c2036c00a874d148619a45ff8001075e20dc2d48557025a13dc56240938002018406d80150e9a024c0a78601106d036e26d8017050d018600a8061011e290c05ec08f002a005c343406180c2028655f8abd09de2b2a049c06b14a9018676a8017002a018434382bb00c614b40ae8ccb1b7e1f92030c001002a005c343876f0f32016c169401585620052015c0bd028609cc12d8d691c12069408680a0802b05f4015819f002a1f54143402b80c2024c08a8241001a0054030819f005602f404981430be210ec1398e09034a096c086817d014309bc050806301b502861d781de813b080c75c4093812600140be8015013a25cc04e8093033e00ac0308361017a00544ba896d12d60a9c3758118813b1c2c00a8497013a01840cf802b06c20b1c03482b7033e00ac05e82a7035623443758a0c813b0004049c2b1002a024c4b98093033e00ac05e801512ea258c4b680a10ff9024e1588015092e067c030802b06c2024c0cf802b017a005403382251386201415c89c08127067c01580bd158a20dc55e8a8b01422b0a015c2b1002a024c4b68497002a258c030802b01e2067c21c809d12f2042c1d6875a82171abc4a5896312f60e8408c409d802a01840cf8ed512d63bbc04e8972812700ac0308093033e1d6c1d6817c8127)))) (q (q (ReplayFast.packedGroup 6 0xd3c074407980f22454498870700f602e4485848312561354309861b01d6247c17c847b09360a32075c07b121617442b540b9886e14643ad847b1ad60e7c2918043123e02e447b407980f2233a05cc15d0c0d01e63838529002603ac485807900860fd410d80b881d70ddc24580ed01d60a8c79f8cc7120503b61bb80ed05463cfc144892105c609aa076c0ed1242252446b40ed80f6122c1bb8c11197d03ae03d856b09aa184c619859b0c92185414984c108ce100a074c0111215030e0618055003224043f888ff18e6039e0698ebc81bb1e2c48840d38116123a064c3af1daa2f446ef8391019102de07c815280ab00644808d6912061e2c6b480b70032240c02a8d9b00f61e4c00187f080ab0154073873d11fd015605b8f551ad2000c3f8805511fe030e5e8848e80ab01ec4818e1900a902fe03d847902d60bb474740b78132239a057c07b0591026600a815880f710b403d8019085e12da03dc07b085e1b02048c119112101ee03d80911cde02640f180a199b63d541c5409980f62b6c460807b9cde3df4074809900de01ec5458ac1086635a4565407b80f610840e0877d1db1026603d89b90efa21d2048c091013202844ce40a5803229ba050c0911cde02847be8a688143024403d842100da01bc4f58a6f03820064535409994da024604880150cce10b400a8a468123023c447407b885a01ec00a888f0e9a023c2178a3a80f701ec001842f105101fe2a78db1191d01f603689a080f710bc52c407997ba36c408781130396153a03ac08f0141018621a800c80b7257c03389a280ab0c245db403d8e0a328c28d402d86ca127c0a64023985e2972006c023007a185c2c2802d001a015403781551e8a040c46140558012003201ec02d091a008c0478880805b008c016800d00320a3c3008130805b008c047800d003218b41f88009120a00b456d8dab15d21bc40968950805b003400c8023001224140c5808f15de0a3c098812d0b1e13c427a81fa804700544a3800d804600340df4023801a2b3c02a802d011e2b6401186170b0a14fc01e889309420ebc6f98ad30dba059c4808cc90c6101560068acd001a00b4047802307ca185c2ad85e30a7e01544808bbf08e619da02ac00d005a008c3008630807b00b40118798806f02c41f24023801a00dc011808f1d222b3a01bc00d005a023c56c848515aa00dc01e8acc806f003401680371202023c56c848515aa062c030800d137618f4036836517fe28141cf80551126022430481b904421dd4032825480ab1ddc5bf8516806f0034016808f15b2121456a8037007b26ec31e806d17fe0ebc5024037801a00b40478ad9090a2b545668037112626ec31e806d01e2281201bc061001a00b40478ad9090a2b540b2863d17fe00041cf88390eee3514664402d801a008e00a8a44801b0184050808f001a008c016814b092e00dc03788c300aa188201bcb5d16be2bbc48282e900aa2822016c60d17260f9400084970186159a011c06101420034011802d006e06a401e812b050d00f61f2859b075e0d241a5834d06e217dc620403796ba2d7c04781430f320242016c02300c202840068b5d16be023c01e81a9005a249c0008ee5066500b603080a100460034052402380c20284006808f004600b401b83ab15ca043430740378f16240a016c02d19420eac35b402d8e4a240a011c0610142003404780cb00020dfc41d400d80c202840478037001a008c01680b700b605740b380d30872342c17e831d08b9016e0478c9b1e66016a039c24f15cd00b604780af011e18b4016815d02ce034c68582fd1dde0c1c69e8c79023625cc03f8780805b023c03940238142023c006810b0d21003601b802d0142018403a802300f238ec03d815d022a0264006407b993616645b18287066e01ea03cc08f075e02a429583490f620d2c1a682a3054e0aa41b8807900fa1c743d2407d8b3216745b185cb0fb101e61d78eb303de0bdc76582da804701d4016801500460e64036807901d611544de407980d211d405f896e804700dc050808f0046057401c807c804701d401b8079005a018405080dd06ca01ec304808903720084011838b0eea042440a8585073a241a06ec08f00fb0e9c277860e80f301f403ac037005a01840508075124e00042ab80ed02ce037403c4075811e01d45ff80f1077501d60478001074e01d427781ce80eb0fe44de40378142023c01b82b502ca01d405b846d1936016e2cc805b07aa18b205bce67120902be39080ae80eb023c15a816500e70634000859f0f0100de03080a1005a00dc0398bff075e02dc129816517fe0ebc03d8371023e01b403a411f82ca1c9c46840b7811e00041298165016e037442340b7800201e42ab811f01d901ce14380a100c200b401b80730ede059404783af0a560d241a58371016e0f0403a8c8d047e019c6de8238816f1c9c75940758e4e230a039c0750142023c4bd848912f20184016807302ca00dc3c2852b075e06ac4ba834905460bb411c834d1bde11dc7474079900a01b440740758142018401680370c760ebc3ea87b105460a9c18a82db064637bc385407390e2023c4508489113e00dc3b983af03560a8c15383151de6226201bc49100ea00dc039807b17fe0dc41cf815b00f2059405b87271205056e03a803717fe0e7c039849100f2059405b80011076) (q (ReplayFast.packedGroup 6 0x1c088819904e2074a032c13f1e7207ac088406387e6079c6c3405b80222f041b54053864609b2021c0090cfa2fac21b818508be081c28e81d2800b2f2c1d88029000a0dba014c0530052005c04780431909014e014867d008629bc014867d1965010e014867d00322f4405e80fa8053010c01483b117a210dc00381370a0232341e04043805200f65e8801501f500a600a8949007a29b402983f514ea115c32c80290086018c251805a80c7121c537405b802a1db2014c03d002a00a45354053807a005402d40438c5e2a2201ecf55086e2ff4029821b00860b440038079007a058c2f085af073e142201ec00700c62f847aa843717c6014c10d804305a209c42708bfd129201e418b818b0a7e02e43158c2f03220574089810f037204a4091803d0d6608e418880650f2e2caa01ecb1f163a00f458d406586f21aca031c949151d014e03f849680530acc014404f86e20e7c0cb404d9b321062025cbd1003218f45e88015009a1ccc003822500aa072c1848bd10322066c143804b0a7e0ec40708f09033901365e882d90c1d00e66d18714806b01a44f540338cfa256a011c00d14d500260048038803f29b400ec00d151d002600e8005001209bc139817f0152086c21b80ab1b4e09c4137800500420744120401d800a0024137827302fe0bf407e8d0a80130024002867d01ae031411b821f0132084c0ae83c1073e37ec27e83b314da0074171803503660cac22c817e803b2f5c52c400981ae00240008f07046a084c002867d003a06e40ae804d011e0424125858080130084002867d000200745fa81b90012057406b8033003e03dc1a6808300c60da401a84a505c60c0c1908323083e23a40478c03004629b2026c021000a1a5a019c021003a08f406b8153076a013417b8034803b000400280d7010e00745ed821104f209d40bf8095043e155c032401d8002001401080d7015a041c06b827e800b0014000802101ae020c03180350632088c00e8369010e2f64297401f809e0b8200ec0d7006600140e18daf01de092402940058042035c002801d006600d40bb815305ee0ed200ec325016e001469e817b02ba005401080d70006305c00e8089010e0d340dc85e714ea239c09a823e800b035c00280c700690016171801f02e602dc06b8c17002a000c473899d000a02cc01082410386086431f8f071e060e7c0708a6d02c2177c0958bad0182012a063c0b701ae305c0598021003a0da4044401f816e2d1400f810e816f02cc01080d704460da40e6852f010e08345ed40b381ae0c0434080348153054c01083b480cb0354010c0d7004235a41d780a90c7e031c00080b2804729f453f88d314f5008606b80210046018c01a8065060603bc019800106ca035c0568daf0386051a056c1af0585019606b802300c600d40008f071ab60c64029825f0469008e06b815f0046019401a40238072008c05680b7015a037411b8f1281bb035c062826f04e60c0c0bf40b79e0e0c0c093402382be035c0118381021d008e06e801514da057c056802106ca006406b815d016e0e7c032802282bf037415e4127846e3a6410f40dd802606c40018013015a00841b28363069a006406b852107820e7c01c815d02e605dc121824f04e209742408bdb09c606e45f28249024e0fcc38a825302be0374635825510a62c6c72f8b0481bb0064367825504ae07c418780dc84af095c18787f284af006417280af109d095600c825503e202bc425415f8216172c0b185e1062e098412b87af0f5a057c3d583fd0e8d094e0b185e105c6094c130c161105a04d43fb42538216172c0b185e104a6095e3678d9102c209561ad81351225094e0af8285160e2c2c1a88b08849f10f45f14021804200e2125cb5f1e5e2962010c02101ae088a010cbcb0c1208f40a9839f02ba022400c80d70006000400e8021006a0c0c121827302fe00542978a6d004700d417188e702c2179429f80231bd22032121c21f018909061b48608847f299c1a88a6281ef03dc00082228367035c01a81b31a7902ee05d831106e2339c72f407b8002239a006c07b001900de03d8036807b01ec01e403b80f600ea0e3c07b038d06a603d81a8847301ec2a1423180f61ae208ec07b0239088603d8636841701ec541420980f60dca101c07b0add07ee03d83aa83eb01ec2a641f180f639420f7c07b0795078e03d86e883bf01ec1d141d580f620420e7c07b07ad072e03d86f4839301ec5c141c580f61c6a0e0c07b1a7506fe03d8f16836f01ec32541a580f6146a0cfc07b1d1d065e03d8b78831f01ec73c418d80f634020c5c07b0c2d060603d861282fb01ec306416380f62d720b0c07b059d057e03d82ca82b701ec224415980f611320aac07b08dd052e35786e2828701ec397413188720be469a82590dc5032e03d80ca818b03dc062412b86220c3c540405b8fa2016a08fc4df1ae1046e03d818e821b232c086890b01a6004a086c0031196040c0868f7d12060a44247410d8fe2040c46588ff00f60154248831e821701ec1f2410392822402078c13b086e153c6d883c881db01ec69f8cfc81d736346da827a80ff2f7c6d8807f021d03a603d8bfa817301ec61940798a0a3d5403c8905119e02e403d83770916184c619860d181617ac5b18b7105520d0425c828505360e7c17183070ec6000c3fb40b9869a) (ReplayFast.packedGroup 6 0x2ae0138011029e2b0c0558027020e000c55f84a3106d02ae0138ac30022053c0c08649158e2b2432e81dd09810286020806b004e0196045866880a3014402080271516006406d8a5900223afc0838003151e22a4414405180ca2a3c21c8051060e315436040518082006406d8a59004e01445454065804e2a2c020801901b6296418480518286000c4144041804e0044032800d15362a2c0208a9300a21f8c05c80a111e6032c12840a18c5600340ea86c307d62a62028c065001a010454980111536014415180a111e6064c1888d41153215c440a837102521bf2050c065001a009c545805105520942028c065001a01045498027151600440ef8ebf0f6215c4777839f06e200740cb830911e60304128404180ca00340138a8b025e01440208a8f0aae23ca032c027020219f40328a690142062c29f801114f20084055807b94da14ac4f5826700f502ae080867d004207ec03d40a18142040433e80111d6200a477780ab14d9028601381010cfa01945348a71054e0284081888902ca14cc47381170b3a172c0588c2b14da0b8c21c8344822f0594008802714d229e40f785ab09ea27ac0e4852b14d9040e080867d01de27ac00480fa8143009c080867d14e202bc5344065820219f452c40278cb2009a029c00111e5009e02980271daa0044032802900fa208c0988a6d0946115c538407d802e003454d896310522a5c096807880cb008c029c027020219f2013c027000e009c029867d00fa019476a83f302820bfc14482a317a2004408b817902ea301c05083710532174c5af83e908a6057418d8329026e041c00c810d1b360e9c04d82250ede183c7978057032e13b4347407d8006009a032c07d00ca009c33e81371daa04fc1f78d891e7204440ba80690386040a032c0270cfa04dc76a8db504c601f409f83ef1b120194081c2470d4e3752074c007021901f676a8011004e014c33e836d00361c54003820b0219014e013801900a62b3412c863c80a73b5400c8ad500222b642428a8d0ef6001c08140278e66006406d401180222f4400282868037006405b40118036000c0088015000a157a00dcd690035008641180cb0045006e0748021003610dc008801900fa2f8c0298027053e032c41d405395ae2b4456a805303d23b3c0d240279152009c321883e81d3006c21b80111b4635a403ec01514da208c4548022804300142ea82868037001400d85d505dd006e010843700362f8c7aa801913722b1c5648abd1586046c41b40218006006e01080118cfa0014008807d011e267c00d407d802219f400c80db14690046335808f0cfa04ec6bf8a6d0256001400d801114ea006403e808f000a1f2c241822101d104ee33e808f06e204ec0a3cd6914d904ee047867d000a006c095801114ea04ec00c807d041203a607488e68277120c3e5401182760044536413b8baa0eb42ba401180220d3428c8be10baa00641fb857508fa0e7c1ca82e3194904ae002812b003735a400d412b9842023c33e801900da35a453689a1067e2692014c7e3001a00a453c4127875e2ab2091c0791165021e191808681f303e45ef854f0289047e2528cd480eb01d408781111b1a19cc5f882730619028605084ce82273ce46c4818702ba346a084ced502820132083c3f31b5503f65368d6914f101160e0818f07120c2c08680448107005c04140f794d6208c0fa8a7281e3022c31e40238032008c54640ef80da0182074c0cb00da000440040e18da2053206ec02d0c79035e09782a708862d1c2e7839b0c3d035600c8900818f0c2c2eb85e50c4a16c46294079890a01e2060c12d1cd2397c2e7834d17261c2205ec84b0fee214c42a8849103a180a05bc9bd10762b745718ae102362b32026c04d027e0fbc1238327023d01360268d9907c102ce184832c815b2224004803281571e7407d404d82760fbc026406384e2018a054c0991f0502961fa83ec8147005453640a1840a137204ac00d0439013e1b18347009e0d22048c9a9097a019c0048960811320c476a882a81073b544b3405b80b6296a03ccf4702f901d613c82750306081a030c99d001a26aa02dced514e9010e4df8019137500de5af81628053121453a4021802a29a2002c043086e2f8c02d8cb30042016c0218029086e01846b485f1053a1c1c0028a6d14ee29d45348a591112120c01b406180b6018453740699b1a01a2030c70700850086021867d00c2016c014843714de29a46b485f1053a07845368a7714ea0084241868d1111018602d80a514d5016e0478015008610dc0358f251489010e02d8019008602647b1405b808600a4030805b14d629a40f98a7080b7010c047805a80c3010c0308a6b002a0542030c075008600a45378a6914e201845368441111200243e8406180520bc4534405b802a0d4c0308a388087010c17a82de808700a433e8043053a020c02d40439e02000c7aa80a105a2001c021859b0215010e7aa867d00860224014830506e2336c168817d16e20b4403c80a2811300a40294079812201e40be8b7101722d8c0448ac3039e2b72044c28f03d2319446f8ac880f32b0456d8ae705ce063a029cad115aa224c56b8abd159a07a42418078808700240bd8e01030a010c103805303a609bc19180f080a705ec02940878642069a041c67d086e14640ba8bdd0d0901e617380e880d3))) (q (q (ReplayFast.packedGroup 6 0x161a00fc001003e05f42428035002e023c4b489b71cba20d201ac01114c6208409980fc803f12445c98605003e121401a812f002e023c6918968806b004453187911041007e008801f14c6025c410401f811e01f2007c01f001e2704033897300121aea00fc0351132003e0078041006a007c024800d1111012602f8886803f003c01a888b001e0a9c020803517d2001c432400f803e003c020805d00a20124028800d11ce249c2af405f802a035c035405d801e010402e867d0116089202ec05d00d6035c52c405d802a2962024c67d000e034a00fc2a70082012400f8007151e0e14479401f86be007a024c049003e0d7c0204049801e19f400380d3054e2fa4020400f854e01040078049002a29d4003890b070a01740288aa880bb0a9c6b4800300be06a45f487e280a30c4403b404980d619f40288a74801f0104007806b06be19f4028804914d90146047812f088600a40be400f80820144153805d001e01ec1c280c280f7010402882a700f635a40578ebd090a180c0c88a9a80f7010400c8d9b151e240c03bc19101e90176020835f00820174028827d00220064001805f105a1fdc0c880bc80bf35a416980ae80bb014400a82a711ce0e1405180499ad201240484051800e00541af80fd00931214057404180222bc40088a95006a014402082a70202004400389090a6606445ca83110ba607042ac8b5f188e01240ce8239034608a4278817115fa168c6b4856115be089c02f4041802a0102028c0110cfa0144539403580ba008401a801115e2283403b83af00061efc420407784fa3d842098ade80bb00840088a7300420146008800d1529008601f816b00420bb401a8dbb00ee0144142819f0b9215445af861908e200bc7078e8903760684119824d042e16d42b08c2f00ba11ac684405182d60bb424a835706b214940dd86270c52154c29f802f1d1208ac0284077807e05ac17680211b7600d43e688a701c606342aa853f06ae0d64287802f1c1e0146068824d0e85011e00689ea807f00842488035007e0e7c02382ed1a422ddc0c487e2808f00fc01a8046807f0d24176834d050a17242f0863900420bb41a682850922172c5478d690fc638f2010c03f152e0bb4010834d050a17242f0863900ee00841b282ed069a0a142e5803f006a09f403d834300a20eb41d786d1140207dc4ff4051940e01440fb8571155501ee03b802105da0d3414285c716c600fc547834b06e2006479888f3062a0b6c78c832104d213641c54077807e3be41768021069a0a142e485e10c7200fc01a87b1008f27cc1d78a8e804300fc176803500420d241a3839f06e2072403b8195008d01de1768021050200fc2e585c90bc201ec1a4839f039200d44f9834900222f2c02883af029a07dc5554021807e0bb415482a700ee142c0108ab31062021c0ac815d02da3034520402180ee142c15382a9054600fc1768349004205640ae816d013a0b1404f882f147a00546928a60813f004404f84fb087902761768021068e0d2401a8047036e027204fcbe300d600546068820813b00641c5402186920e7c01a80110c4e18642f181bf008e008426b814c804300841a44077854e00fc01a80770c4e18642f1808706920e7c0df80471dda00860108162810f189c2f1807b806a021a03bc03f006a01ec2f18077010f27f41a4839f075e06fc5544077854e0a8c176803500320d241a3839f037e01dc0234021804227fc5038489075a2802010cbcb075e008203dc2a7007e00d471e8349068e0dc403d8087020a3afa043c39f1dda07fc023407b868e0dc41a4839f13fa0ebc0ff8aa880ef06dc1c540518762049a023caa5075e27e201fc2ed006a05ac023803f005e154c31381bb078616747078e89049a08b42c681f90a2500fe02382ed006a0cbc01f81bb0c4e18a42e5853f05023a24152822b00f500fe0288077007d014611982ed00a20a04152807b80ee0f1404f405185da172c2c6404782d60bb401a82850b92172c2a88b5f0c3200bc7078e89037609342c6823303f236e2020c01114e500d602080350d31010603683391ad226f201cc01500220e0a01ac6bf0022085403689c300c23a242ce85cb0a3e000c402402787de04fc5f18d89089e091a010caad09122aaa008c021004619f40108019151a008400c8047000e043401080190072004456c8041159a10e4010801900720044478803515b2009c55e8041159a34d417181c7010e2b42020c16f15ad00e6008801900422b640838acd0072001c3bd810c8073008400c801115b212140788ad4806b008400c8168804300d4020801901b600e40138a69002229e4028818b004214fc3c5807a806b010400c80db007228cc0138a69002229e42428a75011600d4411809d01460c2419c88891dd60474538409d8872052a01ac0270082006406d803914d200445198a79090a29d4045895b115229b421c86af006901163b38045107d00e6001867d002200e404e82d30116026a04ec0110072211c0288163013a20ec18483a9101e001c1ff810c813b01440088039108e041c4228c3f01d100e605082a903be028433e8011115200e4045809c807300e421c8754813b004430781071b5617bc04e40a18142009c33e80510022053c6e881810316166c324853f0156044c0ec80c1020e08ea060c3ef0cfa04fc56484c31371) (ReplayFast.packedGroup 6 0xcdc2684023803e01ac00e801b001e004400c8a6d0322066c399853f14d2055c5e680f68043007400d800f003e00840018a79004601ac0a48c0d02ba00044738c3f0a660c446178a77054616641f5841b0c562362011c01f001e006c010800314f20044539801d02ce00044738c3f185e29dc5af816301f600b40144021803e003c00d80110046008421e803314da29cc2f887331d6231cc534403397c6003a011c01b0026003c00888230cfa3ce46c48007016a2014036809b0012203a010c021003e06a4010801b00463b5453480650cf9008e00e801b001e008c534867d02c636245af800702ba30bc47f4023801e008c084867c804705f45c9800f003a2f4401e82bb012900860078021004609dc0a740238036003c76a8a690d961bdc33e4021803e09f415487b10042006c007801114f23ac42428a75005a0382010c01d003e003c33e8d89000e057429980e6803b006c007801f00222a5452c80030cfa20a4003810911e626ac54581f505522a3c03681ab13e5006e08a800d0036008c00e800901de27ca00ec00f003e003400d8a8b0032036c0088a95007e00740478a9b12c6111454b8021105206a43df80e10d510086007801f001a006406d808f1536045400088f300c2064c18884270b662a6200dc019001e036c008800d152a023c0194013801e007c008801b00d60084009800d011e2a54545803395363b5400b8a970fc601f44b1850d02fa076c0de860b19bd004e010801f003601ac0098a5914d23b5453a80411112010c07e893717a200ca021c01f00260104444802114d23b5400d8a59002229cc31c85dd17a22e4c04a40418042004c00782bb14d100ae00088228043007c0158013002229cc010801b14b20184036804700ce02b2015c01f003601ac0ec800d011e2a6c01587e3038a34dc0298828807f007c0068011152a0b941e3830911e63424128402b801e0034008801303da00b4112401b802a004c007801f00222964539801b0292208c01f803d14d2008406582a9115222243d88a6d1ad20ebc04889eb090a02ec53a88e7011600aa01fc01303d9006e009800f0036096c0f6401b802604441008d8d03a6007c00a801114e62f445348021111200242af4013801e19f409f801b002607940f38141028a00fc00f8003022a004400380cf00aa23fc4848ebd00761fc201fc01f0cfa003c00d80130282079409f81e7028a008c6c4815d0a660a8c0d3847f01d5006e33e800f0dee003c33e813f07de044400d840a807305746c440259daa007c2cc853f16c6066c14b8abf055220ea011c01f00222a54545803f1115007e012801f0046003c0088019065e010c01c867d027e3ce46c48007035a02d4034806d0012281201cc01900220372012c2af001e008c00c801f03ca079c0128abd00220064569867d027e05144498d8901d6001c0da80d50dca069a012c1410cf9007e00780230cfa0094009801b003d009609f83ef0815007e011800f0cfa04fc088401b8032047a009c04d0cf9003e00c800f151a0044007801915a6003c0118019001e004c56884791daa006456a867d00962b6424281fd0a1a078c3028c951785004e00780110032006c00f802515a62af45688039148a004c0eb8630807300640088ad308f2001c06a8191007235a45668d9b1b5900e600380d500322b6431e8009011619dc56a84850489009600d800f002200645698abd11262b440b582ed017e30a41a686270c520d24058853f159a3a246b483af0ced007e007802280370abc007c0250036010401c801b00aa007c012800f00220064027401b804a00e400f800f00362f44028401b804a00e4009801f001e004400d83f300a20fa4024843c80a3004400c88ff009f2b145618be9000607a200dc0250072004c00f800f0022006c76a86cb009e034a00dc039003e003c028801b0e2a0c246e883e70166166c1cf82e306961c5c14440518022024c47f804f83220c44072401b804a00e400980030036012606482868083012c33e4039800e0096012800f006b1ccc5344025801a007e00f806b004a00d476a804b0fc500d60088a95004a007c03580351daa005401c81fb0bfa1bfc1518371051208141f982f314d900e600f806b002a296400388f2806b009400f806b002a2a4c01a803911f6001c53240399526007c0358025002200d400a803914c6001c47c40399526007c0358025006a003c0be86051daa11e401c804108061354003890a808311e415182ab05120b8c681815d021e34940948cfd011100e623c817d0c16181408585e3002a016c26a80ed080604a4151866f0512016407e4035802a004401c8a63006a299201cc1fb02fa182c76a801100722ae455a8aab06220b641018abb106604f433740398216166c0088035076e26ca01ac163188e05f430283110bfa1bfc23c8155054612d4144840505c604a43498d02804b003c545401f9526003c080867d003e016c5458ed506aa020a00fc011003e009452d88e714c611e401a803914f21214286817d0bfa188c3058401093a056a01cc03909fd00d601a8a7900722564691857f0b0a2d8c0638f31045e29b201cc3d9009e29b201ac485186e01e41b88d2b12b100960978035090a1b84012801711e900d604c88fd015200e41888e8a804b12143708122803f1244008801f153a296c0478025012e)) (q (ReplayFast.packedGroup 5 0x19f4016800b0006001c00e801900120b4400783f30046007c0108039005100260128001004e005c33e800b000e007400c80090316082c037853f15b6044c7be8ae70d562ba2013c0250002005c33e800b000e007400c8009137e2714243818b041614fc4de81131efa270435589c2802f000c4028001000601bc41e400f800203cc16885e707e63d5400b4009800e002c00180190cfa00241f78d8902ba003c012801d004e00a400f4027826a009200ec0011195002600088cb004a000400481e7001e07941f980190cfa125c2bb807f004603643818139021e057400b8163114e154410980c5019a021414682e3005e1f7a00bc001004a020400f801d01be0afa004c009001f004c016400980020064168800f0416125c2bb80b700123df40908125002d008e07c867c803f00042f38ebb014d004e009867c800b00cc3358035000a00b200ec00101fd00160018001004a007c03f8bdf003a0014011813f0a5e179c01381e7006e044a011c001003e00740048007021a001401182b50bce18b4039878117820fcc6d58057055a057422386908047007c00e8009000e0434011852f039a04a4085802b01722d8c085800b00323dac0228f291075008e00f817d16e2042c00e80090056002c0188022805710e400580191ed60b5a010c00100c60b4200fc021003e00ac29781cd17ba04f43814031800200647b58d9302310086010800b003100860008021039a2f7460d8703001215da010c007004200c40be8b71000215dc0048858806300040798031000600042f3808103ea029c3be8576806300045744021804a0004001813f1b1214bc005800702ba00640108081006203ca010c00100160064001803d137e00040368021107a2ba4004803b112d00f609f852f00e20084004802b80de00aa01ac001097d00ce33580330cd60054659403380020054537402d8002125a015c877138608c44e24025800212da009c025002500a66f486410a65009618085fe80470004412402180021ab200fc009003b00042bb401b9966000453740198002083a00bc0750cf9004e1b380a50119004600b8cb2801f242c46187f1121a046c48340018036008400781010cfa051c007801d0036007c00881010cfa29cc0b3801311ce000400f801b001e040433e83091046089c01a40139722031a007c021003a004c007801f003201ac014802b00aa008c0018ee30226366c012804c8047008401580551ad2008a015c01f0042006c0088d69005500a6007801f0042006c00883eb1d7600a4015c00714e629b43998a6905ca14c40154029801e007c035802107d63aec00e801300aa008c089859916c6) (ReplayFast.packedGroup 1 0x400680248003006c33e8101000a19ac003801500061f440004007800e00060008015000629ba003c011000700b40098001004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24671 : (runProg 6 (evenMask 217) (s24671,get4 s24671 0) p24671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h55 h66 h67 h75 h85 h89 h104 h114 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24671 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z6766 u75 75),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u96 Z1440 96),(R Z7433 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2648,Z3758⟩,⟨⟨Z478,(R (R Z6948 u25 25) u89 89),Z478,Z478⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7597,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2888 u119 119) u128 128),Z4785⟩,⟨⟨Z883,(R (R Z7119 u25 25) u89 89),Z883,Z883⟩,⟨(R u104 Z1963 104),(R (R Z7731 u25 25) u89 89),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R Z3152 u121 121) u127 127),Z5202⟩,⟨⟨(R Z1144 u85 85),(R Z7294 u75 75),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2215,Z3491,Z5543⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z6806 u85 85),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7458,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2681,Z3800⟩,⟨⟨Z565,(R (R Z6991 u25 25) u89 89),Z565,Z565⟩,⟨(R Z1812 u97 97),(R Z7651 u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2971 u50 50),Z4921⟩,⟨⟨(R u67 Z970 67),Z7146,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z7777,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R (R Z3205 u110 110) u128 128),Z5296⟩,⟨⟨(R u32 Z1209 32),(R Z7323 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2300,Z3531,Z5766⟩⟩,⟨⟨⟨Z309,(R (R Z6834 u25 25) u89 89),Z309,Z309⟩,⟨(R u96 Z1558 96),(R Z7509 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2737,Z3842⟩,⟨⟨Z654,(R (R Z7056 u75 75) u85 85),Z654,Z654⟩,⟨(R u104 Z1863 104),(R (R Z7690 u25 25) u89 89),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R Z3020 u51 51),Z5032⟩,⟨⟨Z1024,(R Z7179 u75 75),Z1024,Z1024⟩,⟨(R Z2104 u33 33),Z7824,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3335,Z5361⟩,⟨⟨(R Z1330 u25 25),(R (R (R Z7347 u25 25) u75 75) u89 89),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u48 Z2359 48),Z3619,Z6045⟩⟩,⟨⟨⟨Z380,(R Z6885 u75 75),Z380,Z380⟩,⟨(R u96 Z1601 96),(R Z7572 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2786 u114 114),Z3878⟩,⟨⟨Z724,(R (R Z7084 u25 25) u89 89),Z724,Z724⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7709 u25 25) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R Z3103 u108 108) u128 128),Z5111⟩,⟨⟨Z1099,Z7226,Z1099,Z1099⟩,Z2170,Z3397,Z5433⟩,⟨⟨(R Z1383 u25 25),Z7402,(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R u48 (R Z2471 u40 40) 48),Z3665,(R (R Z6497 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z6774 u75 75),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1451 96),(R (R Z7437 u25 25) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2652 u50 50) u51 51),Z3763⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z6960 u25 25) u89 89),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7612,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u49 Z2904 49),Z4861⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7123 u25 25) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u55 Z1989 55),Z7745,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R (R Z3157 u121 121) u127 127),Z5228⟩,⟨⟨(R u55 Z1152 55),(R Z7300 u75 75),(R u55 Z1152 55),(R u55 Z1152 55)⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3500,Z5564⟩⟩,⟨⟨⟨Z262,(R (R (R Z6818 u25 25) u85 85) u89 89),Z262,Z262⟩,⟨(R u32 Z1521 32),Z7469,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u49 Z2688 49),Z3817⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),Z7017,(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨Z1822,(R Z7664 u85 85),Z1822,Z1822⟩,(R (R Z2993 u114 114) u121 121),Z4942⟩,⟨⟨Z989,Z7151,Z989,Z989⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7798,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R u55 Z3222 55),(R Z5312 u127 127)⟩,⟨⟨(R u32 Z1219 32),(R Z7331 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2315,Z3575,Z5784⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6840,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1572,(R (R Z7515 u25 25) u89 89),Z1572,Z1572⟩,(R Z2756 u50 50),Z3855⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7060 u75 75),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1874,(R (R Z7695 u25 25) u89 89),Z1874,Z1874⟩,Z3035,Z5059⟩,⟨⟨Z1031,Z7189,Z1031,Z1031⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7832,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3352,Z5390⟩,⟨⟨Z1350,(R (R (R Z7352 u25 25) u75 75) u89 89),Z1350,Z1350⟩,(R u48 Z2364 48),Z3635,(R (R Z6125 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z6893,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1635 32),(R (R Z7578 u25 25) u89 89),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u55 Z2796 55),Z3883⟩,⟨⟨Z747,Z7097,Z747,Z747⟩,⟨Z1932,(R (R Z7713 u25 25) u89 89),Z1932,Z1932⟩,Z3111,Z5132⟩,⟨⟨Z1104,(R Z7237 u85 85),Z1104,Z1104⟩,(R (R Z2183 u108 108) u110 110),Z3452,Z5437⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z7411 u85 85),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z3679,(R (R Z6720 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6784,Z158,Z158⟩,⟨(R u96 Z1458 96),(R (R Z7442 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2663,Z3769⟩,⟨⟨(R u9 Z516 9),(R (R Z6982 u25 25) u89 89),(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1770,(R (R (R Z7636 u25 25) u85 85) u89 89),Z1770,Z1770⟩,Z2946,(R Z4882 u127 127)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z7128,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u55 Z1996 55),Z7761,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3179,Z5251⟩,⟨⟨(R u55 Z1164 55),(R Z7306 u75 75),(R u55 Z1164 55),(R u55 Z1164 55)⟩,(R u48 Z2248 48),Z3506,Z5575⟩⟩,⟨⟨⟨Z293,(R Z6826 u85 85),Z293,Z293⟩,⟨(R u32 Z1531 32),Z7487,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u49 Z2698 49),Z3824⟩,⟨⟨Z618,Z7040,Z618,Z618⟩,⟨(R Z1843 u40 40),(R Z7672 u85 85),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R (R Z2997 u114 114) u121 121),Z4959⟩,⟨⟨Z999,Z7156,Z999,Z999⟩,⟨(R u9 Z2087 9),Z7805,(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R u48 (R u32 Z3280 32) 48),Z5331⟩,⟨⟨(R u96 Z1238 96),(R (R Z7337 u75 75) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2340,Z3593,Z5817⟩⟩,⟨⟨⟨Z346,Z6856,Z346,Z346⟩,⟨(R u32 Z1576 32),(R (R Z7520 u25 25) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2768,Z3868⟩,⟨⟨Z694,(R (R Z7071 u25 25) u89 89),Z694,Z694⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7699 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R (R Z3051 u121 121) u127 127),Z5067⟩,⟨⟨Z1039,Z7196,Z1039,Z1039⟩,Z2145,Z3375,(R Z5402 u127 127)⟩,⟨⟨(R Z1355 u89 89),(R Z7372 u75 75),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2406 48),Z3644,Z6293⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z6906 u25 25) u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1644 96),(R (R Z7582 u25 25) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u55 (R Z2809 u51 51) 55),Z4743⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z7105,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R Z1950 u40 40),(R (R Z7718 u25 25) u89 89),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3118,Z5170⟩,⟨⟨Z1121,(R (R Z7241 u25 25) u89 89),Z1121,Z1121⟩,Z2189,Z3458,Z5441⟩,⟨⟨(R (R Z1412 u75 75) u89 89),Z7422,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u113 Z2615 113),Z3713,(R (R Z6737 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6791,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1502,Z7451,Z1502,Z1502⟩,(R Z2676 u114 114),Z3793⟩,⟨⟨(R u9 Z524 9),(R (R Z6986 u25 25) u89 89),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7641 u25 25) u85 85) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2962,Z4899⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7138,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7768,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3189,Z5285⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7313 u75 75),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2259 48),Z3519,Z5685⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6830 u25 25) u89 89),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),(R (R (R Z7501 u25 25) u85 85) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2713 113),Z3830⟩,⟨⟨Z628,Z7045,Z628,Z628⟩,⟨(R u104 Z1850 104),(R Z7685 u85 85),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3011,Z4998⟩,⟨⟨Z1016,(R Z7173 u75 75),Z1016,Z1016⟩,⟨Z2095,Z7811,Z2095,Z2095⟩,Z3320,(R Z5339 u127 127)⟩,⟨⟨Z1307,(R (R (R Z7343 u25 25) u75 75) u89 89),Z1307,Z1307⟩,(R (R Z2344 u110 110) u111 111),Z3614,Z5858⟩⟩,⟨⟨⟨(R Z375 u40 40),Z6863,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 Z1581 32),(R (R (R Z7567 u25 25) u85 85) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2781 u114 114),Z3874⟩,⟨⟨Z703,Z7079,Z703,Z703⟩,⟨(R Z1918 u97 97),(R (R Z7704 u25 25) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3080,(R Z5087 u127 127)⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7215 u85 85),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2156,Z3385,(R Z5417 u127 127)⟩,⟨⟨Z1360,(R Z7387 u75 75),Z1360,Z1360⟩,(R u48 Z2410 48),Z3658,Z6315⟩⟩,⟨⟨⟨(R u9 Z469 9),(R Z6924 u75 75),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1652 96),(R (R Z7587 u25 25) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u55 Z2841 55),Z4760⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7113 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1956,(R (R Z7724 u25 25) u89 89),Z1956,Z1956⟩,Z3130,Z5181⟩,⟨⟨Z1139,(R (R Z7246 u25 25) u89 89),Z1139,Z1139⟩,Z2204,Z3465,Z5513⟩,⟨⟨(R u32 Z1420 32),(R Z7428 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2628,Z3733,Z6742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z6767 u75 75) u85 85),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u96 Z1444 96),(R (R Z7434 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2649 u50 50) u51 51),Z3759⟩,⟨⟨Z501,Z6951,Z501,Z501⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7598,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u49 Z2895 49),Z4800⟩,⟨⟨Z894,(R (R Z7120 u25 25) u89 89),Z894,Z894⟩,⟨(R u104 Z1966 104),(R (R Z7732 u25 25) u89 89),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z3153 u121 121) u127 127),Z5206⟩,⟨⟨(R Z1145 u85 85),(R (R Z7295 u75 75) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2229,Z3495,Z5549⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R Z6807 u25 25) u89 89),(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7460,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u55 (R u49 Z2682 49) 55),Z3810⟩,⟨⟨Z567,Z7001,Z567,Z567⟩,⟨Z1818,(R Z7660 u85 85),Z1818,Z1818⟩,Z2984,Z4923⟩,⟨⟨Z971,Z7147,Z971,Z971⟩,⟨(R u112 (R u104 Z2070 104) 112),Z7779,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R Z3206 u128 128),Z5299⟩,⟨⟨(R u32 Z1215 32),(R Z7325 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2306,Z3533,Z5770⟩⟩,⟨⟨⟨Z310,(R (R Z6836 u25 25) u89 89),Z310,Z310⟩,⟨(R u96 Z1559 96),(R (R Z7512 u25 25) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2750,Z3847⟩,⟨⟨Z660,(R (R (R Z7057 u25 25) u75 75) u89 89),Z660,Z660⟩,⟨(R Z1868 u108 108),(R (R Z7691 u25 25) u89 89),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3023 u51 51),Z5043⟩,⟨⟨Z1028,(R Z7180 u75 75),Z1028,Z1028⟩,⟨Z2110,Z7826,Z2110,Z2110⟩,Z3337,(R Z5362 u127 127)⟩,⟨⟨Z1347,(R (R (R Z7348 u25 25) u75 75) u89 89),Z1347,Z1347⟩,(R u48 Z2360 48),Z3620,(R (R Z6057 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u104 Z383 104),(R Z6889 u85 85),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u96 Z1603 96),(R Z7573 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u55 Z2789 55),Z3880⟩,⟨⟨Z735,Z7086,Z735,Z735⟩,⟨Z1924,(R (R Z7710 u25 25) u89 89),Z1924,Z1924⟩,(R (R Z3104 u108 108) u128 128),Z5113⟩,⟨⟨Z1100,(R (R (R Z7227 u25 25) u85 85) u89 89),Z1100,Z1100⟩,Z2171,Z3399,Z5434⟩,⟨⟨Z1385,Z7404,Z1385,Z1385⟩,(R u49 Z2499 49),Z3668,(R (R Z6499 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z6778 u75 75),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1452 96),(R (R Z7438 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2659,Z3764⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R Z6971 u25 25) u85 85) u89 89),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z7633 u25 25) u85 85) u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u49 Z2907 49),Z4866⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R (R Z7125 u25 25) u89 89),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1990,Z7747,Z1990,Z1990⟩,Z3158,Z5233⟩,⟨⟨Z1160,(R Z7301 u75 75),Z1160,Z1160⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z3501,Z5568⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z6819 u85 85),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1522 32),Z7478,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u55 (R u49 Z2692 49) 55),Z3820⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z7021,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨Z1828,(R Z7665 u85 85),Z1828,Z1828⟩,(R (R Z2994 u114 114) u121 121),Z4946⟩,⟨⟨Z990,Z7152,Z990,Z990⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7801,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u55 Z3229 55),Z5314⟩,⟨⟨(R u32 Z1221 32),(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2318,Z3579,Z5792⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6848,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1573 32),(R (R Z7516 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2757 u50 50),Z3861⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7061 u75 75),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1892 u33 33),(R (R Z7696 u25 25) u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R (R Z3046 u121 121) u127 127),Z5061⟩,⟨⟨Z1036,(R (R Z7191 u25 25) u89 89),Z1036,Z1036⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7847,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3357,Z5391⟩,⟨⟨Z1351,(R Z7365 u75 75),Z1351,Z1351⟩,(R u48 Z2403 48),Z3639,(R (R Z6127 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z6895,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1640 32),(R (R Z7579 u25 25) u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u55 Z2797 55),Z3885⟩,⟨⟨Z748,Z7098,Z748,Z748⟩,⟨Z1934,(R (R Z7715 u25 25) u89 89),Z1934,Z1934⟩,Z3112,Z5134⟩,⟨⟨Z1105,(R (R Z7238 u25 25) u89 89),Z1105,Z1105⟩,(R (R Z2184 u108 108) u110 110),Z3454,Z5438⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R Z7412 u25 25) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u113 Z2603 113),Z3703,Z6723⟩⟩⟩,⟨⟨⟨⟨Z159,Z6786,Z159,Z159⟩,⟨Z1466,(R (R Z7443 u25 25) u89 89),Z1466,Z1466⟩,Z2672,Z3771⟩,⟨⟨Z518,(R (R Z6983 u25 25) u89 89),Z518,Z518⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z7637 u25 25) u85 85) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2950,Z4885⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z7129,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u104 Z2004 104),Z7762,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3181,Z5256⟩,⟨⟨(R u55 Z1167 55),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u48 Z2253 48),Z3510,Z5582⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6827 u85 85),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),(R (R Z7490 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u49 Z2699 49),Z3825⟩,⟨⟨(R u9 Z619 9),(R Z7041 u85 85),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u104 Z1845 104),(R Z7675 u85 85),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2999,Z4971⟩,⟨⟨Z1005,Z7157,Z1005,Z1005⟩,⟨Z2089,Z7806,Z2089,Z2089⟩,(R u48 (R u32 Z3283 32) 48),Z5332⟩,⟨⟨(R u96 Z1241 96),(R (R Z7338 u75 75) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2341,Z3594,Z5833⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6857,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1577 32),(R (R Z7521 u25 25) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2769,Z3869⟩,⟨⟨Z695,Z7073,Z695,Z695⟩,⟨Z1899,(R (R Z7700 u25 25) u89 89),Z1899,Z1899⟩,Z3052,(R Z5072 u127 127)⟩,⟨⟨Z1040,Z7199,Z1040,Z1040⟩,Z2146,Z3378,Z5404⟩,⟨⟨(R Z1356 u89 89),(R Z7375 u75 75),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u48 Z2407 48),Z3645,(R (R Z6305 u25 25) u89 89)⟩⟩,⟨⟨⟨Z459,(R Z6919 u75 75),Z459,Z459⟩,⟨(R u96 Z1645 96),(R (R Z7583 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u55 (R Z2810 u51 51) 55),Z4744⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z7107 u25 25) u85 85) u89 89),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨(R u104 Z1951 104),(R (R Z7720 u25 25) u89 89),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3121,Z5172⟩,⟨⟨Z1133,(R (R Z7242 u25 25) u89 89),Z1133,Z1133⟩,Z2192,Z3460,(R Z5442 u127 127)⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7423 u25 25) u85 85) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2616 113),Z3715,Z6738⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6792,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1508,Z7454,Z1508,Z1508⟩,(R Z2677 u114 114),Z3794⟩,⟨⟨(R u9 Z525 9),(R (R Z6987 u25 25) u89 89),(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7642 u25 25) u85 85) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2967 u50 50),Z4904⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7139,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7770,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3191,Z5286⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z7320 u75 75) u85 85),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u48 Z2260 48),Z3521,Z5689⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6831 u25 25) u89 89),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1549 96),(R Z7504 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2724 113),Z3831⟩,⟨⟨(R u9 Z630 9),(R Z7053 u75 75),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u104 Z1856 104),(R Z7687 u85 85),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3012,Z5014⟩,⟨⟨Z1017,(R Z7175 u75 75),Z1017,Z1017⟩,⟨(R u9 Z2096 9),Z7815,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3322,Z5353⟩,⟨⟨Z1325,(R (R (R Z7344 u25 25) u75 75) u89 89),Z1325,Z1325⟩,(R (R Z2345 u110 110) u111 111),Z3615,(R Z5862 u127 127)⟩⟩,⟨⟨⟨(R Z377 u40 40),Z6864,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1582 32),(R Z7568 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2782 u114 114),Z3875⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z7080,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7705 u25 25) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3087,Z5089⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7216 u25 25) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2158,Z3388,Z5418⟩,⟨⟨Z1369,(R Z7399 u85 85),Z1369,Z1369⟩,(R u48 Z2411 48),Z3660,Z6341⟩⟩,⟨⟨⟨Z471,(R Z6926 u75 75),Z471,Z471⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7588,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z2866 u40 40),Z4761⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7116 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1957,(R (R Z7725 u25 25) u89 89),Z1957,Z1957⟩,Z3139,(R Z5189 u127 127)⟩,⟨⟨Z1140,(R (R Z7247 u25 25) u89 89),Z1140,Z1140⟩,Z2205,Z3467,Z5530⟩,⟨⟨(R u32 Z1424 32),(R Z7429 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2645,Z3735,Z6749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u96 Z1446 96),(R (R Z7435 u25 25) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2650 u50 50) u51 51),Z3760⟩,⟨⟨Z504,Z6952,Z504,Z504⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7599,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u49 Z2898 49),Z4819⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7121 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1969,Z7742,Z1969,Z1969⟩,(R (R Z3154 u121 121) u127 127),Z5209⟩,⟨⟨(R Z1146 u85 85),(R (R (R Z7296 u25 25) u75 75) u89 89),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R (R Z2236 u108 108) u111 111),Z3496,Z5559⟩⟩,⟨⟨⟨Z187,Z6809,Z187,Z187⟩,⟨Z1519,Z7467,Z1519,Z1519⟩,(R u49 Z2686 49),Z3813⟩,⟨⟨Z588,Z7008,Z588,Z588⟩,⟨Z1820,(R Z7661 u85 85),Z1820,Z1820⟩,Z2988,Z4929⟩,⟨⟨(R u67 Z982 67),Z7149,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7781,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R (R Z3207 u110 110) u128 128),Z5301⟩,⟨⟨(R u32 Z1216 32),(R Z7326 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2312,Z3566,Z5772⟩⟩,⟨⟨⟨Z320,(R (R Z6837 u25 25) u89 89),Z320,Z320⟩,⟨(R u96 Z1560 96),(R (R Z7513 u25 25) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2754,Z3852⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7058 u75 75),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1871,(R (R Z7692 u25 25) u89 89),Z1871,Z1871⟩,(R Z3025 u51 51),Z5052⟩,⟨⟨Z1029,(R Z7181 u75 75),Z1029,Z1029⟩,⟨(R (R Z2130 u97 97) u121 121),Z7830,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3339,Z5374⟩,⟨⟨Z1348,(R (R (R Z7350 u25 25) u75 75) u89 89),Z1348,Z1348⟩,(R u48 Z2361 48),Z3632,(R (R Z6059 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u104 Z392 104),(R (R Z6890 u25 25) u89 89),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1604 96),(R Z7576 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u55 Z2791 55),Z3881⟩,⟨⟨Z738,Z7087,Z738,Z738⟩,⟨Z1930,(R (R Z7711 u25 25) u89 89),Z1930,Z1930⟩,Z3105,Z5130⟩,⟨⟨Z1101,(R Z7231 u85 85),Z1101,Z1101⟩,Z2172,Z3434,Z5435⟩,⟨⟨Z1395,Z7406,Z1395,Z1395⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3670,Z6713⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),(R Z6781 u85 85),(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨(R u96 Z1456 96),(R (R Z7439 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2660,Z3765⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z6974 u85 85),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7634 u25 25) u85 85) u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u49 Z2910 49),Z4876⟩,⟨⟨Z920,(R (R Z7126 u25 25) u89 89),Z920,Z920⟩,⟨(R u55 Z1991 55),Z7757,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z3163,Z5248⟩,⟨⟨(R u55 Z1161 55),(R Z7302 u75 75),(R u55 Z1161 55),(R u55 Z1161 55)⟩,(R u48 Z2243 48),Z3503,Z5570⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6821 u85 85),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1523 32),Z7481,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u55 (R u49 Z2693 49) 55),Z3821⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z7022,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1834,(R Z7666 u85 85),Z1834,Z1834⟩,(R Z2995 u121 121),Z4950⟩,⟨⟨Z992,Z7153,Z992,Z992⟩,⟨(R u104 Z2079 104),Z7802,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3234,Z5320⟩,⟨⟨(R u96 Z1229 96),(R (R Z7335 u75 75) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2338,Z3589,Z5793⟩⟩,⟨⟨⟨(R u67 Z331 67),Z6849,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1574 32),(R (R Z7517 u25 25) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2759 u50 50),Z3863⟩,⟨⟨Z671,(R Z7063 u75 75),Z671,Z671⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7697 u25 25) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R Z3047 u121 121) u127 127),Z5065⟩,⟨⟨Z1037,Z7192,Z1037,Z1037⟩,⟨Z2136,Z7852,Z2136,Z2136⟩,Z3359,Z5395⟩,⟨⟨Z1353,(R Z7370 u75 75),Z1353,Z1353⟩,(R u48 Z2404 48),Z3641,Z6177⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z6896,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1642 32),(R (R Z7580 u25 25) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u55 Z2807 55),Z4734⟩,⟨⟨Z749,Z7099,Z749,Z749⟩,⟨Z1943,(R (R Z7716 u25 25) u89 89),Z1943,Z1943⟩,Z3115,Z5166⟩,⟨⟨Z1114,(R (R Z7239 u25 25) u89 89),Z1114,Z1114⟩,(R (R Z2185 u108 108) u110 110),Z3455,Z5439⟩,⟨⟨(R (R Z1410 u75 75) u89 89),Z7416,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u113 Z2604 113),Z3704,Z6724⟩⟩⟩,⟨⟨⟨⟨Z160,Z6787,Z160,Z160⟩,⟨Z1486,Z7444,Z1486,Z1486⟩,Z2674,Z3773⟩,⟨⟨Z519,(R (R Z6984 u25 25) u89 89),Z519,Z519⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7638 u25 25) u85 85) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2952,Z4887⟩,⟨⟨Z936,Z7130,Z936,Z936⟩,⟨(R u104 Z2007 104),Z7766,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3182,Z5271⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7310 u75 75),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2254 48),Z3515,Z5666⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6828 u85 85),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),Z7491,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2700 49),Z3827⟩,⟨⟨Z621,(R (R Z7042 u25 25) u89 89),Z621,Z621⟩,⟨Z1847,(R Z7680 u85 85),Z1847,Z1847⟩,Z3005,Z4975⟩,⟨⟨Z1014,Z7162,Z1014,Z1014⟩,⟨(R u9 Z2090 9),Z7807,(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R u48 (R u32 Z3284 32) 48),Z5333⟩,⟨⟨(R u96 Z1242 96),(R (R Z7340 u75 75) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2342 u110 110) u111 111),Z3595,Z5841⟩⟩,⟨⟨⟨Z353,Z6858,Z353,Z353⟩,⟨(R u32 Z1578 32),Z7522,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2776,Z3870⟩,⟨⟨Z697,Z7074,Z697,Z697⟩,⟨Z1905,(R (R Z7702 u25 25) u89 89),Z1905,Z1905⟩,Z3054,Z5074⟩,⟨⟨Z1041,(R (R Z7204 u25 25) u89 89),Z1041,Z1041⟩,Z2150,Z3380,Z5406⟩,⟨⟨(R Z1357 u89 89),(R Z7376 u75 75),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u48 Z2408 48),Z3649,(R (R Z6307 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u9 Z465 9),(R (R Z6920 u75 75) u85 85),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1648 96),(R (R Z7585 u25 25) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u55 (R Z2813 u51 51) 55),Z4751⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7108 u85 85),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u104 Z1953 104),(R (R Z7721 u25 25) u89 89),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3124,(R Z5177 u127 127)⟩,⟨⟨Z1134,(R (R Z7243 u25 25) u89 89),Z1134,Z1134⟩,Z2201,Z3462,(R Z5480 u127 127)⟩,⟨⟨(R u32 Z1418 32),(R Z7425 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2617 113),Z3719,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R (R Z6795 u25 25) u89 89),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7455,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R Z2678 u114 114),Z3795⟩,⟨⟨(R u9 Z528 9),(R (R Z6989 u25 25) u89 89),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1799,(R Z7647 u85 85),Z1799,Z1799⟩,(R Z2968 u50 50),Z4909⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7143,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7773,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3193,Z5290⟩,⟨⟨Z1201,(R (R (R Z7321 u25 25) u75 75) u89 89),Z1201,Z1201⟩,(R u48 Z2261 48),Z3524,Z5691⟩⟩,⟨⟨⟨Z300,(R (R Z6832 u25 25) u89 89),Z300,Z300⟩,⟨(R u96 Z1556 96),(R Z7506 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2731 u85 85) u119 119),Z3832⟩,⟨⟨(R u9 Z631 9),(R Z7054 u75 75),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u104 Z1857 104),(R (R Z7688 u25 25) u89 89),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3015,Z5019⟩,⟨⟨Z1018,(R (R Z7176 u75 75) u85 85),Z1018,Z1018⟩,⟨(R u9 Z2099 9),Z7817,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3326,Z5356⟩,⟨⟨Z1327,(R (R (R Z7345 u25 25) u75 75) u89 89),Z1327,Z1327⟩,(R u48 Z2350 48),Z3617,(R (R Z5985 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z378 u40 40),Z6866,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u96 Z1599 96),(R Z7569 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2783 u114 114),Z3876⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z7081,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7706 u25 25) u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R (R Z3099 u108 108) u128 128),Z5107⟩,⟨⟨Z1095,Z7218,Z1095,Z1095⟩,Z2159,Z3390,Z5431⟩,⟨⟨Z1378,(R (R Z7400 u25 25) u89 89),Z1378,Z1378⟩,(R u48 Z2466 48),Z3661,Z6343⟩⟩,⟨⟨⟨Z472,(R Z6927 u75 75),Z472,Z472⟩,⟨Z1712,Z7591,Z1712,Z1712⟩,(R u104 Z2878 104),Z4764⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7117 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1960,(R (R Z7726 u25 25) u89 89),Z1960,Z1960⟩,Z3141,(R Z5192 u127 127)⟩,⟨⟨(R Z1142 u85 85),Z7265,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2209,Z3488,(R Z5531 u127 127)⟩,⟨⟨(R u32 Z1425 32),(R Z7431 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2646,Z3741,(R (R Z6753 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z6771 u75 75),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1450 96),(R (R Z7436 u25 25) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2651 u50 50) u51 51),Z3762⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6959 u85 85),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7610,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u49 Z2901 49),Z4824⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7122 u25 25) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1977,Z7743,Z1977,Z1977⟩,(R Z3156 u121 121),Z5224⟩,⟨⟨Z1148,(R Z7298 u75 75),Z1148,Z1148⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3498,Z5563⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6811,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1520 32),Z7468,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u49 Z2687 49),Z3816⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z7011,(R (R Z612 u75 75) u80 80),(R (R Z612 u75 75) u80 80)⟩,⟨Z1821,(R Z7662 u85 85),Z1821,Z1821⟩,Z2991,Z4940⟩,⟨⟨(R Z984 u81 81),Z7150,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z7790,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R (R Z3208 u110 110) u128 128),(R Z5302 u127 127)⟩,⟨⟨(R u32 Z1218 32),(R Z7330 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2313,Z3569,Z5777⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6838 u25 25) u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1561 96),(R (R Z7514 u25 25) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2755 u50 50),Z3854⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7059 u75 75),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1873,(R (R Z7694 u25 25) u89 89),Z1873,Z1873⟩,Z3033,(R Z5056 u127 127)⟩,⟨⟨Z1030,Z7188,Z1030,Z1030⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7831,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3351,Z5382⟩,⟨⟨Z1349,(R (R (R Z7351 u25 25) u75 75) u89 89),Z1349,Z1349⟩,(R u48 Z2363 48),Z3633,Z6063⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),Z6892,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1606 96),(R Z7577 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u55 Z2795 55),Z3882⟩,⟨⟨Z739,(R (R Z7096 u25 25) u89 89),Z739,Z739⟩,⟨Z1931,(R (R Z7712 u25 25) u89 89),Z1931,Z1931⟩,Z3106,Z5131⟩,⟨⟨Z1102,(R Z7235 u85 85),Z1102,Z1102⟩,Z2182,Z3451,Z5436⟩,⟨⟨Z1404,Z7409,Z1404,Z1404⟩,(R u113 Z2511 113),Z3675,(R Z6715 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6782 u25 25) u89 89),Z141,Z141⟩,⟨(R u96 Z1457 96),(R (R Z7441 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2662,Z3767⟩,⟨⟨(R u9 Z515 9),(R Z6975 u85 85),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1765,(R (R (R Z7635 u25 25) u85 85) u89 89),Z1765,Z1765⟩,(R Z2916 u25 25),Z4881⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7127 u25 25) u89 89),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u55 Z1993 55),Z7758,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3176,Z5250⟩,⟨⟨(R u55 Z1163 55),(R Z7304 u75 75),(R u55 Z1163 55),(R u55 Z1163 55)⟩,(R u48 Z2247 48),Z3505,(R Z5571 u127 127)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6823 u85 85),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1530 32),Z7486,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u55 (R u49 Z2694 49) 55),Z3823⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7038,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1840 u40 40),(R Z7668 u85 85),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R (R Z2996 u114 114) u121 121),Z4953⟩,⟨⟨Z993,Z7155,Z993,Z993⟩,⟨Z2083,Z7803,Z2083,Z2083⟩,(R u48 (R u32 Z3274 32) 48),Z5328⟩,⟨⟨(R u96 Z1232 96),(R (R Z7336 u75 75) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2339,Z3591,Z5794⟩⟩,⟨⟨⟨(R u67 Z344 67),Z6851,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1575 32),(R (R Z7519 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2764,Z3866⟩,⟨⟨Z676,(R Z7066 u75 75),Z676,Z676⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7698 u25 25) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z3049 u121 121),Z5066⟩,⟨⟨Z1038,Z7193,Z1038,Z1038⟩,Z2144,Z3372,(R Z5396 u127 127)⟩,⟨⟨(R Z1354 u89 89),(R Z7371 u75 75),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2405 48),Z3642,(R Z6257 u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),Z6900,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1643 96),(R (R Z7581 u25 25) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u55 (R Z2808 u51 51) 55),Z4737⟩,⟨⟨Z764,Z7100,Z764,Z764⟩,⟨(R Z1946 u40 40),(R (R Z7717 u25 25) u89 89),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3117,Z5168⟩,⟨⟨Z1119,(R (R Z7240 u25 25) u89 89),Z1119,Z1119⟩,(R (R Z2188 u108 108) u110 110),Z3456,Z5440⟩,⟨⟨(R Z1411 u75 75),Z7421,(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u113 Z2605 113),Z3710,Z6730⟩⟩⟩,⟨⟨⟨⟨Z161,Z6790,Z161,Z161⟩,⟨(R Z1489 u25 25),Z7447,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R Z2675 u114 114),Z3774⟩,⟨⟨Z522,(R (R Z6985 u25 25) u89 89),Z522,Z522⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7640 u25 25) u85 85) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2956,(R Z4888 u127 127)⟩,⟨⟨Z941,Z7132,Z941,Z941⟩,⟨(R (R Z2029 u111 111) u119 119),Z7767,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3184,Z5275⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z7311 u75 75),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u48 Z2255 48),Z3517,Z5684⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6829 u25 25) u89 89),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),Z7492,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2712 113),Z3829⟩,⟨⟨(R u9 Z624 9),Z7044,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1848,(R Z7681 u85 85),Z1848,Z1848⟩,Z3006,Z4994⟩,⟨⟨Z1015,Z7166,Z1015,Z1015⟩,⟨(R u9 Z2093 9),Z7810,(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3318,Z5338⟩,⟨⟨(R u96 Z1245 96),(R (R Z7342 u75 75) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R Z2343 u110 110) u111 111),Z3613,Z5848⟩⟩,⟨⟨⟨Z354,Z6862,Z354,Z354⟩,⟨(R u32 Z1579 32),Z7547,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2780,Z3873⟩,⟨⟨Z702,Z7076,Z702,Z702⟩,⟨Z1911,(R (R Z7703 u25 25) u89 89),Z1911,Z1911⟩,Z3073,Z5076⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z7206,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2153,Z3384,(R Z5407 u127 127)⟩,⟨⟨(R Z1358 u89 89),(R Z7383 u75 75),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u48 Z2409 48),Z3651,Z6313⟩⟩,⟨⟨⟨(R u9 Z466 9),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1649 96),(R (R Z7586 u25 25) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2840,Z4754⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R Z7111 u85 85),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨(R u104 Z1954 104),(R (R Z7722 u25 25) u89 89),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3126,Z5179⟩,⟨⟨Z1138,(R (R Z7245 u25 25) u89 89),Z1138,Z1138⟩,Z2203,Z3463,(R Z5502 u127 127)⟩,⟨⟨(R u32 Z1419 32),(R Z7427 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2626 u119 119),Z3724,Z6740⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z6799,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7456,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R Z2680 u114 114),Z3799⟩,⟨⟨Z531,(R (R Z6990 u25 25) u89 89),Z531,Z531⟩,⟨Z1808,(R Z7649 u85 85),Z1808,Z1808⟩,(R Z2970 u50 50),Z4915⟩,⟨⟨Z967,Z7145,Z967,Z967⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7774,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3202,Z5292⟩,⟨⟨(R u32 Z1206 32),(R Z7322 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2295,Z3525,(R Z5707 u127 127)⟩⟩,⟨⟨⟨Z308,(R (R Z6833 u25 25) u89 89),Z308,Z308⟩,⟨(R u96 Z1557 96),(R Z7507 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2734,Z3839⟩,⟨⟨(R u9 Z637 9),(R Z7055 u75 75),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1860,(R (R Z7689 u25 25) u89 89),Z1860,Z1860⟩,Z3018,Z5030⟩,⟨⟨Z1019,(R (R (R Z7177 u25 25) u75 75) u89 89),Z1019,Z1019⟩,⟨(R u9 Z2102 9),Z7818,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3328,Z5357⟩,⟨⟨(R Z1328 u25 25),(R (R (R Z7346 u25 25) u75 75) u89 89),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u48 Z2352 48),Z3618,(R (R Z5987 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z379 u40 40),Z6868,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u96 Z1600 96),(R Z7571 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2785 u114 114),Z3877⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z7082,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7707 u25 25) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R (R Z3101 u108 108) u128 128),Z5109⟩,⟨⟨Z1096,Z7220,Z1096,Z1096⟩,Z2162,Z3395,Z5432⟩,⟨⟨Z1380,Z7401,Z1380,Z1380⟩,(R u48 Z2467 48),Z3663,Z6377⟩⟩,⟨⟨⟨Z475,(R (R Z6935 u25 25) u89 89),Z475,Z475⟩,⟨Z1723,Z7592,Z1723,Z1723⟩,(R u104 Z2885 104),Z4768⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7118 u25 25) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u104 Z1962 104),(R (R Z7730 u25 25) u89 89),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3151,Z5196⟩,⟨⟨(R Z1143 u85 85),(R Z7293 u75 75),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2214,Z3489,Z5536⟩,⟨⟨(R u32 Z1430 32),(R Z7432 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2647,Z3756,(R Z6764 u75 75)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24671 ok24671)
