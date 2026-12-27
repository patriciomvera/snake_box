import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s10236 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 9445732885817342951584) (lf 1107967979624366102) (lf 17314136068)) (node (lf 1315075283132653572) (lf 139105067180221) (lf 137447141605414) (lf 1315075283132653572)) (node (lf 138001394393267) (lf 3473785) (lf 138001394393267) (lf 138001394393267)) (node (lf 119861130461395) (lf 2550431756) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 1122313) (lf 581671) (lf 134148203528228) (lf 1122313)) (node (lf 163831125229611) (lf 3211529) (lf 1062964968028782634) (lf 163831125229611)) (node (lf 1459212463588810756) (lf 9150539916047970631720) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 121510330671253) (lf 97859890659340) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 9346855575561) (lf 9298240007367613317292) (lf 97859890659366) (lf 9346855575561)) (node (lf 168229171789875) (lf 3309867) (lf 1098986069003403332) (lf 168229171789875)) (node (lf 99135754527527676485877768) (lf 666607512983797768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14564384969) (lf 97859890626574) (lf 14564384969) (lf 14564384969))) (node (node (lf 7969822190145161576596) (lf 139104664330421) (lf 1107993268392067110) (lf 7969822190145161576596)) (node (lf 1098981675520925844) (lf 3162451) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 61028197556239) (lf 801715503818391560) (lf 61028197556239) (lf 61028197556239)) (node (lf 14832853149) (lf 81366410887188) (lf 14832853149) (lf 14832853149)))) (node (node (node (lf 4630585349) (lf 16242262244) (lf 82470351716374) (lf 4630585349)) (node (lf 3691323431) (lf 1056893) (lf 137447141654566) (lf 3691323431)) (node (lf 12685058221) (lf 3375485) (lf 12685058221) (lf 12685058221)) (node (lf 1744981) (lf 7382269964) (lf 1744981) (lf 1744981))) (node (node (lf 109962438246537) (lf 66528037642313) (lf 7382319140) (lf 109962438246537)) (node (lf 59926403915789) (lf 3178773) (lf 137447141605418) (lf 59926403915789)) (node (lf 116561924391109) (lf 8855355984270085161004) (lf 116561924391109) (lf 116561924391109)) (node (lf 9003002018649834291348) (lf 97863514603532) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 1220629) (lf 140753663295664) (lf 6979665958) (lf 1220629)) (node (lf 133053122248883) (lf 3350935) (lf 129749620686922) (lf 133053122248883)) (node (lf 114912455614601) (lf 801715503818178568) (lf 114912455614601) (lf 114912455614601)) (node (lf 14564270233) (lf 129749620146190) (lf 14564270233) (lf 14564270233))) (node (node (lf 1794235) (lf 113643749955258445145505848) (lf 108859033698342) (lf 1794235)) (node (lf 135801968418967) (lf 3342675) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027448525) (lf 74774172975112) (lf 14027448525) (lf 14027448525)) (node (lf 14967070927) (lf 882786895388786708) (lf 14967070927) (lf 14967070927)))) (node (node (node (lf 2483200005) (lf 909417) (lf 2818883620) (lf 2483200005)) (node (lf 1384489) (lf 2105593) (lf 107759119401002) (lf 1384489)) (node (lf 12819292319) (lf 3383707) (lf 12819292319) (lf 12819292319)) (node (lf 64327135158293) (lf 97859890626572) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 42333143965709) (lf 16846266603) (lf 107759522054180) (lf 42333143965709)) (node (lf 61026049810471) (lf 3227941) (lf 97863917453362) (lf 61026049810471)) (node (lf 1630279) (lf 9150666041026793046100) (lf 1630279) (lf 1630279)) (node (lf 122609976631495) (lf 6979928076) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 116558702772373) (lf 16443662515) (lf 135247849406502) (lf 116558702772373)) (node (lf 31339638579237) (lf 3293509) (lf 1108000964973756498) (lf 31339638579237)) (node (lf 181425459019851) (lf 74769206722568) (lf 181425459019851) (lf 181425459019851)) (node (lf 14832853203) (lf 6979665934) (lf 14832853203) (lf 14832853203))) (node (node (lf 14832345237) (lf 9372081034555501134010) (lf 1062964968028782630) (lf 14832345237)) (node (lf 12416639157) (lf 3178861) (lf 12416639157) (lf 12416639157)) (node (lf 14027432137) (lf 6979436556) (lf 14027432137) (lf 14027432137)) (node (lf 14967038111) (lf 81371242741780) (lf 14967038111) (lf 14967038111)))) (node (node (node (lf 1543577607) (lf 974959) (lf 115454224154660) (lf 1543577607)) (node (lf 89464347826477860678582280) (lf 3293443) (lf 1098987168514752554) (lf 89464347826477860678582280)) (node (lf 1548465) (lf 7822194192156302082076) (lf 1548465) (lf 1548465)) (node (lf 121510330785989) (lf 6979633164) (lf 121510330785989) (lf 121510330785989))) (node (node (lf 9887797121271134789636) (lf 132507057823949) (lf 7382827044) (lf 9887797121271134789636)) (node (lf 16174686353) (lf 3408169) (lf 1062947375977168946) (lf 16174686353)) (node (lf 14362935495) (lf 17247879206) (lf 14362935495) (lf 14362935495)) (node (lf 135804116066455) (lf 135247849914380) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 117659959279767) (lf 16846315731) (lf 945863679390810150) (lf 117659959279767)) (node (lf 64324987412501) (lf 3244363) (lf 135247849963624) (lf 64324987412501)) (node (lf 120960239378628) (lf 9076473698983914684424) (lf 120960239378628) (lf 120960239378628)) (node (lf 16846119123) (lf 134148204068878) (lf 16846119123) (lf 16846119123))) (node (node (lf 1319071) (lf 9372076526007534436538) (lf 129749620686886) (lf 1319071)) (node (lf 12416524441) (lf 3482023) (lf 12416524441) (lf 12416524441)) (node (lf 16174948497) (lf 801722100888010764) (lf 16174948497) (lf 16174948497)) (node (lf 1827033) (lf 945837291111530516) (lf 1827033) (lf 1827033))))) (node (node (node (node (lf 872488965) (lf 1925349) (lf 82466190966806) (lf 872488965)) (node (lf 1315079681179164676) (lf 9445872513900345131196) (lf 129749754937382) (lf 1315079681179164676)) (node (lf 138001528610995) (lf 3187075) (lf 138001528610995) (lf 138001528610995)) (node (lf 133055269994707) (lf 2818867212) (lf 133055269994707) (lf 133055269994707))) (node (node (lf 79791760605864921497911300) (lf 13208400242012188098598) (lf 135247849373732) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 3178765) (lf 1098993765584617514) (lf 24741897609229)) (node (lf 1459212463857246212) (lf 7527082324569524437036) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 9003002018649834406036) (lf 107756703268876) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 114910844559497) (lf 7584210991) (lf 107756703268902) (lf 114910844559497)) (node (lf 168229171806259) (lf 3326251) (lf 1062958370959196230) (lf 168229171806259)) (node (lf 114912455614661) (lf 675614712372756488) (lf 114912455614661) (lf 114912455614661)) (node (lf 14564384921) (lf 107756703236110) (lf 14564384921) (lf 14564384921))) (node (node (lf 7969822190145161576584) (lf 9298262528114529304756) (lf 945864778902454310) (lf 7969822190145161576584)) (node (lf 30239992635415) (lf 3227987) (lf 30239992635415) (lf 30239992635415)) (node (lf 122059751022790) (lf 882780298319020040) (lf 122059751022790) (lf 122059751022790)) (node (lf 14832804045) (lf 882786895388770324) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 1409392645) (lf 16443613413) (lf 82470754369558) (lf 1409392645)) (node (lf 2751782919) (lf 1056889) (lf 97863514603562) (lf 2751782919)) (node (lf 12685058205) (lf 3391869) (lf 12685058205) (lf 12685058205)) (node (lf 51132995625029) (lf 135247849357324) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 109962438312073) (lf 66528037642281) (lf 97863514603556) (lf 109962438312073)) (node (lf 15839133869) (lf 3490077) (lf 882803390882021426) (lf 15839133869)) (node (lf 125358017413317) (lf 9150503889449974857772) (lf 125358017413317) (lf 125358017413317)) (node (lf 1761367) (lf 97863917256716) (lf 1761367) (lf 1761367))) (node (node (lf 10182981059645284720644) (lf 16577896691) (lf 129749620178982) (lf 10182981059645284720644)) (node (lf 133053390684339) (lf 3178821) (lf 7382827082) (lf 133053390684339)) (node (lf 972891882211803272) (lf 882780298318807048) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1794139) (lf 7382286350) (lf 1794139) (lf 1794139))) (node (node (lf 119859250970780) (lf 1153058410180837560) (lf 6979928102) (lf 119859250970780)) (node (lf 1107989974287311026) (lf 3318163) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14027448521) (lf 74774173515784) (lf 14027448521) (lf 14027448521)) (node (lf 17114587355) (lf 891794094777745428) (lf 17114587355) (lf 17114587355)))) (node (node (node (lf 4630683653) (lf 974953) (lf 97859890626596) (lf 4630683653)) (node (lf 22542605918217) (lf 2105585) (lf 107759522054186) (lf 22542605918217)) (node (lf 17114325175) (lf 7822122127965194256400) (lf 17114325175) (lf 17114325175)) (node (lf 64327135043605) (lf 107756703236108) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 42334217707533) (lf 1941613) (lf 1107993268392067108) (lf 42334217707533)) (node (lf 61026049810447) (lf 3309861) (lf 1062947375842918450) (lf 61026049810447)) (node (lf 118211393167559) (lf 10805379110) (lf 118211393167559) (lf 118211393167559)) (node (lf 135804116164807) (lf 129749620686860) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 116560313417877) (lf 16846348531) (lf 882803388063301670) (lf 116560313417877)) (node (lf 33538661834789) (lf 3342661) (lf 1108000964973805650) (lf 33538661834789)) (node (lf 59928551710789) (lf 666607514057605128) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846135515) (lf 97863514603534) (lf 16846135515) (lf 16846135515))) (node (node (lf 14966579351) (lf 9372081034555501002938) (lf 115456103563302) (lf 14966579351)) (node (lf 12416639145) (lf 3309933) (lf 12416639145) (lf 12416639145)) (node (lf 16174948557) (lf 7382089740) (lf 16174948557) (lf 16174948557)) (node (lf 14966972575) (lf 1098959680723795988) (lf 14966972575) (lf 14966972575)))) (node (node (node (lf 1543626759) (lf 909383) (lf 6979633188) (lf 1543626759)) (node (lf 12349472937) (lf 3318163) (lf 6979928106) (lf 12349472937)) (node (lf 1613893) (lf 7822338307344378200092) (lf 1613893) (lf 1613893)) (node (lf 121510330785941) (lf 129749620146188) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 25839664226311) (lf 9298240007368016167084) (lf 134148204068900) (lf 25839664226311)) (node (lf 1466419) (lf 3162411) (lf 107759119450180) (lf 1466419)) (node (lf 14362984647) (lf 10805428328) (lf 14362984647) (lf 14362984647)) (node (lf 9076798002144061571222) (lf 107756703219726) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1253401) (lf 16846315699) (lf 107759119400998) (lf 1253401)) (node (lf 64324987297813) (lf 3260747) (lf 137447141654632) (lf 64324987297813)) (node (lf 129757137731789) (lf 882780298319003656) (lf 129757137731789) (lf 129757137731789)) (node (lf 8389369885) (lf 135247849914382) (lf 8389369885) (lf 8389369885))) (node (node (lf 1319065) (lf 2072701) (lf 7382827046) (lf 1319065)) (node (lf 16711622825) (lf 3309941) (lf 16711622825) (lf 16711622825)) (node (lf 185823237144659) (lf 882786895388639244) (lf 185823237144659) (lf 185823237144659)) (node (lf 1810649) (lf 1098959680723828756) (lf 1810649) (lf 1810649))))) (node (node (node (node (lf 1409359877) (lf 1990885) (lf 882787994900414486) (lf 1409359877)) (node (lf 1315079681447600132) (lf 9445872510601273245884) (lf 134148204118054) (lf 1315079681447600132)) (node (lf 16845856947) (lf 3219847) (lf 16845856947) (lf 16845856947)) (node (lf 133055538430163) (lf 107756703219724) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 92369178460297) (lf 7584161833) (lf 97859890659364) (lf 92369178460297)) (node (lf 59926403964965) (lf 3293453) (lf 7382827050) (lf 59926403964965)) (node (lf 117111747322053) (lf 7527172396562072010796) (lf 117111747322053) (lf 117111747322053)) (node (lf 9002984002601856041108) (lf 6979665932) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 114359947894920) (lf 7449731119) (lf 108856349114406) (lf 114359947894920)) (node (lf 102816619602099) (lf 3277107) (lf 108859033976902) (lf 102816619602099)) (node (lf 119310502125765) (lf 74769206706184) (lf 119310502125765) (lf 119310502125765)) (node (lf 14564368585) (lf 115454224154638) (lf 14564368585) (lf 14564368585))) (node (node (lf 7969822190145161560200) (lf 2023543) (lf 108858631045158) (lf 7969822190145161560200)) (node (lf 65424633258007) (lf 3277139) (lf 65424633258007) (lf 65424633258007)) (node (lf 14899871951) (lf 74773770321928) (lf 14899871951) (lf 14899871951)) (node (lf 16980353237) (lf 81371242725396) (lf 16980353237) (lf 16980353237)))) (node (node (node (lf 2483134469) (lf 15906676933) (lf 9076680872263355498518) (lf 2483134469)) (node (lf 3154436103) (lf 2105599) (lf 1062947375842476074) (lf 3154436103)) (node (lf 16980091061) (lf 3416479) (lf 16980091061) (lf 16980091061)) (node (lf 64327135158341) (lf 137447141048332) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 900812294652559497) (lf 62129453998121) (lf 97863917256740) (lf 900812294652559497)) (node (lf 15839232173) (lf 3178789) (lf 9076680887656518287410) (lf 15839232173)) (node (lf 125358554284229) (lf 8855392028460266979400) (lf 125358554284229) (lf 125358554284229)) (node (lf 47834326425623) (lf 107759119400972) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 117110136316053) (lf 16846332147) (lf 7382319142) (lf 117110136316053)) (node (lf 133053390700723) (lf 3227973) (lf 134148204068938) (lf 133053390700723)) (node (lf 181424653697099) (lf 74774172762120) (lf 181424653697099) (lf 181424653697099)) (node (lf 67626072694859) (lf 134148203528206) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 1286173) (lf 2056315) (lf 7382581286) (lf 1286173)) (node (lf 1107989974287310998) (lf 3514795) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16174948559) (lf 2416033804) (lf 16174948559) (lf 16174948559)) (node (lf 14967038159) (lf 945837291111497748) (lf 14967038159) (lf 14967038159)))) (node (node (node (lf 4630814725) (lf 860231) (lf 107756703236132) (lf 4630814725)) (node (lf 57727112241189) (lf 3162371) (lf 1098986069003108394) (lf 57727112241189)) (node (lf 17114325151) (lf 7822194185559232315408) (lf 17114325151) (lf 17114325151)) (node (lf 119311307530437) (lf 108856349081612) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 42334217805837) (lf 1639371844329504812) (lf 1126007667169984548) (lf 42334217805837)) (node (lf 7583703081) (lf 3326245) (lf 97863917699122) (lf 7583703081)) (node (lf 117661570236615) (lf 17247830054) (lf 117661570236615) (lf 117661570236615)) (node (lf 118211661586583) (lf 7382827020) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 118209782210711) (lf 16577880275) (lf 97863514603558) (lf 118209782210711)) (node (lf 29140480991253) (lf 3457353) (lf 129749754937448) (lf 29140480991253)) (node (lf 42336231399437) (lf 666607518621007880) (lf 42336231399437) (lf 42336231399437)) (node (lf 138003676356819) (lf 129749620686862) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 999903581619609750) (lf 9372081034554964132026) (lf 1098993765584617510) (lf 999903581619609750)) (node (lf 12416639129) (lf 3342701) (lf 12416639129) (lf 12416639129)) (node (lf 14027432081) (lf 81366276538380) (lf 14027432081) (lf 14027432081)) (node (lf 17114587295) (lf 1107966880112754708) (lf 17114587295) (lf 17114587295)))) (node (node (node (lf 2617368583) (lf 909351) (lf 129749620146212) (lf 2617368583)) (node (lf 163830319906859) (lf 3326211) (lf 7382581290) (lf 163830319906859)) (node (lf 1459212463857270853) (lf 7822320299542938452008) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 117112149942421) (lf 7382286348) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 43433863553039) (lf 9298240007368015970476) (lf 137447141605412) (lf 43433863553039)) (node (lf 32439284441139) (lf 3244331) (lf 1062957271447568452) (lf 32439284441139)) (node (lf 1646665) (lf 17247879272) (lf 1646665) (lf 1646665)) (node (lf 8120901705) (lf 6979616782) (lf 8120901705) (lf 8120901705))) (node (node (lf 84122774184073) (lf 16309182643) (lf 107759522054182) (lf 84122774184073)) (node (lf 101716973740181) (lf 3293515) (lf 101716973740181) (lf 101716973740181)) (node (lf 1695823) (lf 1107960283042971656) (lf 1695823) (lf 1695823)) (node (lf 14832853205) (lf 675621315348185108) (lf 14832853205) (lf 14832853205))) (node (node (lf 1319057) (lf 114852675792889672658288700) (lf 134148204068902) (lf 1319057)) (node (lf 1531963) (lf 3342709) (lf 1531963) (lf 1531963)) (node (lf 185823505580115) (lf 81370839941132) (lf 185823505580115) (lf 185823505580115)) (node (lf 1810641) (lf 81371243282452) (lf 1810641) (lf 1810641))))) (node (node (node (node (lf 2483101701) (lf 1990891) (lf 945838390623125526) (lf 2483101701)) (node (lf 3154452519) (lf 1153061708849987774) (lf 135247849963558) (lf 3154452519)) (node (lf 8389107741) (lf 3309947) (lf 8389107741) (lf 8389107741)) (node (lf 133055538446547) (lf 6979616780) (lf 133055538446547) (lf 133055538446547))) (node (node (lf 109961364504713) (lf 7047028777) (lf 107756703268900) (lf 109961364504713)) (node (lf 59926403964941) (lf 3326221) (lf 135247849914410) (lf 59926403964941)) (node (lf 1026937276964864197) (lf 7822338316140471222316) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9003002017000365523092) (lf 7382319116) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 114361021759633) (lf 140753663525072) (lf 115454224187430) (lf 114361021759633)) (node (lf 133602945179827) (lf 3309875) (lf 1098987168515031110) (lf 133602945179827)) (node (lf 110514274869385) (lf 74769340923912) (lf 110514274869385) (lf 110514274869385)) (node (lf 14564368537) (lf 6979633166) (lf 14564368537) (lf 14564368537))) (node (node (lf 1794207) (lf 140204310192311) (lf 1062958370958917670) (lf 1794207)) (node (lf 135802505322675) (lf 3293523) (lf 135802505322675) (lf 135802505322675)) (node (lf 1712209) (lf 1062924286098194440) (lf 1712209) (lf 1712209)) (node (lf 14967070935) (lf 1107966880112738324) (lf 14967070935) (lf 14967070935)))) (node (node (node (lf 4630618117) (lf 16443547845) (lf 82470754910230) (lf 4630618117)) (node (lf 10846928735012546469894) (lf 2105597) (lf 945863679390810154) (lf 10846928735012546469894)) (node (lf 12819325111) (lf 3506557) (lf 12819325111) (lf 12819325111)) (node (lf 46734814781461) (lf 2818883596) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 24740957921293) (lf 66527500509225) (lf 1107983372787269668) (lf 24740957921293)) (node (lf 25841409253391) (lf 3195173) (lf 97863514800178) (lf 25841409253391)) (node (lf 125358554316997) (lf 9150539933640156676168) (lf 125358554316997) (lf 125358554316997)) (node (lf 119311441748167) (lf 1107993268392067084) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 117110136348821) (lf 16443662547) (lf 134148203560998) (lf 117110136348821)) (node (lf 1482805) (lf 3260741) (lf 115456103743570) (lf 1482805)) (node (lf 181425459003467) (lf 1107960283042775048) (lf 181425459003467) (lf 181425459003467)) (node (lf 138003542139091) (lf 135247849373710) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 10478164998020239958036) (lf 1702428837122097210) (lf 115455700910118) (lf 10478164998020239958036)) (node (lf 8120639541) (lf 3359079) (lf 8120639541) (lf 8120639541)) (node (lf 14027448465) (lf 107756703039500) (lf 14027448465) (lf 14027448465)) (node (lf 17114587351) (lf 81370840088596) (lf 17114587351) (lf 17114587351)))) (node (node (node (lf 1006706695) (lf 860199) (lf 108856349081636) (lf 1006706695)) (node (lf 57727112224777) (lf 3227907) (lf 1062958370958917674) (lf 57727112224777)) (node (lf 1564849) (lf 7822338300747308433424) (lf 1564849) (lf 1564849)) (node (lf 119311307530389) (lf 115454224154636) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 9887797121270329483268) (lf 1639378441399271468) (lf 129749620686884) (lf 9887797121270329483268)) (node (lf 11879653521) (lf 3309863) (lf 1107983372787712050) (lf 11879653521)) (node (lf 13826064583) (lf 10805428262) (lf 13826064583) (lf 13826064583)) (node (lf 135804653068487) (lf 134148204068876) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 117658348617879) (lf 16577880243) (lf 97863917256742) (lf 117658348617879)) (node (lf 64324987412517) (lf 3162443) (lf 1099008059235991656) (lf 64324987412517)) (node (lf 59928551710733) (lf 9076464691784659927048) (lf 59928551710733) (lf 59928551710733)) (node (lf 14967070931) (lf 7382827022) (lf 14967070931) (lf 14967070931))) (node (node (lf 270365) (lf 9298289549712696230074) (lf 1126015363751493670) (lf 270365)) (node (lf 12416622745) (lf 3285391) (lf 12416622745) (lf 12416622745)) (node (lf 14027399313) (lf 81366410756108) (lf 14027399313) (lf 14027399313)) (node (lf 1827037) (lf 882786895388819476) (lf 1827037) (lf 1827037)))) (node (node (node (lf 4764852231) (lf 974887) (lf 7382286372) (lf 4764852231)) (node (lf 163831125213227) (lf 3350935) (lf 115455700910122) (lf 163831125213227)) (node (lf 1459208065542299652) (lf 8855392010868080934952) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 119311307415701) (lf 135247849373708) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 43433863536647) (lf 9298226494919463764140) (lf 135247849963556) (lf 43433863536647)) (node (lf 168228903354419) (lf 3260715) (lf 107759522349124) (lf 168228903354419)) (node (lf 40136939708425) (lf 74767730311176) (lf 40136939708425) (lf 40136939708425)) (node (lf 14564384981) (lf 2818883598) (lf 14564384981) (lf 14564384981))) (node (node (lf 101715094446217) (lf 1675407238955171892) (lf 1098986069003108390) (lf 101715094446217)) (node (lf 134702322573461) (lf 3342667) (lf 134702322573461) (lf 134702322573461)) (node (lf 43435743043599) (lf 74769609572360) (lf 43435743043599) (lf 43435743043599)) (node (lf 14832853197) (lf 9076473705580984451092) (lf 14832853197) (lf 14832853197))) (node (node (lf 29140078370853) (lf 139105067245805) (lf 135247849914406) (lf 29140078370853)) (node (lf 67623924949035) (lf 3252619) (lf 67623924949035) (lf 67623924949035)) (node (lf 185823505596499) (lf 1107966880112607244) (lf 185823505596499) (lf 185823505596499)) (node (lf 1777873) (lf 82470754353174) (lf 1777873) (lf 1777873))))))
set_option maxRecDepth 524288 in
private def p10236 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12e625982110971152e10b848a84bf0a6412f446d8a96085c236454b896a087422a43ab875208441d544cb82a60472258c211096111b610884568873087421c446b88d6084410b846c88d711ac10e84ca8a93129410e84488a8f08441d345458422085c1ce4543843a0ed226bc4cd08c9106e26b841b0871147622482110899135e1088217083d1336108821708d1106e10e841a8993006c03e443b832205f2162c215058904fe09f820f041a135a21bc437041610ea260c479041611f225ec4c904161332213c3e307090fee00783fa876f082c1db43e3801a002c1f143fb80260dd21c1c383001e109a0d1c0b703450c2e0c7830a87b7112c054838e861706341fd43058022035404142c58442086c23d425f85820c120b6c1cb058a097a09fc4c1041612f202dc01101aa0c2a025c05b0095048609f818f02da048207cc0f900510b3628e82cc85a30acc14ac2d105ba0a5408f43cf87b60f3a2a0c1b502710f6e10f83da83ef08140d781c5030506a60fb81f9035107f60fe81ff03510b3e07a806082db0b3c172816c87970f2c27ac21d042e0f5a1e7c4f5079d0f2e1e58211078d0f6e10b83da89eb084c1e341a7827a06e20d2c1a703f606921e9c21707a5018e27a8063038604d20b5c16902d50a5e006829682bf076c0af430384ba061a08ac115060514fe12e80cc8a57097406540f981f201820d1c16f008d05ae0fe81ff02d604ac094820f034509a60de822904d106e60dc813889e3003c18744ef853602720bfc17f029d0a7e0b080b3053d0c0612b80cd04ce0c02262c0f101d9079e09b813b027a06ac0f3429781460202149c21d0442085c262414b82960a3609c816b027509c627880848497092c295424d8462093413f827683e3032c07880cc838302a414940c181aa03020afc10704f902b612d810104e102ae05581190159007e00f815f03e20a5a0bbc155051900960158025038205dc100430383ea01d20e2c1c5037e04e20f3c17b09de04820d6c11303de099c143416d835a05ea03dc16d00f5052e0a581388083079c18140238082008a186c1e304010b660e682d88607070418642d982a205fe181817e83e30b640a6411183be056202ac11100aa07c403a453d84ba060a29dc25b019503ee07d826a8a7306e409d451783be078c0c2419b8336014c02880f709e90cd619a851683ab0cd40ea430d866a0c320b1c33502c5080619a820085f7048c16882fa8a6f0a740be4535814e0272273c0a709cd14be0a8815d0a5e04ea299c1b5030d0cb6008832c823f005408f4531855a0212297c1ab02fd0cb606d8082845708ac196452d802a13a2295c20b04110a7e14f814c867b0c4408f433981fe028614d80a0866b0ce419a833c8673084410b8338866b087419a452981460ab4149452784b207640c2452583b20b8a291c0170a0d14860c6825e8a3f06341f942cb82ae054c1c9411d823a0b3416c814d02ba0b2c09d451d85b2053a08ec11d027a04e4165c1ab0595146e09e81ab027114660b48164853f0a7c16f4507852e141c16c82948a2f09640c28183035e075228ac27704e2044c03c4513828604dc0b481288a23084c26742bf813e0afc060450f828e04e2187c30f024514360cd81848a170b0416882dd023e0a5614a814c83ab073c0ea82008a13084c22d42e384b2061a165c17b05c60b8416c82cb029a0a5408e4507861e047a282c2490071140e0a8830302f90b4e0c8817a851b047c01b828d05a50a7e14f809c84eb051c0964273828604da103c275040e09ca280c219083d13fe006808489fb0e6415383468543001c15044e580ba00aa188c4e502990c3e1658000861702940424305815e0272177c017053102fe14c82c7017d0bae185827c854f029415342c981be0a3a153c097000e0202152c09f010a0a2607e82888543006414c429d85ce0aca14ac13d02ba04da149c00d01010a460538157046d0a3e12d810501950a2e0ab814c8513033c0654269851609a213ec28904f901f6164807c851b0b24153424985d60a920f5c31103d5088e18282a083d70bbc1114001852a000203ec29d000101e614681ea808b01f4022404780fa011a03ac07900e9091e149824880f70a4c123406580f60192030c07b00c10a16147828484d70a441354287851a0a1a141c28f05050b1613d82768187030c05082bf857e0b120f5c1eb050d0c360b881df04010c0612b818685db04a4096820d02b50aae18782ed05550be60a3802a8483051c0144077828e009a037c07700dd08f6120820304790b5618082f905a90c2e186830a856b005409182d3056a0212168c2eb05a113ee12d81050199137606d84dc89f30934104416382d6058c10044f7842e0eb20b1c14502c50bde12b80ca857f0bdc15f44e7829a139c04f41c9841a0822031c07b0392018a27ac07b00c50c0e16c82e285ff06740c242f186060bc214bc29700010b0e05780a0853f0a7c161429b85820a66000829b05310b6617f82d889e7005404242b5853e0ad2278c2ad057513be16582e089bf000426f808485530c0c15444ed818213b40be42e785d60b9a172c2f705c913b617382eb058d0ab618182ac85470c0c15144eb802a0202274c4e5023d139e16082dd85d60b72272c2d705970c0c16544e38106138600084df855a0c0c14a44dd8022021215ec2ff0579) (ReplayFast.packedGroup 6 0x60605783d882d309fc0704145801a158a0a1c015001a0e8a099c513063104be10681068253028c27f40ed84b203b2087c1a1058102fe0b78164811300542718089017d041e287814703ca04da07cc155052903d60aa84f081e7051c09c8107036e0c32076c1b502d214ca015c2470a56043c07680f301ea00aa032c2550389009e07c802680b306d402c4051833a0514094814700ca06740d881b5025204bc0a18133040a066410081e100a105160ce8183025d049e12e819e80cb06540a281f7024d01660328058824b04e4089c1df02e204940a281130301077e0ef81e30301061e0c38181049e06a2176c19d04e90b4e0b7848e84eb051c289827502520bb4102851680c7087c206405380160034001835280a3014c0318050808f03fc02342a987c200341bb4213802e0aaa103c21306f903de07b800d00060d6a07bc385000e0d2a031c0f700c5068e29482ba806b054c11b403381be117a017c02f062600cc18d402f805e00d418b413f8a8a04fa02ec4e5026e068c02e415f827e057c109813e838f071c1d64043804e00ac021809a838f084c1d741ad84b603340d682068203071c0868100827f150c1cc401f855212f409f8155062210dc00a84c1003a007c28384c2803f12f409f8155097a0c4421b801f027d0b460aa82d1052d0aa61db83b2825b04ac096429d828a06bc09c417d88521042025c0110a1e06ac02540db800e00341a4404b8322036c169817d05c20244154804b05f105f6196829d05a505b6102820302da05f21b5c219094d025604a801109c20c12163c1a1058d0c2e006836e8107020c0bc82b283b7087424941bd843a10c20b0c21d097d056e180830a825b143c0a38107025a04da083c16b04e5020e04b8007010501be083806e8257051c095414183220daa081c25b0205004e02480128013005400440e383be056a05bc1df02c1004e0088013084d00960128026803f005400f404781c6157a022c1bd0281009610081c3008e011405b802482bf085c1cf406f82be076c03740eb815e02cc23d40c5818a145408780ea82b307ec0ff8158860308c427c4041833a097402042618332044e0eb820080f30764293828f020a13ec130820702260c0403c436b8a6e1372030c0f700c10b0e161840885df0554091405d80ba009a0bcc00705dd02e605c81788677024c1e683688127024c04a836a86170cec18584a28333061c0c281b1033208021aac1530a5a053a0ddc139037604da0c1c205030504ae287812b026d07a60e684ec83bb084c1aa41c58366067e0c38169830604ec14681e903ba0714100416183d205a4100412d83da0c3208fc155023d04ae0f6812a818f05840aa814c818b03140638514825704ac0968169033d073e04a81ce89df07442864495833a149a081c10304f2044c066448f828e04da230c1e902c909a60cc812f033208140c2414184520504134415b82d2056a004c009001e0d121fbc1b702750f3623d8097083d0e7628484608557028c00684ee80df0aac037433b879a123c0c883f686170c2c24a433781460e6a19ac55307390cce2a4851c809f076427d804f051d0216051808480af017402b41e583da04ac0b4830c8083060c0f28040861b0794186419f83ca067a0dfc1e5037d00960f280248633079419a41d583ca07520b1c1e502c508060f28200824706340914315839a05fa074c0e90acd019602b80f500c90b9e0a38540850b06cc2924283839a053a0f7c53105ad0276051809c839308c40e441e583ca0cdc108833283cb085c10e833a80630c640188314839f005404141a185ce0b74297419f833e068410041bb83da06ea0e3c283050a073c0f283ec80f30a1c03c81ef060501860e38060837f06fc0f282008203040429d417582ea0562262c10f01d9015600e8298809f031418183ed009e0154035445f84a2032a030c04d00c10fb612e818487d314fc262852a8327064c22c845f03220fa20c9c1930a3e0fb20c9c193031e11d2123c25d019105e60bc82468acf095c0664029805205bc09b4041808204b22b2c155029d0106097804103090c36096812b037e0c321e6c18d0799158e051825e89db03fc2764121802604820bbc00f02ed133610a84cc87c7003c1f14373843a0dca2a3c54707491586108839c8abf02bc06144878422084c243447f8abe11fa27cc20b09f1157e10c847a883b10741058420891308442444501842e0f421ffc40104320ffa216c2190859134e0c681e689a3134410884d2887f087c10e843e8847140421144d9843e085c10e84d88abb05541cd455b843a13522acc1550a0d0ec610b83b08a071224108848083cf140c0f3455782aa04722aac2170aa90a6e00e80ff0535155610e840e899f063c2678503839a05742814451889a0864228449d843a1272288c51109a5152610b854884df09ec137455384220e622a6c21108a90fd61fa83ee899f004c0c781e6896f0874267449f843212da161c2110815097e00e825e85370a6c1614439842e10e2214c21d085111f610b849e87eb084c1fa43f98a9a11e2166c2cd08f90b561f7821107e1050616a814087b3029404e43cd83260fe21e4c3c904160f32188c3d504160f6208fc311023d131e0a982948987130c10584c68aa3087410b84ce8a9f11bc1088472859b08442424123859a048a2a6c2110905)) (q (ReplayFast.packedGroup 6 0x143c09b820f041a06ac0ae82d908220efc201844f0896003400d804b000100960a380050a1e009409b401d8016041c0a38005041e083409b815d00a5002e00e8035001600ec014800f010e085c1de829b087900a60058035003a00a41b88387002a01fa00ec035001600a41e883a5003a003c03e82df017900ee063800a806b002c0b08029842e002e00580510a3a02c401a803b005200d401d8561000e122201dc253041208c4009803b073211ec23c80a700bd00ee2b0800f0a16141c10884830a6a0f2c01f801b067a069c2054035800a00d423b80ff000a0e5c0aa800f0a16027c0518418806b00141cb815504a611cc104823108e2029c14f83c480530e640038480804b07b40dd81ff0049007e051809e800f07340aa80070a360c52005c0290076099400f82cb001604740c6818b006a10441c0841f014e084402fc29f078d00d60988015052a142c15982f3006a0e3c22480a90382015e1128234806b02941ec84f3013e13ac01a823501a603fc13e8225048607ac184401f80a204fc0aa8203023a063400f8211090a092c241403b805200ec211839d0596005401084c7023a142c15982f3031a062c0af80a9038213cc01a823501a6034405a82250892026404f82b901fe0baa01dc13f073a003c0aa8507023a06341e4801f083a0554007850b08a20b44051809d044e00ec0bb40298052001420c800508b20f141cb801502aa141c00d8407037214e409e815d023d00960e181fb0049014e20c847508e20e5c06b80a9051600340f740518306002a021c0050aa1010621f84228057003c1774029800a134400282190a21009e00a800f0701004e165855c800f003c003400b88ba084422d400980e20354047400782aa13a42b2400580e60024002800705ce0222002c00500120104106825d05fe0144071808c80130014039825d002613bc004800b060614f40eb806900ce065c10080cb03e2015c0a4802680170024009825d09de06bc0d881b5040201940a4802b01ba010c00583ed00d20fa408b809b0051009e03080428017097402f806101921314295400580160a14039800b00c6009c24a8004804f03b4099814704ea065401382d3032a09640ea8198800f077c029800700220d02050c36904220d92047c0d9084101c61f080d707e5018e005807300e2016402481bc80b31054006839280170194005401387c6004c050837a8017016400580630113051c09c8137053a0bb40d880bf004d018e039806303ca0054185400b80c601cc0058007001a0cfa005c35100060db2002c089000a0d3c0058356800b000c002837e811302240ee800b018502260018005040d01c6007815e80c701cc0388089018a00440038063043e023a031c01500c502261ff8011000e00542028089011f0f7c176835881130054003800d080a00441a1821905da0f72038c071011e01cc03880db011102be2a684568113023c00a808880e301cc05780e500e601c41c5800b00060f9c176835c80e301cc03882ed04320782038c07303be01c40288125035e06c4100851904e5039603980af00e60044006800701ee030c1768206818708641a640af820202bc21a800f071902be0f180e5015e03fc06180b30862003c1c44101802a00340e340db802200340ce80da81ef0dfc176834e81d7057409e833c818f012421c407380ca01ca062c21f080101ce26c8072817b031c252407380e60a14058c48708fd01ce032848700e501c60fd8070815f050c1c140a1802a0fea004c00901ed025607880c480e701cc032836b094901ce0398127036611fa046c127035e0974139826103a20662039c08d00b306d409c813b00e606d4173829d0226014402c81f3012901ce0da813b036a0a34230816503f201cc0c38057029502360468409078e1204075801b067101c6038819a812b058c0e88268811f10b4217408d896a019424f4089811212aa045c18d0569022610c84ac810f022c14c82b3010d0126024800d042e150a024c4f50092152400e856305320b0410f8217030208741dc812b09a901260448049011a022c1b9408d8532085c1598371010f0aac04382968117023404581a3013902262808049803a02c404780950092158c03f83ac809302c400e808f0112025402a82b301aa12440cf804902aa13cc18780a90312063c293815b09410226058808f0112035402a82b303ee073c24d408f816204042b1807f09ed02262b183b080ff02bc00e805504be028415b808900fe02f40474101833e0074058826d093a000424e81db003a055418781890a4e088423e801d02aa0c3c0c6855909320c0424b400180020a8c03e82f502ae02a411b84df0072035c03740b1842e02c410e800d076902c608080b107a6085c08080b1091601540e240b182da085c14780cf07a20f540d680b107ad05b614780cf042e152405781ad0ab5040623684f50202085c25b828f019e085c082825b046208cc26c80e9043a103c09584c90412058417482fd003e06340b641ad87b2029413841018a4a076403c828f09f6041402781ad01e203841408100833b0bb41bc4133833a04ca02bc1b500ad071605782c1038904ae12981c881e704ac07941f7842e12ea0f2c3bb001e0db20f1c433001e0e2a0f0c38900160f920efc053068a00141ba41c5842e0f64259419f843a0e9a0c1c21702c1) (ReplayFast.packedGroup 5 0xa3c0678231003e009c20a84430726021405182b30562092416e82bd006e053404e803d0785007e013846b051e033c12d8105005e072c13c8277020601ac13d806d006210641cb8031088e028c282801e8063063417d8520805f009c0a782d7055a00bc0188085072e048c1c940318832048c20a402f888e048c221402d851e13ec07880770462082c0708109021600c40d2813f005a08e405c841b0092018c017402d846200c403b807503a60a3c27d80f10416038408c809b007e02b408481a504b6041411e811102ea056405b817104d602540748267059e04d4016841b0092018c033806480ef08c414784fb01e201d401f807702120c040704077847e08ec0b9811080eb08c414784fb01e2096c082824d04ee0a04070406b820a01ac0fa811501d20a1a018c25b020a01e40ec803104ed01860a9817f0a360d52026c29300c10016002804d00c101ce13180fd04dd01c623384170022035402d81ad05660b74234824505160e52037c3db014a0cda034c0d70251019e0338321063e08a418e406780ce0cc4116832e80cf08bc115406586ca11bc232845b07de048420440638602064a018c259006207f40c2403184b2061417181a9037d00be0178031064d01860308469042a11ea030c4cd0436119202fc0110551017607c801f85820acc051801f051213ca02cc18d0aad00ae0e6802a80af095c066806b01ce01d2029c1cd0875013600282928097055409f4047831a03d2022c549008710e410b821d079605141da40138236004a013c02700b101060ab84e6806b03fc01a402982a600a201fc10d02d100ee26c80b0806b028c15f4029802a148a012c0b3042500860028551000a153a00ec01d0371000600d8001095e0004258801b8002006c2a5821708560ea40068086801f003c2ac401d81d614e200dc01d028e0004002812d027204dc10681ed02ba02ac012820d041e051c0008021000a04c41d5816500f614640b381ff02d6144c0b7801b048201dc13280fb009a12e40ab80a7064a0c8c194832b01de0112012c4250742122c246800d01520a2c0ab82d7055a0bc402b8080803b007400084530782104c1c884570146055414f401d8002110200dc14700ba0092000c00108d5002e0378038800300040058147003600740dc8029079e01040a2815e8053051c09c813703560574014401d8002007410e821708360f2c2aa8049008e136a014c2d9042e05f402484a8803b1524000401b808600060058001028e06e40584001803a000419a800b028e00942878137035606dc0b2841b0a2605bc0c4824102f6024429482e0800300740058147000a151c05880f30372))) (q (q (ReplayFast.packedGroup 4 0x4c20d83350002005423581550076007423580210586003c00380190a060d8400b801f06cd004e20d846b004e00bc014804d0026096c128850309a60b32009c04d005e009c009802b08d600a403081a1060e0e6c00b850303ce134c0c482cd01be00cc1058072802711ac0e6850305920a3c00b82cd019e01bc009808a805700bc013846b0056013402e841a8057096c128850300560b32017c0510007106c00180450076013419a8147025e0fe409b815d08d60004199802585160b5c156804101fa00bc17b4003883600ec02280a1066a000c224847b004a0f2a001c04d0422025c2268297055e0acc11182a1081606e409e8003079500be0678128805b005c2814029802a106a013c0050a9d008e0748056803f02ec005801f088600a41e5401f817600041af400b80160f64000801f056602840bc83ca803f13f414b833b01660f2a005c00105760ab400f800b0041007e1b082a708a9002e15d82f1055a0b0416e82490002029402d84fd02ae003403482910506002a00bc0c7003e11b4011801f0462013401d824b059a04fc000846b0042009c02c841501ae005c1e5402786c6063401340178106005c023845a804f0d8c2ab8346804704ac01d4003802e000c011401f84b607240638051003e012c235401f805a013c16482cd08d6) (ReplayFast.packedGroup 3 0x8a001c003015d002615982c10549001e14984d6800b01342358003087202ec00d8217043a000404983fd060a0044159805507ad000e001805108d60014281800b009a133c0104005809a11ac0138005000e155c26580170735001e0018050800b009c001800100a2063c16a400388d60014162800708c6000c166800107d6064406c844503d2140c00b8070800f000420d846b0076000c00480070256140c19980350669001e05d80070a39002e00082d48007000416a80bb0666000c281830108d6013420d800780160fe2001c04d066603fc2358027039a106c16380c080030004021854900031474001804d005e)) (q (ReplayFast.packedGroup 2 0x11ac0048027048a000400383f08013009c0a882db05ba0004172800904ae094412d82cd0a06014c1fa400b88d607340164005800a0fe2003c14103420b341288008800b001c002846c800f00ec00082c5000e009c12b846b0666029402f8009066a09240d08157004a00e40e581cd02ba01b428183f7020a) (ReplayFast.packedGroup 0 0x11420d8003009a0cd41998005004e002c2358001021e0272000c00d0146))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10236 : (runProg 5 (evenMask 217) (s10236,get4 s10236 0) p10236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h69 h73 h77 h82 h83 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s10236 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R u112 Z2487 112),(R Z7318 u82 82),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z906 u17 17) u50 50),Z3193,(R (R Z7622 u83 83) u116 116),(R (R Z906 u17 17) u50 50)⟩,⟨Z1499,Z3862,Z1499,Z1499⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6946 u70 70) u82 82) u83 83),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩⟩,⟨⟨Z141,(R u51 (R u49 Z2591 49) 51),(R (R Z7498 u82 82) u83 83),Z141⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z3352,(R Z7668 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5400,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2180,(R (R Z6971 u70 70) u85 85),Z2180,Z2180⟩⟩,⟨⟨Z354,Z2786,(R (R Z7567 u83 83) u85 85),Z354⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3524,(R Z7756 u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1843,(R Z6714 u70 70),Z1843,Z1843⟩,⟨(R u112 Z2273 112),(R (R Z7096 u71 71) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z614,Z2991,(R Z7595 u83 83),Z614⟩,⟨(R Z1359 u82 82),Z3697,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z1993,(R Z6807 u83 83),Z1993,Z1993⟩,⟨(R u112 Z2378 112),(R (R Z7202 u82 82) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7326 u83 83) u116 116),(R u1 Z39 1)⟩,⟨(R u51 Z945 51),(R u48 (R u32 Z3280 32) 48),(R (R Z7629 u83 83) u119 119),(R u51 Z945 51)⟩,⟨(R u96 Z1556 96),Z3873,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2136,(R (R (R Z6955 u70 70) u82 82) u119 119),Z2136,Z2136⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z2645,(R (R (R Z7508 u82 82) u85 85) u119 119),(R (R Z190 u66 66) u67 67)⟩,⟨Z1114,Z3412,(R (R Z7677 u85 85) u116 116),Z1114⟩,⟨(R (R Z1760 u66 66) u97 97),Z5477,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2188,(R (R Z6986 u70 70) u116 116),Z2188,Z2188⟩⟩,⟨⟨Z459,(R (R Z2891 u116 116) u119 119),(R (R (R Z7572 u83 83) u85 85) u116 116),Z459⟩,⟨(R (R Z1304 u73 73) u81 81),Z3613,(R (R Z7803 u101 101) u116 116),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1851,(R Z6720 u70 70),Z1851,Z1851⟩,⟨(R u112 Z2286 112),(R (R Z7102 u71 71) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R u77 (R u69 Z664 69) 77),Z3077,(R (R Z7601 u83 83) u119 119),(R u77 (R u69 Z664 69) 77)⟩,⟨Z1402,Z3706,Z1402,Z1402⟩,⟨(R u112 Z2058 112),(R (R Z6814 u83 83) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u112 Z2429 112),(R Z7217 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u51 (R u49 Z2576 49) 51),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u1 Z43 1)⟩,⟨Z989,(R u112 (R u96 Z3309 96) 112),(R (R Z7646 u85 85) u116 116),Z989⟩,⟨(R u96 Z1604 96),Z3881,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2146,(R (R Z6960 u70 70) u83 83),Z2146,Z2146⟩⟩,⟨⟨Z262,(R u113 Z2712 113),(R (R Z7527 u82 82) u119 119),Z262⟩,⟨Z1161,Z3491,(R (R Z7708 u101 101) u119 119),Z1161⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨Z2226,(R (R (R Z7010 u70 70) u101 101) u116 116),Z2226,Z2226⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u113 Z2928 113),(R (R Z7576 u83 83) u85 85),(R (R Z507 u66 66) u73 73)⟩,⟨Z1309,Z3639,(R Z7821 u116 116),Z1309⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6734 u71 71) u82 82),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u77 Z2328 77),(R (R (R Z7112 u71 71) u85 85) u116 116),(R u77 Z2328 77),(R u77 Z2328 77)⟩⟩,⟨⟨(R u77 Z704 77),Z3153,(R Z7613 u83 83),(R u77 Z704 77)⟩,⟨(R u96 Z1440 96),Z3810,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6895 u70 70) u71 71) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u112 Z2434 112),(R (R Z7223 u83 83) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u51 (R u49 Z2586 49) 51),(R (R Z7494 u82 82) u83 83),(R u1 Z90 1)⟩,⟨Z1014,Z3325,(R Z7657 u85 85),Z1014⟩,⟨(R u96 Z1649 96),Z5095,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2167,(R (R (R Z6965 u70 70) u83 83) u116 116),Z2167,Z2167⟩⟩,⟨⟨(R Z272 u5 5),Z2772,(R (R (R Z7553 u82 82) u116 116) u119 119),(R Z272 u5 5)⟩,⟨(R u96 Z1247 96),Z3509,(R Z7723 u119 119),(R u96 Z1247 96)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6436 u83 83) u119 119),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2235,(R (R Z7025 u70 70) u116 116),Z2235,Z2235⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u113 Z2936 113),(R Z7590 u83 83),(R (R Z564 u67 67) u73 73)⟩,⟨Z1317,Z3665,(R (R Z7838 u116 116) u119 119),Z1317⟩,⟨(R (R Z1972 u70 70) u101 101),Z6777,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u77 Z2340 77),(R (R Z7160 u71 71) u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3157,(R (R Z7618 u83 83) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1456 96),Z3830,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2076 112),(R Z6906 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u112 Z2473 112),(R Z7231 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2507 113),(R (R Z7320 u83 83) u85 85),(R u1 Z36 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z3206,(R (R Z7623 u83 83) u119 119),(R (R Z907 u17 17) u50 50)⟩,⟨Z1505,Z3866,Z1505,Z1505⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z6947 u70 70) u82 82) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩⟩,⟨⟨Z164,(R u51 Z2600 51),(R (R Z7499 u82 82) u83 83),Z164⟩,⟨Z1101,Z3372,(R Z7670 u85 85),Z1101⟩,⟨(R (R Z1737 u33 33) u50 50),Z5434,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2185,(R (R Z6972 u70 70) u85 85),Z2185,Z2185⟩⟩,⟨⟨Z398,(R u51 Z2794 51),(R (R Z7568 u83 83) u85 85),Z398⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3525,(R Z7782 u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1845,(R Z6715 u70 70),Z1845,Z1845⟩,⟨(R u112 Z2275 112),(R (R Z7097 u71 71) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z616,Z2997,(R Z7598 u83 83),Z616⟩,⟨Z1374,Z3701,Z1374,Z1374⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6808 u83 83),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u112 Z2385 112),(R Z7205 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2553 113),(R (R Z7328 u83 83) u119 119),(R u1 Z40 1)⟩,⟨(R u51 Z946 51),(R u48 (R u32 Z3283 32) 48),(R (R Z7637 u85 85) u116 116),(R u51 Z946 51)⟩,⟨(R u96 Z1557 96),Z3874,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2141,(R (R Z6957 u70 70) u82 82),Z2141,Z2141⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z2646,(R (R Z7516 u82 82) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z3456,(R Z7693 u119 119),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5478,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2189,(R (R Z6988 u70 70) u119 119),Z2189,Z2189⟩⟩,⟨⟨(R Z483 u9 9),(R u113 Z2921 113),(R (R Z7573 u83 83) u85 85),(R Z483 u9 9)⟩,⟨(R (R Z1305 u73 73) u81 81),Z3632,(R (R (R Z7804 u101 101) u116 116) u119 119),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z1870 u116 116),(R Z6721 u70 70),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2295,(R (R (R Z7103 u71 71) u83 83) u119 119),Z2295,Z2295⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R Z3104 u116 116),(R (R (R Z7606 u83 83) u101 101) u116 116),(R u77 (R Z667 u73 73) 77)⟩,⟨(R Z1408 u83 83),Z3756,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u112 Z2061 112),(R (R Z6870 u116 116) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 Z2430 112),(R Z7218 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u51 (R u49 Z2577 49) 51),(R (R Z7490 u82 82) u83 83),(R u1 Z44 1)⟩,⟨Z992,(R u112 (R u96 Z3310 96) 112),(R (R Z7648 u85 85) u119 119),Z992⟩,⟨(R u96 Z1605 96),Z4761,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2156,(R (R Z6961 u70 70) u83 83),Z2156,Z2156⟩⟩,⟨⟨Z263,Z2734,(R Z7529 u82 82),Z263⟩,⟨Z1164,Z3495,(R Z7718 u116 116),Z1164⟩,⟨Z1796,(R (R Z6426 u83 83) u116 116),Z1796,Z1796⟩,⟨Z2229,(R (R Z7022 u70 70) u116 116),Z2229,Z2229⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u113 Z2930 113),(R Z7578 u83 83),(R (R Z510 u66 66) u73 73)⟩,⟨Z1312,Z3641,(R Z7828 u119 119),Z1312⟩,⟨Z1930,(R Z6750 u82 82),Z1930,Z1930⟩,⟨(R u77 Z2331 77),(R (R Z7122 u71 71) u116 116),(R u77 Z2331 77),(R u77 Z2331 77)⟩⟩,⟨⟨(R u77 Z763 77),Z3154,(R (R Z7614 u83 83) u119 119),(R u77 Z763 77)⟩,⟨(R u96 Z1444 96),Z3816,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6897 u70 70) u71 71) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u112 Z2436 112),(R Z7224 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u51 (R u49 Z2587 49) 51),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u1 Z99 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z3326,(R (R (R Z7661 u85 85) u101 101) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1712,Z5158,Z1712,Z1712⟩,⟨Z2169,(R (R Z6966 u70 70) u83 83),Z2169,Z2169⟩⟩,⟨⟨Z306,Z2782,(R (R Z7554 u82 82) u116 116),Z306⟩,⟨Z1254,Z3517,(R (R Z7742 u101 101) u116 116),Z1254⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6658 u116 116) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2238,(R (R Z7085 u71 71) u82 82),Z2238,Z2238⟩⟩,⟨⟨Z565,(R u113 Z2937 113),(R (R Z7591 u83 83) u116 116),Z565⟩,⟨Z1327,Z3666,(R (R Z7839 u116 116) u119 119),Z1327⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6796 u82 82),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u48 Z2364 48),(R (R Z7161 u71 71) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3158,(R (R (R Z7619 u83 83) u116 116) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1457 96),Z3848,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6907 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u112 Z2477 112),(R Z7235 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2508 113),(R Z7322 u83 83),(R u1 Z37 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z3210,(R (R Z7627 u83 83) u119 119),(R (R Z908 u17 17) u50 50)⟩,⟨(R u77 Z1511 77),Z3868,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6949 u70 70) u82 82),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u51 Z2635 51),(R (R Z7501 u82 82) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨Z1102,Z3378,(R (R (R Z7674 u85 85) u116 116) u119 119),Z1102⟩,⟨Z1749,Z5464,Z1749,Z1749⟩,⟨Z2186,(R (R (R Z6976 u70 70) u85 85) u116 116),Z2186,Z2186⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),(R u51 Z2806 51),(R (R Z7569 u83 83) u85 85),(R (R Z401 u70 70) u71 71)⟩,⟨Z1281,Z3559,(R (R Z7783 u116 116) u119 119),Z1281⟩,⟨Z1846,(R (R Z6717 u70 70) u82 82),Z1846,Z1846⟩,⟨(R u112 Z2279 112),(R (R Z7100 u71 71) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z617,Z2999,(R (R Z7599 u83 83) u116 116),Z617⟩,⟨Z1376,Z3703,Z1376,Z1376⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R Z6812 u83 83) u116 116),(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨(R u112 Z2386 112),(R (R Z7211 u82 82) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2554 113),Z7360,(R u1 Z41 1)⟩,⟨(R u51 Z955 51),(R u112 (R u96 Z3300 96) 112),(R Z7638 u85 85),(R u51 Z955 51)⟩,⟨(R u96 Z1558 96),Z3875,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2144,(R (R Z6958 u70 70) u82 82),Z2144,Z2144⟩⟩,⟨⟨(R Z192 u67 67),Z2647,(R (R Z7518 u82 82) u119 119),(R Z192 u67 67)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z3488,Z7695,(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5770,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2204,(R (R Z6995 u70 70) u116 116),Z2204,Z2204⟩⟩,⟨⟨Z501,(R u113 Z2924 113),(R (R (R Z7574 u83 83) u85 85) u119 119),Z501⟩,⟨(R (R Z1306 u73 73) u81 81),Z3635,(R (R Z7805 u101 101) u116 116),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6727 u70 70) u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2312,(R (R Z7104 u71 71) u83 83),Z2312,Z2312⟩⟩,⟨⟨Z671,Z3105,(R (R (R Z7608 u83 83) u101 101) u119 119),Z671⟩,⟨(R Z1411 u83 83),Z3763,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 Z2064 112),(R (R (R Z6887 u70 70) u71 71) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u112 Z2432 112),(R Z7220 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u51 (R u49 Z2578 49) 51),(R (R Z7491 u82 82) u83 83),(R u1 Z45 1)⟩,⟨Z993,Z3317,(R Z7649 u85 85),Z993⟩,⟨(R u96 Z1608 96),Z4806,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2164,(R (R Z6962 u70 70) u83 83),Z2164,Z2164⟩⟩,⟨⟨Z267,(R (R Z2757 u50 50) u53 53),(R Z7530 u82 82),Z267⟩,⟨(R u32 Z1219 32),Z3496,(R (R Z7719 u116 116) u119 119),(R u32 Z1219 32)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6428 u83 83) u116 116),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2230,(R (R (R Z7023 u70 70) u116 116) u119 119),Z2230,Z2230⟩⟩,⟨⟨Z557,(R u113 Z2933 113),(R (R Z7582 u83 83) u116 116),Z557⟩,⟨Z1315,Z3656,(R (R Z7833 u116 116) u119 119),Z1315⟩,⟨Z1931,(R Z6758 u116 116),Z1931,Z1931⟩,⟨Z2333,(R (R Z7158 u71 71) u116 116),Z2333,Z2333⟩⟩,⟨⟨(R Z775 u71 71),Z3155,(R Z7615 u83 83),(R Z775 u71 71)⟩,⟨(R u96 Z1445 96),Z3817,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2071 112),(R (R Z6903 u70 70) u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u112 Z2437 112),(R Z7225 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u51 (R u49 Z2588 49) 51),(R (R Z7496 u82 82) u83 83),(R u1 Z100 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z3327,(R (R (R Z7663 u85 85) u101 101) u119 119),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5375,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2171,(R (R (R Z6967 u70 70) u83 83) u119 119),Z2171,Z2171⟩⟩,⟨⟨Z310,Z2784,(R (R Z7556 u82 82) u116 116),Z310⟩,⟨Z1255,Z3521,(R Z7754 u116 116),Z1255⟩,⟨Z1818,(R (R Z6660 u116 116) u119 119),Z1818,Z1818⟩,⟨(R u48 Z2259 48),(R (R (R Z7089 u71 71) u82 82) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z593,(R u113 Z2939 113),(R (R Z7593 u83 83) u119 119),Z593⟩,⟨Z1336,Z3668,Z1336,Z1336⟩,⟨Z1977,(R Z6804 u82 82),Z1977,Z1977⟩,⟨(R u112 Z2375 112),(R Z7184 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3181,(R (R Z7620 u83 83) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1466,Z3849,Z1466,Z1466⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6911 u70 70) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u112 Z2478 112),(R (R Z7279 u116 116) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2515 113),(R Z7325 u83 83),(R u1 Z38 1)⟩,⟨(R u51 Z943 51),(R Z3262 u119 119),(R (R Z7628 u83 83) u119 119),(R u51 Z943 51)⟩,⟨(R u32 Z1535 32),Z3871,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z6953 u70 70) u82 82) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u51 Z2638 51),(R (R Z7502 u82 82) u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨Z1105,Z3380,(R (R Z7676 u85 85) u116 116),Z1105⟩,⟨(R Z1759 u97 97),Z5474,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2187,(R (R (R Z6978 u70 70) u85 85) u119 119),Z2187,Z2187⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),(R (R Z2887 u116 116) u119 119),(R (R Z7571 u83 83) u85 85),(R (R Z403 u70 70) u71 71)⟩,⟨Z1284,Z3560,(R Z7784 u116 116),Z1284⟩,⟨Z1848,(R (R Z6718 u70 70) u83 83),Z1848,Z1848⟩,⟨(R u112 Z2281 112),(R (R (R Z7101 u71 71) u83 83) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z3044,(R Z7600 u83 83),(R u77 (R u69 Z659 69) 77)⟩,⟨Z1399,Z3704,Z1399,Z1399⟩,⟨Z2030,(R Z6813 u83 83),Z2030,Z2030⟩,⟨(R u112 Z2428 112),(R Z7213 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 Z2556 113),(R (R Z7384 u116 116) u119 119),(R u1 Z42 1)⟩,⟨(R Z957 u17 17),(R u112 (R u96 Z3306 96) 112),(R Z7645 u85 85),(R Z957 u17 17)⟩,⟨(R u96 Z1599 96),Z3878,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2145,(R (R (R Z6959 u70 70) u83 83) u85 85),Z2145,Z2145⟩⟩,⟨⟨Z261,Z2648,(R Z7520 u82 82),Z261⟩,⟨Z1160,Z3489,(R (R Z7706 u101 101) u116 116),Z1160⟩,⟨(R (R Z1763 u66 66) u97 97),Z5771,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2217,(R Z6999 u70 70),Z2217,Z2217⟩⟩,⟨⟨Z504,(R u113 Z2927 113),(R (R Z7575 u83 83) u85 85),Z504⟩,⟨Z1307,Z3637,(R (R Z7819 u116 116) u119 119),Z1307⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6729 u70 70),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2327,(R (R Z7105 u71 71) u83 83),Z2327,Z2327⟩⟩,⟨⟨(R Z694 u13 13),(R (R Z3130 u53 53) u57 57),(R (R Z7612 u83 83) u116 116),(R Z694 u13 13)⟩,⟨(R u32 Z1426 32),Z3784,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2065 112),(R (R Z6891 u70 70) u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u112 Z2433 112),(R (R Z7221 u83 83) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u51 (R u49 Z2579 49) 51),(R (R Z7492 u82 82) u83 83),(R u1 Z89 1)⟩,⟨Z1005,Z3321,(R Z7655 u85 85),Z1005⟩,⟨(R u96 Z1645 96),Z4869,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2166,(R (R Z6964 u70 70) u83 83),Z2166,Z2166⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z2759 u50 50) u53 53),(R (R Z7552 u82 82) u116 116),(R Z270 u5 5)⟩,⟨(R u96 Z1244 96),Z3505,(R Z7721 u116 116),(R u96 Z1244 96)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6434 u83 83) u119 119),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2232,(R (R Z7024 u70 70) u116 116),Z2232,Z2232⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u113 Z2934 113),(R (R Z7584 u83 83) u119 119),(R (R Z560 u67 67) u73 73)⟩,⟨Z1316,Z3661,(R Z7834 u116 116),Z1316⟩,⟨Z1934,Z6762,Z1934,Z1934⟩,⟨(R u77 Z2334 77),(R (R (R Z7159 u71 71) u116 116) u119 119),(R u77 Z2334 77),(R u77 Z2334 77)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3156,(R Z7617 u83 83),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1451 96),Z3823,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2074 112),(R (R Z6904 u70 70) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u112 Z2472 112),(R Z7228 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u51 (R u49 Z2590 49) 51),(R (R (R Z7497 u82 82) u83 83) u119 119),(R u1 Z101 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z3328,(R (R Z7667 u85 85) u116 116),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5399,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2177,(R (R Z6969 u70 70) u83 83),Z2177,Z2177⟩⟩,⟨⟨Z319,Z2785,(R (R Z7562 u82 82) u119 119),Z319⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3522,(R (R Z7755 u116 116) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1822,(R (R Z6713 u70 70) u71 71),Z1822,Z1822⟩,⟨(R u112 Z2269 112),(R (R (R Z7095 u71 71) u83 83) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z605,(R (R Z2971 u50 50) u57 57),(R Z7594 u83 83),Z605⟩,⟨Z1343,Z3670,Z1343,Z1343⟩,⟨Z1990,(R (R Z6806 u83 83) u85 85),Z1990,Z1990⟩,⟨(R u112 Z2376 112),Z7186,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z894,Z3189,(R (R Z7621 u83 83) u116 116),Z894⟩,⟨Z1484,Z3854,Z1484,Z1484⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6915 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u112 Z2481 112),(R (R Z7316 u82 82) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10236 ok10236)
