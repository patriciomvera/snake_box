import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39087 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3457325) (lf 2113546) (lf 2113546)) (node (lf 133602945179827) (lf 9372026940224896368670) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781587041621250719886) (lf 1126015366369067090) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135039063399366860) (lf 9224470997635414523926) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14295474329) (lf 3318163) (lf 14295474329) (lf 14295474329)) (node (lf 12416639157) (lf 9371927876426256826426) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 909824986230177800) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641205941) (lf 1044950569250865188) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12684861595) (lf 8043483056850111528976) (lf 12684861595) (lf 12684861595)) (node (lf 12819292335) (lf 2105356) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 891810587452260364) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067229403) (lf 137452510462026) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 128104984289447) (lf 8043591149838238384156) (lf 128104984289447) (lf 128104984289447)) (node (lf 127557846040777) (lf 11945787425) (lf 127557846040777) (lf 127557846040777)) (node (lf 1826977) (lf 8560090969007209201678) (lf 1826977) (lf 1826977)) (node (lf 3293443) (lf 9224471044914414518380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 24740152582155) (lf 3522871) (lf 24740152582155) (lf 24740152582155)) (node (lf 12685058227) (lf 9372080988917983051816) (lf 12685058227) (lf 12685058227)) (node (lf 16174948559) (lf 111055640559624) (lf 16174948559) (lf 16174948559)) (node (lf 132507191861423) (lf 115459056353306) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047979033067543) (lf 3408241) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67623924949019) (lf 9372026965513663807564) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571222) (lf 1126027458379579400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 130853024677926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122606218076311) (lf 7527172381168909221904) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564861) (lf 17248141326) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1098989367538040844) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 134156391448686) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 129754989985965) (lf 8043681221830785957916) (lf 129754989985965) (lf 129754989985965)) (node (lf 14631420107) (lf 15570575464) (lf 14631420107) (lf 14631420107)) (node (lf 134156258181349) (lf 9076842997451894620174) (lf 134156258181349) (lf 134156258181349)) (lf 3244301))) (node (node (node (lf 43432789794827) (lf 3293509) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855638) (lf 8043618181331607306286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133055269994707) (lf 1107963581577674760) (lf 133055269994707) (lf 133055269994707)) (node (lf 132507192074417) (lf 11140382756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393367) (lf 3375481) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 88520216551438) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1098960780235292684) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371822262) (lf 9003056034351061729318) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319069) (lf 7527172385566955733016) (lf 1319069) (lf 1319069)) (node (lf 5704884297) (lf 1157540563022135318) (lf 5704884297) (lf 5704884297)) (node (lf 8523604059) (lf 8559964868217642598414) (lf 8523604059) (lf 8523604059)) (node (lf 69827243729007) (lf 9224434984231558283314) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 131403384938639) (lf 6862972508620426952734) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137731789) (lf 17249026170) (lf 129757137731789) (lf 129757137731789)) (node (lf 136905372803241) (lf 91269531746326) (lf 136905372803241) (lf 136905372803241)) (lf 3375385))) (node (node (node (lf 9346855575561) (lf 3359055) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 9371900852629469298742) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 1062940778772611080) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007157) (lf 16778215460) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251082) (lf 3359103) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16980091053) (lf 115459526115336) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 945847186716147724) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812229816) (lf 135251876560946) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11678318759) (lf 8043492070646436053020) (lf 11678318759) (lf 11678318759)) (node (lf 1646665) (lf 1318948) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 91268994875406) (lf 14966972575) (lf 14966972575)) (node (lf 9445881518900173848766) (lf 9076897071433748742214) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11879702701) (lf 9150422816960100646942) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 1157554859894734918) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 9224173760060007530518) (lf 8389533805) (lf 8389533805)) (lf 3490079)))) (node (node (node (node (lf 40134926082057) (lf 3457327) (lf 40134926082057) (lf 40134926082057)) (node (lf 133053390684339) (lf 9150368779262130241576) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465229) (lf 1157562558757945448) (lf 5436465229) (lf 5436465229)) (node (lf 1135037413527748780) (lf 909811792090529818) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1482909) (lf 3473761) (lf 1482909) (lf 1482909)) (node (lf 12416622761) (lf 9150503904843137646664) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 1044943972181000200) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 1126029657402867748) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 7526983229984559317008) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 141301337702412) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 1062947375842476044) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578660539) (lf 134154512400466) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 127555161366694) (lf 9371765730346996776988) (lf 127555161366694) (lf 127555161366694)) (node (lf 6107537483) (lf 13288874054) (lf 6107537483) (lf 6107537483)) (node (lf 1810593) (lf 9002902898769591320590) (lf 1810593) (lf 1810593)) (node (lf 3416479) (lf 9224480053213180903534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 24740957921293) (lf 3350935) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 7379535393577343860780) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 134148203315208) (lf 14027432081) (lf 14027432081)) (node (lf 131957436039342) (lf 134150754304026) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118209782161559) (lf 3506545) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001394393243) (lf 9372026969911710318676) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 747675606019325964) (lf 5973401685) (lf 5973401685)) (node (lf 1684415537855774774) (lf 8560090982201348735014) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 122606218043535) (lf 9372080975723843518480) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105535) (lf 1062938032275816462) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1062964968028782604) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 137455329034356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 61026184060943) (lf 8043744272225569259548) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315497035) (lf 15972810785) (lf 7315497035) (lf 7315497035)) (node (lf 62129453998121) (lf 9076861011850404134926) (lf 62129453998121) (lf 62129453998121)) (lf 3244303))) (node (node (node (lf 9961593097067841052682) (lf 3260743) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 135802102669491) (lf 8043618184630142189620) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385299) (lf 909809593067159560) (lf 5973385299) (lf 5973385299)) (node (lf 9445818463007429755056) (lf 1071947978161569828) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 17044376608779) (lf 3473785) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094074909) (lf 17247076360) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 747682203089190924) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 9224434977634488516646) (lf 2039929) (lf 2039929))) (node (node (lf 1315079681447624741) (lf 9372080980121890029592) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 21743960140) (lf 1071945232067444758) (lf 21743960140) (lf 21743960140)) (node (lf 6376054815) (lf 9224047654872394416142) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227967) (lf 8560199086184591867974) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1071961176731410574) (lf 9150395795362336374814) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028197556295) (lf 945853786940391474) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621449384) (lf 97866601611286) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3490073))) (node (node (node (lf 44531361882121) (lf 3227987) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 7527172404258653405242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 1125991174495322120) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 909835981346619428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 130852689133576) (lf 4228341791) (lf 4228341791)) (node (lf 104575551798932480008470554) (lf 1107976775717404684) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8523849851) (lf 127556637229126) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786663461) (lf 9371657643955939688476) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 115459526115364) (lf 4899528713) (lf 4899528713)) (node (lf 778321) (lf 9076545759876487626766) (lf 778321) (lf 778321)) (node (lf 1056889) (lf 9076843030437243453514) (lf 1056889) (lf 1056889))) (node (node (lf 11879686313) (lf 9150485867354883948574) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 1157560357452955718) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930637) (lf 8781541974282720559126) (lf 68727060930637) (lf 68727060930637)) (lf 3309861)))) (node (node (node (node (lf 1188989886728962057) (lf 3227955) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 33538661834789) (lf 7527172394363048755240) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 1157560360137310318) (lf 5436448841) (lf 5436448841)) (node (lf 7584210991) (lf 1098962979258662938) (lf 7584210991) (lf 7584210991))) (node (node (lf 116560313417880) (lf 3178857) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622825) (lf 9150539933640156676168) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 1044946171204288520) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618382004) (lf 1126034055449444388) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 34636696870927) (lf 8043537100045640073232) (lf 34636696870927) (lf 34636696870927)) (node (lf 516145) (lf 134151224066060) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 909835981346619404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1135045111048782010) (lf 130857453863016) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 13557309514) (lf 5302214667) (lf 5302214667)) (node (lf 2105553) (lf 8781559984283183562766) (lf 2105553) (lf 2105553)) (lf 3547567))) (node (node (node (lf 9887797112474236461066) (lf 3473729) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 34638307680279) (lf 8043618180232095678508) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033618231379) (lf 9529573384) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 7748434236359582302234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117659959230615) (lf 3309941) (lf 117659959230615) (lf 117659959230615)) (node (lf 138001260109979) (lf 9298276023513268551766) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385289) (lf 747680004065902604) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672215) (lf 8707755006783841157158) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843104910) (lf 8043483061248158040088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 1107963582316724238) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1099009158747635724) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 7748542335944778924082) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11142328850567662002214) (lf 9371927859933582409756) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436448781) (lf 16375881844) (lf 5436448781) (lf 5436448781)) (node (lf 1621357445551554600) (lf 9224470993237368012814) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457297))) (node (node (node (lf 113811198713999) (lf 3490121) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015642841255) (lf 8043618185729653817398) (lf 105015642841255) (lf 105015642841255)) (node (lf 7852499029) (lf 1044919782924828680) (lf 7852499029) (lf 7852499029)) (node (lf 16443662515) (lf 13288128548) (lf 16443662515) (lf 16443662515))) (node (node (lf 50029725442059) (lf 3219847) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 10804822024) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 1107970178647539724) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 66528306077753) (lf 9224480013630762303526) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368103) (lf 6641539521041959993372) (lf 1368103) (lf 1368103)) (node (lf 179225630408775) (lf 10335035418) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 747675606019506190) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186097745982) (lf 8707908146763358076998) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3288719401) (lf 8043600158137004769310) (lf 3288719401) (lf 3288719401)) (node (lf 52232104501263) (lf 1157562555134066738) (lf 52232104501263) (lf 52232104501263)) (node (lf 909421) (lf 127553416003606) (lf 909421) (lf 909421)) (lf 3277083))) (node (node (node (lf 82209907429036952849055752) (lf 3391829) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 9371846811632964010042) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 14093533192) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675407238955171892) (lf 1071965570347876388) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 119859250954395) (lf 7526956208386795044880) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341879) (lf 141303753916424) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 13556596748) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727731871803) (lf 135253218738246) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57727649128487) (lf 7379472334386467536924) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 141304022384676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056857) (lf 111060204470286) (lf 1056857) (lf 1056857)) (node (lf 2105593) (lf 9076897073632771997770) (lf 2105593) (lf 2105593))) (node (node (lf 16174686377) (lf 9150512888952648220702) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 1062960573539254346) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091621) (lf 9076707893861119770646) (lf 139104396091621) (lf 139104396091621)) (lf 3227943)))) (node (node (node (node (lf 1812062219) (lf 3391797) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950966136882) (lf 9371900844932887904296) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436416017) (lf 91262015340552) (lf 5436416017) (lf 5436416017)) (node (lf 8523735119) (lf 8707610884998695272474) (lf 8523735119) (lf 8523735119))) (node (node (lf 47832447000599) (lf 3342697) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 9372026963314640552008) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976533143) (lf 1044950569250865160) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 111061815083046) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798358) (lf 7600833256674315042832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 137449758998540) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1098987168514752524) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084829) (lf 130857722298476) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 59926403915789) (lf 9150422815860589019164) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593524939) (lf 14094180434) (lf 119860593524939) (lf 119860593524939)) (node (lf 1982692) (lf 8707809036785230168078) (lf 1982692) (lf 1982692)) (lf 3260681))) (node (node (node (lf 25840603766799) (lf 3178821) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161687) (lf 9371864818334892130348) (lf 65425170161687) (lf 65425170161687)) (node (lf 185823505596499) (lf 945833992576417800) (lf 185823505596499) (lf 185823505596499)) (node (lf 132507192107241) (lf 8560181047596826542106) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004373065261210) (lf 9372063014101892137072) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 909809593067159564) (lf 5973286937) (lf 5973286937)) (node (lf 140204310421687) (lf 9002920926362240368678) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270365) (lf 6862963498122637312024) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 10805755926) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 1126034055449444364) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 9076707909254282559538) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 131403519221927) (lf 8043537107742221467678) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629963) (lf 17248993398) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835899593) (lf 909809593067274262) (lf 136904835899593) (lf 136904835899593)) (lf 3211543))) (node (node (node (lf 113261375783055) (lf 3391821) (lf 113261375783055) (lf 113261375783055)) (node (lf 135801968418983) (lf 9371846809433940754486) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804051) (lf 134148203511816) (lf 14832804051) (lf 14832804051)) (node (lf 16846315731) (lf 15838576676) (lf 16846315731) (lf 16846315731))) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 1056776) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 11140382732) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775554793) (lf 127555295051826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 161631833489447) (lf 7526983236581629083676) (lf 161631833489447) (lf 161631833489447)) (node (lf 117661570236615) (lf 909815645750247450) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038159) (lf 1062927584633061390) (lf 14967038159) (lf 14967038159)) (node (lf 140204310388959) (lf 9003074066341757288518) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288702993) (lf 7822257243650597011486) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 1044943973859000390) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 909387) (lf 135249997512726) (lf 909387) (lf 909387)) (lf 3473693))) (node (node (node (lf 936845490254913678) (lf 3539287) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825639449) (lf 8043744288718243676218) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 16375513096) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028069) (lf 1071967769371164708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51129237069837) (lf 6420169578360718196752) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325111) (lf 91262015512588) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 15972810764) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 129755928952906) (lf 8255135803) (lf 8255135803))) (node (node (lf 57728185999397) (lf 6862972507520915324956) (lf 57728185999397) (lf 57728185999397)) (node (lf 118761216090310) (lf 891803996489564198) (lf 118761216090310) (lf 118761216090310)) (node (lf 1827037) (lf 130851414065166) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 9224471042715391262824) (lf 3195139) (lf 3195139))) (node (node (lf 168228903354419) (lf 8855419026968287068190) (lf 168228903354419) (lf 168228903354419)) (node (lf 131405532684431) (lf 1107996567665557578) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 9076861016248450646038) (lf 132507057627309) (lf 132507057627309)) (lf 3424553))))) (node (node (node (node (node (lf 22541666230281) (lf 3506477) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213615283) (lf 9372080983420424912926) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 1157559260223012968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399366828) (lf 9224480004834669281302) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1482905) (lf 3375457) (lf 1482905) (lf 1482905)) (node (lf 12416639145) (lf 9372026955618059157562) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 1044932977064558600) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641074869) (lf 1126015363751493668) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14832345243) (lf 6198817656675055681552) (lf 14832345243) (lf 14832345243)) (node (lf 12819292319) (lf 97859890585612) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 909824986230177804) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067229371) (lf 127557442535506) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 128105521160359) (lf 6863008536317934354460) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 11946696754) (lf 1663051) (lf 1663051)) (node (lf 1810649) (lf 8781451897892126474254) (lf 1810649) (lf 1810649)) (node (lf 3318163) (lf 9224480052113669275756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42332338626571) (lf 3359035) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702859460787) (lf 6862972516317008347180) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448465) (lf 115454223941640) (lf 14027448465) (lf 14027448465)) (node (lf 140203773255855) (lf 127553684439066) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252047979033116695) (lf 3441009) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11585104751533025091610) (lf 9372081008709192351820) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076770979996205891734) (lf 1126029657402867720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1684415537923154006) (lf 134151559610406) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 105014032031887) (lf 8043681215233716191248) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 891790800202547214) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1107996566926999564) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 135255903092846) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 129754989985965) (lf 8043699236229295472668) (lf 129754989985965) (lf 129754989985965)) (node (lf 1679437) (lf 17248878696) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 9224416950041839468558) (lf 1908841) (lf 1908841)) (lf 3293453))) (node (node (node (lf 43433863536651) (lf 3342661) (lf 43433863536651) (lf 43433863536651)) (node (lf 93696104730989123407757334) (lf 9150539919346505515054) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133055538430163) (lf 747680004065902600) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507191877809) (lf 891803990382395428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877015) (lf 3408249) (lf 14563877015) (lf 14563877015)) (node (lf 4094124061) (lf 141302814277665) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1107967979624251404) (lf 14564384921) (lf 14564384921)) (node (lf 1117028513516011702) (lf 9076843010646034153510) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319065) (lf 9150485864056349065240) (lf 1319065) (lf 1319065)) (node (lf 178126521466952) (lf 1044923634303172630) (lf 178126521466952) (lf 178126521466952)) (node (lf 6376087583) (lf 8707538820807587446798) (lf 6376087583) (lf 6376087583)) (node (lf 69827243728991) (lf 9224443991430813040690) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 855780697969049742) (lf 8043564129339985739806) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 891810591411847218) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 8560036930209727168534) (lf 132506789159081) (lf 132506789159081)) (lf 3408153))) (node (node (node (lf 44531361898509) (lf 3457359) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 9372026953419035902006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1071947978161569800) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 1071954575231434788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10404369013426501148682) (lf 3383707) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091037) (lf 141301337702408) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 1062940778772611084) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302006923448) (lf 137450899849266) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12215189671) (lf 8855148809891132719132) (lf 12215189671) (lf 12215189671)) (node (lf 5436416071) (lf 1056804) (lf 5436416071) (lf 5436416071)) (node (lf 17114587295) (lf 7453232281387094294542) (lf 17114587295) (lf 17114587295)) (node (lf 2105473) (lf 8707908148962381332554) (lf 2105473) (lf 2105473))) (node (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 1071965571623272518) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 7453376400973216923670) (lf 8389501005) (lf 8389501005)) (lf 3178789)))) (node (node (node (node (lf 1188972293469110281) (lf 3506479) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 133053390700723) (lf 7379517376979811090472) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436465225) (lf 1157559260491448428) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 945840589646364698) (lf 1957999) (lf 1957999))) (node (node (lf 1745053) (lf 3490145) (lf 1745053) (lf 1745053)) (node (lf 12416622745) (lf 7896134315027861192776) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 1071965570347876360) (lf 122609976631495) (lf 122609976631495)) (node (lf 134705544077493) (lf 1108016358136594468) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17044242358287) (lf 8043492064049366286352) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 127554154201100) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 1098976173398310924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1144052860663513306) (lf 135254024044626) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 127555698237606) (lf 7379535384781250838556) (lf 127555698237606) (lf 127555698237606)) (node (lf 50032947060747) (lf 13288611910) (lf 50032947060747) (lf 50032947060747)) (node (lf 1777873) (lf 9076689875064563744782) (lf 1777873) (lf 1777873)) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 3375425) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 7527109346167288709164) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 135247849160712) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788145326) (lf 135250265948186) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118209782210711) (lf 3539313) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911276699) (lf 9372062998708729348180) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401673) (lf 9529573388) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672243) (lf 9002812839971183280166) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7010483411371519295630) (lf 5829873772398985314328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 1098966829294845966) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1098993765584617484) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672121417788) (lf 137455463252086) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34637770711055) (lf 8855419025868775440412) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996941) (lf 15973228654) (lf 5167996941) (lf 5167996941)) (node (lf 66527500509225) (lf 9224434964440348983310) (lf 66527500509225) (lf 66527500509225)) (lf 3375377))) (node (node (node (lf 9961593105863934074890) (lf 3293511) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 101717107859607) (lf 9372026952319524274228) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820755) (lf 1125982378402168840) (lf 6241820755) (lf 6241820755)) (node (lf 16577896691) (lf 1107976775717404708) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437673631771) (lf 3506553) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 88520215609352) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 10334978060) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 9076870032243798425638) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 160531650773029) (lf 6198817663272125448220) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 1098966829831716886) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 693632410356760590) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747998) (lf 8781560015069509140550) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8781505959783715618958) (lf 9297969747952281223198) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 1157540564901183538) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992018976014504) (lf 108861718052886) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3522841))) (node (node (node (lf 44533509398537) (lf 3277139) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651826838) (lf 8043681238323460374586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470535) (lf 11945787400) (lf 52232641470535) (lf 52232641470535)) (node (lf 1675407239156768852) (lf 945864778902454308) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 102265185861787) (lf 3506559) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341883) (lf 134151224066056) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 1125991174495322124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827377979483) (lf 129755660517446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 31338833174565) (lf 6862945485923151052828) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 141302814277668) (lf 57729259986953) (lf 57729259986953)) (node (lf 761945) (lf 9224119712466432475150) (lf 761945) (lf 761945)) (node (lf 1056881) (lf 9003074068540780544074) (lf 1056881) (lf 1056881))) (node (node (lf 11879686289) (lf 8043699237328807100446) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 1157562556476244038) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930605) (lf 8560199059796312801302) (lf 68727060930605) (lf 68727060930605)) (lf 3326245)))) (node (node (node (node (lf 1006739467) (lf 3277107) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 7600959370658021179432) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 1126030759531855982) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 1125984577425539098) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9371900862525073948744) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 1071967769371164680) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150688575524852891828) (lf 1126035154961088548) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52228882915343) (lf 6420241635954756255760) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056831) (lf 134149076582412) (lf 1056831) (lf 1056831)) (node (lf 9224362949183415074970) (lf 945864778902454284) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1144052310303523002) (lf 134155988795496) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 26941055082509) (lf 7896044218846057807900) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 13557047370) (lf 6107521035) (lf 6107521035)) (node (lf 1712289) (lf 9002920913168100835342) (lf 1712289) (lf 1712289)) (lf 3383707))) (node (node (node (lf 9887797121270329483274) (lf 3506497) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 30239992635415) (lf 8855274919476792344620) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157846528083) (lf 801718802353078280) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279995991998988336) (lf 8560090975604278968346) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386419859607) (lf 3342709) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 855787295844221082) (lf 9372081014206750490710) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901717) (lf 10066509836) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672183) (lf 9002902911963730853926) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140627843072142) (lf 9150287705672744402968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 1157560353694859278) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1108016358136594444) (lf 14832804045) (lf 14832804045)) (node (lf 139104664527037) (lf 8560199075189475590194) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11142328850567662002190) (lf 9372026939125384740892) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7315496973) (lf 17248977012) (lf 7315496973) (lf 7315496973)) (node (lf 1621361843598065704) (lf 9224480000436622770190) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490065))) (node (node (node (lf 113811198828687) (lf 3539273) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642841239) (lf 9371783759039157452854) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262711230546) (lf 294920) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16846348531) (lf 13556596772) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 91270269943816) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1125984577425457164) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 108863597101106) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 6715326497336932417564) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167279687) (lf 10805788698) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 9529753614) (lf 14967070927) (lf 14967070927)) (node (lf 140204578889967) (lf 8781695123058330501190) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3288719377) (lf 7379535385880762466334) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 945864784204152902) (lf 61028197523471) (lf 61028197523471)) (node (lf 1007725) (lf 129752439291926) (lf 1007725) (lf 1007725)) (lf 3375389))) (node (node (node (lf 114910844559503) (lf 3424597) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655833) (lf 8043699252721969889338) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 15570108424) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 1098987168514752548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119859250970779) (lf 9150269686876188377104) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228243487) (lf 137449758998536) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 14093533196) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523833435) (lf 137452242026566) (lf 8523833435) (lf 8523833435))) (node (node (lf 57728185999399) (lf 8043555121041219354652) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 11140382753) (lf 128107132035271) (lf 128107132035271)) (node (lf 729121) (lf 115458251046926) (lf 729121) (lf 729121)) (node (lf 2105585) (lf 9224471026222716846154) (lf 2105585) (lf 2105585))) (node (node (lf 1466419) (lf 9371873817837565493278) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 1098989367538040865) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 9224281846451064619030) (lf 132507057823917) (lf 132507057823917)) (lf 3260711)))) (node (node (node (node (lf 5033287691) (lf 3359031) (lf 5033287691) (lf 5033287691)) (node (lf 11363716799950966136868) (lf 9150666016837537234984) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965201) (lf 98312) (lf 7583965201) (lf 7583965201)) (node (lf 8523735087) (lf 97866870046746) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447049751) (lf 3457387) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115739) (lf 9298276015816687157320) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116066455) (lf 1071984262045827080) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511255) (lf 115459861659686) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550798350) (lf 9371765723749927010320) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 88520215789582) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 1107994367903711244) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084797) (lf 134156257230956) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11068532865974057410572) (lf 9297996768450533867548) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119860593524939) (lf 14093918290) (lf 119860593524939) (lf 119860593524939)) (node (lf 15906709733) (lf 8707908115977032499214) (lf 15906709733) (lf 15906709733)) (lf 3293449))) (node (node (node (lf 43432789811215) (lf 3195205) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953392339) (lf 1044913185854963720) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107217) (lf 9002902905366661087258) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028833030774806) (lf 3277175) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126003273486450842) (lf 9372081028500401651824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901657) (lf 945838390622994444) (lf 8120901657) (lf 8120901657)) (node (lf 135805995245751) (lf 9076707902657212792870) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270361) (lf 7527046284777389129752) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 10067386390) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 82472901722126) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 8560235103986494619698) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 131403519221903) (lf 6862963501421172195358) (lf 131403519221903) (lf 131403519221903)) (node (lf 120960239378634) (lf 16778215457) (lf 120960239378634) (lf 120960239378634)) (node (lf 136904835899561) (lf 1071939182068531222) (lf 136904835899561) (lf 136904835899561)) (lf 3277079))) (node (node (node (lf 927837191354318991) (lf 3457357) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135801968418967) (lf 9371864823832450269238) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443416787) (lf 135247849357320) (lf 16443416787) (lf 16443416787)) (node (lf 16846315699) (lf 15972810788) (lf 16846315699) (lf 16846315699))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 97867339808776) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 801731996492808204) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905775554777) (lf 129754318340146) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 161631833538599) (lf 7600770212876601507868) (lf 161631833538599) (lf 161631833538599)) (node (lf 13826064583) (lf 1157559254988521498) (lf 13826064583) (lf 13826064583)) (node (lf 17114587351) (lf 1098956382188896270) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 9076861042636729712710) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7583703085) (lf 7896044219945569435678) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929432590) (lf 1157552660871446598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1007691) (lf 137449020801046) (lf 1007691) (lf 1007691)) (lf 3490077))) (node (node (node (lf 114361021759633) (lf 3359067) (lf 114361021759633) (lf 114361021759633)) (node (lf 8120639541) (lf 8855419042361449857082) (lf 8120639541) (lf 8120639541)) (node (lf 103366625961301253300994070) (lf 16509747208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028053) (lf 1098989367538040868) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478020867438799962124) (lf 6862891436130552741904) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325103) (lf 91268122460172) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139035) (lf 16375513100) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204713140467) (lf 130855440597066) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 57727112224777) (lf 7600842270470639566876) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309112518) (lf 945847192018108454) (lf 127557309112518) (lf 127557309112518)) (node (lf 1827033) (lf 134149948997646) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 9224480049914646020200) (lf 3219847) (lf 3219847))) (node (node (lf 168229171789875) (lf 9150566932148176764958) (lf 168229171789875) (lf 168229171789875)) (node (lf 131406606491791) (lf 1157552661676752978) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104127590605) (lf 9224434968838395494422) (lf 139104127590605) (lf 139104127590605)) (lf 3457321))))) (node (node (node (node (node (lf 40133852274697) (lf 3522861) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266796671155) (lf 7822203205952626606120) (lf 102266796671155) (lf 102266796671155)) (node (lf 8781650092566125265038) (lf 1157560359734657128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994217999302828) (lf 10335059994) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1745049) (lf 3408225) (lf 1745049) (lf 1745049)) (node (lf 12416639129) (lf 9372080998813587701818) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 1071954575231434760) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461525) (lf 1126027458379579428) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832607389) (lf 6346391609265000529936) (lf 14832607389) (lf 14832607389)) (node (lf 17114325175) (lf 97865192325132) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 945853783786012684) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067032763) (lf 129756465823826) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101166882300070) (lf 7896026204447548293148) (lf 101166882300070) (lf 101166882300070)) (node (lf 5302231115) (lf 17248436274) (lf 5302231115) (lf 5302231115)) (node (lf 1810641) (lf 9076599803072016171022) (lf 1810641) (lf 1810641)) (node (lf 3326211) (lf 9076897093423981297774) (lf 3326211) (lf 3326211)))) (node (node (node (lf 42333143932939) (lf 3473723) (lf 42333143932939) (lf 42333143932939)) (node (lf 16443154611) (lf 6862999537914772619308) (lf 16443154611) (lf 16443154611)) (node (lf 14027432137) (lf 129749619933192) (lf 14027432137) (lf 14027432137)) (node (lf 139654084813006) (lf 129752707727386) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 100615985504407) (lf 3457393) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399648923) (lf 9372026966613175435342) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061472918) (lf 1099009158747635720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1684415537923153974) (lf 135251071254566) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 122606218076303) (lf 9372026932528314974224) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 945844441963970574) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1126010965704917004) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 137454926381166) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 5436448843) (lf 15839010924) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642313) (lf 8781713106670514438158) (lf 66528037642313) (lf 66528037642313)) (lf 3326221))) (node (node (node (lf 43433863667727) (lf 3162439) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 9372080992216517935150) (lf 101717107957927) (lf 101717107957927)) (node (lf 133055538446547) (lf 10066509832) (lf 133055538446547) (lf 133055538446547)) (node (lf 9445818464107209818288) (lf 945847186716147748) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972878685320454294) (lf 3424633) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107771) (lf 134151224172660) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1125982378402168844) (lf 14564368585) (lf 14564368585)) (node (lf 1144050661371592886) (lf 9224416963235979001894) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319057) (lf 9372026936926361485336) (lf 1319057) (lf 1319057)) (node (lf 21743894600) (lf 1157552657650221078) (lf 21743894600) (lf 21743894600)) (node (lf 6376054863) (lf 9002686725987477143566) (lf 6376054863) (lf 6376054863)) (node (lf 69827243663423) (lf 9224471013028577312818) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1071961176731410598) (lf 6862999530218191224862) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 44535523106831) (lf 1157533967831318578) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835670185) (lf 8707610882799672016918) (lf 136904835670185) (lf 136904835670185)) (lf 3424537))) (node (node (node (lf 26939175854089) (lf 3162451) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 9372062982216054931510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 1098969576328445960) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867061) (lf 1107983372787269668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 127554154201096) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 1071947978161569804) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854496202495295672) (lf 111063962566726) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12215238823) (lf 9150296715071022415900) (lf 12215238823) (lf 12215238823)) (node (lf 5973286983) (lf 2105380) (lf 5973286983) (lf 5973286983)) (node (lf 778333) (lf 7748380186566983991310) (lf 778333) (lf 778333)) (node (lf 1056895) (lf 8781695125257353756746) (lf 1056895) (lf 1056895))) (node (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 1157555959406379078) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 8560181045397803286550) (lf 8389500973) (lf 8389500973)) (lf 3195173)))) (node (node (node (node (lf 1188989885655154697) (lf 3162419) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1482805) (lf 9371765736944066543656) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1108015261510713452) (lf 7583965263) (lf 7583965263)) (node (lf 8523751535) (lf 1044919782924910618) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295670941) (lf 3514795) (lf 14295670941) (lf 14295670941)) (node (lf 16711622837) (lf 7896161336625625464904) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 1098987168514752520) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298276040563618513108) (lf 1126030756914511908) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 34636696870935) (lf 6346436645261274316816) (lf 34636696870935) (lf 34636696870935)) (node (lf 516157) (lf 141303082745868) (lf 516157) (lf 516157)) (node (lf 8191345281055680184474) (lf 1107983372787269644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1144052860663513274) (lf 137453047332946) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1044936280432255142) (lf 7527109337371195686940) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5167996939) (lf 17248600134) (lf 5167996939) (lf 5167996939)) (node (lf 2105561) (lf 7748542316153569624078) (lf 2105561) (lf 2105561)) (lf 3482023))) (node (node (node (lf 42334217707533) (lf 3408193) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796951) (lf 7822257251347178405932) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 675618010907656200) (lf 14027399313) (lf 14027399313)) (node (lf 139654017433774) (lf 137449289236506) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 100066162573463) (lf 3178869) (lf 100066162573463) (lf 100066162573463)) (node (lf 138001528610995) (lf 9372081013107238862932) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901719) (lf 909805195020582924) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538391) (lf 9076599816266155704358) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191075032088930599054) (lf 6862891440528599253016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 1157559254183215118) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1108000964973576204) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792886373586534460) (lf 7453376416366379712562) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 61027123585063) (lf 9150566931048665137180) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551710733) (lf 17248927854) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098120) (lf 9003083042754686468110) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408145))) (node (node (node (lf 9961593105864873598986) (lf 3342663) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802102669479) (lf 9372062981116543303732) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433491) (lf 10334978056) (lf 7852433491) (lf 7852433491)) (node (lf 16846332147) (lf 1125991174495322148) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029859676187) (lf 3539321) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 88520752545800) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 801725399422943244) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393817) (lf 9076897053841562697766) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 160532187643941) (lf 6346391615862070296604) (lf 160532187643941) (lf 160532187643941)) (node (lf 47834058006599) (lf 1157560354231730198) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 6125012664882062114830) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634747966) (lf 9002920943954426413126) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1071961176664227982) (lf 6863008537417445982238) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232104534031) (lf 1157552659529269298) (lf 52232104534031) (lf 52232104534031)) (node (lf 1117020815994978472) (lf 111060741341206) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195163))) (node (node (node (lf 82209907429036952849072140) (lf 3293523) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653868811560468630) (lf 8855337977568157040698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907539) (lf 13288128520) (lf 65427317907539) (lf 65427317907539)) (node (lf 1675407239156768820) (lf 1044943972181000228) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 119857371906203) (lf 3539327) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228309039) (lf 141303619682312) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 11945787404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827377979451) (lf 130855172161606) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 22542605918217) (lf 8043537106642709839900) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094345) (lf 134151224066084) (lf 7047094345) (lf 7047094345)) (node (lf 761937) (lf 97866064740366) (lf 761937) (lf 761937)) (node (lf 2105599) (lf 9076861044835752968266) (lf 2105599) (lf 2105599))) (node (node (lf 16174686381) (lf 7896134291938117009438) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 945866983227408458) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722466349) (lf 8781559988681230073878) (lf 62129722466349) (lf 62129722466349)) (lf 3162407)))) (node (node (node (node (lf 1812045835) (lf 3309875) (lf 1812045835) (lf 1812045835)) (node (lf 64325255864357) (lf 7822320299542938452008) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 1126035157578367094) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574767) (lf 91269800181786) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 3260777) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 9150548940839411433544) (lf 1531963) (lf 1531963)) (node (lf 135804116164759) (lf 1098989367538040840) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298262528114529304756) (lf 97867675353126) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52231030431771) (lf 6862963493724590800912) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 141303619682316) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 1044943972181000204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 135255500439656) (lf 2072701) (lf 2072701))) (node (node (lf 59926672416805) (lf 8043618171436002656284) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175256455500821782538) (lf 17248632906) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9445732885817342951584) (lf 9224281842053018107918) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3178761))) (node (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 9150422824656682041388) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823237144659) (lf 891790796242665480) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279995991730552880) (lf 8707664928194223816730) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117659959279767) (lf 3162487) (lf 117659959279767) (lf 117659959279767)) (node (lf 1126004373065261234) (lf 9372026973210245202010) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385241) (lf 801723200399654924) (lf 5973385241) (lf 5973385241)) (node (lf 136905775308983) (lf 7748542329347709157414) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1318945) (lf 6862900447727854010392) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 1125988427059118094) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1126030756914511884) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 8781560004074392862770) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 91277957943850287122137102) (lf 9372080982320913285148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 16509747233) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 84672461881366) (lf 132506789388489) (lf 132506789388489)) (lf 3522833))) (node (node (node (lf 95668115996815) (lf 3195211) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802505322675) (lf 7822320307239519846454) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368595) (lf 129749620129800) (lf 14564368595) (lf 14564368595)) (node (lf 16577880275) (lf 14093533220) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673615371) (lf 3391869) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 270344) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 294924) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445145505848) (lf 111062620389426) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1324087980348211239) (lf 6862900449926877265948) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 17248239642) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 891790796242845710) (lf 17114587355) (lf 17114587355)) (node (lf 140204578824415) (lf 9003056051943247773766) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7583703087) (lf 7527109338470707314718) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330831) (lf 1157540566243360838) (lf 61029271330831) (lf 61029271330831)) (node (lf 893003) (lf 130851950936086) (lf 893003) (lf 893003)) (lf 3391773))) (node (node (node (lf 114359947894926) (lf 3359063) (lf 114359947894926) (lf 114359947894926)) (node (lf 8120639543) (lf 8043708259921224646714) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 15838576648) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576213) (lf 1126008766681628708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 5829873768000938803216) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 88520752545804) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 15570108428) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833403) (lf 115462277578826) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727112241161) (lf 9297933718055750565916) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 11141390374) (lf 128107668906183) (lf 128107668906183)) (node (lf 1056849) (lf 127552879132686) (lf 1056849) (lf 1056849)) (node (lf 3162371) (lf 9224435013918372233320) (lf 3162371) (lf 3162371))) (node (node (lf 32439284441139) (lf 8043735266125826129950) (lf 32439284441139) (lf 32439284441139)) (node (lf 131406606491847) (lf 1098989368410800202) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104396091597) (lf 9076843001849941131286) (lf 139104396091597) (lf 139104396091597)) (lf 3309863)))) (node (node (node (node (lf 5033385995) (lf 3424567) (lf 5033385995) (lf 5033385995)) (node (lf 12416622771) (lf 9372026945722454507560) (lf 12416622771) (lf 12416622771)) (node (lf 14027448525) (lf 97859890413576) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 108861986488346) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252030385236410391) (lf 3285391) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67624193450035) (lf 9372062992111659581512) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061571270) (lf 1099005860212703240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511223) (lf 127554489745446) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550765582) (lf 8043618164838932889616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 9529729038) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 945866977925742604) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019293) (lf 135255768875116) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12617908397) (lf 9371783744745506291740) (lf 12617908397) (lf 12617908397)) (node (lf 13826097355) (lf 17248698450) (lf 13826097355) (lf 13826097355)) (node (lf 16443580645) (lf 8781695092272004923406) (lf 16443580645) (lf 16443580645)) (lf 3326217))) (node (node (node (lf 43433863553039) (lf 3227973) (lf 43433863553039) (lf 43433863553039)) (node (lf 93694038668630720082395158) (lf 9372080991117006307372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605361377491) (lf 1062927584632881160) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107185) (lf 9002956948562189631514) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252200188107210760) (lf 3309943) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004372998078618) (lf 9372081032898448162936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384981) (lf 1044917583901540364) (lf 14564384981) (lf 14564384981)) (node (lf 140204310192311) (lf 8707908129171172032550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270353) (lf 9371765728147973521432) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 17248206870) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 6567716508253387145230) (lf 6376087639) (lf 6376087639)) (node (lf 9445872510601273245884) (lf 8781695112063214223410) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105015105872015) (lf 7527046288075924013086) (lf 105015105872015) (lf 105015105872015)) (node (lf 129756332400842) (lf 16778535034) (lf 129756332400842) (lf 129756332400842)) (node (lf 128108474212521) (lf 1107967979624366102) (lf 128108474212521) (lf 128108474212521)) (lf 3293463))) (node (node (node (lf 113261375897743) (lf 3490125) (lf 113261375897743) (lf 113261375897743)) (node (lf 105015642742935) (lf 7822347328837284118582) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443449557) (lf 11140382728) (lf 16443449557) (lf 16443449557)) (node (lf 16309182643) (lf 16375513124) (lf 16309182643) (lf 16309182643))) (node (node (lf 10404224882845128286218) (lf 3506557) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091061) (lf 108862456250376) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195803) (lf 891803990382395404) (lf 67626341195803) (lf 67626341195803)) (node (lf 136904835801273) (lf 130853829984306) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 100617059377319) (lf 7822131141761518780444) (lf 100617059377319) (lf 100617059377319)) (node (lf 14362935495) (lf 1157560354500165658) (lf 14362935495) (lf 14362935495)) (node (lf 14967038111) (lf 1107963581577854990) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 9003083073541012045894) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288670225) (lf 8043618172535514284062) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 1062958370958917665) (lf 114912858300615) (lf 114912858300615)) (node (lf 1630370142700273738) (lf 7453286328980669349910) (lf 1630370142700273738) (lf 1630370142700273738)) (lf 3359007))) (node (node (node (lf 1286297) (lf 3391835) (lf 1286297) (lf 1286297)) (node (lf 3825541145) (lf 9150566947541339553850) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 16778215432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028021) (lf 1107996566926999588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020239958042) (lf 7379400270195359711248) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325087) (lf 270348) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 16509747212) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140443) (lf 134153975529546) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 89464347826477860678582280) (lf 8043564128240474112028) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127557845983430) (lf 1157552658723962918) (lf 127557845983430) (lf 127557845983430)) (node (lf 1827025) (lf 135249460641806) (lf 1827025) (lf 1827025)) (node (lf 3227907) (lf 9076870070726705397868) (lf 3227907) (lf 3227907))) (node (node (lf 168229171806259) (lf 9298140884738121613342) (lf 168229171806259) (lf 168229171806259)) (node (lf 8781650092566125297862) (lf 1157555960211685458) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 9224443976037650251798) (lf 139104127590573) (lf 139104127590573)) (lf 3506473))))) (node (node (node (node (node (lf 40134926016521) (lf 3359023) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053122248883) (lf 8043564134837543878696) (lf 133053122248883) (lf 133053122248883)) (node (lf 8781650092016033906830) (lf 1126027460996972648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399170220) (lf 891797393312612378) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295670937) (lf 3440993) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 8855355999663247949896) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 909835981346619400) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 1099008059235991588) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282853224602) (lf 6862900443329807499280) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819226783) (lf 108862456250380) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 1044932977064558604) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578857179) (lf 130855977467986) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1044936280432255142) (lf 8043600157037493141532) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 43435877294091) (lf 13288128545) (lf 43435877294091) (lf 43435877294091)) (node (lf 2105565) (lf 9224173755661961019406) (lf 2105565) (lf 2105565)) (node (lf 3350935) (lf 9224471046013926146158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217674763) (lf 3506491) (lf 42334217674763) (lf 42334217674763)) (node (lf 1098981675520925874) (lf 9371765739143089799212) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16174948557) (lf 130849265778696) (lf 16174948557) (lf 16174948557)) (node (lf 139654084812974) (lf 130852219371546) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001394393267) (lf 9372081009808703979598) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798001593970114710) (lf 1126035154961088520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1684412239320891446) (lf 137450094542886) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 105014031999119) (lf 9372062961325334003728) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564833) (lf 1044923633766301710) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 1044950569250865164) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 135256305746036) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26941189316623) (lf 8043735265026314502172) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241755211) (lf 17248911468) (lf 6241755211) (lf 6241755211)) (node (lf 66528037642281) (lf 9003074035555431710734) (lf 66528037642281) (lf 66528037642281)) (lf 3211535))) (node (node (node (lf 9961448981879765196810) (lf 3211591) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101717107957911) (lf 9371765743541136310324) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 891795194289242120) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 1044926379994693668) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 137449759055994) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 84664811470860) (lf 16711885013) (lf 16711885013)) (node (lf 1144050111280234678) (lf 9076861025044543668262) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29140078370853) (lf 9372062965723380514840) (lf 29140078370853) (lf 29140078370853)) (node (lf 21743960136) (lf 1062938032812687382) (lf 21743960136) (lf 21743960136)) (node (lf 8523604055) (lf 9076473702282449567758) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227999) (lf 9224480020227832070194) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1071953480082833550) (lf 8043591150937750011934) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028331806735) (lf 945853783786012705) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117024664621449416) (lf 9224119716864478986262) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473689))) (node (node (node (lf 44531361898505) (lf 3195219) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 9372080996614564446262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254355) (lf 1107976775717404680) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305913909) (lf 1125997771565187108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 141302814277640) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 1098969576328445964) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 115462009143366) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 9297870667660967264284) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 108862456250404) (lf 7047028807) (lf 7047028807)) (node (lf 778329) (lf 9002758783581515202574) (lf 778329) (lf 778329)) (node (lf 1056893) (lf 9003056054142271029322) (lf 1056893) (lf 1056893))) (node (node (lf 16174686383) (lf 8043681222930297585694) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967695) (lf 1157559257941311558) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 8707754997987748134934) (lf 7315497005) (lf 7315497005)) (lf 3260709)))) (node (node (node (node (lf 1188989886728896521) (lf 3195187) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 31339638579237) (lf 8043618178033072422952) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 1126029660020228204) (lf 5436465169) (lf 5436465169)) (node (lf 7584211023) (lf 1062934181702828058) (lf 7584211023) (lf 7584211023))) (node (node (lf 1745077) (lf 3539297) (lf 1745077) (lf 1745077)) (node (lf 12416524441) (lf 8855392028460266979400) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 1107994367903711240) (lf 122609976631447) (lf 122609976631447)) (node (lf 9298276040563618513076) (lf 1108019656671526948) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 52228882915351) (lf 6420223621556246741008) (lf 52228882915351) (lf 52228882915351)) (node (lf 516153) (lf 134148203487244) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 1125997771565187084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1144052860663316666) (lf 129757942218856) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 127555698294953) (lf 7600896313666168111132) (lf 127555698294953) (lf 127555698294953)) (node (lf 6107553867) (lf 13556596769) (lf 6107553867) (lf 6107553867)) (node (lf 1777825) (lf 8707773007988211138574) (lf 1777825) (lf 1777825)) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 3440961) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 7896044227642150830124) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 78067741605896) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7305712378589747757082) (lf 1974385) (lf 1974385))) (node (node (lf 117658348617879) (lf 3277173) (lf 117658348617879) (lf 117658348617879)) (node (lf 138001528610971) (lf 9372026971011221946454) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 1098956382188716044) (lf 5973401625) (lf 5973401625)) (node (lf 136905775538359) (lf 9224173768856100552742) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140627843104918) (lf 7526974227183351070744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 1107974028549603342) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 1099008059235991564) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 9002902918560800620594) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 61026049777679) (lf 9298140883638609985564) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315529805) (lf 16375513121) (lf 7315529805) (lf 7315529805)) (node (lf 1621361844068098088) (lf 9224443971639603740686) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3440913))) (node (node (node (lf 113810124972175) (lf 3457353) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802102669463) (lf 9372080995515052818484) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852466261) (lf 945840589646282760) (lf 7852466261) (lf 7852466261)) (node (lf 16443662547) (lf 11945787428) (lf 16443662547) (lf 16443662547))) (node (node (lf 32437539397643) (lf 3187075) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107757) (lf 141297310679048) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 1098962979258581004) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393785) (lf 9224471006431507546150) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 160532187676709) (lf 6420178592157042720796) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468220762757857351) (lf 1125988427595989014) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 84671925010446) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 9076707920249398837318) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288719405) (lf 7896026205547059920926) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 1157560356110778418) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117024664621220008) (lf 115458787917846) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3244315))) (node (node (node (lf 82209907429036952849072136) (lf 3342675) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 9298059835337991585850) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 13556596744) (lf 52232641470487) (lf 52232641470487)) (node (lf 1675405039931916340) (lf 1062958370958917668) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 981886983952629915) (lf 5829855753602429288464) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 135250735710216) (lf 4228309023) (lf 4228309023)) (node (lf 104576584816600607743361050) (lf 13288128524) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389615675) (lf 134153707094086) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727112241189) (lf 6862963500321660567580) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 141303619682340) (lf 7047028745) (lf 7047028745)) (node (lf 729169) (lf 108861181181966) (lf 729169) (lf 729169)) (node (lf 2105597) (lf 9003083075740035301450) (lf 2105597) (lf 2105597))) (node (node (lf 11879653521) (lf 8043708244528061857822) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491851) (lf 1044946175029739594) (lf 131406606491851) (lf 131406606491851)) (node (lf 68726792233005) (lf 9002920917566147346454) (lf 68726792233005) (lf 68726792233005)) (lf 3211559)))) (node (node (node (node (lf 5033271307) (lf 3326259) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299813) (lf 9371846801737359360040) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965257) (lf 82464848576520) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 7748380193164053757978) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 3309929) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064487963) (lf 9371909869724328706120) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804653068487) (lf 1107996566926999560) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040562678857908) (lf 108862791794726) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664234464075638292494) (lf 7379472327789397770256) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 141303753916428) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 1062958370958917644) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 137454523727976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33538124849165) (lf 8855274910680699322396) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410416455883) (lf 14093533217) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990885) (lf 8560235084195285319694) (lf 1990885) (lf 1990885)) (lf 3211529))) (node (node (node (lf 25839664226315) (lf 3547567) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424633258007) (lf 9297996777246626889772) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505580115) (lf 909805195020582920) (lf 185823505580115) (lf 185823505580115)) (node (lf 111225898279994892218925104) (lf 9002812833374113513498) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1253401) (lf 3211639) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 9372081016405773746266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 891795194289242124) (lf 8120901705) (lf 8120901705)) (node (lf 140204310421719) (lf 8560199068592405823526) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270367) (lf 8043492068447412797464) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 10066599958) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 1108019656671526924) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131196) (lf 9002920932959310135346) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 97318524477583) (lf 6862945487022662680606) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 16510099574) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388457) (lf 10066624534) (lf 132506789388457) (lf 132506789388457)) (lf 3162391))) (node (node (node (lf 113260302041231) (lf 3342667) (lf 113260302041231) (lf 113260302041231)) (node (lf 100617327796375) (lf 9150485880549023481910) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206611) (lf 130849265975304) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880243) (lf 15570108452) (lf 16577880243) (lf 16577880243))) (node (node (lf 50029859659787) (lf 3416479) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107357) (lf 1318920) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 134148203511820) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955257345633878072) (lf 115460666966066) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 161631296618535) (lf 7379409283991684235292) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 1157522971104264218) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 1044913185855143950) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824383) (lf 9076843028238220197958) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3288703017) (lf 7600896314765679738910) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 1044943976006484038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007727) (lf 134150485868566) (lf 1007727) (lf 1007727)) (lf 3440925))) (node (node (node (lf 936845490254913678) (lf 3424599) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825639465) (lf 8043735281518988918842) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 15972810760) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664576181) (lf 945866977925742628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 33537051025421) (lf 6198808649475800924176) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 141297579147276) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 15838576652) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243499579) (lf 127556905664586) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727649128485) (lf 6715398554930970476572) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874766045382) (lf 17248337958) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 106390194915959185433296928) (lf 129751902421006) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 9076870068527682142312) (lf 3187075) (lf 3187075))) (node (node (lf 1378133375436881971) (lf 8043744273325080887326) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439662223) (lf 1107996566926999585) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091565) (lf 9224416954439885979670) (lf 139104396091565) (lf 139104396091565)) (lf 3326247)))) (node (node (node (node (lf 15944059559947) (lf 3506487) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025331) (lf 9372062974519473537064) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448521) (lf 108856348868616) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735727) (lf 111061009776666) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047977422454807) (lf 3375473) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624193450011) (lf 9372081006510169096264) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191327264458147414166) (lf 1108013059601661960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440148023) (lf 129753513033766) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87421577519247) (lf 9371783738148436525072) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 10805690382) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 1044946171204288524) (lf 6241820749) (lf 6241820749)) (node (lf 68727732019261) (lf 137454792163436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 129754989985965) (lf 7527172387765978988572) (lf 129754989985965) (lf 129754989985965)) (node (lf 14631403723) (lf 15570108449) (lf 14631403723) (lf 14631403723)) (node (lf 16443613413) (lf 9003056021156922195982) (lf 16443613413) (lf 16443613413)) (lf 3178765))) (node (node (node (lf 25840603750411) (lf 3260741) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 7822239238048180518958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119861130461395) (lf 1071934784021839880) (lf 119861130461395) (lf 119861130461395)) (node (lf 132507192074449) (lf 9076870025646728658970) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028833030774792) (lf 3342711) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 10805583884) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 1071939182068416524) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371822294) (lf 8781695105466144456742) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1319071) (lf 8043618169236979400728) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 1157533965952270358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 7305586271203111387150) (lf 6376087631) (lf 6376087631)) (node (lf 2089087) (lf 9224416969833048768562) (lf 2089087) (lf 2089087))) (node (node (lf 131404458746023) (lf 8043555122140730982430) (lf 131404458746023) (lf 131404458746023)) (node (lf 129757137707210) (lf 16778272890) (lf 129757137707210) (lf 129757137707210)) (node (lf 136905372803273) (lf 1125982378402283542) (lf 136905372803273) (lf 136905372803273)) (lf 3326231))) (node (node (node (lf 1187857) (lf 3539277) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 8855392018564662329398) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482325) (lf 801731996492808200) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056519836713138) (lf 16509747236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10404368998033204142090) (lf 3539325) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 141300532297736) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 909818389160312844) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360920) (lf 134152364916786) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 100067236446375) (lf 7895918118056491204636) (lf 100067236446375) (lf 100067236446375)) (node (lf 14362984647) (lf 294945) (lf 14362984647) (lf 14362984647)) (node (lf 17114587343) (lf 1125977980355772430) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099197104318) (lf 9076870049835984470086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 1062958372368515142) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 9076599807470062682134) (lf 1941613) (lf 1941613)) (lf 3408159))) (node (node (node (lf 12147990681) (lf 3490139) (lf 12147990681) (lf 12147990681)) (node (lf 8120639513) (lf 9298140900131284402234) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 891810587452260360) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641205973) (lf 1126010965704917028) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020239958028) (lf 7600761199080276983824) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325179) (lf 1318924) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 16778215436) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140411) (lf 135253487173706) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 89464347826477860678565896) (lf 6862999529118679597084) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874766045382) (lf 1125991177113255974) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105567) (lf 137448483930126) (lf 2105567) (lf 2105567)) (node (lf 3260675) (lf 9076897092324469669996) (lf 3260675) (lf 3260675))) (node (node (lf 102816619602099) (lf 9371927861033094037534) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 1157560358258262098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 9076897045045469675542) (lf 139104127393965) (lf 139104127393965)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p39087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2984523808d044e021c4c4820b127a14a4168856f017e1f0c3c487d511aa03f439580c7118b1b9c15c456f8eda1dbc533877114ca01fc2cd8a590b3e300c3318a610cca291c2c68087127a164419d8337141901fe52c85df0eda1dc4532877314c61dbc53387630b1a161c81c807f0ad615bc25984bb14c224f4230866101022624168872d11aa1e2482588a11236077c31b407fa0721dbc3b6877114ca299c2c6858700fe1984331846114c101fe52c85df0eda1dc4532877314c61dbc53387630b220cf419d807f131214a416890510e5a0c6446a87891142412203fc77314b2177c3b6877114ca298c3b1807f0dae23143c588a32096246c82ac1df083618da829c2cb0e5901fe13f827b127a01fc523505185a214a436b872d209f230c826c8d711a9412e2c8833d067601ea824c637083601ec48d487188a621c446150478ee21dcc2e450438fd221064408840a0731dcc3b786030eda1dc45328a67066e410c2cc865d207141162cf90438c9e166281ccff72072291a820c5a3207f0cec19b818ea07b1e443e5503b8b2240ea52cc76d0ee229943b98a630b4a29642c885a3207716341c050398cca2eca506c381031e29640048a0ca06f196c158820aa06b165c1055033887221ae000886b113a1dfa818c2b101d540be08f80ec94bf003c3f68795919e1e523fbc7f714be0d4a816c49306bd40ae3b6855f0b2925d62e086e4859f0b3c16282c112e90b3e4b782cf133540a6807882ea04f10941bc500da01a03fa80ac57f0eda4052812c5770e9e238444150238602078c0ae81c2a043050416b82f9067d407e32685988c931dcc2158648a03b14cc1dd501b8ee6192280cc82d063d405e21f84410cb21442803d007063d40563138404a0271e44447501182ba098a807c78b118940362bb87d511ae2212805c8d70ffd21c646b887091171e3c4458576a013200c42ec88d10b9401e41588e191c623823dcc8d10f713a0e74184e11cfd401646b881890d3038c43487cf91721f3a801c2ad04a2400632d820a9fff17143724ffd83d20b6c0ce4ffb82863f9c2c6833e9ff3194c2cc4ff785b6089a7fac59b0b313fce262842507013fc629c873c9fdf2e145c1833e96ef2dd45bb833e9fdb0c243a981c89fd70be41594fe98cb616627f3c14301893efe17d82b8825704fc17e812a8fdf3efc3f74fe585a23f723f8c7f11fc722e43d44fe189221112411c8e310453f7e3a986c69fbb1d9c294831f01fe20b47edc8d70fa93f663b586351faf0c7c45288a710613f5646b88a09fa715dc43d88e311053e5632b859890db238c43a486191c621823c1c86d0ce21e0c4584bcf8fe61eee44e87ba947f138c7e34a0582a21dcc3b6833b0652281451f865b0c4a189c1e181a503860fe41f98599172a2e342ea8ba70b362e8c7ca8367179d212e440884a8efb1df40004fd18fc61fb27e7ca1b0f9d3ece00087818f061e023c3c7870fed2f163fb835514bf1e1c4264a3f940a05443b987710ede1db42c3857f147e194c385870d14be189435f86c109a60a5428683c308c608a41f58bc503fa3ec44078bd50ef71dec4238354978b2f2c7e28bc4947f1dbc3b68331065228fc2cb8fb29f93042c071804d0f9a1e9e46887a69f7b124c05a4a3f940a1dcc3b68a3f0c492cce52e815a947f0ca43b7876d06622ccc51f4bcf86a2055c5aec84b11021fd2599c3c3179e28143b987711f7a140c1f983eb171a3f245ae8b3300323f343bd884706a20d841b385c718093f363bc80009f931dcc3b8876d046a189c0d2815b0fea1e0c425835506a211c41b085c706ce2fea7dec3290ede1db42c3857f06623ef42864bcf8ede1db41988329179e2f2c7dec6591f652f3e5e78a051f963ef421785870afe134c7e4850c9f971dcc3b686249f930f0c1f58bc51f8f11c47e2c3551f8710e47e0c8471f7f23444334fbd8ede1db41988329147f0acc3874a058ede1db41988329140a1c3c385865b056528661a48a0990721ddc3bac775000128165048a3f140a2eb23f5c7870fd528165ce85870b1a3ef4230815106520cec0e2876d066e3e4c2cd818717663e542268a190c3628127dec59f1f2528fe51f85990cb62e127ddcfa710c93e860008fa1029d3ee6440886c9f6f00b45864fb5913a21aa51fca091f6a19343298b9d1766161c2bf850d1f6e05440f98329066e09945d6859702a21dcc3b7858d0b0e0cec19481c51f2618041cb8461089a28fa7dbc23517713ed60f9876f0eda0cc41948fb385661c327d8c43903fa3ebe436888110293eb60d7815a941319642818a089f5705bc0ac4a5f8ee21db419b83290d7e1b0424a826294bb1fbc3bd880f03f928fe52e8a3f0c2e297a7d4cf97101d3e9611a81fc960320343f1c8cf0fc5287e10981fa8f3f233c3cf4813913a204a50dc8b90ef928262cc8bad14123e4a509c199160128260a88329067607142c8858d0afe0cdc2cf859b030e28247d283fd06ee2e547ca8ba3171a0f241b38a1294133e5419b833b02a2061c5dc8a0917661b2c5d14a098ee61dc43b68a1f1436185450448559f3e21527d3c8cf10713e963b8876d09221afa7d1c0011f431f8c46787749f3f23444234f9d892611127cdc3c31f33118c1af4f9791a21fba7cacba302de2d927c9c5d1174d3e4614a81f69f1f05740c34f8d8b2216347c5c35706ed) (ReplayFast.packedGroup 6 0x3f2034c06301261dcc3b6857f067a0ca40978a0100fe2ad4066854315ee114c4a2876d0ee21dcc55c827f09761dbc55d82d10a5204e43b18591067a0cec07e87d50f121f0c44280bf0aee01a483244538eda1dcc194857f00c6024c19e812f140203343b78abb05a214a409c87630b22161c229407f8ede1db43b98abb05a214a409c87630b22161c3ef807f128a114e41080fd16b61f6c531878f11ba4184396407f8fbe1db43b983290afe018c049833d025e28043b78abb0ee22ae42c68587012e0254557807f08a61e2c554843b0a1e128435d870c8f1709fc25d82d10a5204e43b8876f0ec60cdc19484470cc62d6c07e8691044a1f54416826688a7018c3b68773065215fc049833d025e280404a80970ee22ae425d87df09a61dbc55d82d10a5204e414a88d51552198c5ad80fd0d2208943eb8b570f163ec443984528fbf1db43b983290afe018c049833d025e2804198810f01962a0c50b8aa9118a1f7a50bc76d0ee62354042894491ab1db43b983290afe018c049833d025e28043b78abb0ee22ae43b1858d0b0e12ec13f8097155e10ec250850f0d321b9c46a866108c1235616885290e52413c369482d8f121a6446186d28fbf1dbc3b6877315760b4429481390ee22ae43b18591067a0cec33184b30e52235446e87890f1e22143ed8577152e0ec451c8397154a103c83240a986620cec0ce87730ede41da031c76f0eda1dcc55d852900c61e243b187711572235405485df0f62292c168872d0cc6023c55440a980c61e243ea80a9174e1db43b983310676068c51d819916c9045e3b687730b220cec19e807b124a23543ea876f15760b4429481390ee22ae43b185870cc61cb42ef8a9700560f0451c40a98eda1dcc3b78abb05a214a4033c13901fd018e3b6877302721dc455c87c300c6251425d827f0175018e19d833706620ca47fd876d0ee6164419e833b20ca1db43b88773157202a455784ad110a1f7c3b78abb0a5204e43b18117061e09d403f80a5140215242bb811d00ce018c564411791861db43b98a1714961dc455c80a9155e12b48208885105a1f7c3b78abb05a214a409c876306620ca418f88210da61a7c03f80a5140215241748577150607fc15980c72106045c0338ac8a0831dcc3b6831903ba28743b687710ee62ae43b1882120821b5a054c76d0ee6285c52588c3105a1dbc55d82d102721dc455c87630b220cf419d80a70152280403f827505de0c7c410808700f62aa449284b303ba1b5c8208a1c942f1f0c3b687730ee22ae48408945142e12cc0428aa8a10722143ef876f0eda1dcc55d852902721dc455c87630b220cf419d869f00fe029450085490aee045c01a806300ee249250bc76d0ee21dcc55c827b0ede2aec332876311861b5c2d1876d0ee21dcc55c833b066e40ec0c78a16a10309ec09c84bb017541fe3b8876d04b2195c36047fb914e1fea834c13b20d141f618f80bd105e41ee46387c4a0f320bc18f50779472181c81c8ba6a05340a418f50158ee61db42c890150c55283609d8a0ca0eb1f1446387aea0e72aa40468a4aa0e316442c6833b066e06341bf9048a0df2abc04c807e90431dbc3b6877315761dc455c86630cca2aa40438a4a8f2323341218791104141b6471881aa0c3177c1e05053919616a644687c8800f16a4003503f81523f9a54bc2d101fd1ec6332905283431dc43b7876d0b2216342bf84470f62198c1bc8bb30b3e1a340d0864b0c9e40fc24e8a1717b62b9c6028bfb06d211c454b4a658f1e04ec3e480be942f1dcc3b68a170b4a418250bc7730eda285c54c491b8b4e29923d8c7b112352f9e3ee8882928f15dc493c7c5118e221a48dc76d0ee2251c2c8858d067a0cec1bc8a9d00f6249c002891b149b166c7ea47b18ee21db45f38669010629323c6c78d0f612f9e22380830ee21dbc3b685910b1a1a445f3837915da0da454e47dd91c61f72835c19d0c0541a605f8a6101fd419e3549063901e22de46888b68eff1dfc00050598ee21db4360504b92360dbc82541a18b1a16441bc81a094c7298c83150398ee61dbc3b6903920b22aea831ca3920c62e9a832c07b1249418e83185e920ad24f649e8a3ca0c71dcc3b7876d157624f481c50618b56287282fc5e9174d285e2d38a16800f001c573505d893e1afa82dc7710ede1db455e869f156541662f68a3ca0af1dbc3b687731576164419e833b066201ec0d18929147a00b42f68b0ca0731dcc3b69038a0970da45ed50498ee61dc42e7876d1572251450e8a990b56002457350398bd217bc51d4fd58ee61dc42c8858d06f2171a5bec34915bf410c0a647b58f221ed2561c16d16f92a8641188c094cb000c5734a399472299449e4a3994ca1db43b78aa30ee62a8451c85eb174d1ffe7ea87fe94cb1dbc3b98a5b0c0d298e3b9876f0b3e1802530c7d511ae1f0a452c78d1149296e19d8a598662067248dcadf06ce2b9a34bc8a7109d1a4634b85970d2106863b987710b3a171a03fc76d00fe296c2c8833d067601ec0d0891a80ff01fc523c5910b0e0f02513c5a3070106863b6877314c61dbc53385e900fe0cec1988b0d005a06845134a0d80e226263d7878b0f8a02fa49ec33b0662068a2b7cfa7108901fe3b6877114ca1dbc5338763066e0cc419485df14b201fc2cb859b0b3e1b045618c0518061b3c33186650d9a)) (q (ReplayFast.packedGroup 6 0x2ea03fc6530e19001e3b7876d067a164419d833100f624a4003819d0eda1dbc5518a3d005a01fa003c5910676001c3b787730b1a161c19883bb078203141f6835b0702166c83540c58bbe018c3b6876f0b220cec19e807b1252106c0ef813d000e00d43b88abd0ec616341bc8a9f0b4a4154454888d0f662e341b4806e814f1fdc0ac40a5827a09fc25d898900dd001e0038b2080f306741dd8606800f1dbc3b68771067a16442c6833b066e01e449480e5018a001c05380a514ce1b1482d8af100c22c5a003c33d0eda1dbc2c8833b00f224a41948a03007229140e1876f0eda280c25b80070b220cec19e882d00f224a401d8aa706ae0cdc2c680e5018a02d401c8a450fb60cc412b815d044e28848238a4f0b3602143b6876f0fb61dc455e8aad0cce2dbc0a3893c81cb1db43b7859106760cf403c89290fb616342c3857f066e0cc4194894908f623542308003109e2884113818520fe039409984a114061e2401c8a6702ba2912072c33706761db43b789490b220cf403c892908f623540018a21030a05443ed83310b0e1634230884f044e07cc0308771157a12ec13f813d0afe0ca404982570176299c05687c10f8a04c447188c7018e206c3eb823d061a0b9407d8a8501ca26d223dc76f0eda1dc455e8949097609fc003882d00c6164419d833d00f224a420d81df027a168c1a587630afe0ca421788390126124c81680bb156602bc3e087c90262238c4468875115211ec31a853d0c162adc282840290731db43b7859106760cf400384b700f224a42bf8337065204cc5018039007629145538357156620e404b8789159e299c001826b02ba2882427c76d0ede293c2c8833b067a01e449487db0ee22af4556866715da018458a482d8ede1db43b88abd00c60cec19b882d0b4e063c510482d8ede1db419e858d06760cdc5b5882d12922b9c062818f109e2b0c510484f909e0cec19b82571237063c0b1484f8fb6300c5b5876f0eda0cdc1988227179a084c527482d8ede1db43b88abd00c60cf42c8833b066e01e40c7882c896f246c3b880070ede1db41ae8063153e105c55e84b7069616941b8884f114e1f1c3ed833d0b1a15fc19b8329124a04cc501813711aa124457680c515e2252436780be924b001c1ae849311a9246e3b7876d153e001c3ed833d0b2216342c3833b066e01e44948061000a2524062835d092611845568b15089a2c2241cc655107123563ed8aed0ede1db42c6858715c611842268aac800f1db43b7859106760cf403c89290b221dbc3b68587000e3f542cd83c120ae2a8a429c83710a5231645488c3911a1eca439c1df083601b241cc7710eda1afa416c92912362882410c64b103316742cc400780c61dbc3b685910b1a0cec19b818f06fe28840038a9e8f2714a454b87930e591f6e52d87db14c51f7e24980ae80ff1dcc3b7807f14711f6e2c8858709d20f023c4c76f0eda416c3c48ab28fab04ec13f84bb0176414c36b479391ba1e3e44687da8f17192c2cc478981322d32034c0691362267406c896880d301a44f280cd15011dde32882250411197e3278f9c89df2d545e082a1170913a63b9876f022f167c30140a99fae18da034c0d3019627fa031c0a900c601a458a40638eda1dcc03189b30ee21dbc044808b0d2101a6034876d0ee6164419d833d00f6249405485870662018c4d981070b1a2bb40308b2d022e25140028a9907760de41f683a101ce015a08bc76d0ee6018c03e89b281531db43b9806313661dbc55d87711572198c332907280d31db43b9859106760cf403d892514b228e43b9876f0eda28ec30390391f6d018e3b7876d0ee62aec3b88ab90b220cf419d833706620ca4031809300f63fec492894500d228e40158ac9000628745318b150cca292c7fe807f8c0e40e458640698b2201a42c383ba80d31dcc3b6811715520cec1948331066e018c0498ffb0ee202a42cb80692092171c0c740698ee61db403480c7022e2aa4054877115720cec1948331066e018c0498ffb128a09fc25d807f156a1414284876f15760b4429481390ec616342bf80fd0faa1e24461903b0b461b5c36a86610cca1a64525865f0942080483741178eda1dc43b98ab906760ca4198833700c6024c7fd894504fe12ec2c8833d00f624943b78abb02721d8c2c68663022e1e243e188c3017e1b5c00285a307022a62054c4470eda1dcc19d832906620cdc03180931ff625142c8833d00f62494034807f156a14140548a99000a2b24571802b08a710dc10cc8650eee20e41a440a98ee21dbc2c8858d0b0e0e04230808f0b3a1a3a03fc06900c6024c3b7876d0ee62aec16880f50ee22ae43b1858d0afe0cf419d833706620ca426980a90ace14fc2a1853d154a2804557813307da127c25286550d3203c403f81f320fe3fec4a2907104fe168c36a86c1118607fc3c48a4b1032199410c407f8ee61db4054853d155e018c049858d0afe14fc5528329067a150c500813307da127c217876f157614a403480c7070601fc3c9887b09de1b9c26980f501e20cc415a407f8ede1db43b98abb05a214a409c807e815301a406383830ede1db43b98abb05a214a409c85910b0e03f43e987db0f261e3c43d88dd09d210bc22983c10151114e3b7876d0ee62aec16885290ee22ae43b1858d0b0e177c39686610cc61184554407f8fa6) (q (ReplayFast.packedGroup 6 0x109e213901aa1331274057509783da191284ac8bb0fe5424e05684c30939424631785b0a11f08a40ac508d8e46146c41a4be588ea2f92845c47106a54226210835aa00f401c3a8508786de233a842c3c308c60d62841c43521030d84231835ca0ef118c1aa50738452081a837c493205a0d7420f906ea0e30ea41a4506f86ba3ffc1ba84fea0d7204c3bf50658cb2110c220847f09fd41867d1814aa0bb1c44386830506f9416e389870b05b21cf282bc15d0b9d415628b8348a0a70b7439e5051850e1b82827c3e320930dcc1ad5047868a09b6821814a84d309b41918268a08306940ad503b8cb2110a81cc65906e60dd427f8fff0886122c22b85949577069455d502782ea056280ec459088513fe27984ff0b29404e388873d06421d82808c5350e2140363f18bcc9fff19642224ffd830605827fdcfa706893fde50483449fe31e5c0064fe590960d527eec1830496058a7eac3250666099a7e7c73f0d513ede0dc8c1183020582602c64d10312f9e11b8b2c97cb08ec05147a58f4a210a5f0c27f10692f360b6814a970b0f241aa4b6f8476056a5b5c7b901452d6e3f0831e91c7238c45e4b578426053a5a6c4c10dc12d062698438967f0a540754b2d842607e258bc36706a52c561b58352961b08a4584c16702c52c06365866e95ef0d4c578cfc108692bb67d9881503f12b9e08f805495c705940b08123159f0a0c13342af85520aba564c8850d2e0dc2157c2af067d2b0e37d8598806701840194abd86d20d4a55cc42115712aee39f862c957307c480d4ab782f6052a55ac22902c92ace0b38160956307040b04a59834a2962557c3c306b52ab60d2862f0c512aa6030877d0f4200ca553c1f91602053a552c25702c92a8e12b9036953f059c0d281609533113421a4a97911623aa4bac65b05620822471cfb90869235e7e688d19f3e0d4a10cc2190869233e1d48344918f1cfc35148b989c210e2457c3cb06a922b631988a7914a221244ec6a908721cfc26987128f9712e43e5489b827240323edc4190fb5031609d80c48f2704e43c948938ece41420d0c1391fb9001e0d08006911b04e47f247f7896a1fda3eac7690fa90cf609d833c8ec71d9c3b147b18ed21ec2440c77112e921fe1419010906f1dc47ff46d78ed21b5a36ac7690da903f609c80fc8e9f1d943a747518eca1d423a5c7650e951d363b2874c8da71da436947278ece1c9a038c13d00e101b609e806c8c6f1dac31b40bf827602fa05dc13b017502e609d80b8817b04ec05e47298ece1ca2396c7670e591c963b387248e571d9c39546338ed618ca402c83710092146446887e9053223442847e1911a1f82000c8290001205e41488168f7f20a43df47a590521e923cec8290f391ef644087bc8f4722043d1479b91021e6a2eec8a70bb9218e453886290b7229c42d4809914e2022400c8a7100121de4638876903b231c40e487d91ae21f242cc8d710b121ee471887a9123227445747d1913a1f423d0c8b90f41223e46888928f2f23443cb4889919e22b2443c8cf1121177644d85dc8aef223c2bb4885911215da441c8870aed20ce44285769063220c2bb431f90660c7a3c2c831063d00063c28000823304dc08c411b826e046a037c13d00dd047609b811c880f175c203437d8eda0df23e2c76f0f8921ce09e8872950b1dac82a4a83898a409a540c4252039299e3b78ff094c70a247fb407b828a01ea03ac14500e901de0a28076820f05040834133827e04ca097c13f025d191e3b986468c8b1dcc322473d8ede1cf2372c7710dc91d863b687608dc71dc437146e18ee21b8236fc7710dbd04b609f812c826304fc098475f8eda1d7a3aec76d0eb91d6e3b6875a8e771dbc39d47398ede1ce239bc76f0e6d20be0be831f105e1fe646387f894b318bc1e18628906b0c7c2bb9013106920ae415831e949f0c7c41b88349497047c02b4a4587f20d7a51fc11f01e528e62ed85d31df1101e2e88f1e880311c451c41cd880e15f420041c7838e0c940e647a980321ea2403c8e3100d28f67cf87e4947728ec36040638c32183c0314a3b84c2417251cc4df1f8901fe3b7876d00fd280e5f28be917b62fac501874100c528863b7876d0a12194c3854a1d9f3e203a50dc6691561285e3b987710b22163419d8337030a0de42e74a0588f20d52501cbe50c622f82500c6cb0d4d26d628283a093671dbc3b685030e1526c61aa86a7109222ee44e88ba933b021405749898a1228124a2c945182125264a48bb892d32f6c602847117f525265ce8471171925165f2847117f924f65e2815a92533e5c41d492782b61e0600087810fe9235646a892917d1235649388d492532f5423a8b3e924f11c423c8b40924b095c05a48d597fe11cc5a64875823e02d2429c3c3147d211e1aa87798002211c4688778909f1bbc37a8006907301f4056482d823e017240dc03b007a270a3d4c10b009a000450d87a88fef04e413e80be8f9702fc1b888530f951f6e00281d90052283233ac6750d0a16621bec5550ec10dee1bd858b06f91f26212852d0b2918d63b586348f8b1a2429a87388f671dbc146867d0dc11e2632b84448ec70b4439544b78fba1f0223dc57717ce047219ec4af012e02ea07fc13d0056149c07f40fb82720b3401480fe81bb00047e780dc81cb193c22d8442818b09fc25d8577124e) (ReplayFast.packedGroup 6 0x22c252acadf068d290e521893c949b0fb41d04a478cba111251dc54f05ee409251bc2f70ea128d622682189467268c4f580cb14e526fe28380ec937725344df80d3137528be0b385b2945b223c45b85b3161a1a9a515c17502ad28a623c823b014d289611981f8944721041a34a2194fe032c4d741d583aa24f649e8b94942f006482c4a158f4e012a49ec5d51279284e12b80ac94071f8c0a6493989c210da48ad00f11051dce22683468b0f204c0fc41d58b2e001c3b7876d174e0754269870b09df174c5e041d589de290c5c6876d0ee618941e181d50b2e189c87a891512923f142c344ef89de2eb2136c26d068d24563b8876d0b1a15fc51d458783aa2e72277c5d1127907564d98939122a285426985870b220f0c0ea89b30b2e16342bf83310652280c01a82b9175a0fac80a81a5142e13bc5098209094a023c2204a17967a2d5400c8fc8942b161c1cf45918a0a0e7a2c3c5910b0e001c1e04a138ee61db4277907f21ea189c5d64a03975a24541f98b2093cb276c4e680991269251637589e49273175c5e041d583aa245600385910b0e0f041ce41d583aa124c5018007122a10ec523839e922b0cc419489b3056a165c00387730ee21dbc19d8337088614141cb84ef122a1674113819f127228b45128a33146a28ac51b86670bd2302a49cc007128924567c6904b09de0cc419482b5000e1dcc3b78a6d14de417c53441d583aa165c20bc45b088107562cb84450ee20e5c28284411366001c3b985910b1a15fc19d83310652023c4ce8085011604c486985a1034601ec05883ed142e0de412b82b9128a13bc512896f145e24e45198a35145624545148a2304f612ac0ea8417005600145064a03942a0834249849508c60f0c4d98597000e1dcc3b683310652284c2ce868b0886141415c903504ae43d43138a0316ca25140a7877b0fc928564d9859706620ca41048207057202ac8214a139366001c2c8858706620ca42d08a1704ae40d415c850507820e7a4c4c723106925a634c874e928b2e9c5098b64927b001c5d348d582de055a40ec3c312791b4687881fa8cd33f440ab44e98f0e2262121c59f0b3101fe114820d040d01e67d38346800f01e43b8876f0eda16442c684e91fd629341bb807f000e412c5d18bb90d962a6c3748a9c800f01fc2c685911fd629341bb84e90cc2161c2bf8945000e30244d98461093a25a45fd8a8c800f001c4d98bc080c7439c3194007928a01fc4c48feb21ea05442c68591149a0ddc27486610ee61dc43b685870afe118424e8007151a2a4c5488a8f11aa151c36586d10c1a169c049874b142a239c0ae881d14aa0bc412140078afe01fc2c68feb093a161c274866108c229344a28a2100c60f0c4c490f50b220ddc3b8844d17fe001c3658a9511aa1a8452b825706a22f2c42488130cd128862c6859106ee19843b8858717d62f6c5f489b30d96118486e8bd4928b3fac526904a909f2bc41aa40638b1a16441bb904b1f9619842c685870afe2f044d98461093a018c5fe89451441018e2bf858d093a018c4a48a8a80ff3fac526904b00fe3f2c87b407f93123fac87a907f06620ca403f82b50b1a164452683770ede1db45ab884f14e21ba45374b57878626247f590f520fe01fc5e88beb06a221143f18fa716ae2dc61d1834496af13a43b9876f0c0e06445ab8b70a1ef43dc2eb8baca1ef262487a907f00fe2f0287ac7730eda0cec19481c503860fcc31250dd889a2a42334c57f0b1a12743b8876f0eda2f541b38bff0d962a6c54a8a91153a19a435081f880ff0cc4194807e94431134546407f80fe288415946a38d961a8a4d9c65913654166085804ca0871414076808b08853fae87a859b1312290c2c8858d06760ca40e483ed07020d6a52dc3452086053a521c7730eda0fac31244e99766296c2744989a1ea26242cf8bb2931343745d68a4300f243dc3b7876d06760cdc19883290bae2ee45e090590e1a1c2c5108feb131241fc5bb4a43a1ba290c5d64aab8fd2052a521c66121ea166c03c90f70ee21dbc3b6858d0b0e175c5e08ba30e16140c3658461173a1134555861b1485440e40a81fca20306bc0ab50ff80323eca219c44d086543f63f1814aa1f7118404850f980f60152840d04d1065300e84085b297f72fec2268c02a1ef165c87ac76f0ee6296c30150f390820d12019c01300652aa60098aa8a1e33ebc21b50ef8fca3e5c0ac50ed8f020562875c79d109943a61d18606a1cf229447450e58f5e438e83d80be94cb299418f40798ee61dbc2c8858706760cc403c50e186ce3fea86fc56f06a13fee1a88ffb108943763b9876d0c4d1d160ef841b05a214a409c88dd11521cac39686330c6e1b443a2831ea1b7188c3b050d9850e1b8a86bc53705ae041a86ac52b0a21434e8668053073943460c18162a19f071c0e481e302c543361838130a19719642838442a1931de41a850c78d9616ba862c3610b95430e02e90c180ae42fe0f2807aa17b1b243534ab5834a2ad285dc47106a92d1650e81f896872d145a1833ea1731ca485bd04d203142d623a8434a16708a40b150b1846a0562857c23b02b142b62318851888e1102413c851104d42ae2838ffea15308dc0fe50a7825e0172852c7150cd9428e389870d0a5e414a850c6cb0b65427e2268670a13b08d40fc466d8d9619b284dc16702ad)))) (q (q (ReplayFast.packedGroup 6 0x222a374c589065e1b9c39d813f028201a48d391a50b120cbc373873b0dd229fa8d5c5930672170480d51a980de1e343c24b5b812a09cc5ad811ca34f04fc0a086f70dda29c28d2c13f02821bac537ca6f13c5468e12c8657040e195c12c87530d820a340b191a30d0216628d1c2590cae1d4c3608fdf09821b942dd8598a343195c105519f850209aa8ced13b0579466e1528208a3330e0421584250c0d44668c29118a32f12cc33186d2a32b039c083c531020d464e602875ca32302ac2ae812ea31f12ac2a28576a31b0a3434186e4a31707ac03d5189803200028c3c261207546161ae841f06bd17962f28670a307192c121518185c245fe0f0819ca2fb194c389517b80f20d3a8bcd14b09c621a28bbc39f083a0e828bac64d0e5e1c428b9c88f0fc945ae2b1875c975b1134580458d883a19642c686591ffe2eb42215167868a0e141a8516188aa120c21f515b855a0954105401f803e456a3bdc77b10cd2bd60cc814a803f134c8b0916b072e459c57a83c3027e050c7e2846308e602bc00f4af587863f142318473027e050c0578af4803f0d2c2c7859306f22b341b4801ea2cf2e248b583972112459a8b8c7530c4945be3288598a2db118c057516b828a04fc02b9167a2ce2bfa8b4c22701212ff60a0813f065e0c9c5fe516780262c7a4cfc13f0286098405649218b2616242cc859b078100960a2813f00ad007e0a28141004a248400f899e96bb2d741a85165828a04fc1f68056a2c7110433f86bea2c3456c5cc850522bf2d4c00a8afe8fbf04fc0a187dea2bb1b64347515b95fe1f4e00b8b9081fb03f408c87dd0fa5456605d907b20f124f6186830f127a019a8abc2d10e5145563288206a2a741ac0fe407980f2211247ec33506720612012c1450282008c01288fca2a30dbc1b38adca257196c153870c80a3108c0284289851244aa8a7c36f0d960d1c89785b2a29b0da4514514b89c610e28a4c2bb054a099a8a3c20705a6082a8a2c3cb108d41d60ef841b0c69129e13f84bb017a41d403744a3894e15ec251514380720bcc08e51418506078c7c7448f84fe1b4a095c65d2286082c09582fd0262123c8a051438cba0c0c60481312283155c222513f89c610da89ec16502c6081c10582fb03c60a2411182baa277131425e835ca2731b1c36084850dc944de2bc8585080544d62269133886a3eee7dd8346a2630c142ad86bd0ec144be4208896a1130fb41ce504ba096422432346498c92422480d512d8e5e1c32895c28102c544a61f9839ca24f130436f51258f2a003a891c473086944862a98404a23f09740b2511d850a058a88dc7370e7a15e429787610e2544661c0835ca22f0c2c2b18130a22b14bc39d5113884601ea0f2c3050ebd01de143816280a307940288076a2230d9c1a2510f889a114a886c5550e121d72885c3092019442638791078e26193439e51058abe43de182875ca1eb1894878c62d03ce406a873c35b06be0cc62a88330a1bb10a403d50db87560d12869c55d219942e68408728a0ff137c21b506f8f2e20ec1a3506586de0d1282fc4bd09494166030800ea09710ac323504389961b9281dc1c102c940e6810800ea06b126c05843bf883a100a1dec3bf0b0a0ef2812c55f0ebd40863ce8842a02b0da41a2500d8abe436a7f7c28f01593fae3658fd1979616ca7e5c48d08893f261b383469f37140c7ff4f93820203aa7c6c8bb11290cc625f833098170a1c86c86e50d5e090a604c303015615740994a13827e050c5094bff88e63f125fec2b501d52fee0b68157201a1fb25f5c65d08812fa6301860505ba2f6e29c873897ab108431081e70c8d2f461b385b106a22f2e4258896978315740964bb981460d545d9c7bf10992eb625e8ba78ab20af25d1c7530d7d2ae6313862d157205825cecf9f0f2e3e5c1a9801102b2118c05b8b95845202c25c6c503073d2d9632d820896af0bf42ab80e9025d1a7e7cb8f9f06a61a7c0ac4b558cb6081a59ec23321d92c8614390510dca1abc7fa4a9d8d6a414254dc4c10dc52a5625e843b09410b5616d82d506560c8410482668ae715ac2b885730dda0bac85c4a93892a19542204837852220da548d00b0335199613d86650da52a3e0ed863292e3156c18286bd0eb9245e4b8802b005e245a4b8c971005a23f2546c1750b6613a40ac4a61897e13340584a438b7a166250dd01b13671cec4a4cc050e7924f653080ba8f93133c37247718cee16623b7c50320751db631c8595061218922cac6390c5116362968533088515fe31c860489ff1e9c3dc804d1f36028a277c183049a058a003c00720710cfe003906e8677001c8324337800e13fa157c007055d0cc600387c88653001c81042bd800e165215dc007067d075615d83210579001e00381d514862e320eac93d09de252426981d506620ca43b7876d0e1e0e841e18295151e19345d9833706763fbc4d98b9d151a2ee42c6857f069611c424e877110920d523b8c7710ede204c7da81fb086a199c50d4949800e2e9c277893d13662e745468a9112922e342e88bad1f960f0c7e24a91800e290e5218f9317592a3e0ea893d09de1dbc3b6833106521c2c38685090565075627781d51fd12a3627781d51ff113be00384ef174d2a2e1d183c3073929c651089fc94df03344cd4a6d80263eca534c8411161295e33884371f72) (ReplayFast.packedGroup 6 0x4fc4858241026a050419785930b120ce406781d303be270c4fc8645135e182c310861f13ce27bc03491090832152c39d8751235e2a5a7c7c72913f9033e23e80cb027e24dc0a2890b026a1d34161907920f60c7c4d6878f019e303607f8ff694f317ac532c19f137526be2c983390b86406a4d6c005017d1d3609f876b0ed227e48d589fa88fb05041978589028611f44d7873d0e9a245633e867b0121230600181dd14c91d362c4832f028211f44d7873d027e258417489370b260ce44d6886d203626ac460874d122926ce1978339033d24560a081451202077c25d827f0ed2198409f89610b0204d41938a4f1056233440386d7091e16942d38699134225b43b089b3122a00e401d897d201a269248ac60b027e05044b0813516b606cc4c3891512f926ce0a0813f12c2163c2c9854d0a9226947c589a8922b0cd419c8f8e9183050423e89af0b120cbc43cd1070e7521de5d58ba10c622e92436c589065e26ca3a6c2c1033e25ca38bc581064e20848c9447d827e05044b082e9028a240449b85930e2a0b1423e89ad04fe12ec38b870f0e9a168c43681d903a6077c4b9897d1356187c84b486d8e2a1c3c25d827f0ece05040a28901027e25842c08135064e293c41588cd1156201c36a86990ec2182c8d88fd91356187430f89a512fa00ec0d9474d8e2a09fc25d87170e1e1d9c0a081451202160409a859306720c9c80d89ab03be106c52788cd0e9a1b547ec86990c161d823a6c8df0e2a09043a687270d9630343c4c6530e211d360a083390b26406c4d5813f0bd21c7c5194721821e02ea38fc5930b120f0238bc76702820514480813f12c209042c081350b260ce41938c0f0e2e1d74034854f0e3e168c80d89ab03be18c4803471f827e05044b0854f0ece051448081350e3e26ac0ef841b149e20d446687210dad1c7e09f814112c2153c3b38145120204d42c983390c8a182c3a888e711d623b48078a4f0dae074c390897d1116188420789a48e2f1d9c0a081451202090409f81350b261a6438b85a30daa230446688e1149e07640e981df12e625f44d590970c3e182c3a680688e2f1a641208c0f0ece05040a289010b1e04fc09a85930b120ce480d8c07135618c40ef85a70bd6293c4b6897311da23343a686d3232e19940348661134e260453184610cae082c35e878888fb0b143b38715027e05044b082e9028a240449b82410b1e0cd409a8593067211f43878069181e1c5c80d86e30dca301c4d586990cc218c40ef874d11ca23b48268a4f0e5209e429089810e371a0c4d34717848205040a2890115e6001400189a10b8a25b2374c00315e511f638a858f0b020cd4193847d0eba1b84326871088fb04fc0a08961126e050c35986b1130e02cc04a8b388483160409f8141064e050c37386e90eba090435986b1016611f438b89370e36032c4d4898701362ce238dc13f028602cc4e889f701322ce238bc13f028602cc2c4832f0dce1cec0a281350282164c19c89dd123a29fc4ca893f14f229443b3852905a2026c257854904e60bbc5a3871716961b6480d8a7b03be106c41a447d8dce1604193875d0d321d7c2c4832f0e7604fc09a814309ae138c26e8299062625dc3b3871b019a1c744f289db095e220c43b847c8e371d9c09f81430166051409a814112aa23ec4c18993012a09cc17784af08fa2d1c43c886d0e3e40f4415883100d602f214cc13f02821c6a120c6e90b120cbc373873b027e050412082990e37036406986f112cd0a663738581064e1d7434c875f028a050453782990e361c7406688fb0836103c4cb861d131d1c6e18984bb04fe162419786e70e7625dc3b384dd09ae051409a81410b260ce448a888b0b46232c80d86d30e3620d449680cd11f6077c4cb492d828a04fc48381df13bd0a662c4832f0dce1cec4bb83130b020c9c3af860b0eba1a64496829894df04fc0a089e1019a26624bbc13f028229ba496c14502821c7406682f311f625e420d861f132d1c760a2813f120e106c20789df0c3a275a189c13f0282050c49680cd12690a66188830f0626137426b813f026a05042c983390976245444585a3119622a480d86d30e2e18cc4ef80cd132d09063738581064e1ba43af860b0eba1a642c4832f0e76051409f81350b260ce40a18241203646b414c89dd123a29fc49f8a7d14f61d9c168827f0976077c20d871d207a293c08680ba8533051409f813505320a7c49b80cb13f627f4485897713f146b60a281350282050c4ca89af135a240449889ab05320a7c4bbc76704fe12ec0ef841b149e1c7646688ab0da61c5c31942418dce160419386e90eba1a643af8589065e1cec09f81410b4646b41508299053e1c7412088c9935a032c4fd4241926e1a640a2813502821da413f84bb0daa230446488cd20da229452791b3122a46d4065854d0a92043c48089a5135209040e986230d7a25da8dac60b028a04fc485907503a627e430f89c2a367182c0a2813f2362032c4859075081e27e430e89eea363182c0a28141120241d420789ab0c3a269238ec589065e1b9c39d813f028246bc4d7871d174946be065852913f924de09f8141028624dc0658930922b1da413f84bb122a1b528d6c60b028a04fc09a81410286277448e8a7f132a24fc53e87670a5209fc25d86d51192232c452907514f6187453a854d081e)) (q (ReplayFast.packedGroup 6 0xc4c120813512ee1c3c28d8c0f182618c460386cf14de09fc25d883511161c8c46586d68d9f05140a088fb15e60014001898b0b8a25aa23dc1450282033c06688fb07b6265c20d81df027e067c034876502aa150c18982410b1e0cd409a832f0b12182c3a888e911d6229431a85a30d9a1cec4bb851b111612ec537847b0dc91b361978589221111ee33088e5209a23ac09a81410a361ca444582cb096a25fc341899087b704fc0a0819f00d21d940aa8145019e033447d8543062609042c983390c8a406c30585a310da1d444bb870f11ce23ac476851b181e403c1ed8a6f23561ba44b543db828a050447d813504fe12ec36b888b0e46103c527898f03a618844bc419f82aa05140a080cf019a23ec2a182410b1e0cd409f81350b260ce40cf89970c8a406c2a5861d10da25e44c7805b0e4225dc0e98039081e2ca459a87670ea6301459786e1165629bc36686cf1311067e0aa8141019e033418982410b1e160419a813f064e050c1ed819f08f629bc35986b1130602cc04a8b4f0ea62b0223dc60b028a050406688fb12f200e420d81df0ed6035c2a18313026a12ec390888b1062202c45487dd036a18d48a185a7012a43b20cfc0cf019a05542c08327033d0f6e0aa80cf019a160419383db033f1d8434c847b14de1c840678313097609fc0a28141019a23ec20d81df0ed605542a18135065e162419c88351116232c36986610e7a067c167447b8b020c9c3b081450282033447d841b03be1dac2a18313066a04fc09a832f0b120ce40a186b30d62260c0598993012a09cc5a384af169218c45a186d90e7a2d2c846897687b705140a080cd11f6106c3b58543062604d43058623131e00ec39083db14de1acc358898313260254257847a87b712ec1ed472182820cbc2c4851b0a2e266c4c8847d8cea1cf21edc145028223ec20d81df0ed6163c09a8593111620c445488610c6a0f6c2d185a506960dfc4c54155828a050406780cd11f6035c1898241027e0c4417b8111021a0bcc177806912f2260c2a586b3132e29bc20d84a700063ecc4b587f5152e05740aa909716fe1d4c8cb40cf827e050406789dd13f629ec23e82f705e601a42a58a4088fb05040678995027e27742c9833913f629ec322901b10da288416885290c16050c49f847d14fa12ec13f8721028a24741208135147601a42a7875111d623b44458a4f081e074c53a8621148128ee2c983390c8a051448e813f13ba04d42a5861d148229d40e9854d081e20d251bc54f146d27ee0a180cf127e11f453e84bb04fe1c840a08995028a247409f89dd026a0cbc2c4833903be106c3fb8a210e7a27ec08a82cd236127ee0a1893f028a247409f89dd02820bdc088810d05e60bbc03484a71482294438b80032282283a08ac1150836077c41a831f01f2230c2d48873021602ea08ac1df02291fde0ef84bb04fe0b443fb8115822a043c8ac49498b5202ea3fbc2d10a52106c0ef84bb04fe20d408680c488fb1c840678143127e05044ca8145123a04fc4ee82410b1e0cd409a832f0b12305423e827d04e609e45078a51149246ac3598a7b00d2106c2a787f70e7a1b8441b8a210d3229ac29484b914751fde0a1893f0282265409f89dd026a1984341867d14ee288429184b521711c86067813f13ba09040a0832f0b26162419c876b0ece2b1c53d8a211292406a23ec0cf2352305423e8143127e05044ca8145123a04fc4ee82410b1e0cd409a832f0b120ce418f90190b52464c8268a6b0e42283c00187f714ee27ec39e86e5144216fc294876314f617ac8d8c1a314611c8606791a9182a11f40a2891d048246ac390841b14f546a609f89dd02820bdc17780690d66294260ac141019e265409f89dd065e162416482d1149230545104721828624fc0a08995028a247409f89dd0b1e04d418f90190b5241348c98a6b106e27ec53b8523096a1c8441a51938b5212e44d649fb8cc219ec51085290e5111f60a2891d03ba077c50791ab14f5033e1208145027e04d40a0893708fa032c161890b019e159c2b8856b096a12bc25c84bb13ea27dc4f389fb14ca1ac40348f8f220e293c0ee81df137226bc4fc51078b1e04fc13e82791372271c34188369f1f163c19a813f11da237c3a786990dc2198433d8f8e8d63163c2c08335064e1ac4560c6e323261b82532c13f02820b9417589d10e9b1acc03440cf827e11f4065814512160b0c49b8141019e26e400181dd04fa1d340348ac113f2106c506813f02820cbc19c802914c9230613e88c09583051409f890b026a164c19c86450c3a152c4f7805b1386103c40d82e7158246a23a6c93704fa051409f80cb12160b0c09a876505d62302067c13f08fa032c0a2890b126e090409a8141065e16243a680cf061e09cc13f827913a227ec4e391ab13f2106c35980690e8e1a6435a89f70a8e1d3c475888b235e305633e873c8e8f04fc0a080cb0d6601a40a2890b08360b0c2c78335026a1ecc3719051235e27f438785a30cc2305439488db11ba2294445874720e91ace2c78581066a0c9c35986e323264142067c47d019604fc1208141019e0b9c17282eb13862744034815d152e425c88391978b020cd4193875d04ca196c38851078ea62ef284bc339064e071254bc15d066a0cbc2c483390e7a1c5c0c3454b8b260ce430f8644819f11f4065874d028a) (q (ReplayFast.packedGroup 6 0x4fc47a815512c6106c0ef876b028624ac120858f066a04d419785890672168c1ed86990ea61cec60789670a360b142f588331106222c4dd904d201e1ca433086e512ca09fc2d38665063e252c4a882e514c6254c12c818687b7168c0a0813f0b1e0cd437189650b4a0f6c4ab447ba1c6220a1edc58f0b260e020d0c19f0282033c06880d9028a04fc06988f502aa258c20d81df0ed6050c49582410b1e0cd4197858903421cf44b3851b058a0f6c034870f05d6303c6098631180e11ec25784b90976257c4ab89650dc216e4356859888f704fc0a181411256163c09a8831106a2384139827f0e9e254c4b2869920a10f6e2c4832f0e7a160419383d78ec21e243af42f1828204fc0a1892b095e12ec4af86b112c906860cf8141019e034406c8145027e034c47a815512c6106c0ef876b028624ac12081350cc206844b3851b058a1ca446e888b096a12bc25d895d12be259434186b112a201a413c8572834319840cf8141019e034406c8145027e034c47a815512c6106c3b58143125604d40d0867d0d1225944ae827f0976145c441900f0dae168c43b41a18282050c33a8090833f033c06880d9028204fc06981430b020cbc2c483270a7a15044af8069033e1d843af86b70b321c4439e86850d0e02420cfc141019e034406980d9027e0cbc2c4819f058a0afc4b389510e7a1a1c3b8419f81a2033c06c80d3027e05042a080690a7e256c311894f05ce182c0a1892b0a7a257c358896504fe051447a815512c6106c0ef858f026a164c7ec85a30b4a3e2c4ab4155819e034406980d9027e05042c983390c8a05542a0853f00d218744ad4155819e034406c80d30342055409f81410b260ce4322901b10da259c162851b0ece051447a8143125609042c78335026a222c2bb88dd207a1ca4330819f12ae001417889650dc22bcc3a9870e85e304fc0a18141125609fc05f419f834204fc0a0814511ea050c495819f135e25944a5827f000602fa0d0c13f0286050449584b90976255c0cf896482ab034409f80cf01b2034c0a085930672191480d886d12ce0b143b3860b028a23d40a1892b048204d42b4840f0832256c4ab81a10c42067c034894f12ca0bac0e9827f200d03460678241028a04fc09a8141065e164c2c48339062605544aa890705e20344537827f07ae15a420d840f13be275c32281a10c42286c3058069138225dc17a81d305a2401a1ebc0cf0626034453784bb04fe0bc409f814102aa255428e8145120e04d41eb80690a8215dc81e83db135a17a44e98003135e26da1edc0cf0626034453784bb026a04fc0a0815512aa147417883d700d2150444588a911ba23ac0a2890704820cbc2c489df08f60f6c30586cd0ea21d2c39d830d0d961ca44bb447b8c1a41d21edc13f028a055448380cf062605044aa80d114de12ec178851d026a0f5c034854113be222c120832f0b1221e409f814100d225dc38787450c62304a1ebc0cf0626034453784bb04fe0bc409f814102aa255428e82410b0204d419785930b120ce4193848f1116232c46e83d70c8a1d844ef86990da6198439e89770bc21d8a1ebc2f1019e0c4c0688a6f097604fc0a0815512aa147409a848f0aee1ed40a289070c2a275c1eb854b1382074c01e83db00d90f5e09f81550c2a275c30582f1019e0c4c0688a6f097605044aa851d026a123c2bb903d1062218444588a904fe0514483858f0b26277c496847b0c6626b44e9837f069617541eb46158c160bc4067831301a229bc25d813f028205544aa851d026a123c44588a9066a0ce40d089df125a11ec31a85a7031e26da2f4d03d017d123e06780d114de04fc0a0815512aa14741898241065e162419c853d09b6136429f89db13ae06844ef85e9091e1b3c30a873b181e29e44bb46158ea61852367c13f06ae0fac4e985a517dd18562c78581065e162424e86590e2211f4221448f897604fc2c0832f0b120c9c3b0875f0d321adc38885990e7a1984342848f10e227621fec5810b260ff42488bec8bd3055409f80cf0a7e275c0d0853d13b616041978589064e11ec3b0875f0d6e208439e871088f7168c0aa813f13be033c0a089550a3a051448382410c1621b483a8977114241343b185eb136626ea0d0c5930672187432240d185e204fc0aa80cf028211ec0d080d10a7a15044ed86b100d10bc609f815502820cbc2c9858906721dac3b2876713be01a44f1901b0e2e1cf20d0c13f02aa05044aa80cf0626163c19a84b5095e12e44ec89db13a61ac4034819f125a0f6c2f486e30dca463435a867b138a27344bb82cb04f20bc40d045e9833e24b409f89df08f605144838339064e168c2e289b7000609f403887af11861fe4454817d0c6a05443058615038a27021edc13f028a241c0a089550b26162401583da833f164c19c819e88f704fc0a289070b260ce420d841913be274c0cfc5bf20350346067813f028205544aa851d028a241c18981350b260ce444588330aee23747ed903d01a2277c80d91ab0b7e26dc4e9827d13590346067813f028205544aa80d10a3a0c4c120832f0b2616240cf86610e7a25dc3b185e907b70f044ea419f827e0514483814112aa0cbc2c4915713c61cf433e89c504f20b244d68c0c82ab067c2c4832f10f211ec0a28141019e033447d83db132e106c0ef813f033e01a43b281550a86) (ReplayFast.packedGroup 6 0xec07c81d9146217dc39085291116237439640f98f0a20d43c680f900d903de0a1893f06361b3425d8769029203240a2891d027e27742f0813502820cbc2c480f714f61fdc0ef841b022a29fc17b8111021a0bcc177873900d2129c52086890df6000c0028a0f14d6290c8a040f7827e27742f080cf0b0205042c98339064e03dc17b82f300d2290430f864705931d7c3b086531fe903de0a1893f06361b3425d814900ce03240a2891d019e04d42c983390a46168c32380f7059228c40148b1081ef050c49f831b0d9a12ec3b480670192051448e813f13ba178406785df026a05040ec81d31462290407b85f90c3e1c8453980690a521cb420a854f2101148e3b485df11261b5c53f88cd0bee293c0ec8a308637052403380c9028a24740a1893f0bc2033c2ef858f066a04d48d4831b158a1b942d180a914f62204507800315d50c6e2f091a90292019c0648145123a050c49f813f13ba033c2ef81350282167c8ba886d00d21d9418d8a7b03be0454527856b096a237c53b872d0cf629fa18dc13f02821784067859f22ea21b43a580688293019c0648145123a050c49f813f13ba178406785df026a050418d827304fe09e434486cd14921acc034854f029219f4341872114ee14a425a872d0f262374014802b111628c4519841b0bf229ea0a4c143127e09fc36682730d12033c2c78b2080cf050c49f80cf0b1e1984033827304fe1a2459086cc80cf051448e8067146207640648143127e178409a81490ae215ac25d80fb0d9a1e3c8d4831e82930cbc2c48661029229fc39c8145123a019c518802903b2050c49f858f0b261f6c53586770ada148c5068a770006283c1c084610cb2290a33bc145123a050c49f806714621f6c535802903b21984064813f13ba17842c7813501f641a43eb878f000641ec50780bb106e04343668769063d05260a2891d00ce28c401481d9028624fc09f89dd0bc214a40a486cd097609fc446810d127905263308145123a019c51881d9029229ec3b380c9028624fc2f0858f066a04d437291a9110216fc5078a6b04fa464c18f40678cc203240a2891d028624fc09f89dd0bc2033c2c7833501ee1c843b3852905920c640ee81df141e29ec44085f90d9a29cc25d84150056019c44d87d7021e41ec05d42c981ee1c842948145123a04fc4ee80cf0bbe16042c9814914f617e4539841500560b243c6885b00da0ed401a803900760e0c5208a750c42100a164c145123a033c07b8721029229ec2fc8a7301921f6407f41498a521d9c0648145123a050c49f813f13ba178406785df0b1e0cd409a81410fee106c36686e52352168c54288a9115622944618a4f0ee209cc5078689106e1acc53580690972153c44240f78192051448e80cf0bee17fc53d8a730056149c07b87d900cd03de0a2891d0836077c06785df0b02164c3c6885b114a21cc1da8633006a0f3c1c1860b080629d2064c5e1027e27740648145123a050c49f80cf066a0cbc2c48339062a0c5c16680f705920b445188a4914fe17dc53d8677000600140a48a0f14d619845318739031e196c5214677828a247420d8143127e033c2ef858f00e2283446184b5097622a453b86cd0c6e168c8c641499492051448e8143127e0cd419c8003000a283c5358fb30fd2063c0a48a430cee2db243bc72d082a4202054c1df083602a2438c141028a24044ca85e1019e07640ef89730bee1f12436c581064e1e2c3ae48618bea469242cc41b114e2a123a2c415005620cc42c83b48e4b178440580cf22ea19842ef813f0282050c3918069122a04fc0a0895505ee150c0a288fb0626163c19a8977234a146c39288d311b62384452874f0ea21a6430586e30b462a144cb85c10e8a25aa405c0cf22ea19842f085df0b1e0cd40a2813f0282050c06980d911ea24ac39180690dee150417587f912ce0b1439388d311b62384452874f0ea21a6430586e30b462a144b185c10e8a252a3fcc143028224523e2c13f028226ac06589f88e5304fc0a085e10b020c9c3ae80690b1e0cd43718937019e051431c85c10b7e1e0c39480030012248a3c1c13f028225b406589b88e971e2c3a54771800609f403880f7149d1d2e2c783350dc6051448e8143127e033c31c85c1141e1d16001872995e62bbc3a08ae88e47160419391830eb91b362f086cd14f91c862f0813f028229c238bc2eb0e9d1bc67d481588dd3032c4c046cd827e050446446898bc204fc0a08a51139a03344c1468584261e0c21a4665827e050c05746458d9628b231ac0cf0e221c4c318c5fb15851856388870f0ca640322f5c59b0c723fd42b986fb0c01178609f814101de2d4a2b9c6390c4d152e32a8fe0891f0fcc1d0447d83be18ca1edc1df083622b2120c4bb17c1068610487c50885033e09f814101de033c5a9419f8b3a1b642e341558b3a1b642e440d181a21bc437689fe81a325144ee40cf8b1e0cd40a2813f026a050419785890286090406780d101b2034c49588f502aa258c3b581df0836067c0d0860b07b601a436682eb0e761d444b388e511d2238428d82c5209a229441887290c6a12ec33085a30dca25921edc1a10c16067c0a080cf01a203640a2813f01a623d40aa896308361dac09a832f0b120bc41ed90751152222c28d851712ce11f44ae43db819e034406c80d305e206840cf8141028a))))) (q (q (q (ReplayFast.packedGroup 6 0x45d44c08ac7057e0c7a0dac141028a019c48080fb00de230c0318995027e258417481431262033c19a8135064e1da413f84a7063e024c04a82c1057e261c4b9898104ce17f40a4c2010b3104460a0814500ce240407d806f0f5623844618995027e258417481431262178434c81110d9a129c04a8097021e261c4d4874f0d7a01a2088c0630282019c4ca813f12c20ba4067813501fe044418f82c1057e25cc4c085fd01ee1aac2cc41118282019c4ca85e1019e04fc3b58765158e1f1403486fb0be2166207fc1430282019c498827304f2261c4c086b301ed018e07d814100ce26542f0813f12c20354174814512021c8407f85650a4a04440a4806900c60a7c03787ab036a23844b4429f828605044988145120209060028ff6836b03fc088814100ce265439082c50ece04fc4b082e9028624c406785df0b1e0cd409a87ad1186413418f872704fe198437086cc80c704fc0a0806712c205144808339064e00d401c897d0392019c0a0813f12c20514480803b134a00e44be85e1029201a407f811101f6265406785df0c16188451b80630f8905260a0813f0bc21c8407f85251466019c4b08145120216041938149134a06d401c897d0c4640343af86530c6906d603381410292269439080ff0a42269c09f85e10a4a28cc2b28995058a1d9c07d896105d2050c4988145120204d45ad89870d661b3413f8785063e1e343f0806f023a001404b89a113520d5c54141498282019c39080ff0a42269c09f85e10a4a28cc2b28995058a1d9c07d896105d2050c4988145120204d401d8b5b130e1acc366827f0f0a1e34431806f000a26845408a8307060d2c1ec41118e4204fc0a08067132a17840678581064e1b9c376871900d21d748c18bb081ff050403389950e420b143b380fb027e258417481431262051448085e1026a03fc376806901f2269401d854d16b609044c386b30d9903e63738581064e04fc0a085e10e42019c4ca86ed00d21d7434c875f0c16033c2c7833501f2460c8d686e50d563fd207fc14100ce2654162876701f604fc4b082e9028624c42f080cf0bbe163c19a81350e56234c46e88df11c2293c139827f04f2261c36689810d6601a42a7874f11161a6425a871b0dc103ee0a08067132a04fc4b082e9028624c40a289010bc2033c2ef858f026a15d42b684150836103c51987c5134a17e42fa8721059e03e439588df149e09f4139827f12da261c36685c1181503e62f08581027e050419386e70dda0326034861d0ebd019e2f080cf0bbe04fc0338937019603e407d80c9061e0a7c53286cd097603fc39091af0ec6236483d80bf0bc2019c065813f028a242c49b80f901f6032418780cf0bbe0a7c07f91af0e421d8c46e919313ce236c45282e713860b944e88003137245042d185c3150a1f1207fc5e100ce24dc06580f901f6032453286cd097604fc0a082eb00d20b9c4e182e513a2051448582c3019e177c2c081350b2603fc3e2841b022226ec2ff89eb0056149c0a488a911862174445806d076a0f3401a838313de188c2014149828a04fc485841b06720c9c31b847d0b4e182c4dc811582ba0712088c41b0052066c401900b1186228403886370006168c8a089b881ff04fc0a2890b0bea27ac0158afe81f7051409f85e100ce032c48580cf0ed61d9c3e289fd0bea27ac0158abe81f3051409f85e100ce032c48580cf0b02050419381d903a6077c4dd89c30f8a17dc07c861f07ad03e60a2813f0bc2019c065890b03be1f14067814103b226ec2fc89eb0bee46bc39082c30bbe03443b188dd0f1e03fa064c13f0bc2019c06582c3126e04d40a0832f0b1203242b3856b095e12d425d84b913ee27d436689e70d62441c0348a4f1f1e1b9c8d3867b0e71032609f85e100ce032c49b80cf0bbe0504064827304fe09e44e886cd138e1acc03480f70e4246bc38791a70ec6237446988e101f2151c4fb86b50e521d1c3e240f9828a04fc2f080670196242c09a888b08361d3c3e286990e5103de2c7832f0b121ecc33e917d0e7103260a2813f0bc2019c065890b058624dc06785df0b1e04d40a085930f0a293c80c831f10b6229446f8fdb2326279c06488c101ee03e441a91af0a4e28cc2fa87c50702168c05440f98bc2019c065813f1372279c0a2890b0586033c2ef85930672159407c86330f8a170c32380fb0e421cac068861d0c3e206c4f740fb828a04fc2f080670196242c06781410bee03ec4dd40f98aca00d409f85e100ce032c0a2890b019e177c2c081410b260c9c30583d513de100c202838306ae27dc2a380690ebe1d8432987110c6227ac01583b481ef04d403382c32032032452788df0f0a22943c68145027e1784065890b019e177c2c08141064e03e40368565005200ac4dd8a330bfe17e439087c50e5611f437380d10c161d7a064c145027e178403380cb12160b0c06785df0282105420d8a330f8a17e44dd80291521019e2f080cf066a051409f81350282164c19c83270286277449f891d0192019c0a4831b0d9a1da425d80f70b3e45d4436806905ee153c08a8a7b0a46168c323860b022229d45ea8a41230616640e980390ca21e145ad88090d1206d40a88264822304d42f0813f13ba051448e8143127e0c6c3668769097605240648141019e03dc2cf917510da01a417b811514f6153c03385df081e) (ReplayFast.packedGroup 6 0x3fd2038c5a3027e14fc4eb84dd0282255428e831304fe12ec2ef8581065e162419388a11146413480787630daa25dc34c87390c6240342f5876080cf018c2f080cf0bbe163c19a8145027e04d40a0814300ce033428e80d3120e24d44f0807101a220dc372888113a6168c05c89df09721dac54288a92326222c13985410e9a1a22068c07100c6178403380cd027e034c4f0851d019e177c0a08593067219842cf917510da1fe403489770a824694168872d11a623840688311125a1d442e0860b0c8d034633080670bc2018c06980cd027e27843fc897705a2147406785df0e5a236c45288d311c205042cf917510da01a48d2854100e20514483858f066a0344187874f0d321b8c2d185c1017218dc4ef40d18cc2019c2f0806301a6033409f89e10ff225dc168851d019e177c39688dd00e2167c09f8143126a0514483858f066a464c4e985c501f101c603185e100ce033409f80d313c2050c49a8145120e033c0a089b7000601c42cf917510da1fe403491a515e501c62f0806300ce034c0a1813f019a24d40a28907000607744f080cf0bbe163c19a81410dc21b9405c80f700e200a401589bb13aa17fc49089770d561abc356865301a227940598b4e81ef04fc0a28907066a163c37280b90b46050c49a800303ba09f43d788c320f622a431b89df0b7e04444e940b9883610644ef85bf13a5019e03185e1019e177c2c78335028a050407f872501ee1b94033810f062623ec05c8113083610644cb85bf1315044e0a2814111f625ac00181dd022601ba05cc145028223ec4b5800304fa04fc4aa83350b1e1b942d185df006a042c01d898f02ba265c54288a90b5202e20aec5810b2616fc31c8405159a052624d835c822705140a088fb12d6000c0ee827d066a163c37285a30f5e230c83d88a90c6e265c2df898b022312e405f410f866a163c03187250dca168c07b86990bc2033c0a2813f0282050c06c88f51256043c4a5827d03ba000c08889630b7e18e44ab8ae90972106408987fd02fa0524872806e8293054409f814106720c9c01a81af0396253a089c141028a04fc47a8419028624ac25c85810b26230c414806f06e200d41a583d3080a256a088c13f028605042f0806301b224ac0a288f50006033c2ef8a85113e22a4470811105e201a437b8716822316a413e80be80cf178403180ff066a163c39286e50b46033c2ef8067106e04440a2813f026a050418988fb12aa265c4c580d70a861dac20d8a85097222a444585190a2e2862088c3350b1e018c39286e50b46178406785df028a04fc09a81410286036c06c88f51256258c4ab876b08362a1425c88a50002210c08788850a324152087c0630bc204fc0a085410a7a01a4358895e81ff04fc0a08a6f01b2259207bc0630b1e0cd439286e080cf018c2c783350282019c4cc87251101019e03185e10b1e0cd409f814101b22594405888080c71784067858f066a05140a08067132a240403181d903ba077c4b9896d0f8a17cc07b86cd1102170407cc78b0dc503de067806700c617840a08995028a24040ef87c501ee21c439081d912e617e44d18525082a17cc0ee896d03a625f418c831d027e25840a189310bbe04d419384bb01f202f40498095021e261c445887f11ba1ec40a4898081f3019c03188710e4205040a2890103b225cc06785e1132a077c3e285f91346149420a8317063a04fc4b085df026a1f0c83d904d11061cac2a680f9134903ee0858113128e02f207bc141028a24040ee896d028624c419a8339000a26842e1818e80c704fc0a0806712c2050c4988145120226542f08063022200d40858039007625f44d2829f01fe0c5415f898101ee1b3425d80bb019e05040338063022200d409f8961028a240401c897d0076269414f899501fe0afc4c080f70d9a178416089730bee1f1403482c3022603ec17485df0f821f1c47088a502ba18dc2d3878281ff04fc0a085e100ce018c088803512c20514480803912fa00ec4d2829f00d21d9416181130216265417481431262163c19a8135036a0c6c36680ff105641e4470907b0e9e02f434c84b50dc219ec4d3431b897609fc83e429f86720c9c31181c8836b0b0c0a08067027e25840a28901022200e44be85e1022600d4031899501aa0ba40a18931066a04d419c8003000a25b44d08fb3036a1b343b4827f105641e4470900f053e057418d806882bb050419c83270e9e1d4434e860b130e05740e542c38282019c09f85e100c62654067832f0b120b0a088c0630282019c4ca85e1027e033c197858902220b0e37387390b3e21b437a80688223050403389950bc204fc4b080d5028624c40a289010222000c7d987e905860b040a58b608587050c0a080671262018c0a289010222000c4b68005134206d4366827f0ed226542f0813f12c203547d982e9066a04d419c831f105641e43f088e1201e0a7c161831b8df6290c0c742c38282019c4ca813f12c20ba40a189310bc20cd409a832700d245f4389854f0cb604745ad809304ce261a14fc1430282019c498896d134206d4366827f0976225c4ca813f12c20ba42f080cf065e162439c86610b3e21b436b80690a9e1d4430685b0836b050c0a0858f122a20da088c06301f605040338995027e258417481451202033c2c78335026a01bc4618111036a1b3437080ff0f66)) (q (ReplayFast.packedGroup 6 0x24ac25d8769026a00144ab883111c221ec3a8874f0d321a6c4af806f085e1764273406f827e05042c78581093a0d5c30c895a80d705040a2813f11ea105420d89590bea258a002c00305d6018c2a086f70e7e019c2f080d3027e050c0a080d9125609fc25d814511ea1da42c78581066a04d41978327000a1064418857711c240f43a780bd0d321a7434d809312a6257c25082670cba1c4c0d0400380ce1da403185e1019e051409f813502820c4c25d827f00e2167c8ba806b019a1474483886d00d215040688063027e05042f080cf00e2167c8ba806b019a21b40348541028a241c28e8067062612ec3b485df026a000c015874509ca2c62001c0630bc201ac066813f0282033c038859f22ea21b40348541028a241c28e8067062609fc25d87690bbe27540018111027e0514483813513be106c23d4003827e274c0a2890709761da42c78593000626dc07c838080d717840318313028a04fc0a088fb12aa035c037800500d614647fb406b80c6178409f814112aa051447d831300de035c7d980050006033c038859f22ea21b403482f70a861984033827f09761da42ef813500d6029446588cd1116293c20a841b131a265c2fc85f5059d029644b827f09761da409a86d70b6218341ed406b8282051447d85e100c60c4c03780051316000c4b5813f12aa033c038859f22ea21b403482f70a86019c25d87690bbe04d40ef81d903a601ac4cb896f12f220c444585c30bee41b446e89770f6203fa037c13f0282178406780710b3e45d4436806900c625542a1814511f61984033831304fe12ec3b485df026a029405c899700de0c5c0ec896f0bf217dc4c6887712ed01be0a081350626051447d813f12aa150c05c899705ee01bc20a80c510c2263205cc1df083601ba052c5e1019e01c48ba806309ae13540728c0080e3019c2f08063062609fc25d8769019e051409a814100e2150c06688fb0172265c0ef841b014a25bc064806f0a3614644bb85ff131903260a080630bc201c406680a512de051447d80b9132e150c033831309761da406785df0b1e04d42c98005131603244bb85ff131a146451388588193018c2f08071019a0504189814511f6000c4b580b9132e150c03384bb0ed2033c2ef8335026a0ce428d88590b46063a052c0630bc201c406680d70626032428c80fb019e17840318071019a05040a288fb0172265c20d81df00ce0c4c13f84bb0bbe04fc0528035021600e401d80bd12f2263c3e3829f114a01a4306863281f705040a2824111f502960a2814111f6106c0ef80a4819305140a080630bc201c406688fb0172265c20d81df0a86019c189827f09761da406785df026a03ec1ed88591062222c4b585a320da032418f82c701fe18444bc40ff80c6178406b8067062609fc19a8339031a45047d981510d12205404a81fb0479032603385e100c60c4c25d8145028201c406688fb0172265c20d87690a8604d406785df10b2168c13f80fb12d60bcc177897922821a2205cc14100c6178403880cd0a86019c18984bb0ed2033c09a810f019225ac05c8577207a05140a088fb062609fc25d8335067202fc002818f0b86262a05cc0630bc201c40668141019225ac0a288fb00ce0c4c13f8769019e04fc20a840f083226344c7898b0bf2170c4b780b903b201a417b80ff0189032606785e100c603340878145028223ec2a18067062609fc25d87690b0204fc09a832701f61054207898d131e17d44bb810d0dce1bac064410d819a05040a288fb026a0c4c2a1810f01f610544c685f512ee17e4167800303ba177c062872b021a236483d80bc821f050428d851912ee17d44c640fb80060774037c0fb0aee1ed403740c5828a050447d85df026a15b420a898d0bf217d41678977149e237c395407180ce1784031831304fe12ec0678145027e050448389550a3a01c44db8003021e031420a841b13aa277c088c5f913760b340149068821f04fc03889b7028a241c03380630bc2033c2c08327021e105420d871d13aa277c3b0875f0bea1e22087c313027e051448380030282255428e827f09761da42ef8135065e16242f488df115615dc26e853f0ec6275c4bb87390df603dc4ef8ff5017103de2d38a8480e304fc0a289070bc2033c0a08593067201c449681d903a626ec4e085f913aa105406280f70c3e191a038c063027e05044aa851d028a241c03385e1062609fc25d8769019e177c09a807100d2150406889d301f203fc06284150836103c4ea89df13ae17e42fa8bd5137625dc4e082cd0e560bd485b40c58bc2018c09f814100d203fc2a089550a3a019c18984bb0ed2033c2ef858f0b020cd409a832f0b120c9c0a1888b11ba1d8c4bb873922fa1c4c32d8659018a024c13384a113c903fe19785890dce1ce48d240f9827e051448381350b46170c07c40d1800a106423d407180c604fc0a089550a3a051448380670bc20c4c25d8769019e177c09a807101a2168c07b80f990b2277a07bc581064e18e416440d1866a0ce40c74071827e1784031831300ce033c2ef8581064e15a426d84d90a7e14f44eb89db00e202e44ef80d10ec21d7c1fe86b70e2218c41cf40d1827e0514483827f0b1e164c30586cf08fa22a48c9837f13a502e62c983390c3a191a038c13f0a7a276c2b485df0b020c9c2d180710c6e277c31c87610d6e) (q (ReplayFast.packedGroup 6 0x1bae14686e48d9f0dbc36746e9862e35c2367c17b14a91b363cd87e88d7b0e742a9850e8d67059c0a646b1a2460da47dd46af857203fa356cd710d3717546bb468982de35d2342ca3d06a1159e2cb85668633096c81b431386260c62341d09d1f5e10d233ec36914a919ee11b8be70cef418c500434f9f820d3a2ddc59702c605940c085bb1fda1b0231bc165159e05822fcc2f90bf118d6190832d0656099c48d461d8b2e1872318c6310c6a254406989c68c6b0364374463192fe292406689c48c3f2acc0a646198e0a186230ec47f2276110230cc2d90e7118560bd914e8c2717646bc45ff874245dc5d345fd84963fbc0b145f985f605922fbc7530e1517d62cb86250be21c2a2f9c557025917a62cb86250be21c322f2c63d037218a22f1c59b0b2e15ec3ac86c718161afa2f0c7390c0d170623f837506b9161e0a685870fcd16ae184875e8b4b0ffc2a98559148d15d642185718fd6205c2a3456d8426151a2b5c7e31f4e22240a683470ad316ac33745678ea61b022b2c7e9102a151e2a3814c8a9f084c21a86850a9b21943f18fa7029e17bc1a4454782ce42cc0fc45418b2e09843a9817d02c61b0424485bb05221b9229fc257040d14a62dc86c28a4f096410345218a4235e2291cd790bae35fa0f2c1e50d8514862ec8d708a370dd4243835c8a3314ac299839e8a2b05bc26e451389ce21bc45c44e7803a000226ec23b02b2425450044db8426427226bc48308aa110225cc3eb095f0e84873839c894f1e5423ec84506a511ee05b801088370d541e18b41074110661b3840fa1be0d1a1fec3470ade0d4a1edc503171a16341d043d98a560af2185c30b03f10e2e1c5843687af084c51243cd909621048b3437f803a235a199c14d0cce16ca198c16f063b084c0a6431b92520d1a188c31106330d24421883f0fd622442f2814e8623179c2f1814f062219c218bc5db1afd0c561c4838d03bd0c4e2f385e3029e427c188c8910fcd0c3e18785db0ba6363a187cd950baa36aa186c16f06ce2952185c2290d850bde23182290d921b0a17ac1f9042635ea178c81509a621041cf82ef87460d22175c2a109c63ec2168c50f00050b3e10982a109c61b42164c33107410b0e6bf85d31aed0a7e2268d7a853321bc89f424189a60e8c1cf423d889a10d443388651f3e3e9c1a48a8b06a9077e435843683bb0be48a441cb803645120dac13b0f9502f60ec80bc8343102c8c7406d83be01b20c5c41b08f906260c58333031106362a88a9482fb194c7ef415d8ca62e8a031c2ff00c504d61819190822b0c2c8b54113899620da088c2930f91043e2608a9c821b0bfc88640ff8cba082a07dc65d041103e634f85b281ef1134068d08b08e22bc2067c4d308c61112064c36f068d031631c85c88173147c1da406d883601b4462847c815314542bc8512814b06e40b2407188f20d4a037c26102c901ae32b825b040d01a6297873880cf0b64381873880c71c242aa875e800b3fd439e40038b0204fc0a08327019e177c2f080630006034c06c800500d201bc03385650ad214fc4ad806b12ce0b1439588db114a0f5c0a08145027e23d4305861d08fa258a035c13f02821784002806900c6000c06c80d3019e051447a806b0df618c42cc89590bfa26ec0168afe80d70cbc2c4806a80df0cbc2c486e7053201ae391873880cf04fc0a085e1000a01a403380630006034c0a180d9125612ec0a288f50ed2033c2ef8581026a0c9c037830d05ce253c05c806b12ce1cac46e888b0836103c4b1895b0c3e18543af406b819e019c3b485e100c6000c06980d9027e050c0a0892b097601bc186800500d20b944a982e7129e02e405288050622051447a85df026a0ce4193806b110a22940548959017a26ec2fb896307b603dc03840bd805a066a054c06b0bbe04fc0a085f50152258a05cc13f02820cbc2c4851b0a32145c4b3895912ba18c433a8738815305040a2813f11ea0ce419380f70c6601c64a5860b022901be09f81410bc20014034806700c6000c069814301b224ac25d814511ea1da406785df0b020c9c03788ab00e226ec16081d9014a15b428d851912ce25642fa89630c66182c318875e814b237c2ef813f026a05042bb872b00d6259a038c141028a04fc47a813500e215dc20a841b12b217e44b14071827e0504052406f80ce1784031800301a604fc0a1814101b224ac13f814511ea1da4067813500e226ec03780a58a3614644b385ff12b101be2f08141027e018c00180d9026a019c3b480d3028a23d40a1892b04fe01c44dd800500d212ec06785df0b020c9c03789670bee17f44b183db0c162b0c3af407185820764527406f80ce1784031800301a604fc0a1814101b224ac13f84bb028a23d43b480cf0bbe04d4162872b149e23740ef81d91116258c4dd84150bf22562002c0670bc2018c00180d3027e050c0a080d9125609fc25d814511ea1da406785df026a1bdc2a082eb000a259c28d82c50e56237446f888b149e105420d81d912b2258c2fc89ba800b000c17580630a821bdc03385e101a604fc0a1814101b224ac13f814511ea1da406785df0b1e04d42c980050a3225642fa85ff12c626ec0ef82c10152293c2d185a511da255c3a8874f0c261a6c1bb895b06ae257a002c0cf0bc2018c00180d301b201ac17585410dee019c09f81430282) (ReplayFast.packedGroup 6 0x2f561a0834d072904763ee811c976307042ca497f92fe379a5d3c5d31dd52e8e77985db1dc92dfe7798b6d8bae3bb24a5c94b1f652dae73f85d71cf12d6e2ed8f86969f17642ed8f429697156c3ad4b498bb237525a3c42d07012d0e2ec8edc9683176c6ed45cb8c72172a59ac16721892cbe2ec8f06929711d43de8fb912952cae23a82370efe40cc3dd8813014603648544b298de61aa2590c23708ea0baa58cc9670c7227d2588c64d1fe92bce2ed8dcc95e311344d9895c95d32cf44dd8a191fee40cc0b8817305360a5c1b68acf88de28b2566c3e913f52b1e3c08fac93f71cbc4fd9174958b1cbc34a4ac3889a3c9a560c2351f5913fe08584fe957f3a9c2eb8ea09567175c63e4a9d9e1a175c7834a97803a00646c64a959dea176c7864a918a5e1802541ca831e512a1678085d71df52a0e2ed8efc94ff28e478f4a7d902e257253dc2a11e3d29e63be877f206625963e7881312c91c0e00d870294ef0f741f482bd077213e41cf4a75889a2552539c3a30c090b3e22682ce94e315c443742d1864e162419782b705a129be2eb8dda94d729ac2ed85d71bd929ae6f985d91bf92996877814a94c743643494a518ec21c2a524d0290da51fbe3f781589297252c5f24a438032042c513ca270efd2906792864d1e4128ee780864d1df9209e2768827054528ce27182a112c7006408589630efd24f649e86be91db40f44764a3197ca2dbc01f8000945b112c2248834944f1eec0514961889a2582512cfb5229528862c2857d084a143c1cd49cd8936273250dc64b141f1b6434949ff8db21afa4fed18912b927ee38589f985fe1d824fbc539078127d61fc81c10c5127be1468a9a93d70d841ac49e7a17a1a4a4f2c2a11cc1278e32c859893c30e8c84449df8466249a4edc3ab06912766775859b1dd1275e24d8a4493ab05bc1fb49d38b2e126c36149d18612188c81249cda22e1b1a4e3c1430b120cbc0a083350b1e11848b449c584662bb24e1c1af0099270637586c2937708cc8a9411386ba044c36149b986de3fda4dbc361088e0d1a4d9c7eb102e15b24d7cd170b3634524d6c01d1da926ae76d859f1dbd2386470859f0b363c4a4d4c5d91e41269e2ea88ea934b12440be49a389720fac00f83a0875f0db41d783449303260477549a19342167c2cd8f5493433d442ce8f5887ef1e0488043e587ee0f9415e4497892e0fdc1af499b9e0a167c784497d889a084c4be49998a5e14321c5c8411f720e2c1a449978bb23c624cac49713270fd41af49918a120e7a4c7c0b70121263607a80909317083407a8431012202dc04f4989889a3c824c3c143065e050419a91689307084c2b549818b3e3bba4bfc2331d6125f62b5877492f3005465649778fea05624b9c3b3002628624b7c44d1dbd25b65a0839e92d700044ae496980323fda4b3c3f903822ac4401c80300b12596071809b03f9258e3e880e291c711d4471496188ea08dc471c8e31401257e7dc88bc90d3042c434843685934594164495d90de210c4aa495790823ee44aad083068d254e1a48241086d253e1198fac9297035c21c49479d3a16747514105820a02424a2cf210b3a3c4249fceef0b3a3ba249ec6c3060a409249cc3b3126924de1ba848506b924d60cc8aa8859342241f6835b05920d7a498c2870dc924b617e812e925705bc83049239dbe167476c491d88e628d248dcf6f0b3a3d9248ac85b1109242e3b587690b5d241e1c7843883ef2c340fb49018ffa07f247dc473117123ae2e88efa91d3026c071471b86ce1c6a473c3670f95239672c859f1cb92386787859d1e35237e781859b1e09237677c859b1ded1de63bc871a91b323642cd859d1ed523667b1859f1ecd234e72b859d1cb92336226893891931d4c38648c58f461fa2461c59d1df9218e08588629183158409748ad878641da455c59b19e922a63a98712914f004c6a548a3889a448a450c0150001227e1b3878291370ecc00a8ff691270ecc888488d889a3f22441c0151f6522061eb887f9f521f8243dc7a7009121e623c8237177121de2aa850e90e7388c2cd8e2490e30f4c0d787a890db0f0c5dc486388f2028a430c50907412176119885982da20de877814c906338b42e98e2490530d9c426884306a22a2c888481b846607f23f0c16f0fc1202e0b2828302c1200e0f787b28ffb2dac40747f9854245e23fbc39f06ce2dc23f0c23302b115de2698fb084e715dc04f80a3207a09ca126c24d02c91f6e106814c84e709cc05f47d9909a21bc20d47d7846a029a3e5c4731f861c6a3e4cedb0f8b174476e47c386d23fea189c44d04260c4a3dad0df20291ece0b081650506063a199c17b0665153e226854e8f630dbc0bd90468f5f219c7d887b90f5b035405147ab846e419a3c9c26102c51e3e226826c8f1b11cc289478986d21e0e22687208ef70da41a84771889a077e270801d03bd1d8e2e88f048eb30da420747519dd61d3e2e88eec8e9b1d4c87891708e97059c558474788e61dec89147458786103a396ca0901911ca6183812e8e4f0e841ce84d30746114a392c86b22451c8e88d905c8e430d1c2b7871a8e3b0d9c3f18fa7110e052c88885ed0b611c6e23983528e3309140b246798cf21c3238bc5790b06127a387c55321a91c0e00e8d4e8df7124c1ae46f787420e742a8852d0a1d1bb66b3844d1ac9)))) (q (q (ReplayFast.packedGroup 6 0x1adc3f0816f0fea2cf44418019195e35e42cf80db8ba235da06cce971022034c119829f0f5e24fc5c58b8713020a6c14b87e102de1fd43f687f3167a29943de88411f721f8c40980db032a17bc1d78437029a11bc06c48119ff2121237bc0191ac1121606988110dee3a9c06986f7018e10bc5198d6107da3e2c1ad848514420e0237bc0c7085e21fc78b816f167a006437b8d7e90ff08cc1508a3305d607f4231880f1f163e5c3f08d749023034c77982a11d2e1ebe11981fd10fe3ba23d6c019165508b626980de81a708b40698cad0f5e30143d6801519f91eb665684732066138c3d68ca68f5f08b40698cad1e4e1e2463d454f8f1231ba116c0d308e608b42ce859b0f5e1e2463a854f18a51ebe63c83691e36226c67d422d81a6168c7fc8821045a1c9672e878918a50b3e2719032845b1c943c482cf04591c9663c83691e52138c3e5422d81ae11cc22688a30e4a21bc730821317762efc3df87eb102e05340a785ef03f6075c1168231052e20ba06bc473046620443d780db01ae2402408c23308e61dfc8198d1513751eb61b487788bdf1eb40fe40d381a611d42f7881105922cac289891b802a33c2408c475046e290c59580151955034e06988111236301440d49458982128248dc81101a617bc60282c91afa28cc79548118bde034c408918915862572461c96301ba262c0fd481181a62044434cf270ee23bfa40dcf2b0bb63bfa408c0d30bde1fe61648d7c8bdf17bc59586ed802a33ba2f7c0d31de1035623a894b1656205485480d501b6117e3dc886708710bde0d283c30b290a7e22683d7102e1aea06acbe501aa2caa069c45f05ee194c06986d90b3a007414f445f85ee194c0698ff50617077c22685d51e350bde06985db0ee22084794429f83be111c507820d1f66144c23188150615034e14f80d308be0bda2a6d04f132a0af222fce5308be2bc44618ff888bf168c22f859d1dfa1134109854d102a203442087e311120d240a7909f0bde237222fc65308be2574223844d1dfa283c1068e99046607e440687e3029a16ee0b68c6e88bf205c22f8efd0a9b0f5c74c445fa312205c3df89371d322e446b88233000207f40fc80d5041a028c507846308be0f941af42f7853e034c77242f5889a084c337843505ee07e2178c6d902b9034e2d180d31ff2167417882c90b7608a417a88110ff10bd616482f512ba113416486ec85eb205c8c482f485e3034c7fc82f10a99204622688d28a9b167472e844d0a991fe64ae91891aa51536164854c8ddb23846bd8cfb127231e2178c0d31ff216742d182c903e610bc178844d138e12e435bc9450ba223822a6c95d2312228465542f192ba205c8c482f107ae3582178c8a119f5034e60285a31ff2166c7d480d281b3083c51640d38d6e24fc728809301a627646b7897319dd034e109865304be0bc4069854d13b1034e14a80c709a6036406983a1073e1c441f8853914ce04bc82982e312a1153610984370a9a295a178c2130da20bc450f46bb90de210c4a946b79dde3a5c72883d7102a16f64418cee853f0a7c48d8f0110423bcc2de844d1e5116f621780c70dee16f47b7886e8b7b0fac21b84d307410a7e48d84e305421adc2ce829f1f5e1aec376844d1f1d0a7e2cd859d0b461fe41f5829f06b60d7c2de84631ed51fe61508c1312fe3ea489f46b792361adc3c58faf0d761bb42268efc8ddb0a8489f886910de205c0fe8229207635c235dc2a10d76113475c823305d626ec2318019148a364a35dcd5107f229141ad846306c244ca35bc78b13fa0fac376859906b60d7c35d86b702c6170c31246ed885e031c37b86ed089a1fe41198ea28ff30fac7cc82ea8ddb0a8489f886910de205c0fe82331ac10a7e21780c70dee0a842718d51053e006408587f901c6118c3e786ed1022206a6a8c2a1227e21a4437881703fa08cc6a882cf1acd27f64fe8c1398260a8489f886910de205c0fe8229207635541678d8892ff024c437881703fa174c4bf49fd85423acc11981fd102a3ee4609913e9237246c79289fd0b36101a48dc9fd0b46175c7dd891b059e39e27ddc59d1dda0b244c488691af13ebe73482cf1e993ea6226893e9d67390c1678eb293fb27f479289fd1cb61e2c1678f2090d30a84271801910d127f64fe844d0bae1e2c79446f787da1bdc7c54f8f9a42005453c46ed889a10bc7598f8b0dda006453c4f8b87da0d7a4fec9fd1f0f175c78049fd8bae3bcc16489fd1afd3dbe8c48d7e9ed742cc1754f658c9645727b1c72f0c113d6628491748b8f18e42e34f5188e2397a7a1c0b701653ac61b380d0966b3e7c7cb8351166a055a383c3a10e0e189273fc44d15ed25b61d1896c9bfb11cc1c7839107262ffa1c7c847071e40ca6f3ce710bb239a26d5c70d116e3f3a6c6c20d0d65359677285d51dd51fde1b3871b0f9621142698fa70fed352e3c68ef69a2b1eec06c80a2995b11cc11b8b2b0f5e036c06b87fd21511ebe23987af087101e61b380790e3530565458348982711347774aa190460a8a3a4c237102a22f485481f90d521a9c15f820f0e921b5c55082a2981f0d9c0b780a6981b12f4361425f84be06f40b24c0781923ba2600c13702760272518c7bf0f0e28c24d9c9b310dd1be623a84390df21bcc83381fc97df11c421a4a738c5e29ca5f6c3f30b292f866d785d91b29) (q (ReplayFast.packedGroup 6 0x34e119829f01a610447778ee903ce30147798c6d0df205b43f7441189720fac1d0801f08dd034e119829f01b20e0c069816d082205642c38b3d14ca1fd43f98787041a08443cd87bd10823ee440986bb03fa111c225811b0bae174447081ad08c611d4164835d096e0d840098345001e105405e9009076912de6ba8d7b143635f20d6c0a308720ba42a18826823733e416480131af1034e0698c7708ea0a7c63d85d70ba223847fc8c7c81a7036414f8c770466034c2258449035a00d408d84b70e922a9c2c382c102d609f23a4c211041e09f225bc7b90f7a219c2eb84390e92134c52681e684fb028405180bf05d21f0441185d70545046e1198fb103fa046c406816b041e280a0d6c233070606b46188fad0fea1fcc3de8fb91026028c21c81f90bae0ba42a18211104d06b61198fb11666175c2e884d3035e35fc4708d77074235bc6bd8ff90c9a2b3208dc23303fa2ccc40781ad0f72028405180bf0a8612dc08d417f88e608cc06c87d90f7e1e1c40b80a1014630040ad815903f207f413e810905e6074414a82bf16c638143c280f30ff6134c0bf886986d21f2a242c78709091eb61b4816d014d153649b854c8ee31cb477c474d8b3a3d92396c5d5132d178e32a8526818b166c062446f87420e7426983a320663fdc23189ea882305b4119858704263ba47778c0516fd079e7748ef110423bba0dac4d301e5034e35d913304321efc40b8411014207e413c81b48137036404d80d306ce1c6c42688a10f96138467840d381b2026c0698d4a81b3026c3fb809b08e6034c06c886f108610e4269839f0746405463940d9914233d206ac3c30746438204dc0d908de026c00e85d503ce03542f1867916563c722f1cb2b10d103560f380d50136176c069881b075e11d411b8967148635fa0f3c0d5013617540f3829501a61cb43b885e31aee46242ec886f0e9a3c622f1c653018e10bc2ec85e30ea626548be89990e191dc606a809b0baa034c4b385d90bc63c62396c5d50bb63c7c8c187711e51178e8c18f2115e2396a1d7c5d91e490c7e0f886488137026c18f8d710f5a3bfa18fc3af013603542f1831e8cf3193412145e38dce034c77f896114763bf4121872c875f026c7808b211035026e33c88eb0136034c6b891890ba221bc4ae8efb1ff20ebc14a85e28cf3035433c8ef891d7035406986790e5b259c4758ef88cf3460c729849795e23bf218fc0d31ded026e04d8a331e01026e6b880d5018e024c24b825f025e07cc06381d5085e02a4780891b09c60a8416789dd0136454a06ac72d003a19e418f872d0cf2007406980d51f9a3c547cb87e11cbd19e60f382a1052a19e4753865303be113475185d91d4217543a9912d1d3d19e60f382a1003a034c4e281df1f9a0834223844d1f2e17544a587e111ca3fe433c494b9e2e3c4c4708f0f0ca62b12464c0f5131d1d367fc85e38ca6031c21787530e261c34269852f08721434231857d07ea178c3a6472d9d32034c77b8e530fc21fd44418cf088df0364069846f0e5a079c14a82a11dd23bc47798475046e258445c8d651dde219c397864d1b5511be2379189146621bc39681e7119a175414a8ef31dde3bac2ec86530e5e232477647f98e5e1c2a237c46f0e5a35bc72881e705423bcc0698ee9052a00744be8eef0ff224062ec8eec8ff3194c0e08753225a2ae2396c0d91dc911be06c80d31dca007427081e705360a5c74b8ee917162e1c4e28b3d15d2077c289827702e20e9456741e789c20074289877d12ca1dfa0e9c9290191036606c81d303ce11bc00c8b2b1cbe11bc8c4895d0ff211be1648d53059235f423789010c9a16642cf872c920311d411b82eb1afd230e1b08b7088df2bc46bd41d381b2079c46181d308de46244ae844d0f1623945b085d10972396a461c1d308de46244ae87af889a3972237c2c91aa6074e23787af00321fe40e9487f87d60d6a408c36f02f641623fcc0190eea1f8c3fc822902c6059c0a681f5075d1fe600c877f10263f343dc877d0f9e111c0858a43013a07e421880b7041a263406f47af95e20b246bd91830e5b2c7c25c80da88df2bc406982c91aea11bc8c180d319ea31cc49c8f0e88df034c7894469805a003a0f3c1e71ca1074e7e687b90eea1f8c3be8fe32312210c437810b0e5a28641d18437086a0d1c269846908220e641e187a9009206940e9816102ca059c114814b029a0274016820f1419079e37680d31dd231b41b7872d02f63ecc4dc87750fd20e8c3ca814b029a0e7c00781d9041e0844269813d082a40cc53c846f05362e2c51640d981b2079c18f86b7802a336218fcb2b1d49079e06c80d301aa3bc478a8e5f02de2cf400c87f8832b05bc53240d9832a03647204195832a036406986b705920c7c0f385a91f9a3e5c24240db81b635e2242cd53129e396a18fc485063e16a600c8d52863f08cc4dd89c5167a1dfc150829b052e09dc0b881750f762eec5df8d7f063e042c52185a9013a11a405f46b79ff2036433c801519a919e64f289ba890b35d45198f16832b394406cc0d31022121406c82c9032a079c6b0918910de22cc00c85970efe204c17a8ea30b3e17be75085d11d3d079e164859703cd0ebe00c877f10261eec223810b11850656164859701a60a7c0ca81e787d61d4c8b8862d03ce070c191830105f644e433c8566832b) (ReplayFast.packedGroup 6 0x199442a80390aee1f7c281865d0a0a0c9c19782b9041608a45c488cb0b4a002456587ad163500262bb88551196169401c87df171219742828327065e140c15c820b0452007c0a2813f02863ecc46b88470fea056c0ac8045007a2b5c00488ee919721545098b748b4b04fc0a1916c8aef050c09f916d003e134c8198b988073215401c8b63007500e65c887df15be2154509801f09a604fc2c98339064e050c5c488cb0b4a070c58f803922da15da01cc03915fd232e1938335065e2154509833916ee1f7c5c4813f028602bc0568463045220760a2813f00aa207402b4855830e2e0a3eac5050a1223fa369c3a31fed199602b8acf00a9061e0c386d3027e050c0568665087608a400f81410122083457646d383e60cbc1938003056619f609f814101d9169e468880e8aef0f2c45788550729012e02587f102ad12ee0b6849d9f4605321bbc44d0cf908668358a1e830f061c48941a3897609fc36989491195061e10c834b0aee04fc0a18187015a02bc2318229133e08641a581a316f623e457041a3827e050c05680af08c608a424e418784320d2c2bb85930b1e08641a588fd06ee19840498335027e0ce40a180ad015e098435a89190b3e061c80d8791028a050c0a0832f0b26162419c8aff0782068c48b8a8912822a1c50885a70fa924660f98ff905a123f60f982d110ff16747fc45778b1e160409f81432131127609f814101d603b414a85768433244c5cc81f30b1e04fc0a085930286086405680af12f608a4231849d088e10d4437881703fa0a54075803b05a2301432683810cea21fc82e449d83e604fc0a0832f064e050c048820d03f220547dc843909a6000c07682b28433163c2c0813f0282050c5b382190122199410680ad093a2b7411482610b0e05b45bc4219922619845cc858f0b0204fc2c98143088e19940568b0708c612741bc86b5043244cc13083b30f22454447e89a10b99244e0f989c691ff2ff4168c58105a123e65e987ad16d100ee2c0813f0282162400180eb0a1900e60a2813f007200ec47c802f120a011448948f9828a04fc0a088f9008a23d201dc13f028200b401d802b129900e647f802b007123fe0a28141123200bc47f497b827e050c24d80ae92b71b2c546481d834a207201cc13f028225ec01c895a96cb16041978589064e2d925b8c145027e0fe402b4b65857214440014b638b02162428682b10a152cae1e5835096430f4c1aa4b0186d23fda2fbc6530bed2ba62268b7c8407163c0a0858902861944101865d21f52b7e19c832f03392b3e1f981c4959b210480a4791a2a22b941b48bd68dab1e4436a4a6994d22c02562c657040d0bfe17f82b895870ecc66a4a9b86d616cc5e5835294f321047dc8a7494cf0d9c1fe4a3389964142516ca47129612f42ac84a48e6f1cdc39e84f30a6a252a371c6e3153628862638440941f0964506c16303c60592503c1b702c1280e0dc816103e218a23b0c62707ea1d721bec76106fa156c52344c98986132422046eb89821baa4fec2fb223d149e32b852693d707bc03d49e1897a14d415e412d860602c409643bd883a0eec1de85390c0521f61538b6489db20cc43e84ec86e30d341b849dd85be06724d1c4e101bd098e0b0826292ef29b44bb4999823e45b24bfc35d170d02360ff894b011a03c242fc4570e9d2016365836f1519104e142897e83b705bc1b390e117a226641a8840f108a147c3f1814d058e4324013838d0826076c1da885f100a066a4ccd0e10bda2f424cbc65122792656124821d040d263e0df911e8faf11c43eb498b8ca208224bfc4c3207d25f62958555057919a60b68669029925960dc818102bd137e4b28e131c16137c70449659d0613942718e7692c30884102412f84a2095c0974953a33a10124a8c25102bd252e32e84428df3146437c48eb8a5a0e5c28848c19526125412d806b010e02ca413c0ff233e03ea22fc45f01450a2e123828b01591fee02a88c100b11fbe32e82068f7b095c0af474f8c9e110a2e3c59b0b8d1d262cd86390c0a180417085350e711be625e85fe896f0dac864417782ee0532242c52b097a154415e42e7919e3a7a14fc463172909e61b3916684372b7c1a241c780262b1a0bfc1af1db905ce2ce916e81a7034c3fb80d882e3113435d40d981a608cc06c89c500021dfc4dd8b3d13be0afc3dd816f02e205cc1738c0116c6406435d9005089a086a06cc0d3046603644d18e510fc206543fa884119de009c1a2836f18d9036606980d91102113439386bb090a046e1f68e5081b3034c11980d90236394470e8eef0fc21fcc40981fd16fe1d3c14a850922ea3baa08dc11b01a6168c1198151031205fc6298cd506de409c00987f51aa6210413c417f81a608cc06c8151070605bc3f081950b0e1fd43f98787058e1ef47dc88130d7607f42eb85d1052a05fc23a8431053e0b240e384b7035e004c5038509199512de6bb8d4f1eb235ea14fc5d7080e3ca48c18f2a84fb0fb4430427993c20d120d6c3f30e4d05fe0d6844b0869034e13c817f01a509e611980d308e61eb406c87d90f7e1e1c40b80010142028c0ad81f903fa09e408481a5007e0844618805d07860fcc3a38c77089209f2069c0d3053e11be7288b6109710a7e069829f1ca110460098cd4853f0a7c22682c9090a257214fce5b1cae39742eb8c051cc1))) (q (ReplayFast.packedGroup 6 0xe5c1f683e9087e146425747ab8f5642a22e5c59b0b9523f6265841f057923e675f817b1c9123de08f80ac91e3315c4788c8491eb37bc6dc82131bb923c61098ca49197377c6de82131bfd231611b823318cd22a621d869490ab31fc1b38c82903b0f8c15e4131850e0992096c12d02611f5676d87d384263c6a3c8c1e90c051dc61d58ef8811b141c81b808d12e90216130849515260214058471f8aa60d7a387c11f015d1be607682d705691b168168f9d09260cec28d85530d5e461427a82bc8abb155c2ae8a468c4708cc2e2c15b179e028a2d5c2610936150e1af835d02ca058c2d591190b8a150c4e886c48b5715ec26585430d8a188c2d546d38ca622a2357c4410e1e11122ffc6591fe9169651c8a7f0baa3c022c9c3cb109d0d0e1b383428b1f2f140ab458d8416081c2fc82d3057516260ba914e85a3395c2cd8e5915860b42001c003132d160600189e08aef000c37c454d800617fa25cc00312f912160018484895f000c4a944a180061532230c00314ed0f9600184ae87b7000c1f243d980060f6a1cbc0030971077600181dc867f000c2c640078006001a19dc003067d0ce6001833a866f000c19b42af80060aba19ac00320550af600182bc8577000c15d42d185a2394c72b859b065f175472c42d1865e0b44730432f9cae166c193c5d31cb10b4626988d30a06443c72a42b78caa124422284910caa080e001835f0aa64614220861d07b1051633f84c702221b9412780b08287228466a413f917a225c365813f0c1a431c2d6816706c2058c1ae81418452118c500413f8d9622f444b86a30d4a118c114835d02c60d8451740cb84b64682024c125218500ae462803280531244855402580021f6200fc9a70ee100265d980a2800704fc0a0802b000600242d2903110aa009400f82031241007e09f8141000603b4012802b072e007c1d1858f0b260e047fb835b0f21002601587d5000700ac012832f064e00a402480cb1242002432c865d056e000c1cb843d06b100260248009180a0b42004c0cb028601242cd80290b1e162423081450012163c2c084a106b9032e012915f01950b460b982d08093457c2bb8b53005600a48b28335164e2c2c3be8fe30216163c2c9838115ca01845578048866b00941d1915f13722b5a0a1c71f004900a601285930b120f040148b8881970e8c3ef4029a2be2d4c0a183391042163c2bb8fb3102a00242c08335027e050419384a500520da4577847902e6099c56d82372152273c06589848673163c2bb915f004a3ecc40a83a30012160450c844706721294014836915de2bac5688be7123a2b6c5f58ae0867300941d1915f02862864223859b028b3e544c34143804a0e8c3c88ff681fb0d9c7fb402b8b12164c1dd802480531b4c012c577065e0ce457f80fd004a042c0ce802a804b0094014899116a503f6012802913222d4c57f8015004a00a45c6839d078603f4592916517a60004426835106d22b8207ec029103a15dc07e8473171103f6014839f09a62bfc00a9032807711cc423402995fe1abc5a987d3028a0094014802f81fa432a014c57715be00ac0a280290fa63ecc40a8095004a05040a1802f1432111c048820d044a00ec7c88b82828b2b7c3578025027e05041d583b316b22fc427289bf005f04fc0a09031138d00ae017802a805305040a1892f028a050c49d802911e11f3e0c884e4805f051409f8141005e25640148908805f051409f8141005e00b447a46af804a2b7c35784e5172217545d246af95fe220c3f48015004a05040a186af012208345b0814d0f9e2b5c0bd8ba08f9f050c0a08091041a3e844c381990cb63fd45d246af95fe2284421844706920eac5c844e58b3e3d8a012c02515fd0fae2728962804b00945c885db177903f62238a18804b15dc09f8141004a16945cc80ed09a6007c07e839d07d62e2433ec473206503f65de85d7175500963e788cb22ca00941e186af0cfa007c07e8577065e0c9c15c8b8901fe211c12c8479176d1abe19783270572215207ec8cb004a0f0c5a991651142213407e8b7906a20da456940fd91061fd446586af208203f2357c7cf065e0c9c11486ae91972d4c4658577065e0c9c15c8b1f0006134c4b148e988ea40ca015c145027e05044de894d00562412468c369219119f61978327000619f415c48cb8f9e0a5442a80fb041a1974001801f16c22bfc56b8fb31f421fa40cc814d174a05ec7fa8ba081fb04fc07e48558006160409f81410b1203ac28747cf865e0c9c15a813f028203ac3e7481da2ca2c7a3e7c32f064e0ad45c18b650006007c2698577028a04fc5de8b530542258c58f91651712015c7d983c30efa20543e781fd11d2211a3efc3611fed199633280308fab04fc0a087d501d919963d0877c8b4b04fc0a0850501d915de0048b388a87194c361451d8426161a167c7950ee90b360b68a5f02b10ace00c82ce830f111c5f540cd8f02055a004caff0012000c19783270cfa0acc5098339064e061c0e2813f028603340568229015e118c19a832f16ee2dc440e8b88830f04fc06680fd828a0152066cb1f15be00240498335028a04fc0a0832f06720c9c0c381c3030a2ddc56b8b6102da018448888f71206243c486851d059a03342a181ab01f9061e0c38a13170500e642488bb140100260a2813f06720c9c42a8a130072) (q (ReplayFast.packedGroup 6 0x23ce40e87ee91df2acc63b48a9840e20762e680fe8f9b0d9c46b47a58826024421d8576821f166c2cb810f1442302a2e6c2d30bf228342e64665844221f22e6c2890575139628180e4894f193c38288a8886b31d41d184e4883f107c2168056827b165c3618681040d04ee2cb80e186ce254c58b404f87c20e72006c00d01ba2e1c0288b97027604e409e80e1205a461421a8a93088210fc5da864f0e3e2ebc25388fd057a146c2668b9f015e1b2c49988f301ce013c09644a780a22e5c06e8b87001a461421a8339177610fc27887cc886b03841b08ad5027604f422388ee81c303745c3835d001b2b5406e8b8700a22e5c2498b3708c6038406e8b8700a22e5c2498b3708c604ec09e8137013e1edc3ca800d06c210d42538b1d07da2e3c00b8afc894f004c57e443581ba0d6c5c340dd894e2d4406e8ad506d201445cb8aaf07220f0c21a44a781ba005457e40dd81ba2bf2116c36922cd038609d81370b99037606e8463094d03760288b9701ba111c0708b51219610fc4bf8bba81c3037422380e1170204e409e881d0cca2e3a06ec0e1170201445cb8139026e1e945a880dd0efe2eec3e8822d1ffd1e960288b9721562eec3d287cc92ff01445cb85050f9b176c5c740e180a22e5c5f58a4709a603845a8850521562e3c2ed8bba81c3023c0288b970cba04ec09c813d026e082414a8ad501c20da47f887cc8f4b01445cb8139027a16441d180310f4a0d2240ec051172e03743b78bba886b26d45c740dd827204dc15080dc870f04e409b89a281570fd440e409d86c20032028cad500a202745c3835f078602ac58e8a4515962ea2055c13710f62bf204ec09d166e02ac5b9805115aa04ec09e8369094e11c40068bb50f2e1e6c13087931076225c0b383870ee62eba1c3c64b0d861b2436c85b3173d02ae56a813b027a2d7c0b6800b0f2e1e5441d8fcd108a02ac5c383690ef60d141e183a3070e0e745c740ab95aa027459b8b5f027604f40b6800b0f2e1f945e68fcd107602ac5da814906c20d140138afc815710d40558bae886b2b54028844d086a2d7a477d06f00191e664218a74886b04ec09e816d00161e5c41d834706c20da44bf405195aa027459b813b027a118c2538b8709362ed402880ab175e113421a88670f2e002c0b68b5e81572b5409d813d16be05b400587970f361f943fa814d02b20834114823522aa2e02028c09d166e118c2538b8716e62b5402887990f2e3ed47e6843907262e3c1648afd00262c72028c13b027a04dc005800d02ce0d840b1816106b6104c055805111dd2b2e2ec82c9171d129e56a813b027a0da4253800c9587059c41b4945841a455204ec09d16bd17367e687b9013d027604e8ad48a8708948aa409d827604f409b8ac30fca17345c3854316e605b4005814d0f3208343dd809d17ca08a41198bb5158a2e022e6c13b027a04dc2398369013e00343ca87b68a872b0c433883b012610bc09d813d026e29d45d78543013e1edc3ca800b001a059c0bd836102c62e7c1ad835d0b3a15642e686b51289150e09d813d08c611d41ae8bb506c2150c00682290f321eec6004ac3827604f409b87970f72003404f836106d2118c4bf4665875619924d8c47113620d54427866716892abe09d813d001a43ac3bd4a8d98de2a262ea8c74950f097c50682ba94ff06f488f4a7786ce422a517c82d115a21d2054c557145e143c05480530a5a0e72517c557219921ee009806110f63f32507c10908c602d2293c657132a149c12c8a0f041624340b24a23892228762228a1388820d7c8c285530a5644ec15e4a118aa6107415e468f8db2192c50d85350d1d27ae2638c0c93c321ac21a49d1836e057a0e1c321065a070a4e7ca05143a42a24e3c65508861104278864389020af2113c019021611cc8bc420185020994190822683ff07fc100905c85d30ba40ab44278ea645c487a8643084d1a161b58685156d26f6366800e8c0b181430487330ac526861098310933f0154211805c932f111c3a2862493271fa40a64987957a15bc80a498586de256a099c0ed026603c24bec36f02f605344bdd1730b65256e11a895a92b3165c24a86c292a7118c4288346929b176c7944949811603c210dc36902da086a4a0c0b102221b0a49dc16f029922961d189908f8f212c42083510c1f2a2c1a244ad87862f4213fd027151a1fd43338a22817705ec1b5814d0fca3e7c3cb888f06a60d44008800f0b6216cc256827f0176183c0c588a50f8d11f62cb850508fa1112497d0ad14011f7624982028f8313d480e471d8e3a37c42498f4e8e3b124424a8de28a93116c865447d8b2e14142bb8442867b0dbc0bd871d08f90ba601e800e8407165c10184448233291c2bb894a812f0cf41748549012e1f043ee81188ac707c414182ba89331d4c313412f8ac604544ba812e860b199c24c42ad855a1c4c182820a92430c8419681c89233154c201430986121d7248bc60123021812489c2d90575244600b8a188daf0a4415d44178c9e105a24cc27b0dad0616195818485fb12641af413385fa04ca267c42923150a4e26782930dc1243e7288eeb033233ba380c6551f950016002870100d106161968184921b0b4c17d82ba9213095c00149058c721892481d04f0b820af42458992814308ec23c80a08847108c4f548a7802a229a47fd1770926) (ReplayFast.packedGroup 6 0x165c4068865020e08dc67482b719c229e445882f4820f05e467b859b19ea3354034816f02ce058c66e8cb10fba33840bb8a7480d301a4223811280d333dc2cd8cf519aa05e403482130b0e05343f38813143e22443f288b70b2e167c083842f0882169c2cb844106de0d8460f84630452059424887dd06b6442c61582950b2e08dc351866d0dea1c543868cc4820f33dc2cd8cf519aa05e4034836f020e044e67b859b19ea33540bc806906da084c0a687e71026287c44887e910820d2433882c50dde149439588db10b60ed41c68fb2820f11346114069842605343f488410fca223c2c382290b3e166c2cb8a550ee6111c56f806908c6110468981630226428469640698b36167c1098587029a1f9444787e910821dcc52a844715be07cc6798cef088e165c22184410f2e08a40b1816509221f7423f81e30dbe191466184471856063c31a8289051e00440488095020e465486589c900d2198c4e54adf8452165c2d3844119c208d42d986c9175d169e2d38233046e3374670849119d1169e11485a71a26338465d8235022234b22d3c5a70fba2a4c66e82351a35169e0f98cb1196e08d42488ade82f333541098cf70b3633d41b381770ee60d1c22385a7161208a40bc816f19b12c261098597165a161c407816f1f3e2eac67045a799aa33dc2cd8cf506ce05dc1a384470ee6084c2cb8b090b0e05ec2d384630882308a2d3c5a716592c2666a8cf70b3633d41b38177068e111c3b9821304522c240bcc14d0fca3e7c44785b30d921b2c0bc8baf8b2e1b0c2208d2c975711040bcc463162d05de66a821319ee166c67a884310821fac40b814d029e05dc50f8b2d02de05e416082e50336402c2b28afb15f240624e9c73f0d45044681a811113a52ea60ed8684974b118c8994ba18b3e33da382c463082d0a1e2cb84430b3e16741048705050d2e7e1068586906f05bc11d88369733087c5c04b97984a167c6144b958bb633c2153c321065a0a9c5bd47378e6e0b7443e4b91856225d4284808901e12e3e4b88b8e8ec30aec50181b902c2158c3b04b8fa20a0d7a50bc221233510061e58400929f11c43ec47f1835e253c3f88a16915711cc0514275997a1ad413a46d592fe1d4c8b884810bea18ec19b466f915633da335cd270b3634a213acd090b36341a09cc66f05ca09d436a4137889e0d941a340df826e04e406f42cb8cde19ac165872a8ecf1d9c3b4866a971b0f2c4684b8b88620e525c4cfa317992e1e3c387eb0b2e053403f81588d6b095c2c642878cba11043f78691050e1ad437146818b2e01ac12d8680924f11d451a4913841a42940ff45ed8bda081a0a0c58d0282080a34ac2fb122509fe2cb820d20e609fa177c59f0d2a182422382ee80570ecc0cc802b15e91fee19287fa8aff166c2bf45c586de41621aace6d0b3639ba021c45b0b4100fe01f85c501462ee43dd80430efd00fe01f884d06aa01140208926807f1e1c000803f02b5096612c858d941a165c2c68289040d1a063a9817d1ff21a043604b8387a628125c0c87d16aa091415d4b7b8cb6082c388820905ba0a0415d4b79a2ee0e7c1dc82bc96ef0fc415e49cf852a273a5bac3ef05792dce16780108ff707bc3fd4b719a9a00746b1428f851e4472133c16510161ecc192826696bf00545af4b6984263bba5b3c5d51e091bc611a86f096cb11d411b80a296c73e8c375489d916e3ed444e46f18de22cb25b0c23510b12d7e0cc8fa096b305d48804b5389e20af25a8c3b300263fda5a2c2130dd52ce63658c03140117b62e6820a81f30dac0ba888f01f102f62f680bc966f098405a4b27802e0eac4dc434386ce0d0c85683528dd705ec0a646818d021baa2c9c44d0b2500162978004809315f40244387803a0e1a087c59f021d04be12c812e855b196c15649ff8c9627fa347c59d0d1d23ae2a988ea9437167450d4b2587f20d6a382c2d90e0928462968a108c3314bc30c405180a22e5a06ec0dd170d297e0068b3693f719344fd468d8db2192c2ce868d05ba286a339c5990ce61802528ca5f02ad021e10380870159127e32d82ad14a1121624f8484963f10a485f4b1d83322f3258dc18f03120a0c0b24b0b860e0c040564b07833235da57fc1991e312bf625f842d057918ce7eb863295df11345334aeb84260dda572c36911ad2b86398870c95bf330c1198d0c838b0cb40e24add947a052a1b8c4ab06e12a860ba8e56949f38742388e2093f32a84415455b8ab627e219ac41d14220cd43fc464783da191a0d0ca4f034120762968551057913de2a984f707ba0af2065c25b019612540318adc8bc7178c12c881c95bb19743634ad789ea116421f49d184ae047c2fe80ad15ae2b6c15582bb13a206dc0f7805495b7020c1024ad782020a94075421f843e088c15d4ad38a060e6227fc01909fd2b4624883e911fa0d72567c65508892b2e42187eb10763e5c0ac814d128b08a44a241178e5e045a394c0570e520162445c6550b3118162cf86048a8315047fc481f83320eb401941bf837e18b23b2c765200d08fe4458835103e084411f4ab382da05bc63948f9956623e46314ab382da05bc64d47af8f5e3952557c7390e7619cc12147058e0a4452454c65d04ae22a224fc57d0b16127a510d1110ade2c5a4d1c16f106d25fe0ae91830b32043c0be47f98c9a1fe2499c6551445)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c42087eb0812118c0079065156e343c351841503b21d0c41a41799a16113430a8c1c82ef33dc083866f02ee05bc0bd8179017230ac60c86cb0d6a163460b822908ea29e445e86a682ef05e433780b902ee33f453c842d8b2e1fa444b88bd029a01fc59c417982f233ca13fc8870fc60dbc0bd8333229d074e1b7827f12f905e6337817902f6306a0bcc0b90cde33dc0e98cfd0b2e110c2cf817909e613c427a842d0b4e2e5469245a78bb634e4669814109ce22fa216c66f19ee1b7c0e98cfd0b2e110c0bc84f309e2169c231859f085a34e42ed8d208b4f02e43ee82290b1a191411d8cc50bb632e20bcc66f017233dc67e87dd0b3e165c0bc85a70452081c10686190d961c844be8c188e4319bc36585970452081c10680b90fba08ec4be8c168c33330411d8ce68b4f05e405c86df0cde33dc0e98cfd0b2e110c23187dd0b3e10b46608ce7215e1fd43f688410fc6221c30c83450746169a30cc36f172d10b63658a01116a22fc44387870b6605641b78c1882f302e436f848b08fe0af43378cf703a633f42cb844308c61634114817914220f6c1f183dd084210b40a088b50fc62224390859f0b2e144448982090c32181c0c8814a8e4302345ca8d250bb234d2216c0b90fba33dc2cf8cc1195e290c390808d199d05e605c858d04521b7c245847f057a19bc67b8cfd08c61f742cf835b06c210b4215876b0e5605e23b5c6cb02821d1e7c685b28e5708a42cf808d21ee189429287218e4234e2292c6cb0a4a16ca361c787029a1a7e0ac8289841a08a43f741799982333c394817883a7111c36f846301721f7467b859f0cde0a240b7869f0d86330461481d3215d1b0e33785150b12305a144c4470dbe02e43378597051233a4615858d01921b3c421820d04121b0c691847d21ae1e92361c58d048a09442cb84e719a2023450b87610bb234ca144c6df01721f740c68447091611fc67b859f0cde165c3618ce71852163412880c90452091442182891a42139c667808d142e34e43b087218bae34c2361c66f01721b0c0a088bd1082165c064834706c240741ad82bd07c60f7461385d918411b7e10180b88d87185460c469f9a6e30ac335c36f04fe1b3a331c2c50fe918d61ee86348c2f096c088437f889a11d44f041058442116408242758e6244aa05cc0b906fe185c33589af11c2113467b859b04ea1d1c48e83c3062a1c9c68f463b8dd628f458a46178c2e02e40348ba10c76342c12c8d368c7718ec30b837f017201a43318d0504b234b2331c3670b2e113444687831076223c3318d0d196a1e4c13081670b661b245d286c28cc71ad412c8cc28c77185c05c80691a02096468d461786fe02e4034863b1a2e3404689859f0d6a346465b86cb089a11d485a8867116e185a31dc37f017201a45d083670c7603dc68286b519761b2c1b3847900e2212445d86178c2e1a9a31dc3671a1634ac35a8471198228843bc87cb07460e34269839f1a410dfe5d0837f19f5169e2cb814d029616c410681910c5e082430c860686ff0dfc67e85a70b3602e4034863b04ea1b2c3318d0106ce19b444b85b302f63072336c597109621044a983528cc71ad465b83670cc6212c4208353030f0d1c23181868cc70d9c35a86cb112e22f42d6862f0b1a08a450086a508c61cfc3068beb132e32fa13ac06904e918ee2d3859b19ea02e43658cef08f20d9c58b88451092221c45d85b3161a2802165c833209a0b2a30bc2290b19169e5d085a10b4619ba25cc17b153510262838503199a139c681437f8172178c0348cec83130d9c1bf40b98b4e1024337806919b6338c2cf8ce70312338466e8367017233a43658525097216ca292c597112e225442088bb125e0d1a25cc17b183102e60348cdb19c6167c2d18597132a02e465884d70dca185a05cc06919b6338c2cf8597132a168c25c844708aa1b9405c44b986ce165c220846306a6288442683a30972332429284e7148633ac66f8ca90bae44a467244b988fa023432240b980d2336c671836715f22bec2cb8347081e02e441d8f9f162e118c5f584450d7e115425c863b000119165ca8cea8c770f0c1c88cdf0c6b0edc1ce461784b625620c4ccdd06ce11343908cb10b4630640c4837b02f6453c505825b19d1169e2d38cee80c7167c2cb8beb088a1afc22384550c3212e403183490c7643a22d3c4090cde3eac3f688870fc61fd4420878702de2e841b3814d068e16c42d9876b0cce2c3c05c4409881219ba2b5cb87109910262048cd88a4b165c220876f08c60dfc66f440980d22e84114816f0b2e14941038d0b1a020d9c20487e51076053444683471a0a199c7e8813a8a4b05bc106814d0fca33bc204cf9702ae06944478f9f0b2e0d9c58b83510b6616c423183c30d921a7c31786170d8618a469943b59532257c50042c580363eca05cc843109a0d9c1a883532222459c1a38545081202e428f84a912290a2623e8ccf0fba080c1648cc108c605e65218cae82ef041c67b411380360f2c864406999ee167c0348cfa820f167c67d406999aa33dc2cd8cf5042605e4034817b020e2cb4407880d116e15ac223844d1846165c22084631402307c15b8c2a820f33dc2cd8cf519aa01a40b7816702f2084c2cf85970452058c083856b088e11342d3844119c1041e0bc8cf70b3633d466a806902de059c114816319ba) (ReplayFast.packedGroup 6 0x1f8c09d8330819712540654bf18bb2389a2dcc49b029216e40ae4be584522f5e24a817c97a71a0c3298a2297a316548828572979f19441214bcb8c72166c0b68bcd02ae06440d2857f077a16525e2c1911187172c461857e879b0d9c1e64bbda05a124c1f1835d14c20e02341c68317652eee0c8814e976b056c0ac86c9834a059c2b980c50e7e1b243524bb39c3e2ebe2ed8e2c9757124c32f4ba5975e3882341caef0d052e6610689a28d0738ac5d58683174a381470a8229176616645dd8bb517312eee7108e231c5238740b783670a492ed62cc8e231c522ed40b78bb7913222fc59c4bb582f2388a5d9c6591c412e965d28e1e975f29ec6da4bab94fa2bbe70f85d515dd2dde00b8cca95df387c5778e2916a711343f34aef8cf23892567cacf06b929767fa8b568d071a0c71547e7862a28641c984528d071f9c70a8e1f16ae387c5d5868314ba2d4c5bb84710cf22bbc11a8c0f0f5a3142577ce3315de38da5bbce391c5e05bc37886791c752d4e5a98a5d9c1a381c2388a5c8d072eac7028baf16ee30143414b779c0a150c5bb4baf975a19e4341ce1d08e238a470d844d04261a0a5d6c65b1fe92eae70f8a7d1c0a2d5c33c8b5317310cc671c8e3b066238ba5cccb991c512d4e33c8b55041a388c70e8e2902de2c561b38ad094fb387c58a8b568fcf29f45a98e2b1c2a387c70287e7173238a45d2c67916ad1f9e32d8b55041a388c49d87e711222eb42ea8e29048638925a9ce2b14fa2d745a98e1497432804231820296a719e47028e2916a62e6670d8e2316eb08d4109816f0b0d2d4e5aa820d1c46388441b8a9b1b6929f67158e1f180a2d4c5ba8b9914fa175470c4a7d96ee38a422685d51c6a29f426d4b998baa383a5bace051c2a3fd432d8e1f1c5211345ba881507163eca5cbc3ab14312dde5aa820d1c4a38a4188c44d06212dd671484db1c352d4e7158c0516a62d7670f8b578baa38925a9c5ff0b36385c7058e3d1fd238c41098b61189d2c562ff8e20961f083442c4b0d8b1a3fa235cc5730d721652584c0ad21a602c223dc0b102ce11ea583d0031731264e0a581910afd255e226821312ae264a582c471157928ce2e58a330189262e10f898a9607084c42e46178c2e3e5257dc47106d63fac58a4a8f9fae2a3a57cc773225e4282460c539077515761b480f68197291c5f580cb04b623040be855c95bf0da41a34ad1a14245cc0a64a138452150a32fc64f1426197a567c9cb06b52ab624884169537197453dc49314263e72463c5c7120a1b244634a5d86ce39fc2ed85d51c22384c33c8e0e949313cc42f4a3d8ea6057426386c693ef0e7c8bb89f6863705641b3831a94570aec0c0826a9417124c21f49fb94ba05624f5cba71de51be637c80f293d3045431349cb88fe0f6a3adc55f0eb51da63b48213042229224e4cbc502b1271e69d8dcb07963732096c12d015d15de32a84430aee2b3a4e0c36b16ba28aa35cc55f0d7126be76d8a7b1c49173629f85cd20011fe63fc855f13f524c672a8db71f3a39422aec55d21a91b1e35f89310d8d265e0c78323219d256624d80b492a719544e384fd0885071617d81c5057118ae180862a92870f7c5ba47158e2a18020fdc2a103f524f61f08b768e8f197450e44c587da3e2c8168746897f131425f8bea8dd71fac375492f873a0e7c1ef84c88a6714b4299843e89830af426084c7202d24b60f790dc925303fc8a38fbe922b1954568893c9227193c40c48e38af215f42bd855908291d1e3948afd06b51a8e29d813289d31a8c3658746850f13a414348dba09e1682384c3e30e121894215835a851b0a345a64895a0b6156c809488987b23b923cdc3970f3521961cb8ee690b71ca403d90bf064a429a40ec81d08c20e7240ec3b9076e20742a648338bf2433a3d2c65909e640723cdc4910ab51dae40b90a88e874304416472b87660d12390cc7d1cc233fc6bf89391e3d1b7e0b6802a8d731ae487b45c39ae64624710431f8b860c7a353c19919e519be78286458ba63c3230cca2b155a0a1a308c7a10b4f03d4018459792524192264c4fd16a511461dc83b70579113e11d90af212a1aa220ac2bd078215441cc4409916e223c36586a30b5a1cfc199c62f0c490a4e70d8db51c42034c70a428782ea16c212cc16d029908e66558b071aa508263708293098202c2094d129091e0fcc296882d00ba04a428741d98b72410a0bbc519098a0af2087c55d1259033e2cb8a43019e258a083c45b050d02e622688e2812b154423186cb0b2e0d2c1b38b17094a212426484bf1176250c5008095045227a45ab820a80db08ec23c803980722c5a031ccd5006f33dc08380b90cde33dc0bb806919da076411c806302f22264204816f06de03242d883330fca1f8c3cb8f97001e23543088775006e01b2031c1d9047210240b7859f0b46165c611849117d6018c3f28f971f5608a410389eb1381018e2cb814b029a064410687ef0412043c03141798fd61e1c0bc423984b20adc67041d9889a09640ec823914ea102641d88431f2e1fac0bc423984b233620ecc86710ca3e5c3f18fa702f2032460c41798b2e05bc7d5807f029905de67b859f0cde02e4034859702ee2c145818d0b1a1a1b2c0bc8d050fba32d460e836f02f609fc4be86150a4a16cc45a8217042a111c228844f0472225c44c84430882)) (q (ReplayFast.packedGroup 6 0x23821fbccb507ee035c3768cba8d031a047fc4cbb99aa395c45080fd06ce210c1d983471cb232e633c87ae996b035c7278d530cb633546028ff50f5e25cc72c456981ae39421fbccb501ae39441cb80d71c9e1bb465d8d530eea3e9c7d988b1197208a45aa820d1cae1ebc72d8e5d068e15a41fb4cbb8a8608a46a98cb992b2396a65ac0d71caa1bb406b8e510efe00047da8e4f180a1ebc6028bad0f32356c66b89731d0d329e63d8ff91042166c63c831318e92bd632d915a8f0b2e7441d443587863f1a213c23515d908e689483f3084d035e21a80d707b233ca06bc4350f0a08e467680d71966306c0b683690f8e2e743f4883b179a0d143b985e7127f24fc67d4785886a08e46588c1a886b08e421a801508d2329a21ac239002a00044a78fb30fd211a40b8878508d22acc6398c7902962bd407e8191086932c60b683690f8e320e3f487f519060962234cfcd0f2e05b41b48b8908d22c023c2cc7b104231e22eec5dd0f0931fe1068c7f1f552e661148b98995b1fd40ac822916aa083425d4ca795a631c2628cf9b0ede118c223856f957a15bc56f42e982da1dec1b482e8985711e462b4ad39f361dbc2318447108e2b4c50c44db9dae3c2c26d8f0895a70f0c1d18ad297bb3b5c7858ac11e0d2ed60b788ac85eb35b417a8d7a95ff08d45da4ac98cf23c4a555c20d18fd1b7e061812c87ef00641fb4437800205c455542ef98ee31ec5608c6a84731b7c21b82c90dda1dfc7da8001072e1e64555864d0cf230143b38ab305de08e2555cc791af6238c790442d8b460b241cb80db0cf235ec53c89571ada3fa421686171af924fe33c8cf68ecf31cc6ba88e31e210bbe0b789cd1f6633e457f8aaa84731bb47d98001093a1fa4421820d0296064411c872f05dd1c1e3fa90b08ddb005400c8caa8bd7084c25d4437886e17ac4878cac8cd7113433545eb994e1b7a255c00102e110de60285a30dbe12ac3298ff50dda243c5c484371ddd12ae62886df0bd6243c3768c0509563bbc76982131f4112ae2d18fe9127e1bb45c4843799de1134450886f108622cc54c843706921dcc3b384d909aa0ec41d984ab17ba2b222f5cff50bd63bb431c83f30e0d17ae5d68c050dbe3bb42f583a31da63bbc2268cb1185517ae31c859b122e17aa658c8172312136c6c54c518dda314436f4cad8dda2e244958c889953134c4744ca78dda00046534c5180023144653c17118c532960b78c859f6612743fa8c83841a056463fc22916a9318e33c8eee98a3174477549cd803227524acc019158d1e6e7cd879b091611fc22847378032286219ac33507811b7e62883d90dbe3b9c1648fe91ff23b5c6b980191f661fd45608f0a8dbf1cdc1ec8ee70592168c46f8d7319e61b7c638479b8ede3e6c32c85030f351cde62883d91dce0b2439b8d7291c705b41fb4737835e3c0c46a87f514da33ca2fdc9cd12b1127e4f18f9b0916140c2a5876f093e19d439b85810bf60f7456948959dce0e5c783479b91c6152c44a85350e221e6c3854c5198a20e5c78382c9072e140c5d78f9b0a96118c6bc8f231baa315e11d8a4298a30f64773497b968a05ec1b5897a989f0e441c690e097a72f4c1864c2b90860d221a1c3ab068530a60b690b0984f0a3c0c74c2588e240ca60ec6390c05306612b85ec982308a44794bb388c628725d7c65914f52e96109849c95df083424e4095812a387c5778bae96af06dc60849f584263ecc2b2431f964a27d418f8ab094bb1cc42e380c50c060d840b381910f1d02567108bb314ba025253ec36721920e147fb4a5d94ba387c5ab8a7d1ff219545f88e2312fe1b5423183c3108e0e345104b5d86ce19b253ec9331c39297670f865514b9272e2db8498812b025471045cd8cb6095c2e640959c3e2ebc715809516b91d2e0558a02820f08940834073891611fc15e89cb036e01cc02c41418426307209dc213058a159204ac67914fa04ec70f8141012a2fc47028e231c3a38a470d83670426044c568874b1a9d025632c85990cf222a47118e1d1c5236d41b3847907fa111c4a58beb224e02520a0c6590cf229f409d8e1f1c0a2fc47118e29174a259c38181411846386a0a0ce1f0e0619e471486590b3230640a04c238426302a610c3c306c2231a0fbc7e9102a07dc0a64c1f842608dc60ec01b15d9019e033820498333ecc45e4a7d94fa2eca60bc65d1fe9304e71385d71c593036827890308b20ce239acfb70c72166c7ee898f09260aec29987350c01302e11b8aec98070af41b98ace8a531134294413b8276385233fc4410cfe0572456cf971f3e1d4c0ac8157045206940be88ad0c592ff62aa86c6961f08a45874bd3888e2a4a368c213089a1b42435c16d12ad14a6435907e8937195c12d849b029214a47ca43c982de0d9c1e4835103b62b725ddc4910e8d04ee09d8bb28d07116c549424f841a2eec5f4413d8936096c09e8f9483b30834035411189360524088815d049e076209dcaef0275163e22686791c5104ee09d8e208ad70d9c88890e110760f0c447909122e10cc6329875312fe1b5423184810786163c2f881a5093104ee70f868314fa38145e98b570ca616648c183310ea625fc23184810daa17c424c81a51c4615ac09d88d48be317c421083370e1515ae0b78e1d0ad62c5a36ac6530da90cc65f88e1e82771fd43f6884b1082) (q (ReplayFast.packedGroup 6 0x8567978f61185232320b4c16f1749037e408902120c90116022804b01be05a410a8d1d0baa34a210ac04b07ee1dfc7da8cf1119a175401b901f1a5d05a6679804b042a0fdc14b83a5074e05a40ef844d0cf232ba0b4c4e10bbe00dc16286790efe1fd440a87d11f6a0e1c4668b131fd23fe46858d372066077c858909d1f4a12a4236816b02d2084414d8834842b0fdc68e87750efe3e9c7da8a750cf2348206fc04500960fdc06f8215042e0db46cc8199171230e21b6c21714da1fa47828b1d18e1085e1d58296842b0eac14b8d7300960fdc1d5829706e2177c53687371fee1fa43fa8815112e19e42ec84051e12102c0b788d506da24ec0a581ab034e084c10a82170cce2f245e38a8f0b5d102e79d821309763262202c6790b363fe426d437187562eb41b88d97137230e21b8ca6d0fd23c0c0b7893b155625da14bc04b07ee13843bf80011fee3ed442b8361087242141ca40df80963bd4022804b07ee3ecc3ba877f0fd23e9c7da837101be29d46c986790809037e7d987e901be2c7463740df9df21dfc7da87751f4e25543ba87951f6620543fa86e7089a19e45f98f3717ea037c7b88ac121623e940b58169052e0a6c2ee40df8cf2194c06f85c5192910166c78b1d186d0dc602583f7034316ec64240df8bbe23642cc40458096101477383f70efe3ed40228d11119a175468c86791a2d01161fb877f0fa2037c00088571f6a3ecc3fa87e91dca0eac2ea89111fee0e542ec84490896102c483854506e2321424e814b02ae0b1c0c9804502b22c8c176826f0341011606f897705da09bc022883501c607d45e143718a8a102c1b0816702de05b41b88697110a2f645f185cb17bd10160258ee709c23b921fbc01d003225e2025c3d900950f861198a4280d3118c62b8e5e809701a40258e5486ab44943ba433f82da2992034c06907c221841f6850913220cfc0258ee707460f0c1fb406980960d540348861132214245c8833f1ae63b5c6798dcf046629b43fa88151f560f5c78180d7980a3c22034c0d7009601a47108ccb1a9e004c569406986aa035c2028db50626332c0348d4e880b035c0258e210626387470d860b093d0d56025835507c221844c8850907860e8c19f83f78f8631c21f0c0d700960f64710435580960d54284886113220cfc6b98ee719e60e5c78383e11e06146c230876287c3004c4ea43558096035c7108e1d0a0619647ce43139c3a03661cb8e268097012c18983e11722393c4c883a310c20f0c28480d9085e43840698e571b6e301481787af00fa2664427431381b2012c1f08991074621841e1834b1aa6335400990e11cae211c1898f5081b3012c06c83e10237046c43040d980960fdc06c8d531c9e335462a8013038e3ecc11a87f51cbe194c1aa43e187ee012c70240d997223812025c0d910c226441e1804b17220e8c3e190e118e631ac6028ca718f208d44d8431b88e62ee2025c04b01b226441d1886107da0f842848c6d066a0c6c817853b00fa0f04387867908c628d4777433592ea2c3c81b431b9b96034c76940d987ee036466542938fd620a206cc31b07ee0cd42178151052631341b4816d0f8e2e743f4883b10ce2c7406c8e24866b0c6c1fb8cb118990c6e1fb804b05923872189c99110c210742848ff90b360f044fb85790bee101203fc16f063601fc18642efa24a2112025c31313220e8c43083c305de012c3e18c1a86270fdc66582ef85de26441d188610786142419a804b0626004c3e18c3086270f0c189842d06ce4322216c46918e50c4e1e1884708e210741a5842d078227dc2bc8405180a17dc79383131e3910b62cd8ff908d231ea19ac2ef00960cd40098b911ad90cd643083c30002211c2388b911dc220a40b889231ff10bbe02583f71a9e004c000886f108603643cc8e25089a224c07ace29180a388a06cc5df0b1e2fbc1a38e2b06ce21cc7fc40698466071a025c973009601a406c82ef1322218420e850907d204cc29d83c101ea34ec19a8cb285df34fc1778cb6866b26441d180130efa00043d08171006219e40308c7885df004c4c88861083a1424000817105de04cc29d8c6307810bbe20e85790af60cd47774069809625cc4c883a30a12218460a839705de32ac67c8c1b035e19a42e8821300d233dc67d8ff90ff10bbe4c883a303e60bbc618816d086e10b46ba4437980a255c6bd42ef872e004c5368fcd1fee10dc3fa879706c230140a4876710220bba60acd6f19de31b400984ab13723bbc6028ee892e70fdc4b9404b87ee25cc43083c3172231ac7698d6d19da05b40308397002605fc02549739a9e38746658c4d072e004c0b680611c4e440401581af0fea389402588410b1e30523ccce251a9e25cc6654569802600021fbc3f701ae15a23a2c72706d21d122b4c42f0f3232d21fbc42f0ad20fda545ca8b21910fde1fb80d70b521e6465d43f781ae0fdc62a45c582ea171262ace510bf70e5c72d43f787ee026c06b80c70bf52d6653a8e8e86ab00040b885d116b20d542cc4b59997a19e46ac8b5918a932f66ad8b5918b117ee6a98e5119aa36dc0e38229046a397c32985fa88373ee4425847108350fde1fb80d71ca9234e1b487c687ef234c1fb80d7196b335400a8cba91a70fdc06b87998b463354450894f1cbe3fe40b888d287ef0fdc2b4c2c90ad10d5643783550f32) (ReplayFast.packedGroup 6 0x2b7a05fc01d02da3ecc65640a1a15e08ec23c80a102d61aa405180bf11da28da0b4c297008a0574026804b04aa0bd400e8fb31f9a17643fa868902d222b461f42f58096013461b4297808a012c0268255186e085461d4169988230cc34490b080ff01fc8568b1682bb0134022804b052e35bc17a8baf1ae20ffc00e816d0cb23ecc25d85d50fea0f5c857848d02ba12442208a3d02d1123633c8417092236a21ebcd3d07ae084c33c8d4487ff35c400e8ca51ae905a62ec816885eb0114025804d05e90f5e2ea8d4285eb17fc3564297809a01140258c37186a007412a868918762ebc6168ca5167a30ca12acc370bfe175461e415d84aa05747d98b3d102a05bc1eb8d9e84ab34f46a08d4716ea351210bc0e5082e041c3bb8225094d085600e8ca482bb36146c08d3d02de1e04857404d8032011402580011f9a21343cb8f97009a057410a82e91f9a3e5c000884d0efe204c32c8217115e118c2ec8441082e095451e8297046a11ac64f42979f562cb464e425588d6326a10bcfcd1f2e085c6488c9302de1f847d590b1189208a45eb8c96842b00647e68f970f2e000442682e90cb2012c17a415d809a07cc00c8fcd1f2e011432c804b04aa0ffc0b688e32162057410a829714f6166425d8213091a1f8481382290baa26946fc86791195123647085df00861104231849107c237d214bcfcd1f2e05b48588fb30fd20a5c5a285d512663e1433c8f7c852f24cc7bb421580323f347cb816d2162238c0f98fb30fd21e9406382970b1e2d1446a9027034a08a42ea82150ea63fe424c817d0ace18b424684210981085610a86791eb5163e32c8f570b1e16ba14bcf531ebe1f845a28de90d063d720aecfcd1f2e05b485888e303e61964025815d14f612ec10982970fc21c7420b88f4852f3da45568f6682bb1964025829702ba3d2c2c7c49515263fe44bf804287ff00647e68f9707fe2acc858893318f50ffe00c8fcd1f2e32240b789cd0fc242c40ac8c8b188e2f946474255809a0064022804b04aa0ffc2ff81f3180a107625d85d50fa90ffe00c8fcd1f2e012c12a816d21623ecc3f4877f102619641ff86c5009630142a243ff9e9e21fc12c82131e99095632c80190efe204c2ee8c870d8a31241f083d708c6105c64a404d80323f347cb879700022134022804b04aa0ffc0268b2b05d20d2c2c7885487ff00647e68f970f2e000442682e90cb20bd66378ff51511095600c8fcd1f2e011402582550b8a238c17a8ed302da2ebc20e8ed9204e03e411489a485eb006412a8ca505ea0ffc7f484bb041a2d5407d8229052a033c6e845c58096011412a8c6b0032163a21bc4371da909562e2861304aa17fc12442558b8a196412a85ff0d8a00644f184bb041a2d5407d8229052a033c320c5d51ba518fe2ea8f188c2717142eec5ff1511171676a801918de196477286c513c612ec1068b5501f608a414a80cf1b99163e6528c7281f33b848578dc8809b00647e6804d0b8a10dc799858f01f23ce22e2cc91194a32022ddc3cf0fe116be00c877f102619646f28f5307c20f5c3a98ff908c6458c7aa42979bc61f847a4415d9e9e0a5c7a441459ff21254549814502b915166e683d71df911ae0b783cb06ce076c56e8b2a886f329477b441d82fe235479e43ff8fba3fa217ac0191da6329477442559da617545d68eea8493175476d411d809635c205ac7530ca61b4c386852f0e79011608e8d73049202d4022804b023a3bd454b82551f9a3c0c5da8b2e84ab3bd454b81cb08c61dfc4098ed7165e1d4c0be89ff04522cb47844249816a0114025811d1dea2a5c6528f0302260d840e58463152e3f347cb834b165e1d4c456817d13fe059c114824904aa172c0ad81a5093218b431f864107fe0aec2bc887d20a644aa05ac0b50096047477a8a971f9a3e5c17a84059e063b5c14b8f0a85eb2a5c7d982f51dae3c2c2a28b6685eb3f347cb8bdc816b012c08e8a97016a0bd21c3c16f0fd21fd463f814c85eb329478140b5808a012c08e8ef5152e3f347858b670b36044c1b081cb08c63e5c1e580c718562cbc31c85cb166a059c0d281590ae6373c1149117016908ae0b38bc4823b0114025841d1ae200747e682f5023a08ac1c385d90baa36945da8d9a870f0074000886f1f9a176433c8169115a05bc20241699b3a360c0b48dac8457011420e804b1ae20bd408e801d194a0074000886f0f1a22e46a084630bb2096c0be8d9c823b00743bf87d1070e3ecc3fa87e9000221bc2708c251b422cc40b78ca51f56235424e814b1b0a08ac11781cf042207d43c688b91056038c235811c85eb35c400e800110de16bc21b82f50b750bc623182f08b7717642ea88b91b4a118c3a988cd13fe369a17ac653003a3ecc40a8001116621bc33c82f4886f16bc6b8801d000221bc3c688b908c6184c21b8d3a8b5f35c400e84e1184a35f22c7cf33176a3cd2026c0191f9a1e9c1e981af10e227544ac8847009a136c6f5441d809610740224545917a1fd457f44db8452283a20ed18910ae006420e83cb022613841ca8341062910de12d817c883b00647e687972312213487f87f505d231ba205c6791e11074e781865b0cf2166478486811e161b2c0e98c7085373fe414d4405919a367a1fbc8cd1e250dc633c8efc86db233476f429b9f66205426d429782de42c210bc9d51ded)))) (q (q (ReplayFast.packedGroup 6 0x2fc636813d18890c2e124830b083a05b405f8ee11db20f5c76f83958baa0e5220ec33502da02fc67a801719090cd60258335042a0252185c24918d6306c05f83ab061625d4106822515662ba463c430b8756012c04a84e1221e12c2124c51700963b540b6804b066a025448d8c84827b04f430b40bf817e00bc12486592156432c23184470a920c2c229856f18f2268420e4453a19642ac25e87a507261524229448d811640ba229d0ab18da3bbc1098b6110ba3bc424a8dca861700bc12480bf215602348658447097a1e941c9846306163b4a1c9c48b18050c2e2b78c6a8493012c1248393005e012c1858453091a3b9c1c68cf2891b168c3738cf3002e17ac2464453805e12e422987e70baa11341c6893e897305b42d186e712ae12346028cfa891b005c1d585d51fee23842ec83610b322c94520445399de005c1d585d5091a2862185cef506163b9425c84eb08a50c2e0b686e712ae0c2c51d8818872731bc63883930fcd12c62ea84b0849302fc12484fb18e1092605f853d0ace092419a8ced071b005c234438b87220e343e14249817e00bc1c58ed3049233b400b859b16223fe476f8ee106fe37245a183f9209e156a1c5c16d12ea083411282590fd2127400b838b089a33ea2b3c53d017e012c19a8ed48ab7047c3a1453d817e145c6358975044a2d4c63c4517809631ba27dc3351dad1236226848c88170eac00b8a190baa113476d86791dbd08ae33c8f2083432b3411540bf80960254205801d0342196405f85d504aa10767fa8c748817068405f804b012a246c32c829b84aa31ba0b5c84b108205ac55e422b82da320a0d0c22b009602540d08ef516ce007476b8b2f03be084c205422b809602540d08ef516ce00747d987f50cf22cbc0ef8639041a2d54114815b02b206940b384991465077e00088431f4208ac24e40bf805e13ec14d80070bfe012c04a81df017e2a2400e841c817f0a6c025809503be02fc2ee40079492001c567429b83be068402580950a2e00745b3859b16220a6a28bc1a1175a2d9a27dc1df09f6168c4f185d513b113ee0d08ee686db1c2c2ad871083bf077c02581a11dca31bc77a816d0cb228742488eff0de2301477e41df8342012c76a8c6f1dea3b9432d8bad02da0cec77c8dcd143a124477f823b14ca066467841a1809602541b681a103be144c260c01d0002210c42b884d09c22f548b341a186da06840258095005e130460284e109f62914231851289f73bbc6b28213089a443c2cd863914ae0e8c38a44c1980a00742ec8c770bd63c821b6c4c106da068402584b909d71934637816d06d21f5c77f87530db227fc360846304521eb2260c36d0342012c22984b99dfa31bc109816d06ed114e33c801e86db06840258c051dca0c2e77e886b18dd0686025809503420c2c273886f0baa0db2185c30b03433b5448d81a088630eac887436d86da0e5633c8eda8727175422684b086170e4c5d6830a872716747f44315862a114a08ec473039502d61c983911f8d01167d98706805f047405a804b008a02541ca8cab1ae6005c1d5802e872b1f9c2268d7b036b175433c8d76823b02d408e4149821206d205ac0b5009601140a4839487ff0f2c00d87e70002044c0e5885706822e2a1caccf1072a33d40b7801b093a084c2ea8cfb006e407a1cac39519e617542ff8cf6872b006c373842f07fe33bc08987e706820e521ffc001108621bc6028a7519f5052605a804b07fe17540258045016a0ffc2188a6d0fea004c000884303e6012c04a86e707560d1450c8361088e432c1ca84b91e06101477387e10292373a25cc013075628643ba8795089a12c44088ac91e1d12c663a867918f1129e0b78147138a3742246ceef0cf23baa218c04b016a0ffc00987750f3e1e541d58a19088e12340b680610976002c018820d11910e5602884b10002215c1e581cb06c60e5429e84310a2e13ac5cd8fd2891b012c02280950756286422390cb18e211346028c7887ff31bc009816d005612ec77c821306e105a6119816882bb124c85540b5816a05741ff804b08d7092476a43ff8096011404a8975041a40dc11489a31dee0c462ea8f0e82bb0c446b6831102ba02d40258045012a11ac76c848d1dae00a41ff448d9dae3b8432c85072156118c33c8edf0a2a37247ce83fe88d70574188867916a63b7a1ffc46b1da50f5e226914f18d50c4605a80450096025481b822912ea08344d18281866a31ca0aec0b500963b540258045012a40dc1148975041a268c77b40b5850202d4124815c850302d42cd89e31dae057405a8b430cf2012c76f844d19da0eac1a4883b10863e5c3f58bcb18d502d60ae80b50096011404a8335186102d60258045012a02341588281175a007c5b387770cca02d42ea8f1b1e3a11c42c942818096011404a808d175a2d9c5d683d70cb6012c0228095056225d41ff877721461d5c3aa875312ea40dc140820d0562054413583110a36413c15e84fb020603c2188c3111ddd0ffe19a8c7487af012c00f415d8096011404a815d011a3b520aec04b02ba3b5214bd023146505760258ef50096011404a8975041a168c7f4859d02ba23720b4c473007d05761888efc809b242c415404580960114026815d02d20a5c6b842f58d9612e203fc387109601fa14bc01d0cb209561b4800111ae210c0b5c46310a2) (q (ReplayFast.packedGroup 6 0xe0c454874711e6118c114838d06e602521c6cd75148637421b9c35711e6094412289330cba285c3b043579e2e175c78843358baa3a7a0d0c1a1042b176c75341a1926623cc5c781a1042a24cc4798b8f03420cc673083158bae396a0d0c8f30b8224cc3a3865d122606540d042158706085404a85230e8e118c479822914860e0c32e86c50623376c185c5d71ba9085610a85228503175c6bc421591e6094412287470916170449983830cba1b1400d821506b6100c2108913032a173c0b38a2b15de466a10ac747091617041c1865d0d8a0dcc0a241c9842a24840e481e10bc108560b08b1b065a07a42f041d383320e042c2821502c22c6c0f4832d03a508561c08585124207240f081d38e7246620d0c1a106ae074c310905683a7058431385b70b3106861ad86250b6a16620ccc5a10b3103e624980f906bd04868c284030af64462077c6c50caa124c8c2902d1232100c50581211f7a02bc142808104ca0be40774145857a13d40a241958dc241448684145820604ca07ec4f510bd03e624985c115ae02aa065c3ab006502fe15d81bb0c7a126203fc04b1ca501364af88b8806f008472d40239caa008601080bf00963bdc01080bf006e013401190ab2196118c223856f18e5013601b802100fe02fc0258095003a3ecc7e687e90046176406584270099032e03f8021017e084c78980a18cf20c42026cf151e2222b40a78145094d00de010807f017e00bc0258023006e025428390cb0a9212346e88f13160631ca01bcee9003a19642ea80f9006d008e10a802180fe012c011802119e1008e050807f005e00d4025802314be032c02683f68197032c0508c4481970284065838d1965032e06580230cb2028403f802f006a012c52f80fd1f3a141c026809481fb032c011807f017e03f47788235032a268c487821318c503f632c8a93092a116c51e89008197008c32c80a100fe372c5118cb31bb208d40ca89a30332084c2054023805e03f403f81f3004602fc06581a1080a0f343fa41a187923c1c0b7856b075633ca026c01d0099032e0d08235032a268c3538213019506867738f0b13ae2cba07ec0a10046373a065cf090cf23c12050c16f00fe012c0498b3d0fc21fcc40980a1019603f448d809481fb141c07285448197074c050c07f02de2cf444080230096007400b809519e6152467d407f814201fc07e80cb017e012c76a8ed902de0d9c1e48a291dba3b842b58ff907520cc476d40a1850201fe07e81a1017e01fc0508cf4826f1b5444540a181fa032c0d0804b011a025405f802f002a220c45087f5117a210c10b8fcd0f7211a403f865b0dce10dc78985d90baa0eac09b8f111e1e286405084471e2a11044a5888b09020cdc1f386d48343008c05f804b1dea0c5478140fd834233b40d080fd00963b545938c6a8503008c76b41a180960684046809501fa329418a891a834303f4011804b1dea0cd467940fd817e3b6410a804b011a025401780bf1dee3ba400e8cf501f30eac7fb85d906c203e2065c1a11b92032c14081a107ae33b4017804b07ee005418583ab01f90f5e0d083d687ef02541c3c507091a432a0d0c0cb0502068403fc65900fd068602580bf19ea3bdc1d581a118e50a060118ed70196074c10a802319e60e1c42083ab2221085601180bf1e05074e011804b1de9032e065828103a608541fb8baf1b910fde065828103a63b4c10ac0bf005e08541fb841c885b2d1c2458728883b37546e88b25148a0fe40b7836108c612446ec8cb307560d14823883b03321024205cdd30cf2375a1fbca9b042b02fc046804b012a085477441d380463b5c14080cb00463c1c77381d31b9d0eb620f855a83a700bc5928361004602fc781816f03a63c1467986a7075a411a140c5d90195057677a8ed51dca2a6c6e640cb883a008c02580cb012a05740468ef482bb3cc46ee815d1e59032e06382811dea3b5477f80cb1b990a0677a8ee51b9a19642498441088e116c77e82498c2a31ba0d9c7f5112e186207ccb251e2101360b7849d1f66083c10887e90fea225c2ec814b11aa05640e7822f0366201c026402381f2008c2ea87e7089a24fa07cc4530047008c00b80f914fa03e40118017017e10b207cc02301f209240b78017075617544dc8c7518da19e44ab8c788493005c05f8c730bd62e2478981990cf23c3a011c41d01f200860b7804b18de0dbc12480210f62052c01189bc8043009c0109039068909264dc85eb17120e8c1d987710f9e3bf207cc40b04920fdc1408ced02de024c00b83ab1f6624ac50c87f50332113407c89ab1ff1102e1eb83f78502102c18a83f688170a041fb804b194a246c25843f7883a02fc02583f7012a25d41068cf5002e12ec63943f789c2007427388e910de0fda01bc0370b310fde2ea8f1507ee460c7874319973a3f32140c3190502102c67643d7817e3b6218cc2810617012c76a428186160c641408315809608542584281817e3744025802f07ae02fc18a828101290c5600e8315098240ca258c09512ea2e6481b431986160c64229c04b19e10c66025841d1b9a0e1c02584530632220c04a4453870e2104425889314ee22347b686791ee1107605f804b1ded0f5e26984e1012a0ac451f4335802e3292185c249005e0c2c19a8dc91da6275c5a143358616092405f83d7066a3ba409e8dd087af) (ReplayFast.packedGroup 6 0xe0c2499185080615847de82011232282c05780810182099417c8631016e08a437d836105ba007456388f116e6176c0b68e8c800b40b428d84930b3618e405585330afe1d2430082e1000a282a0adc38302b629ac0ad8b4f02b602841c1821705bb176c5f042178466006c56389c51cb6084c5ad415b82b637240ad84410392056c050801b042e176c6df8e0104262d8462542179b7a232c0ef415b82b6085c16ac5db1b0d085e0e4815b0142176c7a382c50fea22f411d8b6f0d9242ba0adc1c907061ba4050801b058a1fd41198b3d02b6059c0d285cb018a15cc2ca83750dc20fd4191875c83ff17542ed8dfa8393063449980a1039208d42ea85db1f05074e1c1830e839302842ea85db1f023a241098859194503e616285d50bb61fd407c87e11ee906362ea85db1e8103e62ea8e888143028407c8933020e06320cac24504a212e415d82dd03fd0636050819515362d24050818d039202341c18095032a16dc29041c9842e06540c680a101f20e0c3a3865d0bda0944245847f0392074c1ad41c988060efc89b84210391085e050865d01f206620cac0a1031a1d1c23f80f9032a085c111cb0714921d2a10bcbcf126619742f6874708fe43641228251171e085c19682230c9203ec16c869108ae15aa10bc9330ec106560c680a101f206540d0cfe90b4219742f6824504a21d1c23f86650f4a0aec05585e4832b0634050865d0bda0914128893301f20ebc3b08a9b126619743a385ed08fe0b5419682450442104c3d980fb020a1a548cc8194828b19742f6824504a21d1c245847f1536285c15d8a0307c605120c6c215031a19e419a418d814208540c6849100522fac22381a1042e3e54242ca19071b0eac242421781f202840c685a11f29063620580a1153608543d2808d0342085c7f485d51f66000445e8843071a11fc24580ab057a13340c6894b11b61c2441387570bd106362318447031a03246338c6118ca274c2fa44cd81f23a721c6cbeb0676115405541e597d61974253841708aa1b940f286c6820f116c20b847f0cba041c2a1822514c50cee5f589b706b106861c1833a832b0d741ad847f01550506266812c814324cc0a081a101f202841c681b503290e361c6839503290e360ca86790cc2278c1018463175e0e0c2ea8dd31e3a23942c9858e832b06546b6801b032a1dd476f8ee11c9e09fc6354195832a2ebc4f18d3b0406118c6be8d530cf635ea0cac9e30b42177c0ca801b175e0e346db41958406118c00d8383058a16e40ca80948b73290c11b8f27086e397a0cad0cb088e2e5c03140a1834203e405080f91db203e40d08baf032916d632c8a1c8343068418b44418bb635220d0c141034211022b3c2430b49110622084f58bb63b8a220c2c5102a1fa42ed8f290882151c73044418426398220ec65509ea1102205c5d91d4105064998d611c823a5420581410baa107420b8463092619e41c18dc50ace163a20ec6791d8d102e205801b083a3ab4755877504fe317a20ec40b028210742498ea3058a1fa440a8b45165a2314621458f846e290c04a441d8cb2006c3ba8441088e260c751440b828203e47238ea91d86102c2ea86791d79102e00d80f91d82084c6058baf1b850506499841d0282176c7268d6b1d5e006c5d58ecf04262d8c63441418baa05042ed8dc68283163c2da841d0b3e05047258ecd1ad23ab4109801b16c6319a0a0c141081516d62cc864f081605042ed8ed0828308dc2ed8e4d1ad60504767458f8bb63b2219dc01b16e103e62d180f90676163a2cec81f19d90cee19d85d50b3a17fc6bb83830bfe16d404a8edb0b6f1d1c47984630452290a2dac08d1db516762ce833b8bfe0cec320459d8bfe0cbc2ea859c8b5f005c00d8caa8b3b17fc1c18593012a24cc00e8c050fa6302c4fa8f7e8b2735dc00d89f50a923c6a2c7c5a301f217fc19a456b815618922b3d0cb088e3a7c6b083a9003628622a2c3970f3514f632c85f08a2f0e5c48a44fb8b3e19ca088c5b9022113d63298a3c85070a0c51544c58b221312156c2ad16f513ae0f187fa898323fc816449f872e127a25cd003170112ce2a8871e896300745bb44858bbe018a21dc43b09090c162598304894f195c4ca423f84de08fa24ac65512fd11a632780fd143a0e4e23f839288a7175c72442e79c8208dc5f382130b0e2a9c40a81670322210446182e6886f084c2b2441d81f20fae2ed8f16834341141d741959aea395c6e88f15183e3c4a07cc1a101f20e0c0ca849314f60d7c8c2865f0caa0fac07789190806025450585611f7a02bc06082010102099417c86311d2a176c72682131d9d0fae0d080f91ac2068407c83eb0817176c75743eb80360654249865f034203e42ed8e4d1d9e175410981df1d9106560d080f91ac224cc0d080f9032a006c6e08ea51c8208dc57682131d46193c1218334832b068474a80f9870603e404a83eb032910162ed8e6087d70dcc4818735075f0e0c2d24195803a03e42e083eb079a19543278195075e35f46b68d3b184635ea1d7c373075e171c062836102ce25a416283a30fd2264a1f5ce4f13ca39846a983eb1b6d0fde15083d7a0d642a21e6c38307933fd42d243af803a0ebc77189f51e510ebe00e838d07d617544d740f98b820dcc07c904f120615e40a2438d9b9227d46eb43738bb60eba0d0c1a11d3a))) (q (ReplayFast.packedGroup 6 0x56c023802f02ba00141cb85d7013d057654d8dda82b7024c34c83970cba05740bc85d704763c440ad89a282f30e5c55f415d8d32024c32e8f171d4e20dc0adc20d040e03ec17c826b06560ae408cc50502310516248854b09fa0792050c047000a00bc45483970622197407c85b7069602842eb83128143197407c8e2c808f001424f802e800b001472980051ae200140ad8005005e011c050865d07920514002802f008e028477b865d1536001474c816f0b4a16646e68bcf02f208ec5db8efc828b001401780470cba17b43a3822908c607cc217834b02ba290c0a280948143028432e85ed200609140d089031f6e13cc15382ba834306847f4861d0445011e0178a9b008d056e4998efe81b303646c84047805e011c0028efb000a175c0468f00808f00147298047012903662eb8d94808f011c0028a85000a02860108e98808f00146b8802f0e8e19742f6822908c600145218dcc805f00140178047072e3b52023c005005e0e5c6b8802f014200bc4998005072e3bfc0178005008e0e5c74c823501b1011e0178005072e011c0ad81d1802633c20e3d06b1f49056e1cb80051b9a2eac4fa8efc808f00bc1cb8005008e394c002815b072e3a6411980d882b700141cb8cf100263f344fa87971dfa056c07e89028357008478040a1800a028206ccc6f02da25dc6784047800a00bc1cb80471ca502861cb8e52808f00bc1cb80950142001449982a100323ecc0239102814300bc0028933008e00647d98815072e290c5968463040628744f1864f1ee5011e1cb80a0805f00bc76e8047005e03620a0c6a3057903661ec80658bae3b8a023c0051daa00be0178d79005e011c00285fb1cf1011e017804700ca027e0a08dd480cb00140328dec808f00bc02380d90126071c0e8809e81b300bc02380d907b224cc7c48ecb035638fc07c864f1f0a10dc7d980131a6506ae00c82a10efe204c50f81aa81b300bc02380930402074c04fc3e507ba0fa404f80d88403011c01781c787b23c92023c02f000a3bea017c047005e175c1ec8d7e808f00bc0028d70805f00bc02385d707b23982023c0051ca500be023802f038e08042eb81411bb508062eb80051be601962498064838f011c0178233038e06662eb8cfe808f175c0cc814107b2011c6ed41418926461437d902d07d21304282814109910666023819880cb29ec8c2902d00ca100c5058561133906660028dcd175e3e1a023c005008e3a642eb819883ff004c66c419987b23a9a04fc5050b2204cc29d84af057a11fc21f4047808e175c04f40f988fa166204fc9331e5606640098cfe80cb10f41af91851231011e0498933000a19641ec8a1d08c6122c02380952196141c0458132808f0064085918901f2290c7e6884307860f541e38229046e08c43d387b906b6058c0b28bf917ee027c1b08167034a0d1c1a2849d192e011c28f84b500ca08fa0e9c01907ed074600c82a11375072628280e483570a844b190a909a603947c241998efe204c5f38407208a3ca20c6c5030cb2166415b8f9b0ede122c1b686750b0215141ee839882b73bdc4088c6e81f3290c55a87a8819728344cb8162814308dc77f40698cba082c41389710c55010e5e085f31ffd00a60c880ca800b028400280211aa601a40508005005217640108baf1b7500a60508383000a00a404680950216006c3be8fe302b601a401b4029814201a4002802100862ebc01485d91b7500a61c18029012a006c010810b0efa3f8c0ad80f91cc5056e00d83cf138503e61c18029012a00842dd8e5a80d3001405080690042354a034c005014203e40c6815b175e00846db8383011a025401080690b69063607c80050086056e4f18659092219fc20e4043814200145d780211b6e02840028021070616d4231804302b60252021c0052196111c07c801b13c61214021415b87c2315c73240f9814200142ff80c180420cba002c00517760c5c00280c1020e0014060865d0cc2168c05740c1880a0304077c5db1e5503060028a9b018202840778b410cba176c78b8bb30a2903be54d865d0332177c2cc88e101de176c70040ef82de03ba060c0050cba0f32002c0050182193c121818c81830014060864f0486074a060c005014203043278bab0b46090c07c81fe818300143278661015f17544708598815717642ed8e8c800b24cc00240818bb2176c6d74005800a07240508151070602040578b4f0156085c06040af89261f748c286fb205a24642019137141615847de80af050a099419083250e72412c540860081830e0c535408181020b5400280810142056c0d580c10df60d840b785db1e8e3d1485088990f0e423c5de415b82b606ae2ed8e6682b703040b785db1bc23d1c077c663215d03062ed8f3e8103001405080810df60d8406080ef1aba355c6ad895b185d03be05086fb06c203bc0b7815b042605343f2888f2142176c6d9415b8bb636c2077c5db1b450306202801b129a084c2ed80c1134608a45de40c1884e3dea040c0a1010202ae22085db1b4636c44408d5e8103182c04085db1c0636fc6fb8b751c01020600d8233138a26ec1628fcd057e1fd445e87b918022cf44ef85db04ee07440d580811d0a3a4c74886cb14021a9423b876481031f841098f78800b00140e4859b111500160e480a102a20e0c0ad800501de02540508151205a) (q (ReplayFast.packedGroup 6 0xde00380050cba00dc034408f82a2043a034c00700e600140478a4502a203a459284bf070210ac1fc806909160634155875d0c4903a60038005164a12fc1c0842b07f2041c3328fe90b42189431487570376209c0ce86ff2331023e0398151000e197404785790b0616143d287c1203a04d4264810f0d5d023e003800500e609ac5238beb096611541ed82bd06b23e2c047851100420a3a047c08f083e03a407d426b800a11fc24582bd04d613142128ace84d701cc1478021020b0dcc5424073800e19740028073143a122c1c98105038b0fe409ac5850cba00143e0885a820b041403982e7000e001432e8a1d0726043e2c280070cba00143e08459203a14c409a91470416043c0e282b900aa0c9403d4135882604d4048821d04d60c9418090f8820b01cc00380050cba28741c985c10bda0794128810505c10b9e00380050cba00da170c5ed048a0a0c50382ba831b063400242dd89d6058211fc3211cb501ce11f8073000a0b7474c896715090b760028073042a259c1b94073800e0014039896718ba3a7466c8b271d3101ce0398c7719f23c445938efa80e700142ec8e990e8e23cc3d2807303290ade67f85d719f10a3e66a8e53002e0eac00285d91cb61f7c5924269972a33fa121c597204d03f621483c0815702ac5b5402f8c9e116c3718690800f001c01780fd047e057627a8ed4800f001c0178005048629142458b2506c20fe411f8c0d050a3bfc78e83a9056e3fda003c02f047e0014121800707f229142458c0d050a0db2003c007000a090c522848b005e0fe40ae8285047e16940aec005148a0e4c231904f07f2170432c833702ba0ce414a9010800f001c752800704d23702142c59506122412134c02f0486001c0028b2506c208fc74c826913c60852134c5a305ce251a121c243047e080e1018f228487090c1428311004236da121c285046a00bc11f800704d2090c1478a8506e60a3e1478004848708d416e821703aa0b8477d8f011c3e1d0412142e186e60b762ff801e851f42ac865827708c60e4c29b8295137e42a408487fc850b00bc0038ea101fa0caa121c2a114a5085e5a5875b06bd03f60028659006f0a1450e402f806e372400280fd006e00bc5228463072e001c74a8ed91dc20b7426e8edf0c9e090c2a485a481fb00dc0178397000e3a5476c8ee11daa386c11d801d051d00de0178397000e00dc10b80fd054e0d1c1cb8323072e0b8207ec00507f229142458463164a0e5c327824301fa2bf402b80590212069419a862306db19046e64335866a3a6210bc005148a118c592836107f210bc1a586590a0e152413b8217052a00844988e5f02bb08cc3d58abb166500de0178397000e00dc0ae8347968237320aec007005e0e5c01b815d054e0b84191c3eb1ded0b86541888105ab101472942a7842a3a620aec3970c9e159a01bc005148a118c592836107f200dc10b82a71bae37640ae8dd0854f008472b8e5f0466008472e880518a5085e7518dc11d3a3a942048237101e2cb47204037800a29142458b2507f2292410b402f805e37240178edd005e0b5401b8ed91dc208ec16e81590fda1fcc44388bb054e3b7c36590c70c1a1a92153c2a70bb23b5216ec17518d50b5601b802f1dc208ec70d8ed9047e26b4147cc6b0f02409a01bc0071d2a00be0178dd5005e00da0aec985188900de11f8264805f001c0178ea1047e00dc16e402f805e001c0ae8ea51e2a3c9c4408e5e82bb001c191802f05c20574147800482bb0b542ec815c85c30b84195433b8bae3caa191c0070646088c00283ed080e0e7452683b709fa216a195c5d71d4d0c8e16a82e100420c862ec8e5285c30b542ec8e9885ab00141f6850307410a9e07e80050a0a16445678ff30e9d0a3e11183ed136900be11f801f0cf2088a003c00505aa001c1fc8bb1063d001e0178edd005e375416a823f005e001c15380c7051e0b72153c23f1df6389c790801d1f6610dc72d400785aa08fc0178f23054e3bec713801d000e0fdc7924007800e001216ac005059200144b3802f1dba00144b3802f1baa00144b3802f05aa0b761b98efa85ab0b5432c800512ce3c8c7888f211cb608dc5f3880f0b3222dc5d042d58cf200144b3863f1df50afe48b8bdb0c050ade00b8cfc854f11a4002402f805e08fc111418d88fe10b2017c02f0c160634132428f831a196400280952156141c86583930a6a0db2017c60b031a00bc140cb431da900be0178280850b1e941c942818c160634101c5d91dfd00be11b860b031a19642ec801f134e16647298679040623740178efd08c619da13bc5071292432a132cdcd0c162d2211fc2c9000908c61098f288447182c2ec8a84842f2bf439442018026332a0f2c28f1fcd071e0ff8a1883430a840e341799182180a0aecef71daa3bf44c28c6e82b71bd4352412182420d7a023c01313e900be76a8efd17ce3732002c005005e011c1cb8280808f0e5c0c68d7e805f0d2c0028047005e05162eb8c54805f011c002802f0143012c730402f808e00bc002849f014239341cb8452808f00bc00280470cba1d1c2e0848b013e0af4264901c813f0f748244047805e0014023809f02b604641cb81451e463c544e68e2a82b7027c0508047000a00bc0ad85050a963a920adcea51c2a12442a5918909e2210c28b833a813f00bc00280470142) (ReplayFast.packedGroup 6 0x57c7d88109167d01be08f85fd04c2461c59b806f150e118c080843901d621bc14a82d305b2205c3a6825d05af0c64738425d943e3c82125c07b037a3bb40de80fd00f6092c26981bd04b90ad678888e71ba909766ea87cb049b0da463b424b80920e4c12e824b023e134c126829501d6040403e82bb0e1e06dc5ab8463105a3c4421c83c306ce0d3a126c2291f6211c479141bd8382048e16b811f021d03f603d83e101fa097c37c81250246394477681c120762ac4405822902ce161c10682131dde192c0de87b3049a0cb41f382b501e2040c15e845d0db61a44349859f0e7506f612f8b570e9a0aec16c82e301e1048e09183e101fa097c37c810900f60b540de8105038240ec55887b3049a08a419681e907860f9c15a80f102060eec18d81670452161c2d28b410c0a23d20dec25f0df204241f08b5709de0aec08080f1052a0b4c16c874d060640ec558822902ce07f42c3880f04261ee40de43039baa31dc3c48f20824703f412f86f900f6123c0918eed0452123c12f86f902120f846ea8337074103f61f082d701fa070402983a1020901262a9804885af059431b8303021d01ee03d8222837b22ac6eb40fd8df206f4087407b81fa0b5c03d40d5887a10ec4ff407b80f6097c07e84430c161be4091822908562dfc2eb83a1073e035478b442b8212097c5ab84ef05760404078829505a60b643a681fd101a1f8c21583a100a605840b38b69029910ae0fe880f0f72175c4558dda8247059402983a080f710ac09180fd0c6e014c16b83a080af015c37c9177037a01ea215c0fd021e06f437c82d789a6182c2eb8b7f18fa21a46ed40fd8446047c30582d70856134c27c80fd00de175c2038b7f05ce3cac2c584350ab501be03787930bfa06dc0c740fd823e10ac5ab8fdd14fe0aec08080eb052a03f41c9887509120b9c20340fd84523ec4231870f01860b9c49e80fc8887182c220c3191ca110f612f8b5709de1a3415d442d88e20baa122c2450005099e55881c10f66099c0f78ae6848b094412281dd1315098e78c85d31e4901661f981c100b244a2126c25f049a0594401826281fb292c07e839c88470e841ce852d0a1e155c215415f88e6117a02cc059125a058203dc055084601ec7ea815e865303cc19480ec873710ac287405780ba015c58f839a885715f41f890c2829311d4513814911d10a668c48298827b126c09e40cb84ae032c552442988c20f92213c4c70d7d10862828576883f0da45b94413891221d21fac9cf07e910262d488a7198d100e450894e87fb253c3df8b648047008c72243f784c201bc3c98a0d184e2c221acc01306b10fd65ff814910f10fae00c83cc87c7156402443198632396a116c84d108608b218cc31906620f6419042f991a2314a16bc11f147e40bc16b82b505f220e21f0ca3f205e0b5c4fe82b487bb252c82f8a4687b714142218445097a12942ac89b487ab118c22383fc879f1414246902f22c210fc081854c843f087c8aa43cd87a6211a18cce5b1caa0c646db8c530f12397419883c98ba219e472c43198bb239541e48e0519aa314c1b480151142235c1e6884308e239043b98e5f063239744108aa0879b3f3446b879708c611c41e38e5e8793394c629836907921dec4228fa7066222941a243c99ca60f0c4308330878f098423d8792877f166c7ca43af90c226441e183a30f850e4e08f909310e90e062148a1114950d660308a151f99096e49e83a0828b0f4c85d40a1814239a4721804b028a39d2050c0a11ca5061e0ba8afa8143390472780a1030e174c12d86510cc2395472b8e5911ca0d9c8c18e5f08e229dc57b8849088e22ec2a182250452279a12dc1871caa395c72e87af06ce2bdc3c1846308e236dc72f825b0cae250219cc451125d061e08c8e571c0a0d9c0c3433788e621b2195c45512a50c061e9801921910a1e143902685cf24f4170c4510739061e66a8015030d06be1e981af138106361b588d6830f1dd446b8fa7030d00a6014802101de00840c6816d2162176c3fa8fb3002e33fa0c6c0210317176c63e402980520854014818b020e30145a98ea28053041c578818b0b460e0c0c685db0bb2175405788e11482413c17085a5163235fc00d877d0f4200a413442e18316041c57885d90bb6168c0578a41209e1754470818d0706301478d8b191af6006c3be87a1127e00a60148178831b063408342ab855e3e4c15d41c5803a3eca0c5c107038a062c74e8ea5042a05ec1b785d515f23a7c147c6791d45062e0c580170b5e259c135c5d919f1062e0838af1038a17542ed85d903163ecc5b180010eea1fa444b821110861e5405e418b9e263c3c33c8f16817b05ec1b78ab720ca003c2d880bd0ffe062a0e2c10718ba063657885db151231e433c8c7c82f318e40bc857e826b0eac06f4107800a041c72a410f933e0582083c005020e3a6c002838300422a52083c1510706001474d81071ae604d42ef831f021d04d60028f051632043e0028b2e820f001472a8b67003600144fa8f090cf22a52074cb19063d001e2268006811f3c848c18f1880e711344b540698bb2396a003ca69069100160038493000a3e2c0348005000e124c5228a85000e124c0028069148a0dca034cbaf000f24cc0034037802e33ea003c03700d20014003865d143a0e4c2458073038a001c32e808f1439))))) (q (q (q (ReplayFast.packedGroup 6 0x12423881c503d2005467c85d119ed07a60f485d11e1e063463a41e99e22063463b41e58a7e36343de41c58a4e196c5ab81950bd9063e5c881b70b9a0b720c1ce510012013418c8ab10b9a01647298db7065e1c9403bcb070b3e1cbc31e8790809b013476b8183009a01dc77a8e551562059c81d822916ce063c28e8f088307013403b810f9e0e040e2ec8ef4809b01dc004804d0206060c0c7810f038a3b4a087cab120760704329825f230e12643a9810f0c72158c316873107f61c2c28685830e2e1b1a0e2c18f1dbe3b842ae8c6a831f19e40044183809a2d0c02680771da9040e026807708d502ee0b38792809b002402680bb020640ec558822902ce19e4728851d1ddd043e0e0880b156240ec329825f09321d4c0f24103809a01dc07e40bb809a01dc6b2405584be2d5c27782bb055e02ea026c0770012040c0c181c500aa0254026810f0382126431c863d0f65043e33c85d91e4226cc466404d8012025408781c120762ac411481670cf2063c00e87b30c7a189c314873f0786013463d84b71e29063e2b9873f009a1474793410f801219e42ec8f231e4211c40c740558012060c02a865304be043c0e0903b156212643a9880b03cb18f42b182af15c1043e0c18009038a19e40fa87e680ab00240c181e5038240ec558810f101601540f7832904ce15cc31c859b0dfa180c267860083cb07140c1800903ca07a433c81f58bb226220f4c5d91e463ac478841e5801207946fe8b4883cb2d5c08f8fdd14fe0aaa0e2c183020601dc0e2800883bb11341b841c598de0da433c8efd042615d43b9418f842629c454c4183820601dc004818303822ac40c7875300f62ae20c7c1bd012a07140c7404d88e2013435441c5803a13842ea8c251e39063e55881671df23bfc6378471160a261c42285e721f9060e03b801e8207002418c81c11562059c08181831cae063c24c87530c5e12b4316418f8632002455881c11016060c72f8e5702ce063c629863d03d22bec08b8e5c821f07040874183863240ec11481c1001215cc2ca8753078619e472f89b11cb9040e03b80d7865e394a03dc9cb1ff101de03b8ed700ee01ec77340bb820203c203dc05900ee0194004807b0cf23c24638821311a6159203dc0091e0a33cc63886a707660da403d8a5b1e06084c06b407b85262ada03bc07b001201dc769818318c601643a84077817601dc676810318d502ee03b807b00b2002405d8679024a060c63c412586d203543e380150fd220542b68cfa817702ec67b8c750207005406a40bb8ba202ec63b40d586d22a2c58040bb99f20da444d407780ee002402c87c90cf2035470d8509132202ec1dc825a81770494130841280ef002403d81030bbe19e403b807d0ca63fd46268e291c461e2410980ba80fb3134715855d1c5101de2ef886113220f0c1f883a308a201dc7fc807d0307084c2b8817080fb4384470407793220e8c4308509024604940db8053094603cc0768295055e01f4045818306f6134414880768307060c36e816309a208a41b081fd21e62052081c05900921424430899122ee0f042c18519020603b4817805303ca05840b2809102ce08a45cf41258a12048c08f8a3f036e17f4157410f823e2b8a024ce270ba23892004c0490012043c0748104821f0b24004c009024a043c0ee903b012a095c5d18115038a138c33e8af2838b3c043c68dda821f04945d181250012077404a903b0452043c0fa918709c6045433e8dc9054207f440a81c51b9907d62ed8ed5085a3bfa087c1250012077404a810f230e3c040fa809b1bb507d63c68dc8821f3c04270801d021d0776082812580120164092852703ba07d45bf85d70846214c79141f58bae389a0eec5271c5a3bcc67f8f2b18fa00542388ae4824b01640048441024a077460984e30ba6175c0478edd05421b420eec0591c5a2dfc21183c319fe31f400a88d0824b04946098b7f0bae3c8c2018cf8824b38b45bf8cff08063caa08ac01d1235043e6128f2a8013002407482c9020900260048049953a016454a40098012012207ec9011dc90126024852701fa0412004c11500120122051c3a3004f31b48328ee8801301644e88527001206dc122802716fe028c23985d7047a3c82051cdd9188a15746eb40279de63cac63e855d1e51002602c89d10a4e05840b2810f02ce08a4084800916da009c092847301461efc3ec41258bae32fa013c30b08e6028c51387b70fc63e9c0a58027068a0da447740099de63cac6ed8c7d08e2002458241158092149c22080fd83822ac40878125022a03f43d981f10c4d03f681d825103821c6455889d10a4e2d5c14181dd044204040fa80f080f701642204049809203f403d815f9dae041c77a40fd80f601246798ef51dce31c41d58017160101ee02480591539019618c8e6a8093012407481050592012603d804900ca3b4c76e81c1021e04248c3903b04523724239815f144e134c2478ced002e3b52032c04900c903566358edf0f12372203dc049037a01be0328edc809301ec07e824b09a6012403780d5038240ec558810f0452059c08480e703ea08340fc880d0fc609740a68e5084bb057c2c38db683eb016428585830a56079404840d584be1d7c77684d306320ad412f84d316ae13bc06a82bb02020b4c6ea8473087221bc40b857103ea0972169cdd508e6) (ReplayFast.packedGroup 6 0x4624437884314ea0f2472e404d802633ca023c04d008e01546798af119f619e467b85d519e20e5c2e88cf880ab33bc023c04d00aa01dc023807b017231e46bd80af00c2004c049809b0efa38a43d0850910c226441f483a30b4e04ca05cc3970cf2301406d80b9076624d42e88c768173004c63a80691e1d02be1cb8c791af63c846eb80131f9a1e5c40885d11e263c6c28d83e507d213dc5bc407b808e35cc6388f090cf224e4782404795e2011c6b9407782be2bc403d86790d5a004c3ba80011f661f8c4ae8815088e151c10680af00ee31ba057c7751f4e00a42ea90db143631d41b78f0e80f73bf463c8d7b026a00a432980ae80ef24e477c40559ade004c6368fcd0f2e20447748c0500a901a61678810809b0014677804d000a35bc77280130ede116c02ac9f51ddd013632c80051ade17542cc813b130100de01b802f001201341ec80770501013601b804d00b20572026c037169e00dc3e4802f04be00240348ed4806f0024017804d00ee0f6432a8037012a015427385d9109a210c67c83431e2217fc3964055801200bc02683d9006e025432a8115053500de004802f009a01dc18c83d92156432c2838463088e152402a8277052a02e403d8849109a204c0008a1f006d02e65338ef680f72e14126835280ef07045588ff909321d4c03d8ab90c5a1254240853c809b02e42ed802f009a01dc5588167207608a402c858704263bf4075d1830b4902e603b8ab102ce40ec1148059009a00bc2d291830462161a03bc105005e002412f806500d319542bb84f109fa0b9c3af858b0902109c4a9404d880a01a418c402f801200140178ed3005e002403b8659009a3b8463580b920762ac44f1822902ce0da42ea8edb13563fd42928ed8805f002403b812313c62ac40b3903b0452070440580eb000a39442c3820d0426260477785df180a00bc55c412381d60024026810f800a2402081c0051ca103ae00480770172278c5588167207608a40e08659009a0e0c0de8095003a03ac2c3821302061ecc0f88629078602bc25b8a89208a31e2081c5a30baa2382075c01d0baa39647fa8a7d1cad02e600480770cb201341c180b9012a0074075825518ed03ae2ec804c8173002400290ab21960e1c25e83e3094901de026838302ba02e45588167207608a403b804d070600242d290450a3a2a0a05cc373009901de202804d80ee013476a800900ee013405c85ff01d6001477f8ee51dee19e477e86cb12f631ba075c077009a394a05cc077009a3b5403b804d0012001405c81c120762ac48228bd102ce394c5d18efd04263bfc58a8ef6817301dc026810480a7047c075404d80120f64026805900dd013602680b90012014c0048059000a040c5bf821300b2175c71381fb102a234c63b4103801201640028b7f1c5a19840928c7c817302e400440e59e56175c79140b980b201e682280579e52175c7904053879e14144da805700a6048a026c059009901de03c8ed501722ac40b3903b045201dc28e80791ca502e603c801e80ef01dc77e807980b200241ec806480ef02e4072807700f23b52072c0770012040c0e0903b15623014405822902ce2ae42c3820d005f039437e802e820701dc03c801e817301dc729807989ca002203bc06500b21692034c0591ca501962038262809b002400284408013013416480e9021e0024032804d0cf203a416480770a4e2c340ca81b702c2059c03c80b900d226a4226834916fa20fc1068fb512ea233404a40b98012019403b865b0b320e3403cc04d001201dc0748065161a149c32d8599032a06dc0b081670cf2177c1648eff18de3bf40ee914f11b901de0048065009a19e407482c900ee01e45a18af1135101e624b8ed480ef013416480e9047d019602682c901d2007a02dc4e108610136004804d00b601e403281c120762ac48d181f50b9a094410e816700ee1cfc7738f0b1e06373c784836708f213a2032c05b1e0e040c02d8009009a01e40e28f030cf23c242938f0b1dce0194638836711a605ec44b90a080f3016c004804d00f2468c2e680591dce3c146e78f0b1dea11e41d4898718e101e602d87631e0d016e02d8009009a149c03c903b15621734114812f03ea01dc7788dcb1dd202e4777412f80f2016402d8d6480f3013402d8183001201e433c8eef038a3ba42938ef118da113430a40798ea2016e0c18009009a400c2938079038240ec55885cd025e01dc0fa821d00b63c9c78a889f1bb104be03c804d0306002411081c115720164293805b1e3a175477f405b8e7e2ac40b3903b045211c435488b50fc61f6c39f903b0452070455884b9025e07bc02d83c3031d0886004804d03d201e210ec62704ea158a0fac5cd156240ec293900316ae18e42cd828309721cc416d860283d32ac481d85cd0a4e400c3328282831f11c43548fe5117901e60268527030600240f48679038a01e47918f271e2a063c6ec84730bb208f477f418f8a4e196c29f820d18f605ec1bb4079801201340f481830496063c2388679038a01e404a81f51dee373444f8efc83eb1e345a440798cf207144ba820d048a07d45a485d900f23c420c7c41b0a4e1fa40c78221036e0654800821d1219063e0c784b8849700242e6804c848b3bdc31d8c6e83d307a400f4221841a187a0f4c04d0a4e00240f48f2303f3174478e41e99722)) (q (ReplayFast.packedGroup 6 0x164203dc04700f605446b98c3101c635ea03dc047031606a40c6815101c6084c7868cf30bae004c03d89391e0e3c0c0ef8f0481c70da4109837701c611343c4855d226a05ec421883f08ca205c4488a1f02722cb20d4c04718f233ec0d1c01301a9062e0188047031626441d18213031a2c040098cf3123a0ddc2ae816719fa1e4c659418d98e2306c2b48170831700c40238991074621841e187c318f1060e40886cd156d02ee1b4809e806300c470d80311ada00c402380bb00323b541e5817d91a231aa05dc03118d602ec02341258ede0f547cd410186d22134421860f0ef502ee00c80d4813f28243b9407b86d6027a018c0311a9e00c4023807b1ae230c4381877f0eea3ed47d389f51af602ec6b98369119e41146bb40bb9ae2144c47d85d908c611c469d8d791afa09840be86e880f700c403d80bb09ca411416140bb80f600c40238d731862026c69d80bb1afe04946be8b0508e2289442440bb9862026c69d8c05024a35d46be84710dda063203dc047006201ec6188d7b042602ec6bf82a10dda086205dccab0dda2d7c24e8d7702f617fc6ba407b9ae630c46bd8213013615741bb8d3b017635f2018c04700f602540808031231200640c1822d208a2a220c1c64f05350406023807b012a46240808efd030308b463c412f9dfa2e3463c407b80f600c4023812f189a41144898e251c461c1419e412f80f638a410089f480f7011c018812f00f6193c00c825480f704bc8c4884315be111c3b7836921fe20543f4856d1e520a840fe822902c6059c03d8cfa825f04bc8c48913105231ca080d0ff086d00c60188e2100620404023414186d605ec8458140828f2c04120867c826717442eb8e250cf238b2080cc4d06d204046da81331c561e4c092816715d638a2099c34b149e080446b410186d208043bc40e3889a2b7a018c0470302038c87f88150fd246244218019028e0da456f83011e0e151c1068cf300d224e40188f0302023c12071c0190efe1f4487f8815231221bc42681330306167c3c5818b0cf22c140718f2a831f0f4c3bd418ba312213404d8b051bb1060e00c877f0fa243fc40a918910de21340c180e3160a1c8460283f71e3a24e467e41838032026c5808dd3076632ca099c0190efe1f4487f8815231221bc426818b0bbe060c07189f519f62c1403488e10265062e00c89f51e3624e467d4183803227d404d8dd6830331c402390ff102a1fa48c4886f109a00643bf87d1013631140718c7d0ada31e46028c7307ee29dc63d414793ea3c220a0c36b0b662dcc3bc81a2827737446028dda82673ca47fc8f26825f43fc40a87e90ada31e2092c82107ed048e1c290c880eb0da4650404780ea011c72840ed8d720592023c075008e03b41cb85db1ca503b60238075062903ae28d8428808f01d40238e6080eb01d476980751ade011c03a8ba300ea33bc076801300ea03ac77389f512263bba076c07501da03ac0098c6d000224e477589f51dde175c77681df041a040401886ba820318e40b38147018a2aa41d184fa8063111c00987750f3e3f343cb806100f6002c1a080b7131a00c2076c075008e3bca075c07518da02766778ee900d3004c0344075808e01d40ae839700dd025e31c891680eb011c03a86e9072e148a03ac04700ea03ac09280b9012e041c014801b16a63ecc00087e9102a25742a38447041a286c4a64097800a057c5788f011df63bf46788013012e3ecc77f87e9102a12840768546812f3edc00980611f6600043bf87750fd22054437895d0fa21e542a38447041a083c0918dcd1fba263c07182bb012a040404b8091078602dc04e835a81c70a84271914b01c607f2091c09b046e0f5c0918094824b011c03a822281db083434740eb80ea00140af8075008e2bc405c80eb0bb63bdc1b7817b00f633c2075cf011e5203ac014409f82f601ea03ac04700ea0e5c0028a9c80eb03b404f8397008e04945788c771e4a3c8467c8075002601847d980010fd22054437884312ba151c223820d041e286c10b8f23025e025c1e1835b06be0d841ba881d0e563c6204bc0c700261dd43ca806106b221ec0d2810902c205947fe8167030208a4194800b03fa134c04b9032825f0c4c0ea82a12296247c35081fc824b168c2eb812481c7136c0714125800a01445788bbf18fa3ca467f80130e423ecc00091830fd2205445e895d1e56151c107821107ca0f0c1ac887b034a0bcc30d81a902ca41e4114900f060a1a92091c295029103b6023839701da31dc788836f02f633e403dc01300f503b60cc85d7002631f40348f16819311d435440b9831631ba03dc06106a9015644790a0808f011c76980471c9e35b403d8ed5072a31ac76a8e4f000a3b5c76f844d00aa3b6405c8edb0b363fe42cd80051dae3b7c00d8ee106fe37247ee851b0dc22d0c7db898f057618e452e40b9a0e220f43d0859c80f701ec76f86791db60e5c3e2407b9ada001476b807b013e02bc70d850910c226441f483a301723b842d58937028102e60028ed7072e1f24230851b124e3722057c01900e501ee76c8055800a3b5c2268c6b019220ec3cb881119d9011e0238e511aa6001472a80551ca6006c000886f108629d472e80778cf20cba02ace511aa6315462980551c0a1424430899107860e8c66a887b00260184084877d0c2203b202ac0051caa) (q (ReplayFast.packedGroup 6 0x66206dc04900fa0f34238833a80fb00c42938031009201f406d81338b9a34ea06dc0db175a1fdc6ba407d806201f409985cd1ba904ce5c885cd1bb205146da407d972201f479181811c4d01f623983cd003204cc03e40498062149c02485231afa00c432d85ed0452173469d8475036235ec33c80da83630ed406d8bad1ae901260248b7f006201240da81b100623c8c0e286510bda095c6ec41c580623c9c53c87e9038a2a9412b816302ce05341068833040907162eb8e02836300c402481b1006201240da81c500ae11340e981c910823ee43b9834906c20e8c1ae84630866134c1cf41d3806237545528257219e17e456d8b0a8393175c09f8e2d1bb63c5c0758064838b02bc02b41b5836a03920deca131ddd06d60da8013056d06d61bf81b51e4219442f682291e4a06de7e688b711d211d459441b58bae3ca40d8c6510b32167c03240c788ea0064819837f09c6290c11485ed0ca23ca2024c03100922e4432d80c7183236d2063c031018e17346e540c78b9a37540578dd70cf217446e940499722031c5c880471de23c8c71580af1e4e19e40fc404797220dfc23a8093161a08a452180470cf20122065c257131e3f740654145828a462442640719e16170c4268070825f213445f812e81973edc06582ba8353376c2e98dd283473bf42008f288317072c1e68efa830311c4521814984522c32076c29717a1032e152896081772f3c2d2409b8a4e00c204bc0cb0061011e7848dd71c52010623a8a42806300c472780311aa600c402080bb008d022e04b80ec8083011c0188041011616441d189b507861f0c629408b808e00c4020808b1c0a19542cc918901c20b442bb408b80623814018809b008e006487f89e5102a07f4114816502c6059c0458b09016e107c629408b93ca00640458dbf07ae3a4a045ce5f03a636da020c0310082011c0d48e548083011c018809b034639540208149104236dc3d786bb0e4e314c3ce83c306d2022c1e341499cbe253c20880008083010441087248083062c72f818107ea0ff411b8295008205220d1c0470062026c72a818d1cae0d9c0c791830f5e066e20783c30e4d063672a8e571cbe0d9c238841111ad062e049819a83031dac4a7409b831600c404d81810bfe035a0c5c09b008e00c40c0818b2156118c0c6418b8136011c01881810cb202548c48e5701c3210c42680e08303011c04d818b15a5026e02380310302026c05dce5300360f2c17c409b9caa301418c809b1322068c1d18e5f08e228d472e409b9c0a301400c809b231206d40d880ba836b301418c85411b6d02ee62d80bb1d1d06c6437884d160a11c454c8c588347142432985f71fea27da0c0c1a3008e00c40d48e811cee060453e41a987fe394a0d1c0470062068c430899107860e8c8708e56834700c40238e05231221340d18db707ee397c72a8a771cad068e72a871b1cad066e7308e551c0a36dc1508226831f0c9c730418d8396394a0c5c031082103661358cf08103020406c418180363bd20bec0191c4105063768d4e82273bfc8c18efc818f1bb41004031806235b402380c70796006c018817c81e725bc76b40c7806231ac76a80470062068c67640bd88e60092045c46322f501ee425877a80eb3b8c2e98eda806300c403a807b036a0c5a018c07b011600c403a81c90a924114187408b80ea01ec0188047011635cc6188d7106d20b0c8c18d7d08e203cc845408b98620ebc6b8407580f600c4023808b017a152400d8fcd1f3e1dd47d381130bb609e44898074817b01ec0458031017a193c07c9045147102f62a4864f01f23c02045c0470116006c7e68f9f07960ffc3bd8c708117011c04580bd00f63bd46378a851e02169406380131729031e2cf86611f663f3406388bd1f3e3bdc097878b1dfd04be23890bb1842422a05ec07b017a011a071c01319f902f6071801319e6004c15b8c1b017a208409741399e56174c78e412f99fa11c41b48b0501e721144248fa71f6a25b41a240bd8c16004c05e878b19fe174c03140bd802633fc67a8cfd0ba60dac20d894f08e2422c3f488970f3a18ec42282111f4e02f2071c0e301aa31c2071c001129e035463e8c7b0ba6460c63a408b808e01ec018808b03a2022c3308fcd1f3e3bd463780c71dee063c1b48b051df6235c1788efe818f3f347cf8fb3112e0502045cc0510c226441e183a30f864384639407b8116038c03d8031008e35ec6b882130bb630c46bf90ab0d5a118c2ff863b1ae9022e02380f30062038c09782130036031c1a582c51f42127457685db102a03740eb82710396287c23182c105ca42ac045412f808e03cc00d8001030103ce03d80f303a227d2079c07b1df9038e0798d73008e03cc6bd815101c630c2079c04700f600c4063834b02a203cc00d83cb058a20540978213143e2cb47d0849d0bb2176c2ea80dd05ca075c1608271054620944118801101220ac0cd81b106b22b62097c01b025d03ce77e8ef502a2038c637408b977e27e203dc031008e01ec0c58d7b042614140458c3106d204e41a2408b908621043f581f7029a0a540b380f101e6058c0458c09087d062e0c583d9031a064e1b489b50b220f0c1d187b4831b084c1a5815118fa037460d8ad900263e8424e8aed1f6600040c9819704e2205450f8829053a20ba0c5cc7919f6004c58081398746) (ReplayFast.packedGroup 6 0x23404a801903150126003800300620f6408c865d0092175c713801904aa23ba024c4791c5a0fac7924025800a140c3b78f9b07ba28b425e85790afa1052003c031000600144548dcb000e00c400185e30049001e02880310006001c1c18049000a2e8a028c0310006001c02480051dca19742cc80f9000a3bcc70e9189117e174c4ec89810d961634114815b019d012634c8005011a278c01d8095003201242ea877513b2260413f8c6c80931a6401d80051dc900ee4f188a9000a140c3b78f9b07ba28b425e85790afa1d542fa8414800f000c0878006804b00147784007800e000c0028b7e800f001c001401784ae021a003c0051111000e0018d730062149c0018f0b0006009454a8017000e11e40e58003004a3bd200bc003014600c2003c00301ea001c00180251529001e0018031014600c401280031dea3b9c58682290cb6166400d85d51336237c3658007012a25d4106897d18e1001e8c48fcd113222fc27f8a9f1671000e01280031ae2001c00b8caa800f00c40038003007601246bf80251ae214a40804049804a000c040803b800e000c0998030800f00c429380250006001c374402b89c223a2003c003004a00c46be8475161a08a43568bad0cf235d41da8d7a800700c42938007000603bc0158007023a000c01885cd1bb100ae00380030062012429380ef0036468c778877f0eea3ed47d38a751e4e05145e78f1d210e31ea003c003004a00c42938efe8007001c23881cb0056001c2388025006200ec78082b3012a000c6e68257131e029410f81a301ee0d9c0658ef680070744780837f036e068c1148002807700945c98051000e00c437385cd1b9a00ec00c809505621ddc2a78efc807711c433e803b1f9a1de406d84d909aa0f143dc836506d2042c139402b800e11c40128efb07a6041400f81dd109d001e0128007174600c4012800700fa00ac00d808b0ca22f3c2f682570c81022e039894c805700c4012802b000e01f46e68257131e029410f8efd0116095c4c780a5043e3bf422680cb04923bda045c0af012901f603e801b0bb60dfc05d8f2880fb07441bf80bb1df9001e01885cd00fa372c03e8031004a025c04a80510b9a37344ba820d161a08a42ea8dd301162f3c5d683891bae001c6e8409780622c3411485cd004a01446e684e10baa022e59d86e71ba62f3c5d68dd71ba2113453c910f076a1b2c45883a7074a11b423382ca80fb00c4015802508ea2c341148a43012a0ac44ba820d00fa006c0e8407d91d212742698167055a06e40b0407188ea3f3444e877e809300ac01280310a4e080a015c02b004a00c402481050b9a2eb41b640498056009404b8b491b9900ae0128105004a00c40248bad08ea1a6401540498062196c2f68031004a11d41148a43012a0ac432d80fd024244c406c8713002632a2015cb0d2006196c114819514860cb404a82b112ea417439186870b3100960128d7300620094015807c80731bac414402b8062009402488650d32043401c8dcf04ae1ad44c780a502c617b410f81671e1201c47818fdd041231c4679808b00563c12045c3970b8e29841bc83b7011501c61b390a10f8e225a01cc031004a01244328699021a00e423c866f0c8a2f3c09d8f0311be259431c8c7106d22af403888450fc63e9c1278345040a0e8c152819d0afd04ee784847905ea31c201cc10d0cde08a423c8699179e03b478480391e0504365c885cd0b86373c4268479157a31c2024c025009235ca07ac07d00610126024802500622a74051c5cd1b9d01260128031009201f454e8b911e0e170c4268b828093009454e80250062012403ec5271e15012601880251722196c024817d1dce3c1c2cc8fb3027e174446f40498cb63c1c2cc85d1133500960188025009201f405180f50a4e35f207ac0f50202157461841019a76095c4c780a5043e35ea07ac473047a1fdc07a85d311c216643288d7a81eb368c0b98db0814701f402480250062028c07a844d02760594080814704ae149c0b18167021a032c78a410d86ce103c3e38a550786225c10683a10b620814086833282cb113400c809f05320da463e413b88e208f207ac0f5027619442cc86b5028f149c6ec413b8a4e3c9a080c5271c5503d607a8471056604ec0808651179e166435a81a88203375c63c810101961e74789881119f504ee6da89091c5103d679489091bb5028e03e8473047a01f40248031014603d4009813a828b3c540b98f2682771fdc2e988e10b32194467d40f58002149c0a3894f18f5028e3fb8f2902e63c5a03ec025072e35bc0248025072e00c403e8dcb04ae1ad44c780a502c6059410f8167072e3bbc2268ef3053238740b887270fd618840a6814b041a064410282a5057e243a03ec0310a4e0e5c778839700fa004c677407d800223a41bf884309a63bbc1cf817301450126012803123461734024807d00622e446a78d7d1a761fdc6ba8c051af61bb41bf407da34617345c886e700fa36d46ec918908e221344378a77153204ec6eb407d972211cc03e87f7047a03d206dc47313c223a446b8847089611241b183d109d901f68c48181109a21bc38d88a31e2a30147934049872e35bc1cb8b91234617347788e1d1b960064085847506fe06f4513402580fa148c01885270092036c7918025002633e2012c4710049036e03e80db0026)))) (q (q (ReplayFast.packedGroup 6 0x2ac38040e99826005415b40db85520b7c02940cf99fe004c6bf405187e644a424780510ab500ee7fa83f3091e2fb448281a50aaa0c24355803a8197047c59283f9075903161f680c5073902ee05d83a0818f0fcc14240c5876e156a05dc501050902be11989fa815715ec2a88bfc814b3c3c2e98f168147113414c407780ee3b4a04dcc7d0ba631d204bcf290ba63c6a018c031204d005e00b8ef6809b01346b94093889a0d9c0cd403f88c600fa045c5950abe15ca043c1c322fe0afa040c1a5145d01fe08a84b11c3d01f62d781d11ae101de76a83971db901c6002815e8087010c0a040518b160e02021c019040100de01b8002805f00bc001402581d2000a004c0090005008e13d8768802f228407040079aa6009400b80231ca2010c0038e5b00960c82021c331000f001c0218679072e035a021c39705a9001e021804b000e394a024c1111ff1001e00387af0fcd010e16a80231ca201061cb83308047001c72a80031c82008c02080770809010603f80070082063c0c68319082200040978e5e8083008c8c1818e8047001c00180410046000c0218e40808f210c446404387fe01fc020c0071caa0b5420884ab1cb900fe11480130eea1e54030835910f6054c0848f43001500ee84d80c4804b001c72a401b87de18e42cd80c50b96132c47e845115222de2003c0051ca2000c003801b0096390200dc0070cb2394c06b8ff51cae0d9c59588451f4e436c66a4007831e006c32a8ff50b320b5472b847d000e381200dc18f1cbe006c012801680631e1c07040258632393c73082d5004a36dc20881a11c0a14144da83ef0057458419c4025846a11e401f401b800607cc32e8005080a063c7fa80a0802f000c7204007a3120382001c0031aa6001c0018e55002e000c08140178006001c01880171caa22a46db401780060c6404d8031002e1974015801b1ca600ec72f8e05003246247e6884d0f72009200dc02b0706006c04a402b8cba023407c82d4804b281443183c30452082c8a382ff037e0ae200dc3cb231221341168a0518b5005e0018e55000f00c429380031aa6000c72f842f008200c40018007002e009416a4017823a394a003c42f0082000c16a8041000600c400385cd1b6e40dc11482b10cb6394c00d8070800f00c40038041000617346db8095002e11d400c802a8083001c00180310082010c6298db7160a0da412b898f014a211410f8fa70ee63972021c041000600c439287f702e6395a020c00308de001a015c37f1486284c73940258b9a36da00bc397012a006400b4007800e000c6a9401788ea02544748a430292137a003c003063239440018e55000600c400380170156104432d8aa3206e0ac411487771b6e0004437884300e22d6200bc031000e000c5c88330800f000c72a8003000e00c400b85cd0155005e0018007012a006401880171b763a2c0158e78802f02540208025045217b432d84df003223a400b40418bb239f2012c041002f17646dc4007800600c40038257154a17348678307124a118c72a8e0505663982003c003006210247028e551cbe36dc02380c6800700c400185e3000e00c40018017011a1ba432e800511520f6a00bc017000e000c0218030802f000c0128095000e00c400b865d1afa35c423c81890d363fd46ba40258062001c01280030cba005c6be847905863fd46ba81410f99009600380930062000c00285031f360094516839908c617fc1d18d6f144235d2021c8a91a75005e0028d6e800f00c400185e30062000c454865d002e023407c83470062005c001865d01f20234003881b0b4a11e48228ff515060c8c17a80b8802f00c400188a9008601241a38049008600c400180171152001c32e859900a2118c52384fd0352118c5f584471152376432e90451fea021c6eb8dd107860d34365866d112e16b4479862f21ee1892028c007009200c400188a90086376432e8599035222a432e8ff500fa37445ae88bc8093010c0038031000619742cc804908c611e45f58a471c563cac22384d32312258c459829501f608343458f270dde19c2024c0310006010c32e8599000e01247158e2d1062174c82288731c522c5c42488bb00a1012600c8048808700c400180171152001c32e8005007602540218dd9138e3734040846317d6111c32080879fea10646e84081915222bc42488bb0c8201f6454865d208a3fd46eb8dd100a330445004043803200ec32e804308f23bfc2ea8f1d1fea29f478a40438216010c1e58c111771010e01d80190cba0a6a00bc043000600c400b808d11520c4200bc0310006178c0188003000e010c0958017012a014400c8265124a118c0c540178062000c0958043002e118c4928dd50086001c01880030256005c231892517d6111c1e9840f06d2311200bc0310006001c021801700a322a46ea40178256005c32e8b21108a1f8c53782571252079200bc65d0ede3e6c2238463002e00942ff8a671ba1012632e8a4304521fbc07f9147041a0ae424e82fb02ce2542021c0310006178c01880030092010c04681048093000c01881190087010c003803100061974715801904aa31ea021c007000611e40248383079622bc42487bb06e600140e68479012600c40469003008602541be810b10c627cc4f682290d3a1fbc4f889ef180a0a32024c0070006012454284790062) (q (ReplayFast.packedGroup 6 0x445d1805f152a011c2cd857f0746019c1b4821b068a0834565919b0291019e008857f0b36307429c86390cae19440768be900cd011e5d180250646011c32b86511036061c5414047804a2e8c191816d00222f3c2cc8a83170e011a02fc101054e004460b80f5064501760128101054e004408f805d041a032c5d18109152a19743f78c1701f6026c8cd822904a60c8c07e836b00be0b32084c06b103604041538ba308e200942ae87ad02122a0a02ec11f004a05b442c8669029a08a40d287e500ba3e7c5178ba28203274400140f7954625d4046820d1d36004401280710d9e2eb474e4089856225d4029c08900a503460ae80d11c9e008474a80e1a30e00ba068c15d0006001c0108e94814b035401240998e8a009204bc025075e3a5a03ac27d038e3582032c40b1d31007e416911315cd004600f8065072e038400880d11d2d004601280e1014a019400f836900ea44a41d188d3068a1fd441d8f9f0f2e0d4c008804b180a0f64751810d1d35004623180e1004a04440c7816d02b2004411480b7013202c40d44075804a0da407080a501ee01d40b981010222025c0c7816d021619bc3b9855d108604e45c38f94821719740b5810a820300941b480e1014a007c092812280eb038400f807500963a5207bc12b020203da095c0e1003e0b0c0258d6081ef00941b480e1014a007c091866f0222063c0b687d701ee2bac04b4123804a0da40258c05075e3a8c70a8e9b0dee027a080c02506d20384052801f1226064c080804b1d3e2d4466c410181c200940888097106200642f5818e81c30194060801e80cb007c03280b9003e048c03240a5814a04043a880050012040400f80a501c2048e02585ee8203007c05280e100960e5c0608e9681c3007c032839713d5029607080a5020204440c7802517520f0c1b58065003e234c0d941119d4e174c74f41018222007a070c01f0096038408080091d3904060708009003e012c74f85d11d42038474d8025075e3854080848f0472134c0958ea482030094071c6f701a903861ec801e81af038c6be40b987b2002200fc5a5003e02e406b86ad15620c7c0e08d65001200dc04685cd01c213ac3d940e18b4a02e400f80d70d5a0c7c6b281e9006d02e605c833481af00d400140cd86d2048c58040b98b4a008406b403d86d223441aa803d0199026e123828b0fdd022e18c8e7480f30c646f34025804a01e40108c5280db00840258e5f0276035c03686791cb9021e010804b0062394a03cc0b911de01e404d802502a2022c48980870b36222c1428ff50cba038463d8c6b18f208d41098ac3003503861988007018e063a03cc08b000a04dc210865500f2394472b8e050286038203ccc73026e022c01280791116182c32a8421000a040409783130ba626042de8655070605bc3f487f51276056410682130452081c03b410182de0d9c070866d0fd61e1c44b814b11aa16c452c81da80f301941ab8079000a2dfc1988655020201bc440821317a60c4209bc08b000a009409b806506622dfc1ab80e506ce05bc822805715a2084c07a806e826f026c305808b000a2b5401285df18a631b40498c7281eb1974080409386ce05bc41487c70fd61e1c44b893b029623540ac890b0b6209bc0ed82c7039e0bb42068632811731c462980b9004a022c4778c7d18f2024c1cb85d318da31d48c18c7b046a11c460782eb18e6313405d83c301ea006a068cba7025d024e63e8c7918d6174c5e78c74811702e409b821318d6083463e85d318ea23bc1cb8c6d089a024c0458c7300d6034463d413798fa174c63a88ef072e31b4012844d061a31cc0b887270fd61acc00d408b812611340b8823d0e4e1fac2388473035237646e8801b077e059c18e8dc8810f031c31c859b010e022a063c59b1116123c27e80c682230194060c059000500960128c5d00120f640128c5d00060164477402598ba31bc0608a8d0bb202e463b865b0012009404685ff18da313463984e701c103062ec8c77004a00dc63640b5801200142f180371dc902ae226811080e31134147403183e60e0c2ed80b5004200c4097807101ae19e45a98e5c806302d4010838301ae030405a80210632001c72a86591fea1e9433c80311cbe04dc20e80ab07ce190a018ce57046a00c462940c1816a0304217802101ff32e43f340b5870616942ed81531e2e0e0c0a08ef306e6055454a8b531e5202d440d80ff071631f205ac0b508e20e3a0aac5db02a63c5c2cd838305aa222c4898f2b129a08d4109885918f9054e0a085db1de6313c53e4149983a2f6c2bf4141820e176c7308029070616948c18140828f0e5c0a2c0050b4a2a545e7814196a6253209fc3ef0a020e8209dc0211cad04ce5d180211cd104be72880211de504ae2388fc314ed04a623a8a31089e21bc3798438823b254c1958459023a0af2090c39f22420e7208ec4c90e01045635e839e822319e475c410f91a6042a086c44d0359042e3fa87e902da1a7c12c410984524552081d0ed128a1272080c16f01c21fac36140d188e22fbc068884f10ce0d841e188b7118d03fe000884d0c72067c0aa836102ce0d4417b80cc817f19942538af5017d03f615c82bb03762b9a07cc4bb051243b207bc821180a04e202ec3f900b903d60b389c881df111c1e58758815301442479129025214b4054839a8157) (ReplayFast.packedGroup 6 0x111c549800306622afc0b6810f02b201bc11a80e480cf009446987f506d2008c02783a3068a20ec3cb8f9f0a460094001833105d22afa027c02300220094033800516fe01ac55f8085009e0e8c1db87c307860e8426484d70cba00ba027c02300d62afc0128067000a2dfc1ce839f009e0f0c26487590906111c5f5803680d700940118067000a2dfc46987f50662043c0b6806f00d642c41d1804f023a0392033c02300160044012806707460ee40048abf066205b40358b7f149a0144287406b804a0da43c2834480cf008c54e800b002200941ce839f211204541e18b7f0a5e234c3ac87e9089a015c2cf86090322019c0048abe80cf00945e6833080a70d7409685bf01061a42028c3e905f901262418a9302621342023c42f00110116887828e8073009406a8e968047002c1ec8009004500ce0128e1501c63a5a011c04b00223a6c70a80710d76026400fc72723123a5c1f68d60801b18d4008400b801a007c0058509004606744ee82a901e1008e0068025003e002c4c884cf0022012c01c802303220784573805301d63a7466c81831ac1006e012816d02f623e42eb8ec4801700e400f80250046002c09f803302ce05ec0b68e9d0022166c31c85cb0b92006c26582e0806700340c880250072052c3f4801f00160e5c023803311a635ba019c00d0322009401c814b0fd2007c0058397004600cc4698e968067007c005800d032200e4012814b0fca3e5c3f487a30f2e3e7c1cb8045074600cc1748cee808b007c005800d032200e4022822902961f947cb8157034a1fa4420813f073a0e7c1ef84f912860124061805101220b6c05880ad033a12240f689e880a32774073832503da02cc31384890eb901261cb8177004a3e5c3cb8f9f0022111c26385c705d2301a005c04700720094011800d0322148c55f8bcd0fca3e7c3cb8f9700160ba45bf400b804a008c55f80470a4600e40b6800d03222f343f28f9722021e5c0228229003e004400580b70162121c40e400b804a002c0308cf8808f00e400f8023001a06440088051157e011411488f710ea011c261881d16fd011e0128039001a06445e687e51f3e0114114808117f5011619f80248073007c011800700a200a4198402b8116175c16b4029809609f404b401f801a00a400382d5003e036c8bf4029805200940b6800d03222f343f28f9702ae06943f48fb300fa007e00f81eb15cd00a60118e41004600340c8801100520a9c74c8975011a083474d814f19b21fa4420807113b500a601182a700463a6401c802300ca008c0068011005619e402480288057064401580251d2e3a743428ab707223e8a015c0110b36278c0158e9a80733a54011c10100cd0036012803903e6019c00680110046011c1538105006205b40358a9500ea2e8c0658957022601f40224075804a05b4018801106d21f5c575811280d700940b6800517460da403a84471526206c11a8b6100d6029a03ac025000a2e8c1b4816d14aa15bc035c21308c6105c5414047804a00e400681f300ce021c74c8065008e358401581071d363a5c07790ca80cf0024042802e808f00e4043800d03e6017474c802b070e3a6a015c087002201c43f3402383e6001c16a8e53010e176472080e11cb50036015800d0662001c18c811a801b0044006804b07b226440048e9b0746014c0388074801b00e4006802b004600440128b7f01d60d5c15b8069018a148a011c02503e60d2c01b8053157e05b402388d306d22a743f487f5112e1f5c04c8bcd04b205640ab80e5089a11240e7822f00ae008c41085b306ad00ae008813f00ce141401540678072014400381f300ba019c1cb860b001a00442ef806b074602240498397011200940b6801111a60da43e187f5068a0f0c0ab883b034a3e7c3cb859505d235d2044c02502da35bc67780df12ee004c11a85eb03cd01ae01c8051000e07cc02e802500ce0e5c008839d0afe0f0c044809d004a0e5c0288007007207cc02e8067002215fc1ce83c3011204fc1cf84f907be0af4269816d001a234c03587f51e0605647e280c3053d02266b78ba91ae9019e1cb8e971ac200940ff80d480a7012c04b4047804a00140c98b7e8073011c0298039066200940378101157e05b408c8a9d0022019c1ab83bf01d603945bf84710aba0da40538a1300ad019e012816d00220dbc03380570b3e08948aa8229050e29cc121406b8022177c01281af0125019e012836f15f2113407281d914a900e602380530022009402880070112000c08c8bcf0136019c0768e9d1d363a8c0bd8afb1d4a01ac106803881db019c0068011179e009430585df02da234c04987e91e263c0c0a6855d03b23c5204dc011179e0e5c0128e971dce3bbc02f816d089a0dbc2c48a5503b23bc202fc0110bbe276402f8ee88113011c028800700ba3a54044802502da35b47708ced0706182c03b802500c2064c1b48ed705de422a044c3830c1601dc74a8025000e05b40089183084233b46b6806101e60da481c8ade80bb0384001405380960f645c880091d29011e023810505022a8c4ba82b100a60084032405380a6001a023c0d1008e001c04482d4808f0344023802101ed011e01280d102020044153816d00ba011c002813d179e2a5440d8a8300ce0c8c1b78af880cf00442cd805f80ce1662023c0d100ba009408082a702da))) (q (ReplayFast.packedGroup 6 0x2c0128dc110d23a5a009c1ff19b2358400a80291c29003e74c8007801e001c01080250026005c00c85db0036042c54a84730f121eb45098efc803700642ed80170026003c76a8025000e05b48a6800f0022217410981128033003c00380211e0200c400b8013001e001c010802502ba0da41c5810b0ef22a5200bc00f000e008400b803106e62e8c0a3815c802f005c00781ab000d005e009800f004a001c0b6802102a200442ed8019000a2a5400b8ed5015e08cc42e86f502b2084c3f981131176032200bc00f000e00842ed802502da00445e78a83002e1fa43fa825902b242bc1068229158a3bfa00bc00f000e00840028a791529004e00780070042002c0098b411be5004e007800b15e5003e009800f002e001c0108025002200745bf8d6f091e0fcc89483a30772008c778823b0486006c7744023802244a41db860b23060474777810d11290076009800f004a001c0b68011003a45346be91831af61e246b981930caa010c12a401d80260094003816d0042453446987e90fea09640ac820d045208cc00e80e5158a01ba00ec013004a001c0b6801711a61fd40ac823304521fa412c820d229a037401080110bbe182c01d80931db22b1478a4013802e037400780070042009400580110bbe0c446e58d3b0c16234c04987f500763742007c0170016004c6e580dd004a002c0038369167605b46598061059a294400782ed034e1e5c3ca87e5107621145e6825915be0d143bd8abd032e09bc254851f07620f4441a40138046007401a801707060094003816d004200ac0168013167a009c03b80691712064402f4027805a004c013402d806a005c012800702da00442ef8cef00c633cc1b4914d0b321de43c4816901ae192c32b8ede805700d400b80250056010c009819319dd00ae00e8383004a001c0b68b3d004e03e403b4027804a001c0b6803c804700740128017000e05b40108b7f06d20adc030801314a22cf43bc817f02163c1a00ec025002e001c0b680210c1644045bf87f507a601ea00bc025000e00841cb82c90a46005c2eb80cf11c5005e0038021072e002c1888005153a00940b682c90a46034c03780110bbe3c9409480e5077e3e54047866b06ad001e00e804b00820074025802b0c163154012800700220074025802b22520e8c00b80230466234c12187f50076395a011c01d0022001c025802b070600940a880a10076234c3fa401d800e00447298031004601e400b82d51c9e007472880bf182e01b2011c005003b394c008802705a9006e05d801a802f002c6db400d801a0e2c012400d819a0092005c00d002e002c0828065004208fa005c01d007e008c0068033004209a4191802502da002c03f836f137200b41aa403f803a064400b800d0022166c31c857f02f20ef421285950eda172c2e381e3030a1b5a019c017001a3a6400b800d054e00740c8800b0022385466c80330b3618e44f181171d36016c7514033802e33641d5800d054e00740c88011004a008c74e813502f60dbc8328d611076210c44787eb0b6218bc08b8ea3168a428474a80bf1d49007600b800d004a00740118033054e00fc74e8cd907561ec201fc00d0022009475b836f02f62adc13687e5088e02ac44786791d6a3ae454990a11d7500ce006800b003a008c012807f1711008e0068e530046009400682d5027605d400380110062335406883ab06de02fc8328e5f0cf220ec02a8e5c803b0034008859b003a00cc16a89e3001a0b54005807f0022009473b86791cf6027c03983691cd100ce00e800d05aa0074008859b13c6009e07f8e548047005c720401d8022166c006800b002e0254011801d0042278c74d8cd907561384022401d802e007410a4023802e0034005802500fe2e2474c401d806200942ed800d001600840b68e2d09ea00740118ba306d2042c54a809f02063ca2011c031028a13d200cc1331d2d005e0068019020a0034005801901b201fc012801717e217641d58023165e00145808eec8047176400884e1221e08aa00bc019008e002c0068e1f0022036477a80050cb217fc00b8ee4803301744548008801b003400c9129000e003400c9129004a0e741cf800b0046010c004839709a60f0c019816d014a3b9c6b78cef21da00fc8194023803200344979129073a0fbc00584830dbd00660068397004600441db8019091e02a41f980590992031c861837b024e120c26b84550186197402480b0803300441d1800d072e008c00580430032013c77380011fee28644218361088e009c2e385cb15260a4482286e1169a15ec21f88eb0509013e005804307462c04012401b8022166c482876d0aaa143c445875c8033008c006801107720e8c0058025085e006400d87c307860e8443b8904803700442cd802500860e5c1dc83a31ade38746778ef31552028c7fb81911dde0d8460e85c70e662aba00cc00d0016010c1d1802516020e5c5048026801b008c0058011004a013c291806716fe014460980190002210c00683a308a2419428d8356801b0044011806716fe001454e800b1826013c2918019000205c402b859f00a200341cf811509a61464297801b2066118c30480530c8d006e00880250c02181c2cd859f0322000c19883570036015c1b7878e80cf0d2c0128023009e002c46987f500ce0e741cf81210786154c2c287590a1e) (q (ReplayFast.packedGroup 4 0x17641c18011004a001c004800517463bb42ff904513c63ba477780031ca20dbc81d81c102f608a43d985250c7a126477840098012001e0058001000e004410a8e97000a19e474d8ea316a60002005c00d0003005c00780130182001c000800b002201c404c400b801e004c0608397000e3a5c00780130182001c74d8025001e3144000c00f002603040008007004a005400b800b1d36197412a4017801e004c0608397002d002e005800f0026030400a80bc8017003c00980c10015004e0078007004a006455f8009085e00145bf801301a9006600780b9000e003c00c83d91d3500660038001001e2e4470a800b004a003c003801100e21ac400f86ba8017001c0058dc08027003c00080150026046454e80590099003e0038e990002003c32d802500120014046807f04aa3b92007c00f0002001c0088025054e041454a8c17208a19742cc832315060dbc00180b505aa40ec40d817b04521492007c42f000e002474c40018002003c00280088027010c02c80e8801f003c00080b5005d003e00080b9006e03045bf4001802600040074017800e3a5a000c0070022005c00283971d362afc00080710d75005e00380388027001c74c8015000e004a00ac007157e0e5c00b8e1503fe35841f9848f136a134c00a8e9a802f001c35b4015800e) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39087 : (runProg 6 (evenMask 217) (s39087,get4 s39087 0) p39087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h73 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have good : Claims4 f s39087 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3531,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1284,Z5309,Z1284,Z1284⟩,⟨Z2026,Z6650,Z2026,Z2026⟩,⟨(R Z2781 u117 117),Z7396,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R u74 Z498 74),Z3756,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1440 96),Z5746,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,(R Z6831 u68 68),Z2218,Z2218⟩,⟨Z2987,(R Z7546 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z703 74),Z4763,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1603 96),(R (R (R Z6056 u21 21) u70 70) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2336,(R Z6983 u70 70),Z2336,Z2336⟩,⟨Z3137,(R (R Z7666 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z1022,Z5122,Z1022,Z1022⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6449 u21 21) u85 85),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u112 Z2476 112),Z7122,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3325,Z7847,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z250,Z3579,Z250,Z250⟩,⟨(R u74 Z1339 74),Z5417,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2064 112),(R (R Z6723 u68 68) u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2823,(R (R Z7427 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3827,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1485,Z5813,Z1485,Z1485⟩,⟨Z2238,(R Z6873 u68 68),Z2238,Z2238⟩,⟨Z3018,(R (R Z7574 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z763,Z4859,Z763,Z763⟩,⟨(R u96 Z1643 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R Z7013 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3175,(R (R Z7682 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5152,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6470 u21 21) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2574 u82 82) u98 98),Z7161,(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,Z3375⟩⟩,⟨⟨⟨Z315,Z3639,Z315,Z315⟩,⟨Z1383,Z5537,Z1383,Z1383⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6746 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2873,(R (R (R Z7489 u21 21) u82 82) u85 85),Z2873,Z2873⟩⟩,⟨⟨(R u74 Z594 74),Z3858,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1521 32),Z5883,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),(R Z6929 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3047 u115 115),Z7620,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5012,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1723 34),Z6268,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2404 48),Z7062,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3222,Z7726,Z3222,Z3222⟩⟩,⟨⟨Z1193,Z5224,Z1193,Z1193⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z6492 u21 21) u85 85),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2672,(R (R Z7320 u21 21) u85 85),Z2672,Z2672⟩,Z3432⟩⟩,⟨⟨⟨Z354,Z3680,Z354,Z354⟩,⟨Z1406,Z5692,Z1406,Z1406⟩,⟨(R Z2183 u98 98),(R Z6813 u68 68),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2946,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z642,Z3880,Z642,Z642⟩,⟨(R u96 Z1560 96),(R Z6002 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,(R Z6964 u70 70),Z2313,Z2313⟩,⟨Z3101,(R (R Z7641 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5068,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1818,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3262,Z7794,Z3262,Z3262⟩⟩,⟨⟨(R u96 Z1229 96),Z5265,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z6584,Z2007,Z2007⟩,⟨(R u53 Z2736 53),Z7352,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨Z161,Z3540,Z161,Z161⟩,⟨(R (R Z1305 u73 73) u81 81),Z5337,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z6672,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2785 u117 117),(R Z7403 u82 82),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R u74 (R u66 Z502 66) 74),Z3761,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1450 96),Z5758,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2225,(R Z6850 u68 68),Z2225,Z2225⟩,⟨Z2991,(R Z7560 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z724,Z4775,Z724,Z724⟩,⟨(R u96 Z1607 96),(R Z6076 u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,(R Z6987 u70 70),Z2341,Z2341⟩,⟨Z3147,(R (R Z7670 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z5137,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u53 Z1879 53),(R (R Z6458 u21 21) u85 85),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u112 Z2480 112),Z7142,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3331,Z7851,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z261,Z3613,Z261,Z261⟩,⟨Z1360,Z5454,Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R (R Z6728 u68 68) u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7431 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z548,Z3831,Z548,Z548⟩,⟨Z1502,Z5849,Z1502,Z1502⟩,⟨(R u48 Z2243 48),(R Z6888 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7582,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z768,Z4903,Z768,Z768⟩,⟨(R u96 Z1647 96),Z6150,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R Z7017 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3181,(R (R Z7686 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z1158,Z5178,Z1158,Z1158⟩,⟨(R u34 Z1930 34),(R (R Z6477 u21 21) u85 85),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2647,Z7165,Z2647,Z2647⟩,Z3385⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3647,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1390,Z5603,Z1390,Z1390⟩,⟨(R u34 Z2138 34),(R Z6771 u68 68),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2892,(R Z7497 u82 82),Z2892,Z2892⟩⟩,⟨⟨Z620,Z3862,Z620,Z620⟩,⟨(R u32 Z1531 32),(R (R Z5956 u68 68) u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z6933 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3052,Z7626,Z3052,Z3052⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5056,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6278,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2408 48),Z7067,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3229,Z7770,Z3229,Z3229⟩⟩,⟨⟨(R Z1198 u85 85),Z5244,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1989,Z6507,Z1989,Z1989⟩,⟨(R Z2676 u115 115),(R (R Z7332 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3437⟩⟩,⟨⟨⟨Z366,Z3701,Z366,Z366⟩,⟨Z1410,Z5708,Z1410,Z1410⟩,⟨Z2193,(R Z6817 u68 68),Z2193,Z2193⟩,⟨Z2965,(R Z7531 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z660,Z3884,Z660,Z660⟩,⟨(R u32 Z1575 32),(R Z6014 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2317,(R Z6969 u70 70),Z2317,Z2317⟩,⟨(R u53 Z3107 53),(R (R Z7654 u21 21) u85 85),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z990,Z5072,Z990,Z990⟩,⟨(R u34 Z1822 34),(R Z6374 u82 82),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u48 Z2458 48),Z7105,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7806,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u96 Z1238 96),Z5274,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z6596,Z2014,Z2014⟩,⟨Z2748,Z7366,Z2748,Z2748⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3557,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1312,Z5373,Z1312,Z1312⟩,⟨(R u48 Z2041 48),Z6696,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u53 Z2791 53),(R Z7408 u82 82),(R u53 Z2791 53),(R u53 Z2791 53)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3793,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5771,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,(R Z6857 u68 68),Z2229,Z2229⟩,⟨Z2995,(R Z7565 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z738,Z4794,Z738,Z738⟩,⟨(R u32 Z1629 32),(R Z6090 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,(R Z7001 u70 70),Z2345,Z2345⟩,⟨(R Z3156 u117 117),(R (R Z7674 u21 21) u85 85),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R u53 Z1887 53),(R (R Z6462 u21 21) u85 85),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u112 Z2484 112),Z7148,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3339⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3617,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1372,Z5459,Z1372,Z1372⟩,⟨Z2084,(R (R (R Z6736 u21 21) u68 68) u85 85),Z2084,Z2084⟩,⟨Z2841,Z7437,Z2841,Z2841⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3848,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1511,Z5860,Z1511,Z1511⟩,⟨(R u48 Z2253 48),(R Z6919 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3031,Z7600,Z3031,Z3031⟩⟩,⟨⟨Z774,Z4916,Z774,Z774⟩,⟨(R u96 Z1651 96),Z6163,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z7031 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3193,Z7705,Z3193,Z3193⟩⟩,⟨⟨(R Z1170 u21 21),Z5186,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u34 Z1937 34),(R (R Z6482 u21 21) u85 85),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7171,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3395⟩⟩,⟨⟨⟨Z336,Z3658,Z336,Z336⟩,⟨Z1397,Z5658,Z1397,Z1397⟩,⟨(R u34 Z2153 34),(R Z6787 u68 68),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2928 113),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z627,Z3868,Z627,Z627⟩,⟨(R u32 Z1535 32),(R (R Z5974 u68 68) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,(R Z6944 u70 70),Z2292,Z2292⟩,⟨Z3067,Z7632,Z3067,Z3067⟩⟩,⟨⟨Z936,Z5060,Z936,Z936⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6301 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R Z7082 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3235,Z7782,Z3235,Z3235⟩⟩,⟨⟨(R u32 Z1206 32),Z5253,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1995,Z6532,Z1995,Z1995⟩,⟨(R u53 (R u49 Z2682 49) 53),(R (R Z7337 u21 21) u85 85),(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,Z3446⟩⟩,⟨⟨⟨Z379,Z3708,Z379,Z379⟩,⟨(R u32 Z1418 32),Z5716,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R (R (R Z6822 u21 21) u68 68) u85 85),Z2203,Z2203⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7535 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4742,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),(R Z6024 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,(R (R (R Z6974 u21 21) u70 70) u85 85),Z2326,Z2326⟩,⟨Z3115,(R (R Z7658 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z996,Z5092,Z996,Z996⟩,⟨Z1843,(R Z6400 u82 82),Z1843,Z1843⟩,⟨(R u48 Z2466 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7815,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u96 Z1245 96),Z5289,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z6610,Z2018,Z2018⟩,⟨Z2771,Z7375,Z2771,Z2771⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3564,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1330 u10 10),Z5402,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2048 48),(R (R Z6718 u68 68) u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u53 Z2801 53),Z7418,(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨Z522,Z3800,Z522,Z522⟩,⟨Z1476,Z5785,Z1476,Z1476⟩,⟨Z2233,(R Z6863 u68 68),Z2233,Z2233⟩,⟨Z2999,(R (R Z7570 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z747,Z4805,Z747,Z747⟩,⟨(R u32 Z1636 32),(R Z6098 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R Z7006 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3164,(R (R Z7678 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z1114,Z5145,Z1114,Z1114⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6466 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7153,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3355⟩⟩,⟨⟨⟨Z308,Z3632,Z308,Z308⟩,⟨Z1379,Z5480,Z1379,Z1379⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6741 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2867,Z7455,Z2867,Z2867⟩⟩,⟨⟨(R Z586 u10 10),Z3854,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1516 u85 85),Z5870,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),(R Z6924 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3038,Z7609,Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4955,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),(R (R Z6246 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R Z7035 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3207,Z7710,Z3207,Z3207⟩⟩,⟨⟨Z1181,Z5203,Z1181,Z1181⟩,⟨Z1958,(R (R Z6488 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2668,(R Z7312 u82 82),Z2668,Z2668⟩,Z3424⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3672,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1401,Z5671,Z1401,Z1401⟩,⟨(R u74 Z2169 74),(R (R Z6803 u68 68) u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2936 113),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z634,Z3876,Z634,Z634⟩,⟨(R u96 Z1549 96),(R (R (R Z5983 u21 21) u68 68) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2308,(R (R (R Z6959 u21 21) u70 70) u85 85),Z2308,Z2308⟩,⟨Z3080,(R (R Z7637 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5064,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6318,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2432 112),(R Z7090 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3254,Z7788,Z3254,Z3254⟩⟩,⟨⟨(R u32 Z1215 32),Z5261,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1999,Z6579,Z1999,Z1999⟩,⟨(R u53 (R u49 Z2693 49) 53),(R (R Z7341 u21 21) u85 85),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z3455⟩⟩,⟨⟨⟨(R Z404 u68 68),Z3724,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1425 32),Z5738,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,(R (R (R Z6826 u21 21) u68 68) u85 85),Z2209,Z2209⟩,⟨Z2983,(R Z7542 u82 82),Z2983,Z2983⟩⟩,⟨⟨Z680,Z4754,Z680,Z680⟩,⟨(R u96 Z1599 96),(R Z6049 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,(R (R (R Z6978 u21 21) u70 70) u85 85),Z2330,Z2330⟩,⟨(R u53 Z3125 53),(R (R Z7662 u21 21) u85 85),(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨Z1004,Z5104,Z1004,Z1004⟩,⟨(R (R Z1866 u68 68) u98 98),Z6414,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u112 Z2472 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3319,Z7841,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5303,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2022,Z6623,Z2022,Z2022⟩,⟨Z2776,Z7390,Z2776,Z2776⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3533,Z158,Z158⟩,⟨Z1287,Z5312,Z1287,Z1287⟩,⟨Z2027,Z6664,Z2027,Z2027⟩,⟨(R Z2782 u117 117),Z7397,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R u74 (R u66 Z499 66) 74),Z3758,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u96 Z1444 96),Z5749,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R Z6833 u68 68),Z2219,Z2219⟩,⟨Z2988,(R Z7551 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z704 74),Z4768,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1604 96),(R Z6057 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,(R Z6984 u70 70),Z2338,Z2338⟩,⟨Z3138,(R (R Z7667 u21 21) u85 85),Z3138,Z3138⟩⟩,⟨⟨Z1024,Z5127,Z1024,Z1024⟩,⟨Z1871,(R (R Z6450 u21 21) u85 85),Z1871,Z1871⟩,⟨(R u112 Z2477 112),Z7124,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3326,Z7848,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z251,Z3589,Z251,Z251⟩,⟨Z1340,Z5420,Z1340,Z1340⟩,⟨(R u112 Z2065 112),(R (R Z6724 u68 68) u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2833,(R (R Z7428 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3828,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1490 u21 21),Z5816,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2239,(R Z6877 u68 68),Z2239,Z2239⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7575 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z764,Z4863,Z764,Z764⟩,⟨(R u96 Z1644 96),Z6135,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R Z7014 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3176,(R (R Z7683 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5160,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1924,(R (R Z6472 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2628,Z7162,Z2628,Z2628⟩,Z3378⟩⟩,⟨⟨⟨Z316,Z3641,Z316,Z316⟩,⟨Z1385,Z5569,Z1385,Z1385⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6766 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2876,(R Z7492 u82 82),Z2876,Z2876⟩⟩,⟨⟨(R u74 Z595 74),Z3859,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1522 32),Z5930,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),(R Z6930 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3049 u115 115),Z7621,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5018,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6270,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u48 Z2405 48),Z7063,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3223,Z7729,Z3223,Z3223⟩⟩,⟨⟨(R Z1195 u85 85),Z5230,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1977,Z6499,Z1977,Z1977⟩,⟨Z2673,Z7326,Z2673,Z2673⟩,Z3433⟩⟩,⟨⟨⟨Z357,Z3684,Z357,Z357⟩,⟨Z1407,Z5704,Z1407,Z1407⟩,⟨Z2189,(R Z6814 u68 68),Z2189,Z2189⟩,⟨Z2958,(R Z7518 u82 82),Z2958,Z2958⟩⟩,⟨⟨(R Z644 u9 9),Z3881,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1561 96),(R Z6004 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,(R Z6966 u70 70),Z2314,Z2314⟩,⟨Z3103,(R (R Z7642 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5069,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1819 34),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2437 112),Z7099,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3264,Z7803,Z3264,Z3264⟩⟩,⟨⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z6587,Z2009,Z2009⟩,⟨(R u53 Z2742 53),Z7362,(R u53 Z2742 53),(R u53 Z2742 53)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3542,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5353,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),Z6680,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2787,(R Z7404 u82 82),Z2787,Z2787⟩⟩,⟨⟨(R u74 (R u66 Z503 66) 74),Z3762,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1451 96),Z5762,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,(R Z6852 u68 68),Z2226,Z2226⟩,⟨Z2992,(R Z7562 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z735,Z4779,Z735,Z735⟩,⟨(R u96 Z1608 96),(R Z6078 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,(R Z6989 u70 70),Z2342,Z2342⟩,⟨(R Z3152 u117 117),(R (R Z7671 u21 21) u85 85),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z5138,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨Z1880,(R (R Z6459 u21 21) u85 85),Z1880,Z1880⟩,⟨(R u112 Z2481 112),Z7143,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3333⟩⟩,⟨⟨⟨Z262,Z3614,Z262,Z262⟩,⟨Z1362,Z5455,Z1362,Z1362⟩,⟨(R u112 Z2073 112),(R (R Z6729 u68 68) u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2838 u115 115),(R (R Z7432 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z557,Z3832,Z557,Z557⟩,⟨Z1504,Z5851,Z1504,Z1504⟩,⟨(R u48 Z2247 48),(R (R (R Z6889 u21 21) u70 70) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3026,Z7585,Z3026,Z3026⟩⟩,⟨⟨Z771,Z4904,Z771,Z771⟩,⟨(R u96 Z1648 96),Z6158,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z7019 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3182,(R (R Z7687 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z1165,Z5183,Z1165,Z1165⟩,⟨(R u34 Z1931 34),(R (R Z6478 u21 21) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2648,Z7166,Z2648,Z2648⟩,Z3392⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3649,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1394,Z5649,Z1394,Z1394⟩,⟨(R u34 Z2141 34),(R Z6778 u68 68),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2921 113),(R Z7499 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z621,Z3863,Z621,Z621⟩,⟨(R u32 Z1532 32),(R Z5958 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z6934 u21 21) u70 70) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3054,Z7628,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5057,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨(R u48 Z2409 48),(R Z7068 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3232,Z7772,Z3232,Z3232⟩⟩,⟨⟨Z1199,Z5245,Z1199,Z1199⟩,⟨Z1990,Z6508,Z1990,Z1990⟩,⟨(R Z2677 u115 115),(R (R Z7334 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3439⟩⟩,⟨⟨⟨Z372,Z3703,Z372,Z372⟩,⟨Z1411,Z5712,Z1411,Z1411⟩,⟨Z2200,(R (R (R Z6818 u21 21) u68 68) u85 85),Z2200,Z2200⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7532 u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3885,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),(R Z6018 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,(R Z6970 u70 70),Z2318,Z2318⟩,⟨Z3108,(R (R Z7655 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z991,Z5077,Z991,Z991⟩,⟨Z1828,(R Z6380 u82 82),Z1828,Z1828⟩,⟨(R u48 Z2461 48),Z7106,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7809,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u96 Z1241 96),Z5280,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2015,Z6600,Z2015,Z2015⟩,⟨Z2749,Z7371,Z2749,Z2749⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3559,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,Z5374,Z1316,Z1316⟩,⟨(R u48 Z2044 48),Z6698,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2795,(R Z7410 u82 82),Z2795,Z2795⟩⟩,⟨⟨Z512,Z3794,Z512,Z512⟩,⟨(R u96 Z1458 96),Z5773,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2230,(R Z6859 u68 68),Z2230,Z2230⟩,⟨Z2996,(R Z7566 u82 82),Z2996,Z2996⟩⟩,⟨⟨Z739,Z4799,Z739,Z739⟩,⟨(R u32 Z1631 32),(R Z6091 u70 70),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2346,(R Z7002 u70 70),Z2346,Z2346⟩,⟨(R Z3157 u117 117),(R (R Z7675 u21 21) u85 85),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1107,Z5142,Z1107,Z1107⟩,⟨(R u53 Z1891 53),(R (R Z6463 u21 21) u85 85),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u112 Z2485 112),Z7149,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3341⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3618,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1374,Z5460,Z1374,Z1374⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6737 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2864,Z7438,Z2864,Z2864⟩⟩,⟨⟨(R Z563 u67 67),Z3849,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1513 u85 85),Z5862,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2254 48),(R (R (R Z6920 u21 21) u70 70) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3032,Z7602,Z3032,Z3032⟩⟩,⟨⟨Z775,Z4918,Z775,Z775⟩,⟨(R u96 Z1652 96),Z6164,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z7032 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3202,Z7706,Z3202,Z3202⟩⟩,⟨⟨(R Z1172 u21 21),Z5189,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u34 Z1943 34),(R (R Z6484 u21 21) u85 85),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7172,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3397⟩⟩,⟨⟨⟨Z346,Z3660,Z346,Z346⟩,⟨Z1398,Z5662,Z1398,Z1398⟩,⟨(R Z2159 u10 10),(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2930 113),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z628,Z3873,Z628,Z628⟩,⟨(R u96 Z1546 96),(R Z5978 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6945 u70 70),Z2295,Z2295⟩,⟨Z3075,(R (R Z7634 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z941,Z5061,Z941,Z941⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6302 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3248,Z7783,Z3248,Z3248⟩⟩,⟨⟨(R u32 Z1209 32),Z5258,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,Z6574,Z1996,Z1996⟩,⟨(R u53 (R u49 Z2686 49) 53),(R (R Z7338 u21 21) u85 85),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,Z3451⟩⟩,⟨⟨⟨Z389,Z3710,Z389,Z389⟩,⟨(R u32 Z1419 32),Z5720,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R (R (R Z6823 u21 21) u68 68) u85 85),Z2204,Z2204⟩,⟨Z2973,(R Z7536 u82 82),Z2973,Z2973⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4748,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),(R Z6026 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,(R (R (R Z6975 u21 21) u70 70) u85 85),Z2327,Z2327⟩,⟨(R u53 Z3119 53),(R (R Z7659 u21 21) u85 85),(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨Z998,Z5097,Z998,Z998⟩,⟨Z1850,(R (R Z6401 u21 21) u85 85),Z1850,Z1850⟩,⟨(R u48 Z2467 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7816,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1254,Z5291,Z1254,Z1254⟩,⟨Z2019,Z6617,Z2019,Z2019⟩,⟨Z2773,Z7376,Z2773,Z2773⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3572,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1333 u10 10),Z5412,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2050 48),(R (R (R (R Z6719 u21 21) u68 68) u70 70) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u53 Z2802 53),(R (R Z7423 u21 21) u85 85),(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨Z531,Z3806,Z531,Z531⟩,⟨Z1478,Z5786,Z1478,Z1478⟩,⟨Z2235,(R Z6870 u68 68),Z2235,Z2235⟩,⟨Z3005,(R (R Z7571 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z748,Z4848,Z748,Z748⟩,⟨(R u32 Z1638 32),(R Z6114 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),(R Z7007 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3165,(R (R Z7679 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R Z1119 u21 21),Z5146,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6467 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩⟩,⟨⟨⟨Z309,Z3633,Z309,Z309⟩,⟨Z1380,Z5505,Z1380,Z1380⟩,⟨Z2110,(R Z6742 u68 68),Z2110,Z2110⟩,⟨Z2869,Z7458,Z2869,Z2869⟩⟩,⟨⟨(R Z588 u10 10),Z3855,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1517 u85 85),Z5871,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2261 48),(R Z6925 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3041,Z7610,Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4957,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),(R (R Z6247 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3208,Z7712,Z3208,Z3208⟩⟩,⟨⟨Z1184,Z5211,Z1184,Z1184⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z6489 u21 21) u85 85),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2669,(R Z7316 u82 82),Z2669,Z2669⟩,Z3427⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3675,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1402,Z5679,Z1402,Z1402⟩,⟨(R u74 Z2172 74),(R (R Z6804 u68 68) u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2937 113),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z638,Z3877,Z638,Z638⟩,⟨(R u96 Z1556 96),(R Z5986 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,(R Z6960 u70 70),Z2310,Z2310⟩,⟨Z3081,(R (R Z7638 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5065,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6340,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2433 112),(R Z7092 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3258,Z7789,Z3258,Z3258⟩⟩,⟨⟨(R u32 Z1216 32),Z5262,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2002,Z6580,Z2002,Z2002⟩,⟨(R u53 (R u49 Z2698 49) 53),(R (R Z7342 u21 21) u85 85),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z3733,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1426 32),Z5743,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2211,(R (R (R Z6827 u21 21) u68 68) u85 85),Z2211,Z2211⟩,⟨Z2984,(R Z7543 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R Z692 u10 10),Z4757,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1600 96),(R Z6051 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2331,(R (R (R Z6979 u21 21) u70 70) u85 85),Z2331,Z2331⟩,⟨Z3132,(R (R Z7663 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z1005,Z5107,Z1005,Z1005⟩,⟨(R (R Z1867 u68 68) u98 98),Z6422,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u112 Z2473 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3320,Z7842,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5304,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2023,Z6632,Z2023,Z2023⟩,⟨Z2777,Z7391,Z2777,Z2777⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3534,Z159,Z159⟩,⟨(R (R Z1301 u73 73) u81 81),Z5333,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2028,Z6668,Z2028,Z2028⟩,⟨(R Z2783 u117 117),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R u74 (R u66 Z500 66) 74),Z3759,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u96 Z1445 96),Z5752,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R Z6835 u68 68),Z2223,Z2223⟩,⟨Z2989,(R Z7556 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z716 74),Z4769,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1605 96),(R Z6059 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,(R Z6985 u70 70),Z2339,Z2339⟩,⟨Z3141,(R (R Z7668 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5132,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u53 Z1874 53),(R (R Z6452 u21 21) u85 85),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u112 Z2478 112),Z7126,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3327,Z7849,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z256,Z3594,Z256,Z256⟩,⟨(R u74 Z1343 74),Z5432,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2067 112),(R (R Z6726 u68 68) u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7429 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z544,Z3829,Z544,Z544⟩,⟨Z1498,Z5834,Z1498,Z1498⟩,⟨Z2240,(R Z6878 u68 68),Z2240,Z2240⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7576 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z765,Z4900,Z765,Z765⟩,⟨(R u96 Z1645 96),Z6142,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z7015 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3179,(R (R Z7684 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z1148,Z5167,Z1148,Z1148⟩,⟨(R u34 Z1925 34),(R (R Z6474 u21 21) u85 85),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2645,Z7163,Z2645,Z2645⟩,Z3380⟩⟩,⟨⟨⟨Z320,Z3642,Z320,Z320⟩,⟨Z1388,Z5586,Z1388,Z1388⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z6767 u21 21) u68 68) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2890,(R Z7494 u82 82),Z2890,Z2890⟩⟩,⟨⟨(R Z616 u68 68),Z3860,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1523 32),Z5943,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R Z6931 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3050 u115 115),Z7622,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5053,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6272,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2406 48),Z7065,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3226,Z7731,Z3226,Z3226⟩⟩,⟨⟨(R Z1196 u85 85),Z5236,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1984,Z6500,Z1984,Z1984⟩,⟨Z2674,Z7327,Z2674,Z2674⟩,Z3434⟩⟩,⟨⟨⟨Z359,Z3697,Z359,Z359⟩,⟨Z1408,Z5706,Z1408,Z1408⟩,⟨Z2191,(R Z6815 u68 68),Z2191,Z2191⟩,⟨Z2959,(R Z7520 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z647,Z3882,Z647,Z647⟩,⟨(R u32 Z1573 32),(R Z6006 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R Z6967 u70 70),Z2315,Z2315⟩,⟨Z3104,(R (R Z7652 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5070,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1820 34),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2456 48),Z7100,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7804,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z6588,Z2010,Z2010⟩,⟨(R u53 Z2743 53),Z7364,(R u53 Z2743 53),(R u53 Z2743 53)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3553,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1307,Z5362,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z6682,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2789 53),(R Z7405 u82 82),(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3763,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1452 96),Z5768,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,(R Z6853 u68 68),Z2227,Z2227⟩,⟨Z2993,(R Z7563 u82 82),Z2993,Z2993⟩⟩,⟨⟨Z736,Z4784,Z736,Z736⟩,⟨(R u32 Z1627 32),(R Z6084 u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2343,(R Z6990 u70 70),Z2343,Z2343⟩,⟨(R Z3153 u117 117),(R (R Z7672 u21 21) u85 85),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z1040 u68 68),Z5139,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u53 Z1881 53),(R (R Z6460 u21 21) u85 85),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u112 Z2482 112),Z7145,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3335⟩⟩,⟨⟨⟨Z263,Z3615,Z263,Z263⟩,⟨Z1363,Z5457,Z1363,Z1363⟩,⟨(R u112 Z2074 112),(R Z6732 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7433 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3842,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1505,Z5852,Z1505,Z1505⟩,⟨(R u48 Z2248 48),(R Z6893 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3028,Z7586,Z3028,Z3028⟩⟩,⟨⟨Z772,Z4910,Z772,Z772⟩,⟨(R u96 Z1649 96),Z6160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z7020 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3184,Z7697,Z3184,Z3184⟩⟩,⟨⟨Z1166,Z5184,Z1166,Z1166⟩,⟨Z1934,(R (R Z6480 u21 21) u85 85),Z1934,Z1934⟩,⟨(R (R Z2649 u50 50) u51 51),Z7167,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3393⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3651,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1395,Z5651,Z1395,Z1395⟩,⟨(R u34 Z2144 34),(R (R (R Z6781 u21 21) u68 68) u85 85),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2924 113),(R Z7500 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z622,Z3864,Z622,Z622⟩,⟨(R u32 Z1533 32),(R Z5966 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R Z6935 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3055,Z7630,Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5058,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z6288,Z1770,Z1770⟩,⟨(R u48 Z2410 48),Z7069,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3233,Z7773,Z3233,Z3233⟩⟩,⟨⟨(R Z1200 u85 85),Z5247,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1992,Z6512,Z1992,Z1992⟩,⟨(R Z2678 u115 115),(R (R Z7335 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3443⟩⟩,⟨⟨⟨Z377,Z3704,Z377,Z377⟩,⟨Z1412,Z5713,Z1412,Z1412⟩,⟨Z2201,(R (R (R Z6820 u21 21) u68 68) u85 85),Z2201,Z2201⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7533 u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3886,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),(R Z6020 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2319,(R (R (R Z6971 u21 21) u70 70) u85 85),Z2319,Z2319⟩,⟨Z3109,(R (R Z7656 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z992,Z5083,Z992,Z992⟩,⟨(R u34 Z1830 34),(R Z6390 u82 82),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u48 Z2462 48),(R (R Z7107 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7810,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u96 Z1242 96),Z5286,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z6602,Z2016,Z2016⟩,⟨Z2750,Z7373,Z2750,Z2750⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3560,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1322,Z5375,Z1322,Z1322⟩,⟨(R u48 Z2045 48),Z6710,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2796,(R (R Z7411 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z518,Z3797,Z518,Z518⟩,⟨Z1466,Z5776,Z1466,Z1466⟩,⟨Z2231,(R Z6860 u68 68),Z2231,Z2231⟩,⟨Z2997,(R (R Z7567 u21 21) u85 85),Z2997,Z2997⟩⟩,⟨⟨Z740,Z4802,Z740,Z740⟩,⟨(R u32 Z1632 32),(R Z6092 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2347,(R Z7003 u70 70),Z2347,Z2347⟩,⟨Z3158,(R (R Z7676 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z1108,Z5143,Z1108,Z1108⟩,⟨(R Z1893 u33 33),(R (R Z6464 u21 21) u85 85),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2487 112),Z7151,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3351⟩⟩,⟨⟨⟨Z300,Z3619,Z300,Z300⟩,⟨Z1375,Z5461,Z1375,Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6739 u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2865,Z7439,Z2865,Z2865⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3850,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z1514 u85 85),Z5865,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2255 48),(R Z6921 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3035,Z7605,Z3035,Z3035⟩⟩,⟨⟨Z777,Z4926,Z777,Z777⟩,⟨(R u96 Z1653 96),Z6166,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z7033 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3204,Z7708,Z3204,Z3204⟩⟩,⟨⟨Z1173,Z5192,Z1173,Z1173⟩,⟨Z1948,(R (R Z6485 u21 21) u85 85),Z1948,Z1948⟩,⟨Z2666,(R (R Z7295 u21 21) u85 85),Z2666,Z2666⟩,Z3399⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3663,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1399,Z5665,Z1399,Z1399⟩,⟨(R u74 Z2166 74),(R (R Z6801 u68 68) u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2933 113),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z632,Z3874,Z632,Z632⟩,⟨(R u96 Z1547 96),(R (R (R Z5981 u21 21) u68 68) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),Z2302,Z2302⟩,⟨Z3077,(R (R Z7635 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5062,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6304 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R Z7086 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3251,Z7784,Z3251,Z3251⟩⟩,⟨⟨(R u32 Z1210 32),Z5259,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1997,Z6576,Z1997,Z1997⟩,⟨(R u53 (R u49 Z2687 49) 53),(R (R Z7339 u21 21) u85 85),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z3716,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u32 Z1420 32),Z5727,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,(R (R (R Z6824 u21 21) u68 68) u85 85),Z2205,Z2205⟩,⟨Z2978,(R Z7538 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨(R u32 Z1581 32),(R Z6038 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,(R (R (R Z6976 u21 21) u70 70) u85 85),Z2328,Z2328⟩,⟨(R u53 Z3120 53),(R (R Z7660 u21 21) u85 85),(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨Z999,Z5100,Z999,Z999⟩,⟨Z1852,(R (R Z6402 u21 21) u85 85),Z1852,Z1852⟩,⟨(R u48 Z2468 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3317,Z7836,Z3317,Z3317⟩⟩,⟨⟨Z1255,Z5293,Z1255,Z1255⟩,⟨Z2020,Z6619,Z2020,Z2020⟩,⟨Z2774,Z7386,Z2774,Z2774⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z3575,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u74 Z1336 74),Z5414,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2058 112),(R (R Z6720 u68 68) u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2821,(R (R Z7425 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3823,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1479,Z5787,Z1479,Z1479⟩,⟨Z2236,(R Z6871 u68 68),Z2236,Z2236⟩,⟨Z3006,(R (R Z7572 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z749,Z4854,Z749,Z749⟩,⟨(R u32 Z1640 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),(R Z7009 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3166,(R (R Z7680 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5147,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6468 u21 21) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2550 113),Z7159,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩⟩,⟨⟨⟨Z310,Z3635,Z310,Z310⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨Z2121,(R Z6743 u68 68),Z2121,Z2121⟩,⟨Z2870,Z7471,Z2870,Z2870⟩⟩,⟨⟨Z590,Z3856,Z590,Z590⟩,⟨(R Z1518 u85 85),Z5872,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2269 112),(R Z6926 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3044,Z7618,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5001,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),(R (R Z6248 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z7057,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3210,Z7719,Z3210,Z3210⟩⟩,⟨⟨Z1191,Z5213,Z1191,Z1191⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R Z6490 u21 21) u85 85),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2670,(R Z7318 u82 82),Z2670,Z2670⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3677,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1403,Z5680,Z1403,Z1403⟩,⟨(R u74 Z2178 74),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2939 113),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z639 u9 9),Z3878,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1558 96),(R Z5994 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2311,(R Z6962 u70 70),Z2311,Z2311⟩,⟨Z3098,(R (R Z7639 u21 21) u85 85),Z3098,Z3098⟩⟩,⟨⟨Z967,Z5066,Z967,Z967⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6344,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2434 112),(R Z7093 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3260,Z7791,Z3260,Z3260⟩⟩,⟨⟨(R u32 Z1218 32),Z5263,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6581,Z2004,Z2004⟩,⟨(R u53 (R Z2705 u21 21) 53),Z7345,(R u53 (R Z2705 u21 21) 53),(R u53 (R Z2705 u21 21) 53)⟩,Z3460⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z3735,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1430 32),Z5744,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2212,(R (R (R Z6828 u21 21) u68 68) u85 85),Z2212,Z2212⟩,⟨Z2985,(R Z7544 u82 82),Z2985,Z2985⟩⟩,⟨⟨(R Z694 u10 10),Z4758,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1601 96),(R (R (R Z6053 u21 21) u70 70) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,(R (R (R Z6980 u21 21) u70 70) u85 85),Z2332,Z2332⟩,⟨Z3134,(R (R Z7664 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z1014,Z5110,Z1014,Z1014⟩,⟨(R (R Z1868 u68 68) u98 98),Z6428,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u112 Z2474 112),(R (R Z7116 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3321,Z7844,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5305,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2024,Z6640,Z2024,Z2024⟩,⟨Z2778,Z7394,Z2778,Z2778⟩,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3536,Z160,Z160⟩,⟨(R (R Z1304 u73 73) u81 81),Z5335,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2029,Z6670,Z2029,Z2029⟩,⟨(R Z2784 u117 117),(R Z7402 u82 82),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R u74 Z501 74),Z3760,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z5757,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,(R Z6848 u68 68),Z2224,Z2224⟩,⟨Z2990,(R Z7558 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R Z721 u70 70),Z4773,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1606 96),(R Z6066 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,(R Z6986 u70 70),Z2340,Z2340⟩,⟨Z3143,(R (R Z7669 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R Z1037 u82 82),Z5133,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1875,(R (R Z6457 u21 21) u85 85),Z1875,Z1875⟩,⟨(R u112 Z2479 112),Z7127,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3328,Z7850,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z257,Z3595,Z257,Z257⟩,⟨(R Z1355 u82 82),Z5453,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u112 Z2070 112),(R (R Z6727 u68 68) u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7430 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z545,Z3830,Z545,Z545⟩,⟨Z1499,Z5837,Z1499,Z1499⟩,⟨Z2241,(R Z6883 u68 68),Z2241,Z2241⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7577 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z767,Z4902,Z767,Z767⟩,⟨(R u96 Z1646 96),Z6146,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R Z7016 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3180,(R (R Z7685 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z1154,Z5173,Z1154,Z1154⟩,⟨(R u34 Z1929 34),(R (R Z6476 u21 21) u85 85),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2646,Z7164,Z2646,Z2646⟩,Z3384⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3644,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1389,Z5597,Z1389,Z1389⟩,⟨Z2136,(R Z6770 u68 68),Z2136,Z2136⟩,⟨Z2891,(R Z7495 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨(R u32 Z1530 32),Z5951,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R (R Z6932 u70 70) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3051 u115 115),Z7625,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z894,Z5055,Z894,Z894⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6274,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2407 48),Z7066,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3228,Z7732,Z3228,Z3228⟩⟩,⟨⟨(R Z1197 u85 85),Z5242,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1987,Z6505,Z1987,Z1987⟩,⟨(R Z2675 u115 115),Z7331,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3436⟩⟩,⟨⟨⟨Z360,Z3699,Z360,Z360⟩,⟨Z1409,Z5707,Z1409,Z1409⟩,⟨Z2192,(R Z6816 u68 68),Z2192,Z2192⟩,⟨Z2962,(R Z7521 u82 82),Z2962,Z2962⟩⟩,⟨⟨Z648,Z3883,Z648,Z648⟩,⟨(R u32 Z1574 32),(R Z6008 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,(R Z6968 u70 70),Z2316,Z2316⟩,⟨Z3105,(R (R Z7653 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z989,Z5071,Z989,Z989⟩,⟨(R u34 Z1821 34),(R Z6366 u82 82),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u48 Z2457 48),Z7104,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7805,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u96 Z1236 96),Z5272,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2013,Z6592,Z2013,Z2013⟩,⟨(R u53 Z2744 53),Z7365,(R u53 Z2744 53),(R u53 Z2744 53)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3555,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1309,Z5368,Z1309,Z1309⟩,⟨(R u48 Z2039 48),Z6686,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2790 53),(R Z7406 u82 82),(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨(R u74 (R u66 Z505 66) 74),Z3764,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1456 96),Z5770,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,(R Z6854 u68 68),Z2228,Z2228⟩,⟨Z2994,(R Z7564 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z737,Z4785,Z737,Z737⟩,⟨(R u32 Z1628 32),(R Z6089 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,(R Z6991 u70 70),Z2344,Z2344⟩,⟨(R Z3155 u117 117),(R (R Z7673 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5140,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u53 Z1885 53),(R (R Z6461 u21 21) u85 85),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u112 Z2483 112),Z7147,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3337⟩⟩,⟨⟨⟨Z267,Z3616,Z267,Z267⟩,⟨Z1371,Z5458,Z1371,Z1371⟩,⟨Z2083,(R (R Z6734 u68 68) u82 82),Z2083,Z2083⟩,⟨Z2840,Z7435,Z2840,Z2840⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3847,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1508,Z5859,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R Z6898 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3029,Z7587,Z3029,Z3029⟩⟩,⟨⟨Z773,Z4912,Z773,Z773⟩,⟨(R u96 Z1650 96),Z6162,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z7028 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3189,Z7702,Z3189,Z3189⟩⟩,⟨⟨Z1167,Z5185,Z1167,Z1167⟩,⟨(R u34 Z1936 34),(R (R Z6481 u21 21) u85 85),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7169,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3394⟩⟩,⟨⟨⟨Z335,Z3656,Z335,Z335⟩,⟨Z1396,Z5652,Z1396,Z1396⟩,⟨(R u34 Z2150 34),(R Z6786 u68 68),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u113 Z2927 113),(R (R (R Z7501 u21 21) u82 82) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z626,Z3866,Z626,Z626⟩,⟨(R u32 Z1534 32),(R Z5968 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R Z6943 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3056,Z7631,Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5059,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6290,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3234,Z7774,Z3234,Z3234⟩⟩,⟨⟨(R u32 Z1203 32),Z5252,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z6528,Z1993,Z1993⟩,⟨(R Z2679 u115 115),(R (R Z7336 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3445⟩⟩,⟨⟨⟨Z378,Z3706,Z378,Z378⟩,⟨(R u32 Z1414 32),Z5715,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2202,(R (R (R Z6821 u21 21) u68 68) u85 85),Z2202,Z2202⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7534 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4734,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1578 32),(R Z6022 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2320,(R (R (R Z6973 u21 21) u70 70) u85 85),Z2320,Z2320⟩,⟨(R u53 Z3114 53),(R (R Z7657 u21 21) u85 85),(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z993,Z5091,Z993,Z993⟩,⟨(R u34 Z1834 34),(R Z6392 u82 82),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u48 Z2465 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7812,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u96 Z1244 96),Z5287,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2017,Z6606,Z2017,Z2017⟩,⟨Z2754,Z7374,Z2754,Z2754⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3561,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1325,Z5381,Z1325,Z1325⟩,⟨(R u48 Z2047 48),(R (R Z6715 u68 68) u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2797,Z7416,Z2797,Z2797⟩⟩,⟨⟨Z519,Z3799,Z519,Z519⟩,⟨Z1472,Z5778,Z1472,Z1472⟩,⟨Z2232,(R Z6861 u68 68),Z2232,Z2232⟩,⟨Z2998,(R (R Z7569 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z746,Z4803,Z746,Z746⟩,⟨(R u32 Z1633 32),(R Z6096 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R Z7004 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3163,(R (R Z7677 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z1112,Z5144,Z1112,Z1112⟩,⟨Z1899,(R (R Z6465 u21 21) u85 85),Z1899,Z1899⟩,⟨(R u113 Z2508 113),Z7152,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩⟩,⟨⟨⟨Z303,Z3620,Z303,Z303⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6740 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2866,Z7441,Z2866,Z2866⟩⟩,⟨⟨Z565,Z3852,Z565,Z565⟩,⟨Z1515,Z5868,Z1515,Z1515⟩,⟨(R u48 Z2259 48),(R Z6923 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3037,Z7606,Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4932,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z7034 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3206,Z7709,Z3206,Z3206⟩⟩,⟨⟨Z1180,Z5197,Z1180,Z1180⟩,⟨Z1953,(R (R Z6486 u21 21) u85 85),Z1953,Z1953⟩,⟨Z2667,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2667,Z2667⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3670,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1400,Z5669,Z1400,Z1400⟩,⟨Z2168,(R (R Z6802 u68 68) u82 82),Z2168,Z2168⟩,⟨(R u113 Z2934 113),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,⟨(R u96 Z1548 96),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,(R (R Z6956 u70 70) u82 82),Z2305,Z2305⟩,⟨Z3078,(R (R Z7636 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5063,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z6308,Z1796,Z1796⟩,⟨(R u112 Z2431 112),(R Z7089 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3252,Z7785,Z3252,Z3252⟩⟩,⟨⟨(R u32 Z1212 32),Z5260,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1998,Z6578,Z1998,Z1998⟩,⟨(R u53 (R u49 Z2692 49) 53),(R (R Z7340 u21 21) u85 85),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3454⟩⟩,⟨⟨⟨(R Z403 u70 70),Z3719,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1424 32),Z5733,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,(R (R (R Z6825 u21 21) u68 68) u85 85),Z2208,Z2208⟩,⟨Z2979,(R Z7539 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z679,Z4752,Z679,Z679⟩,⟨(R u32 Z1582 32),(R Z6044 u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,(R (R (R Z6977 u21 21) u70 70) u85 85),Z2329,Z2329⟩,⟨Z3121,(R (R Z7661 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z1002,Z5103,Z1002,Z1002⟩,⟨(R Z1865 u98 98),(R (R Z6404 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u48 Z2471 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,Z7838,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5298,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2021,Z6621,Z2021,Z2021⟩,⟨Z2775,Z7387,Z2775,Z2775⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨Z249,Z3578,Z249,Z249⟩,⟨Z1337,Z5416,Z1337,Z1337⟩,⟨(R u112 Z2061 112),(R (R Z6722 u68 68) u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2822,(R (R Z7426 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3826,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1482,Z5788,Z1482,Z1482⟩,⟨Z2237,(R Z6872 u68 68),Z2237,Z2237⟩,⟨Z3009,(R (R Z7573 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z761,Z4858,Z761,Z761⟩,⟨(R u32 Z1642 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z7010 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3167,(R (R Z7681 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5148,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6469 u21 21) u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2553 113),Z7160,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3372⟩⟩,⟨⟨⟨Z314,Z3637,Z314,Z314⟩,⟨Z1382,Z5525,Z1382,Z1382⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6744 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2872,Z7484,Z2872,Z2872⟩⟩,⟨⟨(R Z591 u10 10),Z3857,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),(R Z5879 u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),(R Z6928 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3046 u115 115),Z7619,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5007,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z6260,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z7059,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3211,Z7722,Z3211,Z3211⟩⟩,⟨⟨Z1192,Z5217,Z1192,Z1192⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z6491 u21 21) u85 85),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2671,(R Z7319 u82 82),Z2671,Z2671⟩,Z3430⟩⟩,⟨⟨⟨Z353,Z3679,Z353,Z353⟩,⟨Z1404,Z5689,Z1404,Z1404⟩,⟨(R u74 Z2181 74),(R Z6807 u68 68),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2942,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2942,Z2942⟩⟩,⟨⟨(R Z640 u9 9),Z3879,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1559 96),(R Z5996 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,(R Z6963 u70 70),Z2312,Z2312⟩,⟨Z3099,(R (R Z7640 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5067,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6353 u21 21) u82 82) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),(R Z7094 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3261,Z7792,Z3261,Z3261⟩⟩,⟨⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z6583,Z2006,Z2006⟩,⟨Z2734,Z7351,Z2734,Z2734⟩,Z3462⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3739,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1432 32),Z5745,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R Z6830 u68 68),Z2217,Z2217⟩,⟨Z2986,(R Z7545 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R Z697 u10 10),Z4760,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1602 96),(R (R (R Z6054 u21 21) u70 70) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,(R (R (R Z6981 u21 21) u70 70) u85 85),Z2333,Z2333⟩,⟨Z3135,(R (R Z7665 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z1015,Z5116,Z1015,Z1015⟩,⟨(R Z1869 u68 68),Z6446,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2475 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3323,Z7846,Z3323,Z3323⟩⟩,⟨⟨Z1281,Z5306,Z1281,Z1281⟩,⟨Z2025,Z6648,Z2025,Z2025⟩,⟨Z2780,Z7395,Z2780,Z2780⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39087 ok39087)
