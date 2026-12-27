import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 9298140892434703007788) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1062924286098178056) (lf 14027448519) (lf 14027448519)) (node (lf 139654084772014) (lf 1099008059235991578) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 1812045835) (lf 7526983229984559317008) (lf 1812045835) (lf 1812045835)) (node (lf 105015642742935) (lf 9298276025712291807322) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 7453232280287582666764) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950812216) (lf 111063828348996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674566190327676371080) (lf 8855148809891132719132) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 516153) (lf 141297310711830) (lf 516153) (lf 516153)) (node (lf 1126021967399051466) (lf 134149948997646) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3318163) (lf 1107994367903989830) (lf 3318163) (lf 3318163))) (node (node (lf 6241361947) (lf 7527046288075924013086) (lf 6241361947) (lf 6241361947)) (node (lf 110514274869385) (lf 17248911468) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 8707745990788493377558) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 3288719377) (lf 9150539922645040398388) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 134149546344456) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 16778215460) (lf 16846348531) (lf 16846348531))) (node (node (lf 81000834017453136196747268) (lf 9372026932528314974224) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416524441) (lf 725157614459142152) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 7748515293456293724172) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578791611) (lf 129755928952906) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1237015) (lf 9371720694350722990108) (lf 1237015) (lf 1237015)) (node (lf 2105533) (lf 10804822042) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 945833994053369870) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 1126035154961088616) (lf 3326221) (lf 3326221))) (node (node (lf 52231030431767) (lf 9371765731446508404766) (lf 52231030431767) (lf 52231030431767)) (node (lf 1486237360290619402) (lf 945866983227408458) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8121032745) (lf 1062931982680129558) (lf 8121032745) (lf 8121032745)) (lf 3342663))) (node (node (node (lf 2617434119) (lf 981891931620196380) (lf 2617434119) (lf 2617434119)) (node (lf 16174686377) (lf 9371864826031473524794) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 7748542312855034740744) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134706483601589) (lf 1098989367538040868) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 17043571204103) (lf 6641584554839210524696) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389107765) (lf 88520081571852) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 7453160223793056235534) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 135256305746036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118208171548823) (lf 7600896313666168111132) (lf 118208171548823) (lf 118208171548823)) (node (lf 1459212463857246212) (lf 135250735710234) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070879) (lf 1062931982679490582) (lf 14967070879) (lf 14967070879)) (lf 3408153)) (node (node (lf 1319071) (lf 8043708244528061857822) (lf 1319071) (lf 1319071)) (node (lf 44535388872717) (lf 1157562559697469558) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 945847186716147738) (lf 68726792233005) (lf 68726792233005)) (lf 3457359))) (node (node (node (lf 92918464454789) (lf 1144030866671910996) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852236853) (lf 9372081006510169096264) (lf 7852236853) (lf 7852236853)) (node (lf 5973385285) (lf 6124994649384040972300) (lf 5973385285) (lf 5973385285)) (node (lf 8523817079) (lf 134151559610406) (lf 8523817079) (lf 8523817079))) (node (node (lf 927837190414786698) (lf 9371846792941266337816) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228309039) (lf 10805690382) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 78072305188878) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783935) (lf 9224317900536851087428) (lf 17114783935) (lf 17114783935))) (node (node (lf 7969822190145161576584) (lf 7896161312436369653788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 47834057990151) (lf 1157533967026012198) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827033) (lf 7748380190965030502422) (lf 1827033) (lf 1827033)) (lf 3178789)) (node (node (lf 57727112241189) (lf 7379535391378320605224) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 7748308125674411048968) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 1062957271447273498) (lf 139104127590573) (lf 139104127590573)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 129754184654988) (lf 9372080991117006307372) (lf 129754184654988) (lf 129754184654988)) (node (lf 113813078204559) (lf 7231871349203642138632) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 909818389160312868) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 9371720687753653223440) (lf 5033385995) (lf 5033385995)) (node (lf 8120639543) (lf 9372063014101892137072) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 9002758782482003574796) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315055288) (lf 134153572876356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237139) (lf 6641584557038233780252) (lf 1237139) (lf 1237139)) (node (lf 499761) (lf 17248206870) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 8707745986390446866446) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 9002956974950468698186) (lf 3449251) (lf 3449251))) (node (node (lf 120958896832669) (lf 9297933719155262193694) (lf 120958896832669) (lf 120958896832669)) (node (lf 7969930299079227113608) (lf 17248993398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 8707754997987748134934) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 7583703085) (lf 7896107283534492270646) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 7748515291257270468616) (lf 14027448525) (lf 14027448525)) (node (lf 2056435) (lf 107759119400996) (lf 2056435) (lf 2056435))) (node (node (lf 112709673787525) (lf 6715317487938654404632) (lf 112709673787525) (lf 112709673787525)) (node (lf 67624059232283) (lf 747686057956655112) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 891789699013197836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501134010) (lf 14093713490) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 47830433718279) (lf 8043564128240474112028) (lf 47830433718279) (lf 47830433718279)) (node (lf 2105521) (lf 1318938) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 1062927584633618446) (lf 14832738461) (lf 14832738461)) (lf 3408145)) (node (node (lf 86441664369572614550798350) (lf 7822257243650597011486) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 120410282221707) (lf 1098989370558283850) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129453998121) (lf 9224480004834669281302) (lf 62129453998121) (lf 62129453998121)) (lf 3490121))) (node (node (node (lf 13745036271623) (lf 954870333990141982) (lf 13745036271623) (lf 13745036271623)) (node (lf 16308953269) (lf 9150566947541339553850) (lf 16308953269) (lf 16308953269)) (node (lf 120410953392339) (lf 8707809033486695284744) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 1062964968028782628) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 43432789794823) (lf 7527046284777389129752) (lf 43432789794823) (lf 43432789794823)) (node (lf 12685107381) (lf 17248124940) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 747675606019424270) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 7748524331441874059332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 819742003801809042) (lf 8855274910680699322396) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 117111478853765) (lf 1318948) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 10066624534) (lf 17114587343) (lf 17114587343)) (lf 3522841)) (node (node (lf 29140078370853) (lf 8043744273325080887326) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947084) (lf 7231754255613330292744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 13288128538) (lf 132507057873101) (lf 132507057873101)) (lf 3277139))) (node (node (node (lf 110512261111941) (lf 5756068777307456864272) (lf 110512261111941) (lf 110512261111941)) (node (lf 134153036562613) (lf 9372026965513663807564) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311307530437) (lf 747674506507796492) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 7453367402570055188518) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9346855575561) (lf 6198817663272125448220) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341855) (lf 891801246435426318) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 7453232281387094294542) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 7748542346939895201862) (lf 1056893) (lf 1056893))) (node (node (lf 50029859676187) (lf 8855419025868775440412) (lf 50029859676187) (lf 50029859676187)) (node (lf 963883583378350274) (lf 1157562554328760358) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810649) (lf 107762206408726) (lf 1810649) (lf 1810649)) (lf 3326245)) (node (node (lf 89464347826477860678565896) (lf 7822320299542938452008) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8117504253868195217548) (lf 882780298318921736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 945864778902454298) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9371927869829187059758) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 8707610875103090622472) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177937) (lf 13153894436) (lf 16175177937) (lf 16175177937))) (node (node (lf 111060205011083) (lf 8043618164838932889616) (lf 111060205011083) (lf 111060205011083)) (node (lf 8120639529) (lf 88520216551438) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 108861046964236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 115462009143366) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3557007385) (lf 9371702679952213475356) (lf 3557007385) (lf 3557007385)) (node (lf 1564861) (lf 88520753217558) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 8707754993589701623822) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 1126010965705162826) (lf 3383707) (lf 3383707))) (node (node (lf 17044242358287) (lf 9297942726354516951070) (lf 17044242358287) (lf 17044242358287)) (node (lf 972891882211803272) (lf 909834887673495620) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 860231) (lf 8707773012386257649686) (lf 860231) (lf 860231)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 900827138058944536) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 9371900852629469298742) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9076680864566774104072) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 945864778902454308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6346382602072256233604) (lf 7895909108658213191704) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16845889723) (lf 945844441561317384) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061472918) (lf 7748542315054057996300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372076526007534436538) (lf 137453047332946) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 47832447049751) (lf 6863008536317934354460) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630403) (lf 141300532297754) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 82465788215318) (lf 6376087583) (lf 6376087583)) (lf 3522833)) (node (node (lf 999903581619609750) (lf 9150422816960100646942) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8043708269824413548682) (lf 141303082745960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 111055640756250) (lf 15906726091) (lf 15906726091)) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 963877534318641198) (lf 13745036271621) (lf 13745036271621)) (node (lf 133053390700724) (lf 9372026955618059157562) (lf 133053390700724) (lf 133053390700724)) (node (lf 8929206034056162730178) (lf 6124958620587021942796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664330421) (lf 135247849914404) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938927759) (lf 9371765728147973521432) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058205) (lf 1098966829160628236) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 1062927584632979470) (lf 14564368537) (lf 14564368537)) (node (lf 9445872510601273245884) (lf 909834883848290372) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 963870386419851410) (lf 7822320292945868685340) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8412670172896167502018) (lf 111061479538724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778329) (lf 945838390623109142) (lf 778329) (lf 778329)) (lf 3375389)) (node (node (lf 1368103) (lf 9371927861033094037534) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 7748272096877392019464) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 15838576666) (lf 130307900154029) (lf 130307900154029)) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 6862891436130552741904) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639143) (lf 9372081009808703979598) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206597) (lf 9395535884) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 9076689888258703278118) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 44533509398537) (lf 6715326497336932417564) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325179) (lf 945833995731091470) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 9076545759876487626766) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 9224281872839343685702) (lf 2105597) (lf 2105597))) (node (node (lf 50029859659787) (lf 9372026939125384740892) (lf 50029859659787) (lf 50029859659787)) (node (lf 1646665) (lf 17248600134) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 10067181590) (lf 1777873) (lf 1777873)) (lf 3457325)) (node (node (lf 101166882300070) (lf 9371927866530652176424) (lf 101166882300070) (lf 101166882300070)) (node (lf 52232104534087) (lf 1062924286098096136) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114734799) (lf 945866977925742618) (lf 17114734799) (lf 17114734799)) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 11745419407) (lf 9371765743541136310324) (lf 11745419407) (lf 11745419407)) (node (lf 7583965263) (lf 111059801817096) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 852004) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143965709) (lf 9150485859658302554128) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 141303619682337) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 135249326424076) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 135253218738246) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 5704687645) (lf 7822194192156302082076) (lf 5704687645) (lf 5704687645)) (node (lf 2105535) (lf 1157559254720086038) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 909805197034340366) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 1108000964973756498) (lf 3326217) (lf 3326217))) (node (node (lf 52228882915343) (lf 8043591150937750011934) (lf 52228882915343) (lf 52228882915343)) (node (lf 1486237360290627659) (lf 1126007669787672644) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 581671) (lf 8707809041183276679190) (lf 581671) (lf 581671)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 878304192388087836) (lf 4764803079) (lf 4764803079)) (node (lf 11879686313) (lf 9372080996614564446262) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 8707754990291166740488) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 1107994367903711268) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7527046286980775231620) (lf 6862900447727854010392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094124061) (lf 725157614727577612) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 9076861010750892507148) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 16778215528) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10256777044239291965446) (lf 8043600157037493141532) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 46734412161093) (lf 10805379098) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 891795194289274902) (lf 8523603999) (lf 8523603999)) (lf 3326229)) (node (node (lf 270367) (lf 7822338308443889827870) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 141303753916520) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 137447141048346) (lf 1941613) (lf 1941613)) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 981891933633462330) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 9371864833728054919240) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7453124193896525578252) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 111061815083046) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113811198697611) (lf 7896107267041817853976) (lf 113811198697611) (lf 113811198697611)) (node (lf 4228341815) (lf 88520215707662) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 9529753614) (lf 1794139) (lf 1794139)) (node (lf 14093889002893308837950) (lf 945863680867319876) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 84628054252200188107210760) (lf 8043699236229295472668) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8412670172895966150788) (lf 134151224066084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 91269531746326) (lf 1056857) (lf 1056857)) (lf 3490077)) (node (node (lf 12215189671) (lf 7379508369780556333096) (lf 12215189671) (lf 12215189671)) (node (lf 130306960629963) (lf 82472499068936) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091597) (lf 891820483057057818) (lf 139104396091597) (lf 139104396091597)) (lf 3408225))) (node (node (node (lf 900812294652502148) (lf 9371648630159615164432) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819292311) (lf 9372081014206750490710) (lf 12819292311) (lf 12819292311)) (node (lf 1098997070630109380) (lf 1098955282677268492) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050111280234678) (lf 8707809049979369701414) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 82209907429036952849055752) (lf 7600770212876601507868) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226783) (lf 1098966829294845966) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 111060204470286) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 9076743949046417866822) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426501148682) (lf 7379454321087469649950) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 57729259970569) (lf 17248698450) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 137449020801046) (lf 1712289) (lf 1712289)) (lf 3506479)) (node (node (lf 26941055082509) (lf 7527109346167288709164) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322848423588720590862) (lf 891787497707962376) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114685615) (lf 1098993765584617498) (lf 17114685615) (lf 17114685615)) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 130304812884109) (lf 9371927868729675431980) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 1098953083654012936) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957100495022) (lf 11140382756) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 5033271307) (lf 8043492064049366286352) (lf 5033271307) (lf 5033271307)) (node (lf 135801968320663) (lf 9372063002007264231514) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907539) (lf 7748380185467472363532) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445145505848) (lf 115461874925636) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850316) (lf 9150296715071022415900) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 516145) (lf 88520752660502) (lf 516145) (lf 516145)) (node (lf 1126020867820241098) (lf 135249460641806) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326211) (lf 9224480031222948347974) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 7822194193255813709854) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614601) (lf 16375881844) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 7453376400973216923670) (lf 1990891) (lf 1990891)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 9372026952319524274228) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 135249057988616) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 891820483057057828) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743115) (lf 9372062961325334003728) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 725162012505718792) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 882782499758440460) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578660539) (lf 134153975529546) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044108140551) (lf 6862972507520915324956) (lf 17044108140551) (lf 17044108140551)) (node (lf 1515681) (lf 8657338394) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 8707809036785230168078) (lf 14832804045) (lf 14832804045)) (lf 3211535)) (node (node (lf 86440483642843358226989070) (lf 7379535385880762466334) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 120410416455883) (lf 111061479784522) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047028777) (lf 1098960780235964438) (lf 7047028777) (lf 7047028777)) (lf 3375433))) (node (node (node (lf 4764917767) (lf 1144021518205829148) (lf 4764917767) (lf 4764917767)) (node (lf 16174686353) (lf 8043735281518988918842) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 909801898499457032) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 1107996566926999588) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603766799) (lf 6715371531134182948888) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 141296639705100) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 675618016410648590) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 137455329034356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118209782161559) (lf 7822257242551085383708) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111747322053) (lf 141303753916442) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 1098960780235325462) (lf 14967038159) (lf 14967038159)) (lf 3424537)) (node (node (lf 1319069) (lf 9298086841542593069086) (lf 1319069) (lf 1319069)) (node (lf 51132458639373) (lf 630578717038575624) (lf 51132458639373) (lf 51132458639373)) (node (lf 1639378441600868396) (lf 1062940778772611098) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3162451))) (node (node (node (lf 110510650499205) (lf 981902379597906006) (lf 110510650499205) (lf 110510650499205)) (node (lf 7852171301) (lf 9298113888429124780108) (lf 7852171301) (lf 7852171301)) (node (lf 64327672045637) (lf 82472767504396) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440148023) (lf 135251071254566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354318991) (lf 8043735262827291246616) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228309023) (lf 17248141326) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 1098956382188896270) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099733975230) (lf 1107993268392362052) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878685320454280) (lf 8043735265026314502172) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 5839052807) (lf 91270270484518) (lf 5839052807) (lf 5839052807)) (node (lf 1827025) (lf 747680008495218710) (lf 1827025) (lf 1827025)) (lf 3227941)) (node (node (lf 26940786663433) (lf 8043618178033072422952) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 675614717875765256) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1098986069003108378) (lf 130307497500845) (lf 130307497500845)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 1062952877965025420) (lf 7379508373079091216430) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972619) (lf 7305658325498614562824) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161132188794928) (lf 945847186716147748) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9597722763) (lf 7379508356586416799760) (lf 9597722763) (lf 9597722763)) (node (lf 3825639449) (lf 9372081028500401651824) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 9076545758776975998988) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180837560) (lf 135253084520516) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161207443) (lf 6862945485923151052828) (lf 14161207443) (lf 14161207443)) (node (lf 466993) (lf 882794047717539862) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 7453376396575170412558) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 1062960569982451786) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853224588) (lf 9371720695450234617886) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 936859236700815496) (lf 16778535034) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547845) (lf 9002902903167637831702) (lf 16443547845) (lf 16443547845)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 4630814725) (lf 4630814725)) (node (lf 3288670225) (lf 9371846809433940754486) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 882780300735184904) (lf 14027448521) (lf 14027448521)) (node (lf 1990867) (lf 1098986069003108388) (lf 1990867) (lf 1990867))) (node (node (lf 112711552868493) (lf 6862891440528599253016) (lf 112711552868493) (lf 112711552868493)) (node (lf 67624193450011) (lf 10805641224) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191327264458147414166) (lf 8707754992490189996044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501002938) (lf 129756465823826) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 47832447000599) (lf 9371729701549977747484) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105505) (lf 2105370) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 1098956382189453326) (lf 6376087639) (lf 6376087639)) (lf 3440913)) (node (node (lf 86441664369572614550765582) (lf 7896044219945569435678) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 129206375243915) (lf 1157562556744679498) (lf 129206375243915) (lf 129206375243915)) (node (lf 66527500509225) (lf 91262015537178) (lf 66527500509225) (lf 66527500509225)) (lf 3539273))) (node (node (node (lf 22541129293831) (lf 954870334661230632) (lf 22541129293831) (lf 22541129293831)) (node (lf 16308936851) (lf 9298140900131284402234) (lf 16308936851) (lf 16308936851)) (node (lf 118211795902611) (lf 9002956938666584981512) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641074869) (lf 1108000964973576228) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 81605370651179753903570950) (lf 7379508360984463310872) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685107373) (lf 88520082128908) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 9529671694) (lf 14564384921) (lf 14564384921)) (node (lf 139104664527037) (lf 891820485338775620) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 963857191877664914) (lf 9150422815860589019164) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 125908377247941) (lf 2105380) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 882787994900398102) (lf 14966972575) (lf 14966972575)) (lf 3195163)) (node (node (lf 1315075283132653572) (lf 8855419026968287068190) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 100344827939109294114897932) (lf 7748263089678137262088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 13556596762) (lf 132507057873069) (lf 132507057873069)) (lf 3293523))) (node (node (node (lf 92919001391241) (lf 7379382255796850196496) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 9395453964) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 7748515307749944885286) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 26939175854093) (lf 6346391615862070296604) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819325111) (lf 909815644944941070) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 7748380186566983991310) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 909835983359918150) (lf 1056889) (lf 1056889))) (node (node (lf 50029725442059) (lf 9150566931048665137180) (lf 50029725442059) (lf 50029725442059)) (node (lf 113263121064130) (lf 13154656324) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810641) (lf 108861718052886) (lf 1810641) (lf 1810641)) (lf 3457321)) (node (node (lf 97318121824393) (lf 9371846801737359360040) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898132620) (lf 891787497707880456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 108858631045146) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 11142112670088899641358) (lf 9372026949020989390894) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893165199) (lf 9076545756577952743432) (lf 13893165199) (lf 13893165199)) (node (lf 16175177905) (lf 13288128548) (lf 16175177905) (lf 16175177905))) (node (node (lf 1155085) (lf 7822320286348798918672) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 10805583898) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 111060070252556) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 13288407110) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 5704491033) (lf 6862963500321660567580) (lf 5704491033) (lf 5704491033)) (node (lf 1564857) (lf 141297311350806) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 9002902898769591320590) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 9224480033421971603530) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870935) (lf 6862999530218191224862) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663051) (lf 141300398358596) (lf 1663051) (lf 1663051)) (node (lf 860199) (lf 9002920917566147346454) (lf 860199) (lf 860199)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 963877532842246168) (lf 1006706695) (lf 1006706695)) (node (lf 11879702697) (lf 9371909859828724056118) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 7453376393276635529224) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 108858631045156) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7526974222789667537028) (lf 8043483061248158040088) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 137451705696443) (lf 88519813693448) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798001593970114710) (lf 909804097522712588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 15838576744) (lf 2072701) (lf 2072701))) (node (node (lf 10256632915856673923078) (lf 7379517370382741323804) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1663171) (lf 141300800765978) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 747680004065935382) (lf 8523604055) (lf 8523604055)) (lf 3178773)) (node (node (lf 999903581619609742) (lf 9297996769550045495326) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8634004080183119200394) (lf 134151224066152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056427) (lf 115454224138266) (lf 2056427) (lf 2056427)) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 954870335600754742) (lf 22541666230281) (lf 22541666230281)) (node (lf 133053122248850) (lf 9298276008120105762874) (lf 133053122248850) (lf 133053122248850)) (node (lf 8929188018558074372242) (lf 78074720927756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 1126035154961088548) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113811198713999) (lf 7379535382582227583000) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091061) (lf 1157559254048997388) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 1098956382188814350) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893577470014) (lf 9002920942854914785348) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1253401) (lf 8043681221830785957916) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 115459526115364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778321) (lf 82470351699990) (lf 778321) (lf 778321)) (lf 3391773)) (node (node (lf 30239724216359) (lf 9298239963929923944478) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849541) (lf 639585920856735752) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091621) (lf 16375513114) (lf 139104396091621) (lf 139104396091621)) (lf 3539287))) (node (node (node (lf 756688309946753156) (lf 7379400270195359711248) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16577405111) (lf 9372026969911710318676) (lf 16577405111) (lf 16577405111)) (node (lf 9003002018649834406084) (lf 891789696731217932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822294) (lf 9224263840848648126502) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 82208726765350394861289480) (lf 6862900449926877265948) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292335) (lf 88520216346638) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 9224119712466432475150) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 945864780378947654) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 9372062967922403770396) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259987013) (lf 13557309514) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 129752439291926) (lf 2105561) (lf 2105561)) (lf 3506477)) (node (node (lf 828759099802173576) (lf 9372026945722454507560) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 43435743043599) (lf 747672307484622856) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734767) (lf 111057654333466) (lf 17114734767) (lf 17114734767)) (lf 3506545)))) (node (node (node (node (lf 73733) (lf 3506557) (lf 73733) (lf 73733)) (node (lf 12819226767) (lf 8043618184630142189620) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 115457848393736) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 15838576676) (lf 16846332147) (lf 16846332147))) (node (node (lf 42334217707533) (lf 9298059812248247402512) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 137449759055994) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 137448349712396) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140443) (lf 137452242026566) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1243039678521868292) (lf 8043555121041219354652) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 1548473) (lf 1157560354231730198) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 8707773007988211138574) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 9003074072938827055186) (lf 3178765) (lf 3178765))) (node (node (lf 52231030431771) (lf 6863008537417445982238) (lf 52231030431771) (lf 52231030431771)) (node (lf 12175256455500821782538) (lf 909835987185123398) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121098345) (lf 9002956946363166375958) (lf 8121098345) (lf 8121098345)) (lf 3342661))) (node (node (node (lf 1543626759) (lf 900827138327379996) (lf 1543626759) (lf 1543626759)) (node (lf 11879686289) (lf 8043681238323460374586) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 9002902895471056437256) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 945866977925742628) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7527046286980976582788) (lf 7379409281792660979736) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107771) (lf 725162012774154252) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 675618011847245838) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019261) (lf 134156257230956) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 100615582834835) (lf 9371765730346996776988) (lf 100615582834835) (lf 100615582834835)) (node (lf 1459212463857270853) (lf 17247830042) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 909809593067192342) (lf 14967070935) (lf 14967070935)) (lf 3211543)) (node (node (lf 270365) (lf 8043699237328807100446) (lf 270365) (lf 270365)) (node (lf 59928551710789) (lf 141304022384744) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 11140382746) (lf 68727060930637) (lf 68727060930637)) (lf 3457357))) (node (node (node (lf 79790579942186610048679940) (lf 927851487487967304) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825639461) (lf 9298140907827865796680) (lf 3825639461) (lf 3825639461)) (node (lf 64327135158341) (lf 7748272099076415275020) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 115459861659686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113811198828687) (lf 8043681219631762702360) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341807) (lf 141296773840910) (lf 4228341807) (lf 4228341807)) (node (lf 51133398212635) (lf 891790796242845710) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114816759) (lf 8707809066472044118084) (lf 17114816759) (lf 17114816759))) (node (node (lf 828750302635278472) (lf 9298077833243826683932) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1630279) (lf 11141390374) (lf 1630279) (lf 1630279)) (node (lf 1056849) (lf 7231871356900223533078) (lf 1056849) (lf 1056849)) (lf 3359007)) (node (node (lf 12215238823) (lf 7822230227550390878248) (lf 12215238823) (lf 12215238823)) (node (lf 121509793849485) (lf 7231799291609604079624) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091565) (lf 909834881834975258) (lf 139104396091565) (lf 139104396091565)) (lf 3440993))) (node (node (node (lf 900812294652559497) (lf 6346391609265000529936) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12282290327) (lf 9150666044325327929434) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269653364932) (lf 91268860657676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440393833) (lf 9002956955159259398182) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 7822131141761518780444) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325167) (lf 1157559254183215118) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 115458251046926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 9224317901636362715206) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 7895963155152276619294) (lf 1286173) (lf 1286173)) (node (lf 99135754527527676485861384) (lf 1319016) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 7305793441184017317910) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522863)) (node (node (lf 59926403915789) (lf 8043618180232095678508) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 909801896485879816) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772278959) (lf 1126015363751493658) (lf 15772278959) (lf 15772278959)) (lf 3309941))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 103365905588364) (lf 9372026947921477763116) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609439695047) (lf 1107960283042971656) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654084542638) (lf 882796790993436708) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1812062219) (lf 9297870661063897497616) (lf 1812062219) (lf 1812062219)) (node (lf 9076653869361651826838) (lf 9372081016405773746266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470487) (lf 747674510937079820) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955257345633878072) (lf 13154189380) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850312) (lf 9297870667660967264284) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1056831) (lf 747686058896179222) (lf 1056831) (lf 1056831)) (node (lf 1126021967331868874) (lf 137448483930126) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 945866979402203210) (lf 3350935) (lf 3350935))) (node (node (lf 103364831715468) (lf 8043555122140730982430) (lf 103364831715468) (lf 103364831715468)) (node (lf 119310502125705) (lf 17248977012) (lf 119310502125705) (lf 119310502125705)) (node (lf 133056612303042) (lf 7748524306153106620438) (lf 133056612303042) (lf 133056612303042)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 9372080995515052818484) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 137448081276936) (lf 5436416017) (lf 5436416017)) (node (lf 2023667) (lf 909834881834975268) (lf 2023667) (lf 2023667))) (node (node (lf 112709673787531) (lf 9372080975723843518480) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622809) (lf 88519813054472) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 7453376395475658784780) (lf 122609976533143) (lf 122609976533143)) (node (lf 138004481663163) (lf 135253487173706) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 30238650343447) (lf 7379481341585722294300) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105529) (lf 91270269943834) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 9002956941965119864846) (lf 14832803997) (lf 14832803997)) (lf 3244303)) (node (node (lf 86441664234464075638292494) (lf 7527109338470707314718) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 113813212455051) (lf 141300801011786) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 1107967979624923158) (lf 66528037642313) (lf 66528037642313)) (lf 3424585))) (node (node (node (lf 4765048839) (lf 878304192522305566) (lf 4765048839) (lf 4765048839)) (node (lf 12550856885) (lf 8043744288718243676218) (lf 12550856885) (lf 12550856885)) (node (lf 185823505580115) (lf 9076707886164538376200) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 1126010965704917028) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43432789811215) (lf 7379454317788934766616) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 747686058225090572) (lf 8389107757) (lf 8389107757)) (node (lf 14564384981) (lf 8707538820807587446798) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792886373586534460) (lf 137455463252086) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100615985488019) (lf 7896044218846057807900) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907840344261) (lf 141304022384666) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 1107967979624284182) (lf 17114587351) (lf 17114587351)) (lf 3473689)) (node (node (lf 1319065) (lf 7896161313535881281566) (lf 1319065) (lf 1319065)) (node (lf 59928551661581) (lf 6124949611188743929864) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329504812) (lf 1098969576328445978) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3195219))) (node (node (node (lf 92919001325701) (lf 1144046259834699888) (lf 92919001325701) (lf 92919001325701)) (node (lf 16443187381) (lf 9298140910026889052236) (lf 16443187381) (lf 16443187381)) (node (lf 6241820741) (lf 675616916899020812) (lf 6241820741) (lf 6241820741)) (node (lf 140204444672243) (lf 137450094542886) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 927837191354310794) (lf 9372026936926361485336) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228243487) (lf 882794047180668942) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 91268994875406) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 1126007667170279492) (lf 2105473) (lf 2105473))) (node (node (lf 17044376608779) (lf 9298113862040845713436) (lf 17044376608779) (lf 17044376608779)) (node (lf 12027664488512367419398) (lf 1157559255793827878) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105567) (lf 8707610882799672016918) (lf 2105567) (lf 2105567)) (lf 3260709)) (node (node (lf 57727112241161) (lf 9297996775047603634216) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 8707538817509052563464) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 1126007667169984538) (lf 139104127393965) (lf 139104127393965)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 129754989961356) (lf 8043618181331607306286) (lf 129754989961356) (lf 129754989961356)) (node (lf 13893197967) (lf 7748380183268449107976) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161131920359472) (lf 91266444738596) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 13624254603) (lf 7822230214356251344912) (lf 13624254603) (lf 13624254603)) (node (lf 8120639541) (lf 9372081032898448162936) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907479) (lf 9224119711366920847372) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056315) (lf 137452107808836) (lf 2056315) (lf 2056315))) (node (node (lf 1728659) (lf 7379454319987958022172) (lf 1728659) (lf 1728659)) (node (lf 1056817) (lf 1157532866440626198) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 7748524301755060109326) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 1098989367538286666) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853224588) (lf 6862972508620426952734) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 972888033719779464) (lf 17249026170) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 134156258156740) (lf 7748542320551616135190) (lf 134156258156740) (lf 134156258156740)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 900827137522073616) (lf 9463472261) (lf 9463472261)) (node (lf 7583703081) (lf 9371864823832450269238) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 8707745983091911983112) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1107993268392067108) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 7379400274593406222360) (lf 112711552835717) (lf 112711552835717)) (node (lf 11585104751533025091610) (lf 882794046778015752) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061571222) (lf 9002902897670079692812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034554964132026) (lf 134154512400466) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 30238650327047) (lf 6862999529118679597084) (lf 30238650327047) (lf 30238650327047)) (node (lf 9445588753034933305504) (lf 107762944606234) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 1107963581578412046) (lf 6376087631) (lf 6376087631)) (lf 3457297)) (node (node (lf 855771900802154638) (lf 8043618172535514284062) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 129207314800843) (lf 141301337882706) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941739) (lf 294938) (lf 1941739) (lf 1941739)) (lf 3162443))) (node (node (node (lf 22541666164743) (lf 963877533915988008) (lf 22541666164743) (lf 22541666164743)) (node (lf 12550856851) (lf 9371927876426256826426) (lf 12550856851) (lf 12550856851)) (node (lf 120410819158163) (lf 1107960283043528712) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 1126015363751493668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81605370723245044522893318) (lf 7822230218754297856024) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685107357) (lf 141296640262156) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 909805195020681230) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 9002902928456405270596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870386017198226) (lf 9297996768450533867548) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 117111747289221) (lf 107762944606244) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 891795194289356822) (lf 17114587295) (lf 17114587295)) (lf 3244315)) (node (node (lf 1315079681179164676) (lf 9150566932148176764958) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 114912724082885) (lf 639585916293333000) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 14093533210) (lf 139104127639757) (lf 139104127639757)) (lf 3342675))) (node (node (node (lf 110511187435657) (lf 9371630615761105649680) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633159703) (lf 9372081008709192351820) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 891789696731136012) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 882796793409601574) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 44531361898509) (lf 6420178592157042720796) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819325103) (lf 945833992576573454) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 747675610448707598) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 9002920943954426413126) (lf 1056881) (lf 1056881))) (node (node (lf 50031738724379) (lf 9298140883638609985564) (lf 50031738724379) (lf 50031738724379)) (node (lf 117661167575234) (lf 17248583748) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105565) (lf 111060741341206) (lf 2105565) (lf 2105565)) (lf 3522857)) (node (node (lf 101716168335497) (lf 9371864816135868874792) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898083468) (lf 945830694041632776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 1098987168514752538) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3441009)))) (node (node (node (node (lf 106662426919044) (lf 3416479) (lf 106662426919044) (lf 106662426919044)) (node (lf 11879702695) (lf 9372080992216517935150) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 107761266884616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16174948529) (lf 13556596772) (lf 16174948529) (lf 16174948529))) (node (node (lf 24740957888523) (lf 7896107262643771342864) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416639157) (lf 17247830049) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 115458116829196) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 129755660517446) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 5704687641) (lf 7527046286976412385308) (lf 5704687641) (lf 5704687641)) (node (lf 1564849) (lf 1062938032812687382) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 9224263827654508593166) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1062964968028962898) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915351) (lf 7379508364282998194206) (lf 52228882915351) (lf 52228882915351)) (node (lf 50033081294923) (lf 1157554859760517188) (lf 50033081294923) (lf 50033081294923)) (node (lf 974919) (lf 9076707893861119770646) (lf 974919) (lf 974919)) (lf 3227973))) (node (node (node (lf 1543577607) (lf 981891931351760920) (lf 1543577607) (lf 1543577607)) (node (lf 11879702673) (lf 9372026953419035902006) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 7748524298456525225992) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 1062958370958917668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7527046280383705464964) (lf 9371648634557661675544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094124085) (lf 141296371826696) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 945832894541742092) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084845) (lf 16375513192) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10256777031044749778950) (lf 7822239228152575868956) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1728707) (lf 115459526115354) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 10066542614) (lf 6376054815) (lf 6376054815)) (lf 3277077)) (node (node (lf 8191210140627843072142) (lf 9371783745845017919518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8634058123378647646346) (lf 141303619682408) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 6979616794) (lf 1925323) (lf 1925323)) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 963877534855512118) (lf 40133852274697) (lf 40133852274697)) (node (lf 133053390684306) (lf 9372062984415078187066) (lf 133053390684306) (lf 133053390684306)) (node (lf 8929206032956583854226) (lf 7231763265011608305676) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 107763280150566) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96217938911371) (lf 8043618169236979400728) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684992669) (lf 1107974028415385612) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 1107963581577773070) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 9076707919149887209540) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1677910025) (lf 9371846795140289593372) (lf 1677910025) (lf 1677910025)) (node (lf 8412634141899923931268) (lf 10805379108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761945) (lf 1062931982679572502) (lf 761945) (lf 761945)) (lf 3440925)) (node (node (lf 100617059377319) (lf 9372026940224896368670) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886871749) (lf 675614712641273864) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 16509747226) (lf 132507057823949) (lf 132507057823949)) (lf 3318163))) (node (node (node (lf 900803498022609028) (lf 7822122127965194256400) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 101717107859607) (lf 9372081013107238862932) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 945832893064970252) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371822262) (lf 909818391173873702) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 82209907429036952849072140) (lf 7379409283991684235292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292319) (lf 141296774479886) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 107761669537806) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105585) (lf 8707809067571555745862) (lf 2105585) (lf 2105585))) (node (node (lf 10404224882845128286218) (lf 9372080982320913285148) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 40136939708425) (lf 17248632906) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 134150485868566) (lf 1777825) (lf 1777825)) (lf 3522861)) (node (node (lf 101166882300040) (lf 9372080988917983051816) (lf 101166882300040) (lf 101166882300040)) (node (lf 52232104534031) (lf 9127100424) (lf 52232104534031) (lf 52232104534031)) (node (lf 16174932143) (lf 115455700910106) (lf 16174932143) (lf 16174932143)) (lf 3539313)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 855780697969049742) (lf 9371864822732938641460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448841) (lf 9127657480) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 16375513124) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217805837) (lf 9371846788543219826704) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 725156514947497992) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 7305793435686459179020) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067032763) (lf 115462277578826) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1243039680132481028) (lf 8855211860285916020764) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 1548465) (lf 1125988427595989014) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 9002920913168100835342) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 9076861049233799479378) (lf 3244301) (lf 3244301))) (node (node (lf 34636696838159) (lf 7379517371482252951582) (lf 34636696838159) (lf 34636696838159)) (node (lf 1486230763086635018) (lf 141300532576326) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 7584161865) (lf 9076743922658138800150) (lf 7584161865) (lf 7584161865)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 918841536836894748) (lf 2617368583) (lf 2617368583)) (node (lf 16174686381) (lf 8043699252721969889338) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 9076689871766028861448) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 111057654333476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 7822131139562495524888) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 1157507577001721868) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 6124994650483552600078) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419804) (lf 135255768875116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118207768879251) (lf 7379535384781250838556) (lf 118207768879251) (lf 118207768879251)) (node (lf 1459208065542299652) (lf 134151224066074) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070927) (lf 945838390623027222) (lf 14967070927) (lf 14967070927)) (lf 3277079)) (node (node (lf 270361) (lf 9150503881753393463326) (lf 270361) (lf 270361)) (node (lf 42336231399437) (lf 1157559260491448428) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 882796790993436698) (lf 68727060930605) (lf 68727060930605)) (lf 3490125))) (node (node (node (lf 79791760533807327459983364) (lf 1080973874818842696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7852204085) (lf 9371927884122838220872) (lf 7852204085) (lf 7852204085)) (node (lf 5704933445) (lf 639588119879991308) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040562678857908) (lf 11140923430) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 783713206245908618) (lf 8855337958876459368472) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228341791) (lf 88520215789582) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 909805195020763150) (lf 67626206978075) (lf 67626206978075)) (node (lf 17114816735) (lf 9002956971651933814852) (lf 17114816735) (lf 17114816735))) (node (node (lf 972865490711134344) (lf 9371864809538799108124) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5839069255) (lf 17248337958) (lf 5839069255) (lf 5839069255)) (node (lf 106390194915959185433296928) (lf 7305658333195195957270) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408159)) (node (node (lf 1384489) (lf 7896026211044618059816) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 7305586267904576503816) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 945863679390810138) (lf 132507057627309) (lf 132507057627309)) (lf 3473761))) (node (node (node (lf 1138699) (lf 6862900443329807499280) (lf 1138699) (lf 1138699)) (node (lf 16577388711) (lf 9298239996915272777818) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269854716100) (lf 7231871351402665394188) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950943320) (lf 1098969576328986662) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 114908697059469) (lf 7895918118056491204636) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325151) (lf 1157562552718147598) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867210) (lf 9530310670) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 1062958370959196230) (lf 3260675) (lf 3260675))) (node (node (lf 1946378253) (lf 8043537107742221467678) (lf 1946378253) (lf 1946378253)) (node (lf 114912455614661) (lf 2105448) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 7748515298953851863062) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 11068532865974057410572) (lf 9371783753541599313964) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448523) (lf 945830694041714696) (lf 14027448523) (lf 14027448523)) (node (lf 17114456239) (lf 129749620686874) (lf 17114456239) (lf 17114456239)) (lf 3342709))))) (node (node (node (node (node (lf 141837671120900) (lf 3473785) (lf 141837671120900) (lf 141837671120900)) (node (lf 129754989985965) (lf 9372062976718496792620) (lf 129754989985965) (lf 129754989985965)) (node (lf 13893198023) (lf 91268592222216) (lf 13893198023) (lf 13893198023)) (node (lf 139653681889454) (lf 891803990382395428) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 5033287691) (lf 9297933711458680799248) (lf 5033287691) (lf 5033287691)) (node (lf 3825655833) (lf 9298276037806919712880) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 8707610877302113878028) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 129755526299716) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674638256168252833928) (lf 9371657643955939688476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 499769) (lf 10805755926) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 882783599270068238) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 8707809069770579001418) (lf 3416479) (lf 3416479))) (node (node (lf 120957017759884) (lf 9150359766565317345310) (lf 120957017759884) (lf 120957017759884)) (node (lf 972891882211819716) (lf 16510099574) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16443613413) (lf 891795196571336726) (lf 16443613413) (lf 16443613413)) (lf 3440961))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 3288702993) (lf 8043618185729653817398) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 7305793433487435923464) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 945863679390810148) (lf 16846315731) (lf 16846315731))) (node (node (lf 112711552835723) (lf 5829873772398985314328) (lf 112711552835723) (lf 112711552835723)) (node (lf 1531963) (lf 88519813136392) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 7748524300655548481548) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501134042) (lf 137452510462026) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 47830836387863) (lf 7822203199355556839452) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450145) (lf 141298384551962) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 9076743918260092289038) (lf 16980353229) (lf 16980353229)) (lf 3375377)) (node (node (lf 86441664369572614550798358) (lf 7600896314765679738910) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 129207314784459) (lf 1157554860163170378) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 1125982378402840598) (lf 66528037642281) (lf 66528037642281)) (lf 3457353))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 1122313) (lf 1122313)) (node (lf 12282405011) (lf 8855419042361449857082) (lf 12282405011) (lf 12282405011)) (node (lf 185823505596499) (lf 945830695518486536) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641205973) (lf 115455700910116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 43433863553039) (lf 7895963151853741735960) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 10805673996) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 9002686725987477143566) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245805) (lf 7453376426261984362564) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118209782210711) (lf 8043618171436002656284) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377215173) (lf 91270269943844) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 747680004066017302) (lf 14967038111) (lf 14967038111)) (lf 3490073)) (node (node (lf 1319057) (lf 8043735266125826129950) (lf 1319057) (lf 1319057)) (node (lf 100344237589254090412032012) (lf 76974940848136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441399271468) (lf 13153894426) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3227987))) (node (node (node (lf 110511187370117) (lf 1144052856904466556) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443220149) (lf 9371927886321861476428) (lf 16443220149) (lf 16443220149)) (node (lf 7852433477) (lf 8707538819708075819020) (lf 7852433477) (lf 7852433477)) (node (lf 136905775538359) (lf 7305793449980110340134) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1187857) (lf 9372080980121890029592) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 1157532865903755278) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 7305658328797149446158) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056895) (lf 9224480030123436720196) (lf 1056895) (lf 1056895))) (node (node (lf 32437673631771) (lf 8043744272225569259548) (lf 32437673631771) (lf 32437673631771)) (node (lf 118211393167559) (lf 1107976778603741222) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 9002758787979561713686) (lf 1826977) (lf 1826977)) (lf 3309861)) (node (node (lf 57727112224777) (lf 9371783751342576058408) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 9127018504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 909835981346619418) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025420) (lf 9371783754641110941742) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972615) (lf 747672311913824264) (lf 14966972615) (lf 14966972615)) (node (lf 111225898279994892218925104) (lf 1098969576328445988) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13624270987) (lf 9371765723749927010320) (lf 13624270987) (lf 13624270987)) (node (lf 3825541145) (lf 88520082333708) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 107761535320076) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 111063962566726) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1946361861) (lf 8043537106642709839900) (lf 1946361861) (lf 1946361861)) (node (lf 96718788214909369626001440) (lf 1157536164975558678) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 891790798524825614) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1107996566927245386) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 8043564129339985739806) (lf 1302559) (lf 1302559)) (node (lf 972891882211819656) (lf 891820489163980868) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 974953) (lf 909809595080851478) (lf 974953) (lf 974953)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 878288798956634136) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 9371873831031705026614) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 9002893888271801679880) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 909835981346619428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552966797) (lf 7822122132363240767512) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845873339) (lf 909815644542287880) (lf 16845873339) (lf 16845873339)) (node (lf 9076770979996205891734) (lf 9076689873965052117004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298289549712696230074) (lf 135254024044626) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 47830836371463) (lf 8043591149838238384156) (lf 47830836371463) (lf 47830836371463)) (node (lf 1614019) (lf 108862456250394) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 9076897040647423164430) (lf 8523604059) (lf 8523604059)) (lf 3490065)) (node (node (lf 999887088878010510) (lf 8855274911780210950174) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8634058124478226456770) (lf 1157562557281550418) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 108856349065242) (lf 16846266603) (lf 16846266603)) (lf 3195211))) (node (node (node (lf 40133852209159) (lf 954870335063883822) (lf 40133852209159) (lf 40133852209159)) (node (lf 102266796671122) (lf 9298239979323086733370) (lf 102266796671122) (lf 102266796671122)) (node (lf 133605092909203) (lf 639588114645499916) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461493) (lf 134148204068900) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 113809185431691) (lf 7379517368183718068248) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058221) (lf 1157554856002420748) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 78072305106958) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 7748542345840383574084) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870386419859607) (lf 9371783744745506291740) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 125907840311429) (lf 108862456250404) (lf 125907840311429) (lf 125907840311429)) (node (lf 778333) (lf 909809593067274262) (lf 778333) (lf 778333)) (lf 3277083)) (node (node (lf 1315079681447600132) (lf 9298140884738121613342) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 130306155323595) (lf 78074452492296) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 851994) (lf 139104127639725) (lf 139104127639725)) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 5829873768000938803216) (lf 110512261177481) (lf 110512261177481)) (node (lf 11437260579666835849238) (lf 9372026966613175435342) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134704738771141) (lf 945832893064888332) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421719) (lf 9002902911963730853926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 26939175854089) (lf 6641539521041959993372) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819325087) (lf 945844441963970574) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 9002758783581515202574) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 9076707920249398837318) (lf 2105599) (lf 2105599))) (node (node (lf 32437673615371) (lf 9371927859933582409756) (lf 32437673615371) (lf 32437673615371)) (node (lf 117661570228418) (lf 13288874054) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810593) (lf 115458787917846) (lf 1810593) (lf 1810593)) (lf 3391789)) (node (node (lf 828759099802173576) (lf 9298140890235679752232) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695823) (lf 74773770223624) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 1126008766681628698) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3457393)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 7822239241346715402292) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 108860778528776) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011597390000) (lf 14093533220) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 24740957921293) (lf 8043681215233716191248) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 141303082745889) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 9396092940) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140467) (lf 134153707094086) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 5704491013) (lf 7600833263271384809500) (lf 5704491013) (lf 5704491013)) (node (lf 1564833) (lf 1157554856673509398) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 7748542316153569624078) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 1098993765584797778) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870927) (lf 7822230222052832739358) (lf 34636696870927) (lf 34636696870927)) (node (lf 50033081278475) (lf 1107993271278157892) (lf 50033081278475) (lf 50033081278475)) (node (lf 974887) (lf 945838392099880982) (lf 974887) (lf 974887)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 878288799225069596) (lf 2617319431) (lf 2617319431)) (node (lf 16174686383) (lf 9372062982216054931510) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 891787499989942280) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 1098987168514752548) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7527046286980976582794) (lf 6198817661073102192664) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094124077) (lf 1098966828892192776) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 9002956940865608237068) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 16509747304) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10256777044238889312262) (lf 7896026204447548293148) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1613893) (lf 141301337702426) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 882787994900316182) (lf 6375989279) (lf 6375989279)) (lf 3293461)) (node (node (lf 1318945) (lf 7896107270340352737310) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 135250735710312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 134148203511834) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 1144021519950659638) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053390700690) (lf 9372080998813587701818) (lf 133053390700690) (lf 133053390700690)) (node (lf 8929206034056095482002) (lf 7305550241306580729868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 108862791794726) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113810124955787) (lf 7822320290746845429784) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564735) (lf 725162012908371982) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 747675606019506190) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577273406) (lf 9224281871739832057924) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 5972893719) (lf 7822338307344378200092) (lf 5972893719) (lf 5972893719)) (node (lf 8412670170696942895236) (lf 17247830052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 1098960780235407382) (lf 761937) (lf 761937)) (lf 3473693)) (node (node (lf 11678318759) (lf 9372080983420424912926) (lf 11678318759) (lf 11678318759)) (node (lf 112713566560397) (lf 675614713312362504) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 16778215450) (lf 132507057823917) (lf 132507057823917)) (lf 3375457))) (node (node (node (lf 900812294115631236) (lf 8043483056850111528976) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12819292327) (lf 9372026971011221946454) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269854716114) (lf 76972793561100) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 9076707902657212792870) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 82209907429036952849072136) (lf 7526983236581629083676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325175) (lf 1062938032275816462) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 108861181181966) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162371) (lf 9002956972751445442630) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033204142090) (lf 6715371534432717832222) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 57729259986953) (lf 14094180434) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 135249997512726) (lf 2105553) (lf 2105553)) (lf 3359023)) (node (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 882780298319003656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114685647) (lf 1062964968028782618) (lf 17114685647) (lf 17114685647)) (lf 3178869)))) (node (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 3288719401) (lf 7896161325630509187124) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 129751499767816) (lf 7583965261) (lf 7583965261)) (node (lf 2007283) (lf 16509747236) (lf 2007283) (lf 2007283))) (node (node (lf 81000834017446539126980612) (lf 9371864802941729341456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622837) (lf 1157502079175065608) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 7453367388276404027404) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578791643) (lf 13556842570) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1243039680132513796) (lf 9297933718055750565916) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 1548449) (lf 2416189466) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 9076707889463073259534) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 1108019656671527016) (lf 3293453) (lf 3293453))) (node (node (lf 52228882882575) (lf 8043600158137004769310) (lf 52228882882575) (lf 52228882882575)) (node (lf 1486237360156401674) (lf 1157562556476244038) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8121032777) (lf 9224317875248083648534) (lf 8121032777) (lf 8121032777)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 963877533110681628) (lf 4764852231) (lf 4764852231)) (node (lf 11879653521) (lf 9298077849736501100602) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 9224263824355973709832) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 1062960569982205988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 17043571204107) (lf 8043492068447412797464) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094074909) (lf 88520081489932) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 82472901722126) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419772) (lf 137454792163436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100615985504407) (lf 7527109337371195686940) (lf 100615985504407) (lf 100615985504407)) (node (lf 1459212463588810756) (lf 141303619682330) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587355) (lf 82470351618070) (lf 17114587355) (lf 17114587355)) (lf 3375385)) (node (node (lf 270353) (lf 9298077834343338311710) (lf 270353) (lf 270353)) (node (lf 59928551710733) (lf 1126029660020228204) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 891803990382395418) (lf 62129722466349) (lf 62129722466349)) (lf 3359055))) (node (node (node (lf 79791760605869319544422404) (lf 963886881576763476) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4094074917) (lf 9372026963314640552008) (lf 4094074917) (lf 4094074917)) (node (lf 7852433491) (lf 675616912335618060) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 129753513033766) (lf 2023543) (lf 2023543))) (node (node (lf 927828394321764490) (lf 9298059816646293913624) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341883) (lf 1157516373229092878) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 945833992576598030) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783967) (lf 9076743947946906239044) (lf 17114783967) (lf 17114783967))) (node (node (lf 972878685320454294) (lf 8043708243428550230044) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4899528711) (lf 882796797234806822) (lf 4899528711) (lf 4899528711)) (node (lf 1827037) (lf 7453232285785140805654) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 22542605918217) (lf 9371765736944066543656) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 7453160220494521352200) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 107759119400986) (lf 139104127590605) (lf 139104127590605)) (lf 3490145))) (node (node (node (lf 1006739467) (lf 7379409277394614468624) (lf 1006739467) (lf 1006739467)) (node (lf 16577388695) (lf 9372026973210245202010) (lf 16577388695) (lf 16577388695)) (node (lf 1761367) (lf 7305658327697637818380) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 108864805060676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114908697043081) (lf 8043492070646436053020) (lf 114908697043081) (lf 114908697043081)) (node (lf 516157) (lf 88520752578582) (lf 516157) (lf 516157)) (node (lf 1126021967399051474) (lf 129751902421006) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293443) (lf 1098987168515031110) (lf 3293443) (lf 3293443))) (node (node (lf 4093878299) (lf 6862963501421172195358) (lf 4093878299) (lf 4093878299)) (node (lf 119310502125765) (lf 15839010924) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 882787997316579350) (lf 1990885) (lf 1990885)) (lf 3359035)) (node (node (lf 90673421238059478307602444) (lf 9371864818334892130348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 74773770305544) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654084772046) (lf 134148204068890) (lf 139654084772046) (lf 139654084772046)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p26732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28dc372832b0ea512f637886ef14720b1c28c86f5146a109c11781bf0de628dc372832b0c5e12f43a9c6851002200c38387090ea61cac3ed818301ea15740cc80bd1f7226827f6ca33008e3f6e194832503e928ce37786f3146e1bd451a8329064a28cc2d389df1fb607d27e8c6ef0dea28d43788a390b763e442b6832b06422b3c04c8fd09fb71bbc37a8a350de628dc51985a713be01bc447807111a23fcc7f8856d06560c847ed8fed1fee27dc04b8fd09fef3e447f7c3290642083a7f6c6f10dde28e47c886f5146a0ca41908acf0b7a083c4fb4fdb8dde1bd451a84270de628dc26181bd0ada0cac190809301f21cac39687090e161d0c3c487dd02b206840c4893a8343048437886ef14721b942b2832b06321464163855d061e06840d889a094673e4437786f3146e1bd451a86f11472215c2bb85730ada3fd42de85bb13ee28b47fd8ff71fda0f9c1f6808d012602ac057888f127606fc1178519058e3f5c39487070ea6060c7ed8475096e130c51988d108963d847f74ffb8dde1bcc51b857306560c941498ff31ff3058c4684ff7956a1bbc3798a37146212f43788a390c5e1b9434288030e121cac37a8a351fea16ec51685bd13ee3e4419483211fe2083c7ebc0930156223c0df8fd69feb3e445d84ff385220a4c4ef807111a13fc6116822f13be01bc4474fef8ae60cac19281629fdb3e4437786f5146a1bc451c83431fd728b42dd8bb09fb73e4437786f3146e1bd451a86f114721b942bb85730ada0cac190847d031218b449d86851fca05f440185bd0b761c244fb8a2d0e560fb4055888f045e3f5e21380f89f231bbc3798a370de228e42b9856d1fae3e442c48587176a18bc23e8a309f2316b437786f3146e1bd437885730ada179c7ed8f91097a13045188a2b068611d27f4c22f084e183a7f3c2c10d893e467ed86f50de216b42f385e90dde15b419583211fce3fa47c8893a9fd33f5c2dc86ef0de628dc37a8a350de228e4372857306560c9428c82c70d8a3f94409830b05220a4c38389df11a21fac0b1860f00e2108c5154fe78dde1bcc51b86f1147215cc2b6862d0c5e11dc5184fe5858e146434286c51fc720047f0c81510253f7e2bb832b065202ac0834fdd8ece1e663ea87989fb716b437788570c5616127ecc70f0e913f5e37786f3146e1bd42cd8a349fab05b47e9c693168928be517853713412b4e37783210ada0cac0c6893b15a605f459f4fd1831624ea356c5b30d593f3e2bf8f3a9f9b021c1ce4fcb8dea1bc42d685e69f93111c3e4c0070f921fa437e4fc78aee15cc018802d07213f16003805f0dee1c4e40687129e57098c7954fc389ca11127e0c5a3067d3efe17781b29f7b3ef415d82b7123d3ef648982c512993eee37584b70a5615727d6c4311f593ee618c856503653ede2ae86d5103e1f5a7dac2d11f613eae0e185211f553ece11981d503e50b361668fb1838606227d7c61b0b093eb61a183889f5714f42bd4f9b865e10ac29e8fa51f3615ec1d184cd06b13e2e37a8f8a9f5315942b3832c9f4f0d0c29183e88c2f1bd430b4fa58a3614741ac4fa38c423dba7d0c785061d3e7e12a862b0c3e11da7cdc42b1f3615ea7cec32f06ad3936726830e835f07040d74f9b86fe10527ccc62504a93e5e38787e29f2b1c24401476f902a1dba7c9c1c30a523e46057818a8fbf1c343ef855c8f7b1f843de4e4d8f06207e410881e8e77203c39d4e459c9a139c7224f8f89a61a223a6c7ff0e993e362b4839084ef0ac4314827704a13e2e21b86169f1316bc2f64f87856209dc314825695872b0c560832c847308e416782049f0b0b3c11c832c82b707140ad4f8386860e427c0c70d0f153dfe2a084fc96bb2d6c5ae832c8f63111c3d8873a9efb163c7214f7b9c86163c71e4f798b1216127bbc6290b0905860e28160835b070417781ac9eeb0e7c7b9c7690f8d327e1978333193d12163ff872489031214240855c9ee318a47b7477f90421dfa7b7c5b30b093db636d867886d30cc41b44f6b8db616cc2ff46d98dce1b627b4c6ed0c1a3d9e18787ef0fe21e222e1c6e90dda170a7b2c6250b090dbe008836e8f9f20843e747bf90421efa3e5c33106dd1c0622287cb0c761c043fd473d8fd21cf27b1c56d0aca043427f4f618aee15b400a802f005a0fb27afc329064200c41074f4983a21bd437886ef0ada159419483190b6618a435384d91ebe17fc30083ef043a036420684fd066a043400a801716562dd40448f4907411bee37d80069e9f022c7a746ff800e1c0437f4f5f808a16cc37781d10dea0ca418c85ff0c0208742098b708e9706440bc80cd0e961c8e40787229ebb15dc2b284f9021610547adc49f02a11ec640787c48ed31ffc3d847058e0a1da27acc33300620f5c1ac4f578f221f0a799c0071e66073a7aac80d0e653d4e3ea87ca9ea31fa43e44f4f806200527a6c17d0042047a3b0c80d0ec11c6e406871a9e970e7c7a4c0070f623d1e3ff86fa9e8b00ac0e54f419e820cf23dac7d50f693d0e1dd839e9e831eb43c8c80d0f213cfe37986ef093a19ca79ec08b01f6038279dc10d04ad3ce608480149e6f073479ac0071e671d8440686f69e63009c04481fb077e3cbe0be80a09e5b022c00a4f2b804e073a3cfc80f0f3d3ca624f84569e4f108c11685a90c193c960ea81f09e4715dc2b98367070d) (q (ReplayFast.packedGroup 6 0xacc2808afd14a21a4c53f475996121bbc37a856506560c6405e81b513aa06445954711961e2c5c2bb856d161a0f9c1dd80ae8e1b1d0c402872a8d4b2a5c0848ad3152e048404986f50dde21942b6856506560ca418c80150116023454c8fb912e2275456d8b310156050c53b85350e1a05a40b38a7f14a21404352827b043a1802386c6f10dde1bd454582c70a3206ec37283210632060c3a887590e221c343ad881b034e1b0416e868d05662942598c6f10dde1bd454582c70a3206ec372856d0aca0b8c59881830ea21d64388870d0eb6206c0d386c10a621a342808a7e96630b8c37786f30dea2a2414486f115160b1c28c86e50ada15940b48a7f0a021a347a486c104de20443bec8210ef92c9e37886ef0dea2a2c163851906563ee44ea81210de62a24372856d0aca2cfc57d8169032e29fc280868d1e921b045b2881104f61c44055877d051209ba56dc6ef0dea0cac7dc89d50de22a2c43286f3151215cc2b685650c5a18bc3188a73144611dc3158adb02a2115c13d82450a0229447a48167164d2b6e37786f506563ee44ea85770aca112424f8a7f082a05a45378adb16660fcc5984ad38ae60cac192802d02c52a662b6832b0642062254bc32b064a15cc0af4a6b8dea1bbc2bb856d06560ca419083e90752023c1d28a7f0206062c7dc8a6f114225c44ea80c502d22b6a534c08f0029299e37a86ef0432180252cc6f50dde16b42ff4a418c623f9a517c6f50de61bc42c386550b0617a24f5c6f50dde27ac2d28a2e93d71bd437789eb14bd28de51887d6946b15743a188050fb51c2e385872c946320843ad49ff8b5a1802468c8d1015e28c45c047a78dea1bc437787a713fe2a2a518c6f10dde28c42dd85bf146719745044a318dea1bc43778a8b0cba1e9a517c5ab13e5227e4fa85a5113d27ae2d389ea945b12ac3394a2b8cc629da4ffc5bf14111e9e37a86ef0f4d27b61498fe492bb1bd437986ef151223944f98a5f0b56227e02c8ab48f4f16ec2e08a048ea704943318b1a8e1f0d0432ccfdd03990b1638787308453064457a40af815e197405786ef0de629ac3788a6d0dea29a42b6832b06520c9419089ff0b7a2ec42d285a714b227b40fa804700de01a444f865912ba062c37a86ef14d2227c21380af0de229b44ff85bd152e0b1411486e5012602d43d380f9011a1ca43a9870710261afa50ec5a716f9195e37986f10ae615b432b81a10c3a11d250cc10d002927de2bb832b065202ec05c808b02091c2625b8684815f02bc37886f50e1217aa4efc33d111f3f740e540af8de21bd42dc86ef0de629ac5368a690dca15b419583210126223c02387a7015e2874160893b176a2a642d285a714b227b4037889f045e109c07c87290e0e204c36285190312257249dc6f50de61bc42c386570b06179a057c0af11a3161c7e547a78de61bbc53586f10f4e29b2447c6f30dde29ac3788a6d111e1e9e31887a71439223e37886f50de61bbc5358a6906520c940fa89ed0b4e2ed42c385e70b5e16c43a98bba90af1c2c3f747a7864a0c842f747538d1a1bbc3788a6d0ada1594190831905661404520869314cd17be31682688bd717bc2be85ea8e130ca419082048cbb0ca419082068cb305ec0fb85bd012e02ec56744bd8d0a0dec40387f10f4d068632e857f0cb1034e312867481a300b400a40ab8dde1bd451a86f3146e1bc451c80ab13ee16f43a98f9113be2ef2057c325064209a2055c6ef0dea28d43798a3701a228ac2d28f910de228e47f586ef0de628dc06988d1052606f40688a2b09821bd451a8423097a3fdc05780ab1276223c1178fd70e561cb4384870b0e861e243ee81a102b112f637780d311a20344515804700aa3f7c44740d38dde1bd451a86f114721d4c7c88a19177a16ec51684bd01a6215c2b9856d06560c9423e847702be3d7c0858015014e2b4a50cc7530dde1bcc51b86f11472277e19283210c6209a450c44bd8dde1bd451a86f3146e034451585a51f221bc425e8a38934315cc195832513411d4e37786f5146a1bc451c8f910de628dc0688a2b0b4a2ec42dd8a2d0b7a27dc31684c110ae15cc195832513be024c05580af014e223c49d8753052623440b1815f02123d824efc6ef0dea28d43798a3701a228ac2d2856d06560c84566818d12760d5e0be8b3a81a71bbc37a8a350de628dc0688a2b0b4a3e443788a3910ae28c431780d306ae3d7c25ec9f70b7a2ec21abc3570b162ed2069c6ef146215b42bb8f910dde1bc451c86f5146a034451580d3145a0fb404983e7011a1bcc51b85a510ae15cc1958325176216f44fb80ab015a02bc447893b097a0a4c46889a1802a04240af40d38b760ce45ca40d19fea0cdc7c886ef0dea28d43788a391fda28b42dd8a97083e145451980470de628dc3728329064a2ec42d389df03e6076c7e88093079626843dc87070fb21fac2ae80d1111e08bc30540d18dde15dc1958329020a034c0688a2e9fa31bbc7f68a2d1466011c2bb832b0652041c7e8888e9feb28cc02385730aee0e427f6c6ef0dea28d47f689df1466011c3788a390ae60cac1928ff50b7a27dc7ef888f00a63fe27fac6ef0de628dc37a8a351fda277c2d38ff49fe7007c19e4ff1811a00524d0ca33008e1bbc3798a370ae60cac19284c31ff11d4e37886ef14720b1c28c86f5146a109c11781bf0de6) (ReplayFast.packedGroup 6 0x15dc19481030346024405183a507560582331c5870bd1028e37a86f1015e17ac3d380a2896f019c37986f10dde1b94194832512e625d443c8921129e241c7de81bf084e08bc2de82dd096e244433188130e0e1e143f5830f0c1e0a4c2d288b503ea01c44aa46638de21bbc4ba86e50ada159436286bf0a161a34280896e896f169c1488f670c1d0b861c080768417019c37986ef14aa169c4f341a582da059c4e841a38dea1bc419483210122082c2d885870bce0e940b041418dde050449541618dea1bbc2ff41418de21bbc50a8a111faa283a051c6ef06520c84567820b014621e404e88888147026404d892080cf1bd4377856d06560c840518067031625c2077c38100e903b62f587a7159d019e37786f501de29cc595806702421bd437785730aca0cac1928319036227540b3816914a203b453f40ef8dde1bd4077413b85120b8418740ef81de044c47240ef80ce048454b40ed81da057c47240ed8dde1bd418c856500ce048419581b113aa1bc454586f315121b942b9856d09860a4c093812514ee02ac22484ad09fe197c34680ed0c62091451140ed858e14643608fe30d0103ae224847481ab0c8419482050dea1bc459940678de21bbc37a8a8b0a32019c38383250dca1bcc544881301aa16e45208a2306420b1c2f786c481ab028c5648b810dde1bd405183210652083c50281fb1695019e37786f50376028c3798a890aee0cac194874100ce2394261829302b2011c08388a100a60582033c57306560c940af880101461bbc37986f515121b942bb832b065204ec53b84b700ce2284083866300d627cc1488acd0d0605f407640678dde1bcc37a8a89027629dc0758a2301de019c148814113e5019e37786f501d6288c09d8a770f0a06ec37886ef0dea2a2c16386e510021bcc54484b701de0c3c3ec857306560c9419081630282035403382690c5a1a1206ac32b064a15cc0b180e70dde1bd4432807713421bbc37986f5151212dc3788a8b0a3206ec05186e50aee159406a89d50a6a0b942ae8a130842106c0578a6f14d603641d283810829035637a86ef0aca0cac09f80ab05b20b845288a1301aa3efa0a0c32b064a15cc0b180470dde1bcc37a8a89096e1f6439486f1151614640dd86e500e2297c212855d01ee14d405e8fb913a904ee37786f50f0a1bc454582c703761bcc54486e50282050c4ea80ab05120b8c09d830e82c33f6c4f9413b8dde1bd40758a230eba06ec05186f3151215dc2b9832b06520c940b180ef1142040c33180bd159a05f40d140ef81461bd4377822b044e27cc11c8a0481d71e143ae86f10dde1bd454582c70376028c3798a890dca15dc1958329051a0444472813b0aa212dc2608a7714be2a5c0a0814313aa02ac171830f035602f408188a101de1bd43778573064a0c0c11580eb13e606ac03889d502820582077c6ef0dea1bcc544813b0982297c25b8a770aa20444472828d0f0a1d743788a8b058e06ec05186e5157a05040a189d501560b8c18781ab045603bc4f98071153d04ee37786f50de62a2408888e5051a1bc4545863110021ca40dd88650dca15cc19583250d021a1408c816302be29cc0238067027600540d2866311421d4c35280f88ea7028c37a86ef084210940578a5f068629aa352c0a30dea1bbc1948321044e0814502466380d601b44f541a586560c9437786f50de62a2408888e50ae6057c14686f1151618c437288010d021e143ae82c70376028c2bb832902fa03b453b81410286275405582e303460c3c05e80eb0d4903b63ec875d0de21bbc37a8a8b0a3206ec05186f315121b942bb832b0652198c055813f13aa14d42ae81a5017a03b4352c103114104ee37786f30dea2a2409e813b14ee198c055406780ce01944f540a38dea1bbc35288e50146288c2b6832b06422c5a051c6ef0dea2bf44ea80a30d4a23943788a8b0ae615b42b2832b0642034c3a9861f031225c40898a7312ba0484093812514ee02ac2568449048a29fc3558a51145705a47e9495d8dde1bd4190856d0656257443286a511ca028c0698753145600540c48971011a18b457e89d501262cc4055827b048a2c040b38a50945704240868247161e28ac055475392ba1bbc37a8afd13aa1a9447288650ea62b6c00a8109048e2c3458c4adb8dde1bd457e89d50ada0cac190808b011a2bec0c48b3f032225c45938b188ea7028c069895d0dde1bd457e89d50d4a23943788a8b10ca1bcc54485730ada0cac190862f14e611f423b810d002a3d3c046818912e22b6c58d816702d2294453f8245089202ac3a98a7696372cec33d8b4281a71bcc377827d01a528ae37786f30dea2a242b98565163612b45154b658de61bc4236861d0ca91e1e18781590f0e1d0e402874295fb029437786f510ca2b7c4ae801495bf15941958319021206c24aec329064a00b40fa802d0d4a25723acc787061d0296195808b1f71028e37a86ef10ca2bf43ac8f390dea1bc4377832b06520c640458adf043a3ee450989d50186228405280a3166702bc2f587a717011d6637786f50d4a2394584875915be219457e80150ada0cac1908b0f14462c5e088818912e12c3e37a86ef0aca0cac18c8247015606c409289d4961b04940554afd8d4a0ca4192802d03de25767e3895c95bf1bc437786f5151615b42b283210632022c0468adf1e92))) (q (ReplayFast.packedGroup 6 0xa4407c81430e5e127c3f08a7910121c22032c32b064a15cc37786f111ce057c023813f01da25d4055862d0de62a3443380670dca15dc2b68a61084616942608b930052050c30e810b0caa116403289f5045a0a443428803100e20143f887ed0ed6183c0f485b90cba28243d381fb14da2b341f3808d1ec1019637786f111ce219c032806b002a229403e8b3b01460234052808b023a2e944eb8af50e6605a4062880d0f5a0e820a1c6f10dde15cc2b68475069e29d209fc6ef0de225d40dd862d0de62a3403386e5065615cc19283370316072453084230b4a13045d6828d008e068c1bd830106160a2414882930f461ea43d28a3913ea239c41087e1100a01ac0af875b10121cac4528121028604fc33e80f914f2275c0be8483034d0a3603386f10dde1bcc54685a5065615cc194832502c62ad4473805903ea27d20e4c18b066e1bbc3788975037618b43798a8d00ce1b9419585770ae615b42b283250392058c1c788e700c60a4c2618093051a29b420f85171fb627d42d38bad0d0a20044018815100a1ee43ed83c70aba2cec1c984df09fa2a12146c6f10dde12da0e4c6f10dde1bcc54681c905220a4c4fa807111cd07261c08047031618b437886ef0de62a3403386e50ae615940e488e709860a342d389f500de2294117842707561a0432f84a914f212041a644b7868612360898a74890306ec28b809901f21cc4396878f0fe21f8c3a2855d091a05621d5c067084e08bc37886ef0376200c402872b01f202641a6c11314da0d0c53a428d8de21bbc3798a8d0392239c2618381008e062c0dd862d00ce1b942b98565175a1a140898803101229d440287e106861f6c3a38a6d02b2107c28b8121090212ac53c41c98702011c0c581bb015618b437886ef0de62a3403386e500da01c445289f5045e109c2d38bad173a07245dc867f0c32200c32a880506861cac536809901f1072637886ef0ae6159432f8487095229e2076c6f10dde25d4055862d0de62a3403386e5065615cc1928259051a195c0d083370222239c0b18047034629841a1893b01d9068e21185a5098212f2076c0ab0cae0cac192857302c600bc37886f303421bbc4ba834300da29b445280990cba02ec07640ab8de21bbc2c38a330dde1bc41a68653144a162c195856d0642068c0c480aa83471bc437786f3151a15dc2b98329064a07d41c889f513d612da055c0ab075607dc2c3858b0aee15b40d183e7011a02c437886ef12ea0d343298a250de62a34033866314c216945ab81c9022227d403588e6869b02ac1d5834c8cc702ac1d586f10dde1bcc546806700de0d344fa86530b4e289425bc1c916ad068e0fb86f10dde1bcc546806714da27dc05d85bf176216942d38a6100de27d2055c58b0de21bbc195856d064202ac0d1818d141229b4076809d12e90eae37886ef0de62a340338329064a3f1c569802d074f298447381f5113d0d361d386f10de604342c586ef151a219c03385770ae600541a6857f074e1bc43778867064a1bcc0d0810d08a611542c3858b0afa0cac2b9856d0aca018c24f808d014a057c38889d70a02239c09286a9048a28e21d3c58b0de21bbc3798a8d00ce15dc2b9856d08ea29d41a785a50b4e29844fa839100e2239c37886ef065615b41908357822606244ba434f972611745d6434d870e088e53085a516f903b637a86f101da02ba0d2c331005e0e041aa41a38aee15b41f483ed0b620eaa0c5c58b16c9050630c858482770e0403c406386420c6403182b3066215dc2b6861b11a204ec0a085b70b5e0faa0a0c5770ada0eac2c2858b07d904ee30d83311fde16bc055858481b3162c2c240d581aa25bc4a78173120d03560d289b502d22932055c3290642161c10740a386ae2b32031c0d90ada0c84195818b01560cc437986f10dde15dc2b283290c3e081406a86a90afa16dc2d7865509fa0fac224844d01460db400a8063020d03561908329040a15b42b2850109fe3d8c00a80d50aee15b41d383ab07da0d3c5b240d98ada0c84195818b01560cc403386f10dde15cc2b283290632068c1028b2b01b2295c526894f13fa05a42de80d5136a2e040d88adf145e04ec00a834d08e903661908329040a15b4195818b01560cc403386f10dde15dc06c8a8512de280c0d285bd01aa3ee456f8b8102820054517834d07d1036637886ef02da03644ba41a38de21bbc30d86aa82830cc437986f10aee15b420483b1076e15f42c185b106d619541a183ec82770cc4085861d1e5103663498b8c81570ca419082050155035e37886ef0ada159428084fd0b5e189c35440ab8346023c05e856d06420cac0c580090c5a0cc437a86f30de215dc2b283190cc615f42c186550d4a16e42f585af1f4e1404159836b06da033c06b80d9028212dc09d8ac900ce1bcc37886ef0dca15cc19583250156058c04b88a3114a227443685a5098227b209dc6f10dde28244c58a03145627f2055c1bb00ce088c37986f10dde1b942b9832b064a011c03a815f028602ac3838427012e03dc5048a070e5e0b1c7c0813a8e0f019c37986f10dde1b9445188a5113a0a242d284c11fc91a9604783310aee15b4195832907d602bc05187a7020e033c5d38acf06d60ef41c08b948cc7023c2b683210656062c2bb83ab07d6028c067816087571bd43788662834715b4190832b0316) (q (ReplayFast.packedGroup 6 0x1e3c3bd471f8f1e1dd238ec7e10ebd19f63c0867c8e331e0439c47178f021c8238ac7810e311c463ea87368e131f5438f47078faa1c5a381c7f10f811bf63f887ba8df31fc43b846f7900a1f42372c7e90ff11b8e3f4874e8da31fa439a46cf8ffe1f92366c7ff0e391aae40787148d4b20343fb455d8fc61572345c7dd0ab91a263ed855c8d0f1f642ae46838fae1572187c78b061d19fe3c4830e800f1bdc003467d8e06001a331c6f9000d19761978f4e835306e40d440f7837e03da0d5c1b90355195e3798f8e831300c40c44065838a01920d1c32f034502ae19980aa83170cbc0c54069837e01a2326c6ed1fd118f61978fa48c6713347d6460f88623e9a083c1c7020d04060e38100820b071c0824355865e0d52081c1c70205061e0e18186830b070c0c243b386660eca0dac1c1036906c60e081b086a70cbc1a94359865e0d62229c33508a5114619a845086a30cbc1a8436d86620db21b5c33106d5115619a845488af0cd422b43af86660eba1dbc333076d058e0e2816282bb07140ae415f838a057a1d8c33307610ed619983b48c1b1bc436844df8de61a2a260c6f30d1112f63798686836707040d944b78dde1b8a246c6f10d9d120e37886cc890314847da446385aa3e4a226c30f0aba3e5c3c6444b8f060c3a211c30f0f1e1e3220fc4130f950f1e04580fb01690a36042828c875719d41418a2c874f1bf4003438d8b322e7a052c6f10dde02921c5c6f10dde13e4353437b8de61bbc0338a830b4e27c21abc6f50de2019c53e8691148d0d3e04487c8869b1a54349806286931bc40578a3f0d1e28f2195c9fb0d222802148c0c5018e263a146c191007603340038f470e490a2631e864d0b0908b62a284a884530e2c2b8838c844710c428e857a83d31bb430641c98de20a7c3228686834f0b1c36141a38b120d520c5c58906b104fe2d6860681db157451b81aa815702341d840658996057a031c06500c603b45c240a58c421aa2032c6f10dde1bcc5468067065615dc2b9856d0642062c0328a75015616942d38a6113ea0e3c038835711cd0196055813f0316019405e80630de21bbc3798a8d10ce019c2bb85730ada16942d38a6113ea0e3c1a1834900de011c0528a6d002a229420f81bf01ee1cc43c787e308ee112c2268a79150a14247dd413f8316019437886ef0de62a3403385770ae6022c5be85a50b4e29844fa813f071d062e0c583810de21bbc3798a8d00ce0ca419281f5143a27d20c6c88f067d01960c5806500c61bc437786f3151a019c2b9856d06520c941908269015628942d389f503ea0e04038847d11ce045453a418b8de21bbc3798a8d0446019a055c063176a2d5c37886ef064a0c84055406b8c463cfa032c57700ca15cc1c7806b0dde1bc42bb83290656019408288a50de62a340338a610b4a2bd455a80e9159906261eb8143811a02ca035c6f10dde2a644ba80930aee0ca41958065020a22943798a8d00ce15cc192816311ce01ac19b8143071e29820a1c4c3084e08bc0df85a500aa03e41bd87310f1e1eaa035c6ef0de20cac192857302c6239c031856d08fa1232032c6f10dde1bcc5468067065615b419080650b4a169c53089f500e2239c0c480630de21bbc192832100d504fe03888e700c61bc4377832b0ada0c94190818d00d709a44ba81111449019603580a500ce1bc437786e5065615dc2b9856506520e1c032860d084e106420f88a514e229b408183d7082901960358063176a029402386f10dde1bcc546832506421fbc3fa87f10f1e1db403288e700e227d414881e9015709a41318a2480cb1d144038a95173a1bc437786f3151a1b942b985650526130c34181590cbe123c0908064814b019c37886ef045a08bc4fa806f114901ae02380630de21bbc3798a8d00ce1b945308423098202ac4738bb5014a0dec3d487e10fe61834793822f13ea01ac45240a580c61bc437785730ada0cdc23380a481db018c37886ef0de62a342b9856d064a0c84134847d144a18cc53a40ab8de21bbc3798a8d0dca0a4c53084c1008e02ac09081bd02b2019c21187490f1e1f8c1958565063203b42ae813f0366275a09fcaf503322cea076c0670de21bbc5308423008e1bcc54684c1024206f414981590e921e3c3d5837b066e1b943a387e110121a1403185730ada118c05240ab8de21bbc2b28319065606d44eb8af51626064459d40a588fa29d2051c7f300db1f843974069845e109c07a4065896229e2031c32b0ada0c840c486ef0de21bcc5468067065615dc2b98329064a04fc031816307220e9a031c13f0dde1bc44ba81bb0c5a1bcc546886700ce1b942bb85730ada0c9418c804700ca0a4c261806d0b4a169c53089f5070e01a40378063114a024c117842701f2044c393872f0e5a29d441087e10fe211d43bb88090e8a1a040ac865f0242043400a80a513ae049c0928a7914723c8c14281d514e2074450a80c505ca084a036c6f10dde1bcc546806509860a4c023813f12ea06ec31688670dca0cac2b2831902861a14089880914ea1f843a38159024201b401680a3002a11340d88b3b150a05a44eb40a38de21bbc052808b13ae08a459d406d8de21bbc051897480cb011c09f86f10dde25d40dd862d0de62a3403386e5065615dc2b9832511ce057c032838700da01c403188a513ea024c11784270b4e) (ReplayFast.packedGroup 6 0x18c1c6856d0d1a159427d8b75142602942bb8b7909ca28b4105835714460c642dd80af07ce0e047ed43198dea1bcc378831881a7292c0b3896c80c7034c0318b748643127c22b43199502166c53e406380c6034c2b6856506420c641928b2b171a140415984eb06ae02bc3298a230b3a2df2057c6f1015e2994348834880c702945c080d30dea1bc42b6856506520c8418c83bb00c62db42c58207170a0c945c686b50a020acc59584eb14fa16fc19543258dde1bc42be857f0d520a9c35384d90dea180410885ff07de034c2b6856506520c9419083191e9213f45958b5d14ce06cc571874b13dd28ee0b48980942b09ec0a443c7805a0f1a508c02706991b3e27384448ca7034c05285770ada0d141f345738ed20eae04483a0871700ac19e40d381a615fc2be86f50dde281c3008b71142a0e2c2ca8b8887171bcc37785730aca0eaa033c6cf0b89018e03385bb00c5058604780e481a705842be8a3b071615fc2b98565064a0c8418c82b3080e034c08688790962114c32982688e97021401d874a81a71bd437780d3142129364d5899b025622e24dac68f13692906042880282c315f40b04a3f811a0f5c1d94a3b8afa0e2c37a86ef06420c641598fcf04f6284650a86008b3f081c058438d8dea1bbc2bb8565071a167c2d985ff082a299c2c8859316c1167e1c68a110b222e7a1c6ca111476167c035838c8b3f284451d8baf0ada159427d8bab0b3e1bd4379859d14f6139c5a24a3b94721884515477b81121dea51cc3311edd28de32f86d2945f18842564a118d1a16740338a110d1e167c37a86f30ada15942808a7a9423167437a86f30de2167c54349f188fe111a4efc02b06810e365178bba869b098c0e640a5814a2df206bc02b13bd02965158321063202941598329064a0c8418c80d31e922d72052ca2b014a034c1a640a594b228ac2d680a5071a035c50889f10aee15941948325082a28ce10c81f0871b034c5b4834d0719035e50880d7041528be2c78bc093df2c2413d8f5c93cb00ac7a0437b8b0e1612105c9e504150d364f886f50dde0ca418c821d0b5a104c2ff420b84160d341bd49e58dea1bcc37889ef069a1a3c5278a530b4e27924f7c6f106ae28bc2d389ef0d22278a517c6f30de22a043488a48945b0c8418c82b29457163c5c44a258b5a1612511c6f10dde28ec52e869114b528763c8833e904b20943054a158dea1bbc1948319043a10342ff4a119422284e5b8859116f928462d88a068717189c1c54a0f83220332504c1dd1e89281e37a86ef080e17fa3eec7dd0f2d281623f87469407116c2204a01913e11024ffc10d08ad05160a281b0883310644fecfe10d0d27de27284468f4b01fc3d2482590ae20924fac5b1011a0f741d949f389121cd24f8c6f50dde27fa4f6c5b1076527ae14d84c093cf146c28049d785f206ca038c0710542058a4eac4cd098a0da24d0cae515ce15ea4c5c0e501be08d611a81068f1708443c549758ac612b24b9c37106d925c65898b1106591c5e38b87b692df31a40458cc892bb3f847d0495587760d041cf845909b211524a7c0a10d9a1bea49dc03b101924ae1d386e302ed24860d880e484630b3c118832c92232cdc59a832c920f0eec39a48a38866185a402c8a30f2a1da41ce83ef100a1f2a473c37517dd09b6245826c87d7148c1f5442d885a0daa472ce4d0d7d1e9e1bc87a691a31da41cf48b580521f5c39b48a589b21112451c33b06e20db4402c47f10092286221889f86e2227623f836c911f163c719480d8df6200c3b4880c8177006c0148bf6816f02ec00480b689df189c22a8453092613ba444c4010fc521e6086825490db163c72348678b1e3bca432c38106d918de3598636904302cc11882d5040d20563eb834090270cf4406c75b073913d6406845489df13bc27a857a901f11b4229880d80160d62403c7910679201622187c70f861da43c8839d0eb60cea401c7d70679200601a801b074d1ffe1d087f99ee611123fbc5b301b11fc622f84428eef139c3bb47ef9ee60e823f6c7c9088509b6136804102711fae38b879a8fd300bc1c08f9c8fcb0a4c22647e386fa0daa3c6c1df0f191dc600e87708fc31f1439d81388fbb3d4422347db8e3a0c3a3ecc4d9088d1f5e3c880068fab008437f47d186f22faa3e0c67b0c711eee0aa801b006a04dc39e83a68f73006c33e47ab8d2e16123d4c6dd0bfd1e9e1dd8ff28f4b03a404f47a3885a090430b47378776117439b478f83ce1e3600e81ca8f1709ac0ed47898e621e161d0878388fe1e061f787ca8ef7139c1b5836d07de11fc3bbc3a11ee61cc23bac36b0f8e0fbc3b483a08ee300d437f476d9ea61d9a3b5c21903ad1d7e209836a8ebb08440ed475b86e20fbc1b546c98c361b24357473588ba1cd23a9c27b03b51d3e314810904f6095a3a4c02303950366197861b01b11d1e22d84428e731f7c413473780520d0239ac02908863d5c1a04733877e0e72398c4e7088d1cbe305872d90ae1a2a392c51d09fd04ee017813a85c300bc17041a78dd2069a36bc6eb14811b5614e8f848d0b1bac34241838376060a369c6e70da91afe37386d6837f1b9c36940f3837e03ca340c6eb0d0106f637486be81f306fc07c40f5837e03d20acc1bd02b11b0637486c08d8b1ba436246bd8dd21af2361c6e90d85182e376860a8e43)))) (q (q (ReplayFast.packedGroup 6 0x1aac02f81e7167104be0e38009038207140f788bb038622b452a8ac70096059405f8ad901ba037c005831f062e1164289846708ba2cf459a861d08aa04bc0c182c711be1a74159412f838a1d5c38580690bea2372096c1c5038222ec0e188ad0016005c46982dd057204b422c851308ce11740c18b3d166a1d4430e8a4f14621dfc12b81a9055a14e434689db11c104b62ba856f038a235c19f879b0e32047412c8f9e809707140e088bb038622b4016800b0012005c0e388f5025a234c0b38aa5164204bc0258037006a03044628b2515fe2b6456a8148825b005c005802d11ea07140e088bb038622b409688db02d22a94590812f001600dc01a8b25142a2bfa097c933000e046450e412d91ea07140e088bb038622b4492812d0232235c07588d9119e2314379812f00962a8a467c323064e07d2465c0351f8904b61918327038a232c122812d16062a8c0fa81c5118a077c0ec8b04825b071446781c1117604b400387130ec224340ee8933154e07645a3897983ca2d52499c0070ec2071c0e18803039e0ee40fb80b6921b017c0e68aa691eb2ab45a688f5121a24945858035000e1c4c02f81dd03be2d7c0ec826b0f7611fc1b68b8f091e09f45cb4925838a070c45681c10296052407588d702320914465490d838a070445d81c3115a234c0b38b2c91eb07140e088bb038622b446d8169165907be563802d14aa002c0e081c511ea2ab40aa80531616052c50a8aad02aa2c2c2ba8323038615bc1938b5f03de16644868b8f0226127c23a89e891eb005c004800b158e00b447a8053155523d64bc83230382070c19381c50aee23d448681ef124a07540a48933024a2c1a4cac61f04a524960e181c111ea071c06e892501862a840aa8a1515ad25e619181c70382070c19381c5154e05540298b03029225e447a890d03de075406e89e1124925e60e281c1154e0554581814900a60c8c0e38327022225e44ec899503de075406e8a0b13c3030c56e4979838a07040a48323064e285412281ef13c225e40b38b2095ab075406e4ac58f221d8419f811503991e7650e879c95871e5c19f4577822604442bb40eb8aea15bc0754abb8226110a52ac00b00120c8c0e381c103860c9c0e2802f00622a7452a887311ea22b40aa8053157624340a481ef03aa037456a892494ab00bc0188a9d062e0c9c191831f158629540ee81df15fa2b1252ac02f00622a7457d815514a92b560618ab894ab002c0e281c100622aec0a48a5504fe165c56a4afb805e00c454e800b002e0c8c0e08327038a231445d81ef142a2aec01a805f0d562bec3314afd80620c5c1938323063e2b0c0e8800b15fa079c5654afd838a23140aa8a5495f7059455f4af58c520abc3544ae79852311c1b98c34853b0a7414a81d895cb15fc2c182cf05a617b2027c7110f321bfc08e804f067d083627484468413082418e820c94bb00fc1f98a5d0df51c36117842703d112ce14984c302b21c3407b44af896615842574ae38af215d41c34adf852e3eca24dc2930d01051e086862b028e095c0d682ef0366126c56f41478c56043417a814703662b7e2a0845695b713a42224ad3899a13141b64acf89321f2a566c6790cea125426f497586d61f2c54f84c712e92b262218abd9eae0cfa55ac08f08120eca302c7cb0c0618142d989da885b3e2c2168616953f0dac3e584c707212a662da8a97881a0eca140c28103b52a562448442951b1c643cd4a8b85320762544c2fd0a9a06ca543c4311f1a0fb2542c37306792a0e22d8a52950314fc35184b694ff1ab4358861b0c1915262a482f7096d29f62ff8a7b8c0e29e611b861694ef0dac3e582238a76088a53ac54713ad29ce4fe86c094e308640ed4a6f8a4615ea536c6750cf229ae26484de94cf017c19e87158e2a1e6a532c2a303e929860aa805e8ccf13943334a5f86e60cfa111c4c70445199e1d08f73088d0a6e14d89eb09be199c1bd4a5d8ed23f320dac3d306fe15ea0a3c2f5028e151c0da4a5b8a9615343034a598e321f3252bc367082929565628abb142b07040e28a1494a70d047ab844494a31e441c54a4f8c56114a51dc547035d1e8e36d86728c03180430387a303ad28e627c83b4945b18a412a418d80560632515c62904a5288e04580fb005a0f1c05982d51f61284e14d84de940f132426049f98546137a3b7c76f03f9276e2a289da93df038c4f6c547028e0bd40d849db85ee19c425b498587aa27b24bfc4d7054a058a48ec61f04ce094248ac4a70f95242626b84de918323044ed8113121118fe31f82d30b0a16cc24648b189f2189c1da800f08a922a605c80b3047604121edc5b5011a0f6c1d9423180761c8c39d80cd0f0604e2031c063046113be03184ee8447018c111474b80c63e6a37ac0631f551b5603186d48af7018c2bd432d80c60cb209ec13d00c91bce3eb833e80d71c147a2406380d6018c2c18a0714251bc606989ce8ddf05a44a6406380d60ccc03186598b6a1612329c76d088916ee01585778cb20cfa2b6c53905d23eda2b2c2e90d7d0e3647e812511610d5e478812711510d2640f86be865725644dd816714790ca64fc891502ce2602192ca3b12290c66475898502da25fa035c06b1426018c052406b80d62e32105c0fb00e902be2dd891c814b18a451c406b942602940358a2b16f902965be80a51702) (q (ReplayFast.packedGroup 6 0x130c14986eb0c5a06dc211880b0b361a1229ac047071d138e0e181bf12da15bc18f848d0c1a186c2d986b08923198436941bf8382070c47f82dd0e720aec0df896b0526070c0e38877036e15e4193861712d208bc2138f6903860c9c2bc86170b3625a20dfc2bb0dd207040e188ff05ba071c43b8739060a15d419181b70af20c9c24880d50c2e130426f89690cbe18b411781bf104620a47f084230d820a2c288892f096b192c4b144918d6615d42b38323062e124425b84bd0b66186c35744918382070c47f8739060a071433586691272053c09286db16390c162b381c103860c5c0e2868d096a12dc182866b0cd2053c24884e30e7214d40b38967127204c45834535838207140a7899f139204ac58344e3838207142b7831f0d1a12340e381b7038615e419389ad1122292c4a388d5148a289c3748519058e12e429a828705c6185c523822f084e1132248c68d0ace0c5c25b865f0ade0c7c24681c1036e071426e84e909c61a0445582770dd21ae40b488b9149a26ac25c86890dee124235cc6e9038207140a781c7036e070c479887112622514092828705c612e42488b150fa61f3c35d8fd908961a0c07881588d0307040e18680860b12d42b7831f0d1a12340e081c314ca0c14340c17302da1a4c48243058d1a159c18b84b70cbe071c0e1894b060a1a0445c816910e2109c20d89490be22502340c8ab09860a4c2b7831f0d1a123413b86e909c613740e381b7038615e419387df1012185c34086b9089a29ac0b48871045e2522535c1c7038221f411789ae860b15bc18f868d091a09dc4558567062e12dc32f8a6b0609252e0e081c3136205a44a542778382070c13b4a6b838e070c45c816905ca21c449184270be6252245cc1c7038221f4213841b135e17c44d348ab8382070c0e288ab02d222e2182c30306020c1427184dd038206dc0e18579064e130c3ef88090fe6185c34086b50c1626bc0b4894894cb1a342b38317096a12dc32f856f063e12340e381c1036e15e419381c50c2e2a8c53589ad1122292c46a8a49148e1ba41638293098608bc2138a65058a108c0cb806982fa01a2535c1c7038206dc15482ab0e72059c4e689cf110629ac4e54aa3838e06dc0e181c5128e25b44b58877116625a415482ab14d71ba414984c3045e109c2118a6590161fd434086b50c1529564b58167139922fe0b38519139d1ce60e081c3038a22fc0b388b2896b15bc18f868d091a071c0e081c30af20c9c06a89e90dde224425a822f143912d60e189470ade0c7c346848d1496146416381c1135a14e417486e7036e15e419384b5084620a436c865f0e72287630b8a468e7306dc0e288d5038e22442ba8323084e113426184c1149112d60e089ad0a720ba40e288d5038e22443738575064606dc14382930516289c5248a1b1416291c21384c111c2197c3368a430db2291425a8738941715e41938616940703dc385867e8fb7049414387db035527a60e081c30d2a1a4437846ef8382070c34782778dde26ca09ec27d0c4a16cc36d8f6d0cea27a42648a0304ee094c0058013021a04240ed81d90b0a0854151832d1f5204f450581c70956161c532842d00ea0d9c2ff4a038c4a09f42d986db13d219d47b6829f143a280c35382b10a76282c324858506660cd427e81db0ade08541964a1d8db609f431286750c8a282e13e86250db619d45358f6c940709f431286750992094479d86a90d621d3c3228acd121927a61578af505a609424f0c3d7006228fc1da8ab50e960d524ecc2950509268624387f0823300a408c83408b3f0c9c18f81c3038e167a364c51d0d9125c61b587cb06e211fc564493388be117471549258212152c0d8831106260bd4177826904a115ce2b987c6921b14ec25548f5804600ac1e548e1853e192c26f48df810a19f2237c46f08e215ea46ec3d507691dde044877691b70db421587ca91b318641bd48d78c4216bc358479d8f3a0d92469c5af0c361b1c35748c58f6e0e8245dc45d115b0cfc3cb889b9ea2225244cc45b0f81225e1eb83b0912b11742224893893a1f2a445c5b5076d1d96368876490ff00b47964873930a14f41da486b96ce164c5db477f8b222b2a3a4c1fb0e911d5e22d8abd14051d5622e8a528007000c5414751838e070406f46f38aea071c2bc81c500e601ec01783868d3b071c0e0840901bd0ab620383b28313077c06b4183855a2b840c18575038e070c18f8579064e01f45948081158e06245b5869d040e0f742d880b3156a00b41c4816500951a760e381c1038602dc1d180de855b021459441ef8b322cba0c1cb7301122ca20b2cb6f06ea2aaa097c5750ace15e42b789a108ba2bba075cb2f0b2a2d02025c575038e07040e1856f038a005c0058a55158e00b4025887310d621fc08981111126222c23e864b0ca218b444c889b0526130c1638519025e03ac44b816903062cb45528b210eaa15dc7ca81e70d0904be0e381c110fe071443581c310e60c8c18f8327062e052c44a812716062a8c585857703ce25c2096c31f062e0aca05fc2c70d81012e5638a550382070c0e281ef115a22ec0258165165a07140e081ef1176070c4568a55158e012c0b28b21038a07040f788bb038622b452a8ac7009605940168aa5038a07040f788bb038622b452a8ac70096059405f8005002e04b4097833f0f26) (ReplayFast.packedGroup 6 0x15d419181b7063e15bc19382c70db61234482850b05761a1c3ef8fe10d8218b426f89030526169c18788e905b223c413e81f0858f070c0e08575064613042cd890283d3070c0e081c5114e12e426188fd0ca2240a076c1c301a602fc0b68173038220dc18f856f01da0aec15a890511de1834327863e81db02fc069817302da07040e1852f01aa14b447c85fd11da0b6c0e288a70a5623f432889030526071c4378a0b1202109c11781b70b363da205fc1c7038215e419380ed10fa209c50580d3115602fc4a584c3036e07040e180ed11e6143416381e901aa14bc3ef87f3038e21f44d7870d038203b406980bf1296166c4d741e98af20c9c30b81c101da0b1c06988ab017e252c26181c311e614340db84a90fbe1fcc4d78a6b0b3607a22dec2c50ded12a606980bf129607040e180ed108a0c1418f856f064e14ac270852d1356269c2f889af0bee138c254848d177e16f413b44a98db612a2271c1c106ce101c4d185a5174512a62ba8567063e15bc25484b10c4e042c35784e308a902fe16381c101da034c0e18945129a02fc295852f1356194406a42c7838203b42bc83270dda0b1a4a6c1c101da070c47980d3115615d425f89a911c204444c949458382071c43e8579064e209e21382c6817f034c0e081c301da23cc28681b70fbe206c05f42c78c2e26ba05fc0d30382070c07688f30a1a22ac1828575064602fc31684de817f07040e188f3063e15bc05f89b30c1a190c0eac113135103b60e381c301a605a44388a0b1292109c0e080ed01aa1b9c0ea853111560c142ba8323036e0c7c2b786bf104e1de424682770a161f7c261894b058e137a3bcc31f0ade16cc53f42c78c5a208c7f08827036e070c28586c10fbe0b0425f892d0c96250a076c1c301a605a42bc832701da185c4a440ed83aa070c069816911560c142ba83230382071407682c7129625b43288931029e049458e85658db61302163c1c7038605a443889230186109c11786ed0a6222ac0db84c3058e1f7c3bc87f30426164c0f442c783860c7c2b7850b129a0b1c24640ed83aa03b406942c78d321592076c1c7038605a443884270dda14c445581b70bf217f44a080c50aca0b1c4a5896d0ca224c44a28125097203b2163c4c3058d15960e18839063e15bc2858507129a250c271c2890c190b1e0e381c310e2109c11786ed0aea06dc2bc87df0d0615743f987bf058a07a41fc80f70b4a0d6c023838f127907560e381c301a605a443888ab03820c0c174819703260b9417180d5124624c42f9896d1292252c21384b300a6075448540e385d20b9406a85f31419034e0718579064e034c50e42bf8a721592069c1c501c623540698a4909860a4c27181c3128e071c44881c1135a06dc18f8327045e109c15f80690586081c4fd42bf838a23540e38891038226b40cb819305ca0b8c2598a0d144e06fe023805315be278a034c069084e08bc0c0c181089901a61178068833708bc14982c7037e01a60cd8199061e01b403441bf858e1464213822f09860a4c226855d032e0b1403440d389c6038c0e288d50386071c44881c1135a0c142ba82bf037e0a3c143828b13c6289c50d8a0b12da291c06a84270a7227e40e288d50386251c0e089ad036e18b432586451486034c28984bf14e5138e0718579064e1bb450e41bf81c6273415f81bf038a23540e18947038226b41828575064606dc7d08fe10226290c27184de939b07044d681c305d20b8c06a896d144d0afe0e180e3128e07044d6831f0ade0afc1638a1b14ca034a3e9c1131485156603687ce89c718b432180d30a321b020dfc1c7112208bc5058a4681c70c140e381c1036e070c39c81bf02ce0ae444180e30aa215642aa84bf0972130c4e389c9139a17bc32880d50d761cac27184228e5715d40e0828f051625f44cc864b13f11aee2ba8323038220a440e86d30cbe12f431686430fa519462ba83230cd213022f7c1c103860b6416f899f12da0352071c1c1037e059c0e3888305721ce41828323036e070c18f865112fa014c115828f0d76035407189cb0dda109c50182d9133e25b44e685a7155a03e4088872b13323e542f78684955b07040e1831f064e024c04b820f0631280e147822b00a60c3c03686f681c7071c0e08883036e17c42f989c101c6263c20d829105b62a4450146bb8e720a3c0e381c102ce220c1158053057206dc37382df08460c3c0be882900da03e42a986be8ca307040df8167038e220c39c8305036e070c18f856f0d761944180828705260a2c4cf89cd1332282c4e5842712da0354526865f0cda272429986d3104e1f7c45f8a658c8a1832526c575064613024b6c575064619ac2604651837e059c0e0865105b60b644c7899f03ab07544b5c323064e07c2328c1bf02ce071c0e088830ca2138e11784e28fa71b044e74651837e059c0e0896b13321ce40db86bb0572282c4e58423103a0c7c2b787d30c1a194408989c692d706fc08887388fa706fc0b383050382070c18f8327117e273c0d385bd8b7a081c18c47cf80aa109437bc17d01f11aee0e086ed09c7282c4e541bf8e72070c18f856f037e25b430684e30d731914321892f022a258a271c56f063e070c0df896d091a183430d81c111fe0b7442087390af20c9c4b5861712d2138c34c86b9056a24bc32785848d73070c0e38877045e))) (q (ReplayFast.packedGroup 6 0xaec37480f311fe0b740e288b3038e21dc0db80c50fb624e44b68699052619fc385870301ee03d402380550126254c307863307260d6c1fb41818de207040e18069128e210459480bf0ace0c5c34686910d6e035425b85ad11b22e0a0b3c1c300d2251c37882bb0dd203cc0e088ff05ba071445981c710ee2ca40db81670d220354076895f018a14dc3ed84a9127225b434c40ed8d1a159c18b81c103862ca43788069128e1a4406a84b70cbe210405f8575064603b42fb88d909be2a8a0b3c1c300d2251c15d86e901e6070447f82dd038a22cc59480bf0b7215d419181b70d86204440d881d103e108c1438293051624e434c892f12da035429c86d30fbe197c25f84b5097903ce0e18069128e070447f82dd038a22cc0e3887710822ca405f85b90aea06dc2ad85570842109c20d832b0f56257c2ee85c90bb21bc47de80ed0d8620742118287052624e414d869881db2ca40e081c30d2217c406a4069965202fc2dc81c7038201a439c8167110603b40cb818106020aac16d85ef0d32130c0df86f1117e069c40b8819103a1d0c385819b0b7a05640be810f08360a34079419b965201a40b381c1038e220c39c80ed032e060416d898f05b2066c4cf41bf965201a439c816701da065c0c085ef0d32130c0e081c305be035416d898f05b2267c0e38883057202fc2dc81b70be61eac21381bf063217944dd80990a2e07fc3f9806d0f7a1f7c07a83c907ea17f44e041ff838e070444184270c7d06fe213809703fa1dcc03680f90337011c0298adf12f9065e0e381c1165201a40b38883017e070c37686e90f56273c2ec85db137602dc04c8a8e81db071c0e08b2900d2059c4418221045e263c3d585f3038e0704594806902ce220c11787ab017e070c11383190bb61bc435680ed171506060e08b2900d2059c15c8739036e070c18f856f030215442aa84b9097e130c4e489c70d32194439580d508461aec34689e90c86120a0c0c1c1165201a40b38739017e16e40e18181050e0a4c145899f0d3226644b680d503261bc445f89e9034e204440f81970a6627243368a4c832f1b4c32f8a4c832702fc2ba831f0ade072432288d7090506060e381c1165201a40b3888305721ce40db867f08463e8418786f90dfa215c40e85590326280c0cb8181165201a40b381c1038e220c15c80bf0b72153c30587ab03361bc436180ed0be217cc14889c08337071c0e08b2900d2059c44182b90e7202fc2dc81c30bb6176418c89bb012e07fc1e588f50aed065e0db806905723e840c9867f10ae1c2c0e381c11652059c44180bf0b72070c07a809701320c6419585dd0c7e1eaa0c9c1c703822ca4034816711060ae405f85b903861084213832b0f56177418c80970edd01a605f885900d2038e2c385ad0c3e1612034c1c511aa1f4c34c84c30dd6192c47781c7112207044d68b29036e038c523822f084e01a40cb819305ca0b8c2598a0d037e1a4a071c1c1135a2ca40e180e30fa61a64375864b0c6223bc0e38891017e16e40db81c311fa108c0cd881d13f6025c56880b70bb21bc428c86c491fb071446a87d30d32130c375863111de071c44881c1135a2ca405f85b9036e070c113822113f6283447e85dd0be61bc451e80d50a321b14210853913f91f4e2ba832309be02fc2c388590ef1192e0e288d505260a2c34c8a1b1262192c3e94931838a23541498699050e1a4c2ba8a128c6302fc18f856f0c5a18c452584830b5e071446a88590aea044c521847d08ee162431385848c6324c434c8631143618b44a2c323063e09a2498c62d0aea0c8c26f419b817e23f4378819b148e172c2eb81c511aa15d42b78113148611dc315848c83371ba40e38891038a23540e089ad165215d419181b70336137c34c48fd817e0c7c2b785cf0906178442c8f7691e3215c30548ef82fe2ca2474c6c5084227f2413c1c3038e21dc4a38b29017e089c117891b0bb61eaa411c567062e1d4425b47e58bb21bba396c4270e5a193235ecb290fca22ac05f88d30c5a16e40e081c310721cbc06a86bd0c8619144a1811512591af60e081c311e60ba429882770dde142c41186bc8fcb02fc469862d165216e40e081c302da05cc41b872f01aa1a5429782df0fca241415d81bd10470d2440847e5838207140e188a70c86191447d811511dd1ae60e081c3165202fc46988410e5e035439c86b913d11eae0e081c312d2059c4e54779949a1d4630c8a248e5f159c18b84b70e1b16b446c469996521a6452446f1965207040e186f08def3d3435fcf55000d1a660e081c314a91a4e59481c10386289c4cd816912611a1e04683b48bbf16bc2ef87aa8c9f188c24e84568c7f08bc30545a7845e109c39744a989861f92246c3350b090c162d8808d07ba0ed205fc0bf16510b1e1c4804a83d32a941bc8b3881db03b4349869113a103b64da89ac81a7022c3a840bf8aea0c8c0e381c1036e070c18f856f038a0c1406980bf02e605b4453886f14162404376842701da07a406a877905be123435f89051046207c28582bb1fc21a0c36084c30c5a137c48141e981da070c06980bf02e6071c0e0816d10de282c48084270dda20dc0db831f0ade07a4163870d0fe61f7c2858507120a23ec246860d0d320a22163c0d3017e05cc0b681e901da070c0e381c110de282c4808427045e1bb40e288a7060a) (q (ReplayFast.packedGroup 6 0x5a40e18509127e141c4a181c710e203e44a48427045e030c4558293098616e4036819102b223c43a240f7838606ac49f406d838e070c4388427045e15d42b780f700da1fcc32685a508fa0d0c49e41ab838e070c43885750af2011c02a8f831279069e0e381c300d22ca4079816910e203e44a48531018622ac26186eb017e16e40db859b0e59065e0348b29018622ac1498323064e011c0f98adf03a21a4c092826e81f3071c0e18069165203cc0b488710a62030c455829309861bac05f85b9038206dc0d381970aba1a2c3ef82c50dfa206c0df8913044e03e449f85d9035609dc7de868f089a035417285f3124506fe0d381c30b720c8c18f85db04ee1b5c134892c81f3071c0e188710aea15e4113809b01f20f2c0238055066e0e4449e41ab834e16e40e185dd0bb23ef43618276832f01a459480f302d2070c0e38871018622ac14986eb017e0704210841b127e25042ee89130be2089c06a82e9032e06620d3c1c30a16142413b85d9127d059e0b3819b8aba0b1407b4199838e070c43885b9036e155c210893f0bba17647de82770846207436140f38382071c43e8b29017e070c0798a6b044e088418c898d0bba269421085f3033103ce03481c1038623cc28681c710fa030c59488ab05261bac05f85b9036e03cc06a819703321084213841b134a26bc4d385dd0bb217d418c8277131a0b0c36182e712b9066659480690382070c06a81970a5e23cc28680c31156130c37580bf0b7206dc18f856f0fbe206c0d38277090616bc31486b0832f0c7c2b7868d09061bba0c9c055084a06062de855c81e701a40e081c311e614340618b291156130c37580bf01e607040e188f3038e21f42ba81b70af206044d785f1117217cc4d386830aba26343df82c50b7a031c1fc87cf008e0d6c1c789a2830316e40db85a681e7070459480691156030c05f85b90aa61384296852b134e26ac2f889af0382070c47981c710fa15d42bc84e30c7e1fcc3fa85590b7a14d44d140c380d22ca42ba83230382030c0b4816d1362137c0618b2900d205b40b481c1136202fc2c381c1108a1de2061c069165215d419180c30d7a137a076c4a706d9030e0e081c3129605cc4814069965202fc2ba8323038e070c0348841128e21dc0618227045e246c3d585d701da1a6426f8751098103b605f806901862ca40e18947038e21dc11787ab01e6209c3788227123617744ac85150842175c2e5830b061a070447f81c5116621042dc81b7098603b40ac8125032a24e43ef881b0dae24bc124858481db01a406188270de2070c0e38877044e246c05f8b29128e08bc3d585dd12b214542108309061a070447f85b9036e1d043a18fe10d121b0c29b80ed12bd059e0c88199146a0562079c1c3038e21dc115819a818707040e1806911fe071445981c710ee251c5948323064e059c079819101860314494895f0bfa060418382b5125e064c34c84c3032e06fc0ac4197838601a407981c111fe071c43b80c3125203144af85fd128e2ca406a819703320b741a4873e830307040e18b2900d2059c07988ff038e21dc0618929018a257c2fe80d50dce065c0cc8191128e0b740e288b30aea0c8c0db81ab03921a640c0844b0eb2207c3a186d302b2197c25f84bd0c86258a0e4c4c305261e1a0d5c1c300d2071c43b81c5035622ca0dfc04700a607d44874197838601a40e088ff1652059c4a382dd038a22cc42080bf036e0c7c2b7819681e7059c0e18069128e2ca40e088ff05ba07144598841017e06dc18f856f01e6065e34682a9090618b42c3882301aa1b9c35c869909860a4c3ac8f95032d03ce0e281c300d222cc0e3887701e606ae029819b921e011c46741978936163c34240f382ce03cc0e18069128e070447f82dd038e21dc05f8575064606dc07b806d032e066c34c84bd03020724469892f15360ad4187419b8386071c034887701e603dc0368167128e070447f82dd038a22cc05f85750ace06dc375829309660c3c0908125024e0adc15a893912ce246c49784ad0b9e1784124848c832f070c0e3806910ee03cc07b8727103e01b44a381c111fe0b740e288b31652197c0cb86990966049409381951272259c369867101a9065e0b381c300d2251c0e088ff05ba210405f81b70302065c18782b7056a246c49785cf0bc2064c3328584832f070c034894710822ca405f81c10dda1b9c54d87ab01aa16bc34b85d30b0906060e281c300d222cc143828b127224bc4b6819282cf03cc0e18069128e2ca40e088ff02de0b740e388770de2059c2a785150a220cac4b18181032e0354356819b037e03dc39381ab103e28da0dfc1c5038622cc0e3887700aa01440248953100606f61a18b988357059c0c081c300d2251c37882bb0dd2070447f82dd038a22cc05f85b90aea0c8c0db872900da3f8418781bd052618b425e8698833701a40e181c111fe071c43b80c512be030c4948b29032e03540b3818101e6251c05f85b90bea0afc41287aa832f070c0e0806911fe071c43b819712be066c06185fd1251066e03481c3032e257c37881670a22258c0e08b290a2a0cac2a7894705761ba407988ff05ba071445981c710ee06dc3ed893912da1a64149867f061e1c2c38e80f70356011c02a812712a6259c1b38632832f070c03486f102ce14444b181c116521454195854f128e) (ReplayFast.packedGroup 6 0x34b21e5c46715f10cae1958440879302341fe83d107650e3e1f787d9076d0d262c080d086571f0c3c889de86430c3467243198a3615ea187c1cd0b4218e2186c59319f90c2e2738cce861300ac6748ce706120ba43cb8f510b0215f422284e506da33cc0d3819909a60a6a184c02b08fe110c3e18791067e0dc43bd8cc8860f33a4181c5931a310c0666b859319c10bfe27380891e950ba64b9833e85cf11ec2b4847885cb0cdc2c642df83c20dcc2dd42dd8772277a13bc59904ed0b6e1ee858c85b30434162c4671a49014604685810afa0ecc02880b68587101c4fa42bf93ea163215dc45b1a550ae626c82a8856f101c1d982b594ee0eda155c40712e10aa61dc83b48527047c795817b03ee02e2148c3b906e2200a145c5990513164c68742878f92111213bc59119d909be0438a5c837306e42b64249811a2782117c02b158906d61be81b4818710a406140a3845e028a115c3d510e5089e00c87a4841700b410541ff8b16203a0fec5b111b907ce31589fe83ab042c19041c9811a225a0dfc5b7147106f60848a14835716dc45841a78c423db20ccc6210f45065e26788e08327023c34e418189a627e20b9c2a5121105b60868a4e82cf0bc4540407189aa01c2088c62b1e750416315887881f3136423f845681ef007c1bc833e81eb0a840af40f3885e040a078c3310b0903561b9838a817f09ec06a829d017d035613d8109017e095c1648268818715ac2b8842b06aa0d4c2c58476817f042412940a3884e03d4051863e80db14142af850280d308540ed40558506076a029c31b063a3c92028c42f020a034408140498382070c05f85b9165201a4024816d02e6014c06a806d00a2153c2a9852d11f2015448282bb0d86206442b81c3038e070443785f10c7e240202ac1c103862ca402980d500d201240b9816d017e071c437883700aa16bc34b85df0b0a23dc2f08319016e026c5634055863e15bc02a406d8382070c0b68173106e0c7c2b7868d0d020156397848280a307040e18b2900a603540618069009205b40e28173114e130c0e3886f0dd602fc2dc81b700aa0bfc16d88ed00da014448286c310361f7c21385f31201014605f80c30dd62ca4034804902da05cc0e081c50386229c261805505fe014c06a806d01e61c7c18181c710de16e40db80510d16215c07b88f701f203c418c40f9813607f207bc0510b7207040e180f680db07040e18837063e15bc28585090a0e241447b88fb0b9a177c144848280ab07040e18b29018601a4024816d038a05cc45384c3038e21bc37580bf0b7201543fa806d06320adc11380f30aae142c284890511ee03de2ec860b120103ce40e85b9038206dc0e1855d0d860144482406d8386071c0e0886f036e01b42ae8421084e23dc2ee890080db07040e180f280ab030c5948069009205b40e081c5038605cc4538293038e21bc37580bf036e01b418c805501e7142c28489050bca23da02acb2903860704034804902e606dc06186eb02da071c43781c5114e0a4c0368319098602fc2dc8055120a03c62ed85a7120101b615b8227084501560618b2900d201240b681c1038a070c0b988a70526130c0e3886f0dd602fc2dc81b705761b0c211881b045e089c3ef8901063210842ee88f680a7030c5948069009205b40e081c5038605cc45382930986071c43786eb017e16e40db86950a5e0b7c02989050a160aec361881b103a1f7c2118421084e089c47b89010bba0c62029c04905be01a4297869501862ca40b681c1038a070c0b988a70526071c43786eb017e06dc029850911ee17642f28901063208bc15b88e480a702fc5948069009205b40b9805105be14bc34a80c3038207140e188a709861bac0db8683103e1242028c1c3038e07044378421084e23dc2ec89008093030c3758069165202fc2dc81c7038206dc0e188ab098601b4316858711a601240b4850d10fa211441180d50a5e014402a84250326014c3ef8309044e206c36283190bb609da028c0690382070c59480bf00da161c469804902d2211441180d50a5e071c43e850d0c5a030c45584c30dd606dc02884210fbe2024078405180d22ca402481690382070c05f806d0b0e234c422882301aa14bc28680c31156130c37589a500a2014c2e481111326044c2c286411351014e0e081c710fa06dc4d78a6b084e0602028c1c1134a268c2ba8579008e0e441a181d4809302fc03688d3165201a445581c70382070c43888f302e203cc02a8051009224f402985090a0e137449f8803037a250a029c069165207040e188f3038e21c445580bf00da161c46988391046035417485310c5a030c14984c30dd606dc02980f71012202c3ef84230842109c49f89490bba17647de40f7898603c6330849a80a7070c0e38871165201a445580f300a6242c0e088f3017e01b42c388d31072208c06a82e90a62030c26186eb036e088407889230d061df40cb40f38382070c59480bf00da161c46988391046035403488f30a62071c438862d018622ac14984c30dd616e40db80f301ee252407c8309044e244c2ee85db127e23a413b40f9838606dc45581c710e20704479853101ee25241748167084206643f2893e81ef08bc213816681e72ca405f806d11a601a426e8b8a80db070c0348b2901e605a445581a70a12141c4a180f7017e2ca403481a701e6))))) (q (q (q (ReplayFast.packedGroup 6 0x7401c85e50bde15046a145ef8072117c14385eb8b2234fa143c4e701120a1a2f2c5911b1d178600e84e30b223c342ec8dfe8bbf177c2c88be28bbf009c2eb85d90bb716445f745d9808615022ebc5911885174e273808908be0a1a2e7c03906ea172e22e879d090e166423d867d0b9617360448d348b9736541698d5e87cb007401c83e50b96138e00e815509c5172e7698de30a83022427383fd1189138e22f8263152a296408e43e589120b4601c837508ba1e720cbc45d06e6139c456415b8016003c07d815b01ba152c0d88311062a081c0cb415b81f6002c182842907ce15a41c3815a859b16446da42338b22386210dc00b001e03ec06e83050b1a0d140adc20b00ee0a841198a3281eb082c07a8076816316445ff40538212002c007857f01f6037410d85e307ca065c058831b05a20b34128805302b5086e07d800b078e288c2b4856b0ade0e1c10d820b00ee0a8425f430581f6002c0078821078d0356084810d001e15f418284e301aa3614013840d147e0edc1d98ec90a820ee461a803502aa3bcc1bc81e714cd1726013826308ce047454689de82b7056c03940d589c60c14084810d001e15f42068a3f076e0ecc1dc85411d0635bc7548c1b01aa1c542d14541801e1502240c1e70b461204508406780ce1e522dec03900862f822d0c55704a1138e271858b0b4216f473f454181f612342a080de8b7b0c141fac40d00560fd202fc45d0056079c01a815506f203dc38a805e8b43138c2d08304891b003c24645a98b8a16a40e545a78b0e16962be86db14f63daa2d1c043004e0ddc0f38a608b43162c20685990b2a164401383f51cda0b4c771455d83ee039c05a42db87ae0b6a29bc45f004e1a1c26c84450f863d543b082938016003c13182928a5b086479e44e3881a0afe2be8a3f057d0c1608683051c620f4608685990b2a382c1698e4a860b0c141e844d581ee00d43eb448d81f63cf406f82f985f206c2182c57d060a103401483f588ba0c3a1e8ce33069f163c2c98e3905a6381a187c00f0afa0c2e1db83b309b20ee4529430585ca103451f42e58b3216547028e2d05a709f453842c58f922a52144c3bb048f23443ca41ad89ce0d3c220415f84c623020adc15b02be135403b4197816202d42948fb080a306b425c819700a204342a883370afe141c24e850c840702246654051858a080c00782e500a2336414e82590afe02fc13482c904ae09f41238d210b1e349a123c2470f86138a123c02b0ec21e440e6848d067e168c695420385ca014466c829d04b20cdc2bf824706920b1405f8269063a0b4c10182c903ea095c0eb827d12ea17d42f583b913be1e5c7a886e509c6349469087c11a4d091e66c82e5058a002c015829d04b209a412382d1040614da028c29d051201441344289860a0f74046828886131e647a982bb91420cfa0cbc4b90afe0aec086819708b2114c24e83f48603165c1e84197835a12e417282bb021a065c18042e9893e0db20cbc2590afe0b0c17485970b2634b424e845308ae14b40cb819913cd0ba60158cef19da163c678849d05d21e6c3cb87050dca0c3a15dc4b9061215742c982bb1a410c2617283010b420d6c18485931a423464185802b12e20fbc22287c70ed20eac667430999d633b42c7830919e1168616182e48b3707840ef8bd28aef0eec406456d876e0ecc29d87248abb33bc22d8cea8aaf0b3c1034509853e137a25ec3bb100512460e181c7016101461ee831d05a2080c02844818e0e1d9a16cc02b09790a260058481053a02e4101826884ef09dc1448ce6835b06b424882c508b215fc16c8453093a155c233850885b3117416c455b8f020eaa248c4670921156604483bb06ea200a2abc4671a5d1556175832c8aa7101456742c588ba0b122a7c2eb0a9d15462bf8550870b0e141b6455189262b4c229454f85da076a29bc0b903b20ee40ee870e8a6b15f410b81db05ee181a299c6db0d4d14c60f681d88a5f15040d7452d8b0215fc2be85610dbe19e414d86728a570a640af450788a6141c22b45098b1e34aa190c4010c2218120d6c321035a1424286ccfd0a17163c68145098afe120a283c51b08f914162ca85911a5912fe10182010659120e0868482835b0c8425c8cfb19b200ac25f81ad1a3a334c281c4e70ef611141b88abc89c7110c22284e30916163c66144e39a3e139c66a41ad866e336417381ac891b00ac4ef833f07720dc41b6836b08fe12343e18442891b1d8435281cd039e18ec0ee81f70d66075c2fa85ea835b00ac2bf80bf091a1e6c3cb87051ea21b940d68263061e330a0d6c57f0886122c1318a110c7206b42d08d2c891b00ac4ef833f07720dc41b6847f091a330c22184dd89361f0a246c26306e200ac22187c31eaa1d84246811d1422126c004815302aa077403c8bd2897f336401582aa897b1d843c886a5039a0cfc2d58638897312a467b44b589ce0e7a259c7971ea22a52254c59119f9126e01587610f223f0450844919a261644695448d84c62844795811f023a168c0fb817b00b202e40168bd2835b09f41288a17035a04c44cb448384fa094a23dc02908f31f343cd844306ba0cfa217c04107f9109e086825288471d9c0e644218a36148c1da441b87fa1f3439843fd811219f21fcc4e711290fde27383aa87eb0fd42cb858f19d90fd667883d18b26) (q (ReplayFast.packedGroup 6 0xf461e2808110290e6e040867c86c70424632429786ee00941cd859108ba0c3c1b1847b0cfa00fc084829687370ddc22e802500862a543e6867d06c7020416d435f86c60d7c564439798e20094708438f8afa003c40a867d07721f3445283b486ef016c1b0c591192d0b8e6c082e31b410d7622f8a9485c70dcc171432b88b6297a172c7c11b39016e086805a855315f4007817902ea13641548118851314fc27f405b80b60b4209bc3b90525016e084813707ae162c2be859100b6354c29b8da280b715f409b858b07ae16442ca832b0b321a1c1ad805b007e1364244844705ca1f14144813d0a6e3832195ce510a6e3c7a172c00b026e0d6c1eb805b007e15f451f83ef0d0e136422387c50f3e0d941b8800f06a6108421e853d09fd0afe2c88e84826f164409b8e84817708fc05d4289857e39f46ff83ef010a064414442dd807e237a14bc40d198504de1ad81370afa0a5c343802909b20b7444a87cd007e19f40428dac85bb15f414b835b026e1a1c01584d911760dcc22e802b007e11ec33e80851b9d0b6e2c88dce852f0ee41ad813702120a5c2c889f31aa50a5e015803f0afa164416d838b10061e4c3cb80850f3e3d4469f8489052d0b6e1ae873485131c8c39d8288852f003c1c78364851303343c58138843715f453e41a982a6047209bc4b907ea08ca06ac37317fd02ee0eb81db052e07d202dc05b097102c603a807306e2077406b405f801e15f425c82db152d016e007857d152d014e013826308be04da027c10d021212e406a803900a6013c2c5858700b638c47748d851bd230d47648ef31dea009c02f405b821202ec058805b0435017e044803506f212f202dc10903520424273808900be35ec6c3805b1b11017e01a828900be39fa144cecb116a3bf210dcc2717d630e40f1c4e701120eec1238736817738bc6d78bf91c4638cc1728e3480b7117414480f6809f014c06a8109021a013c7188ee91b0a37a461a8ef71de6009c044826303ce1dc4211404f821a042406a8053009e162405d81e30436016c69c8d8b1b0e0986273845f03ce11140adc76d1421016e00e815500b637b40ad8dea80b700d40aa801d0016003c27380890ba60ff43b880071dfe1edc3b3871303ce0e7c3c7805b0772157210dcc3b17d62f7461b8c3904c6117c01384e7050e1c0402086b50b1e302c61f813d1879078e6198d831dda3bac0cbc02702aa056e131845f03ce04de08e8765142102ee0848e2f1c6e35346d78bf908be006c0ad404f826e02ec0588197009e06a66ec8d3900be37aa027c01d09ce02240d48d7b1b16117413185d3112a013c3e187671eaa2844026811c8353007401a85d31d9a017c77f4197984e30ec5f581e30056139c44a87c31eaa1d843c882dd052502ee7178933017635346d78bf902b700d414341379c623ba46c28de9186a3bdc764802702aa00d4044826308ce1afc08e40b19866360c763805f1dd5014e06a8109091a014c2c5858702b500e625c80d5021204340cb848d007216f4058858b0b0e04dc10d81a9003a15620d4cbed15ce30a4624802706c104de08681090b7a38ec6d98bfd1c8e389c05d8e4901120ddc25e40b1821a04242de83d1016204dc6cd8d3d17c2022401385ca826f043408483d1016216f409b81a9011237e42408df48353007400387130b463aa209bc10d021202c42de8c4b17da009c04486ff0ece28440ee876b181a078462340b19e1231046c684811e0900e608484b901aa065c24680b10b16161c0d48261026e0cac01c85ee86c3022425e4039803a00e4084837508ba0cfc3cd85cd0cf90cae5ea8bdb17ca0e6c273808908ba0eec45a8361065504de084858b04c20e5c00e858b026e0fc42c88dde87e3007412e43978b16178402184890b0e162c1cb859118550e5e013845d035a2fc445a83bb072e0caa130c5e50bae007409b85911da106a60d482611a622f5c6a98d4b1aaa0b96273808905121e9a130c4890176098409b82e484c32fdc4838c00835302ec6a78bfb026e3892058c0b1035209840d4810917b217ac01c80270ba616446d142e388ba0cfa130c02704c2138c12e85911bfd098601385db04bb010c244841a83c7117422f8c2e835304240d48bdf1a76364c01c801d04c6117c6c781e714221d9c3888f530dfe047c0b584448353306427185911e1904de1ba845d09660cfa058c109016200e470a81371aae34c422f801b050d04de2448039001e006c0aa85cf07e217646db8b23163e117c22187c50f861aac39d8f55026a04dc08e818f05c609ac12e826101be06a453880e7146236ac02d81e30895176600d8489007206b422f85911c9d173e00d85d905991236246855f0ac6158451180f5068a0e1a07ac0fb001603d22acc5911bea3b642ac8f14832f065c1f245cb8dfe1d9c1a681e71b2d0f9608682d18b223aa210dc5911e09014e2bf892504361624029419787de0354084857f04660b442c38589124a014c0cb8039003a0f942f285411a7e34dc1b985ca832f17845ed8be317be2f54015819685a308cc1f780d50212177c2c5815b0736007416885cf0bdf16446bf42d1891200742c882d11da217646ef439b8bc22f945ed8bdf17aa1cdc1dd84e701121e543b4839a8bc3010c24480270bae17645f48bef08ba0dcc3ce45df84660fbc06a81090afe249410d85df0bc2) (ReplayFast.packedGroup 6 0x19046e5438f8a6e116c2eb435d8c22161c1ae430f80be0ae622e8407061d017e29b8039071e0ae401580251c5e38d4639858700bd0ae61c780391d1e00e422e804f09c61a042be82b90ece1fec01c8dc91d2632441318a111e9a18e42d586d11585138e22e853700720c3c343858709c51a1e01c840d1a210e3e1c780390056384a1c7c0391d1e1a1c01c838f1b911a1e01c845b0d0a161c74b46858a6e1a0e01c8e948d0338cc1a78cda8cff39bc336c5931dfd167e0408c588a6f167c29b83bb0e6e1e543b481370ccb36ec326c5931b9d167e29b83bb0e6e1e543b481370c9a00e46e483f9199514de32685370b3e1994336845d005225c42c9841319d119b629b8e9e8ccb167c1fc86648b3f14dc2cf46658a6e193467c466180a2313a322c1fb0c8919363308537007600a422e86410c9a372a330c03b0a6e00e43268e8e8ca3164c775464d810e22d2322c0810c8914de2dc83370afa0cac29b464580520f140be80a1068114de22e80290c8a0c3c20685368c8b00e43228dc88c97010440a464588ba00a41c74641873a125219dc3bb09ce04dc3d687b30f223d44500833a8c7f15f400782b48c230cdc2be832a8c1f00ec52045f18b2637122f7c41312e102ee20f8413043229c43b5806f017627ba037c41f08260864538876b13de01bc1b545e58dc605e2118c2110461174e09b877b0f5a0dc440345bb826e1dec3d6837114a1169e043893a8b3f00e47474537807233da271c40d1a250ad60c982b4896b00e474b44958f9a1e6c15d430988ba00a4184438f807602141c742b9801e1e647a989df05721112240c5931c110fe6007841f043229c420989ed01c90e7601d88de870b00e470943638afa003c20382b70f9615e42b385750ada169c256435d96b20ada195c00b001e101c15b83b30ade15e42cf83ec85cb00e46e442e3892a0db216fc49507090ad655a840905690b3652d81b0852f02242738f42826f022425a405b821a14da01cc233052e04dc01c8027021a042427185870b12366c6be84bd04c6119c1b982df067e16ec6b0879703ba0764372827d05c900e609b81090072016c2c485ee80b70a5c09b81091ae500e614b8137004e04241ad845d00b6161c171832b059a0cfc4ef8373077a17cc01c8362865711740138d3f1a860dcc19582630f2e0b7c2dd8f511a6607744d081d904fa3512171c1370bc9016e14b8137066e009c084805b1b22350416682e2807300e42e942cd8f2e3d441fc4137852e010c166835d026e04342408027073a162476c8ddd0112001c3b08a1103ba078473581d904fa163c76f439d852e0d7409b82cd021a009c24080431bee02241ce80070ec228440ee81e11cf2076413e858f1e3904de1ae82cd00860a5c0868591005617642338df5011210841d38007102a32d43688761026d0d762c8835c8b9b18442c585891c010d7616680431b9e183c3e6802707f90b3631f859100b60a5c2f885cd0c5a0d7214bc05b06b60a5c0868109059a14dc6a78d3109ce022432083a1073e0fcc1df804f18bd19063d687b30f223d4439b83610c67117c22242cd8b220a5c166810d1c8d0b362c88633059a139c2448089052e0d6c22387770f8e0fcc3b4804f073e0efc63b42cd852e0b32319c591052e016c71e45fd8052119c40a42c58776172a14bc2c5052d17ae1df8f310e2e0e7a1f2c08907e60b7446242c5858a0f921cec10d1d510b162c882db058a162c1ae825d804e09721aec04300b60d6c786845f004e0d742108632858b0e742f582c4807300fc01c4377821a0dda2f5c5e50bd6043408481e31add17ae08485ea8bcb016c08485e4873b16e42ac839d021a3a0c01384890bfa0e74021841b1b8d17f62fe839d8c820eec015804306b61914086839d1b9919161dd89f28c83190431fc5910c7d19062c885f1005619021cec08907fa1bec40187b70d9a0dcc1ce83f31e62013c65a4643821a37c2320c48900b60d6c22e8735152a0f14319c7cd05ba18ca31fc05b021a3c12319c04f196518567b585a50c2a3e2a318c5931e2918466f185871bc1175e2eb8ea08c1f1224398460b87e60a322fec05b0b223c342c58ed08beb38fc2c38e408be736842c38da28be3016c2c88df28bc30c1479e45df9c36161c70e45db8b0e3ad22eccf150b0e3c5a2ebc5871d45173e6c885871b25173678585871e19172e04484e71eea16f622d86ce8b533d3454683408b471c243b3455d8b223a7a2acc62d0b19016e02d82328a6f04246a840a18fd60282271c1091b3112f60848d96897337dc2c38df8890312042c385891db9120676d858b1e35016e240810b00b612ce2c88d7087e304246b74377821234f202dc05b00860fc41bb8591021a12e42c4802309663c540fd8df504c6020479944b9821a3b62240c591090112ce78b858b1db112366ff85871bf90fc602183f106ee043402d8591005637d423384208903016c754444b821a31ba1f8c59106ee010c02d810d07e23c5a211c3c503f602821f8c02b00b6161c6fa8f15010205f41e281fb129d0d866a5858b1aad0b1608485ee80b7016c14bc59107e1016e1b0829700b6010c2c882db192e393c010845f01020b121b0c2970086016c2c8836105b6008c040867d0f9a2a5422f8eb4857f07ec2d44297852e162c15f44218102098c37b43f5821234d21f8c1091ae1))) (q (ReplayFast.packedGroup 6 0x2b5c15b4047897a117414182bf00a2011c2c380b519820d8c66340b581761372023c2bf00560144005800f066e33146c884e7048e0b541dc83bd008e079c1bc80f718ce06343ca81f70ed202d407e83aa89bb12f414182bf00a2137431f8cc5197a161c0f0834d198d137625e845d05060afc0288593099735946af85871ace0d8e26e85bc85ab00ac0288cc517ca091c1dc83bd05aa319a1a6c2bf00560d34382835c850716e408683370b1a0d8c14184bd80a204346b742bf80a20afc25cc1091a610afe084805100b61174014897107de0e3c028857d057d12d608684bc85070a0c24dc0511ad912562bf84a70ced0afe00782bf1a9d112e014845d0a050f1e757833b8b1e3aa2141c45d067509d613a853081db00a422e82aa80e30a0c253807101d90e567ab833c80e30764038814e86bb00a422e8494857f2c0c15b4051821a0142118c02518e905ee2c98ea882671d6c19f40b9803e0de401a880280a3014470b8395008204cc0288231021a02e40448dcc817300ac005800f0dfe001c3b38f5504c6119c2258f2b069a3d3440a811f03ee07841dc817b017232d2154c02b057d04ce028813304620aa4086802b06ba02241ca80410aee0f1a1cac051021a04cc11884e305510d760288305821a3732154c10d005600e40278de9194e0aa415fc26308ce0e52154c3bd00563bcc24d8f310d9a1c243b187950fce0afc1c5423180a2043409984b51d3a043431f8cfa845f164c78241538b263482099c10d00560144005803b060a0e7404281910f361bfc37d80070ece12143a68f55026608c4131846708423cac1a68815067e04740fb81dd06e2054c0aa80cb045d08c625a813306ba043426540cb87720214005800f019504ce01d802b060a02140038f550dfe1d9c1ce879b021a0144005813304c6119c210834d102a0cfc08e81dd07720dc40a98155052608be03c8bca82670434028822f1d3a0c1425a810d005615f4007813303c2156c0e9828d07de0dac1d983710772183a117c10d00a23a74015803b060a02143318191096a043402881210266077411883631cf504ce015803b060a0214331873b0df61d3437f8767000e0e743cd8191096a15fc0e6825905520a9c128826b026604e444f822e860b12d408680510afa003c59a830500a2043425a803b010e0d7422584b8896b00e408684b4872b0ef42d440cb816a02e4073817b01960e540bb444b88ce098c01586ff000e3ccc40a87671eaa0ee408f8293013a112a2ecc49d083d175e2ed8eb28ba7164c749457381123a8a118c1d903ae09ac118455b808200ac02880390bb23bcc2ad8f050abf02242bb455b807201447798041005618fc690808503220e9c39e813908fe14de20387ca8823128c20887ca89c733ec1fc8e5a899701441e344b580a23a4207ac4cb01e90f1e1e38eaa89373bdc2c38ef4878f161c756435d80560eec2d34305856e190a028c051078d02562c98e1880a30c1404a805100560d7422d849b0112193425a449b86ba116c015809500a2138c2de82870f8601047aa87610f22277c1dc83bd09360a4c64244e386ba116c0158305012a014401c84b500820b0c40a804f077a31b225ac039199217bc6df43fd805617ba1aec35d0b0e025402884b501120ff225ac02b012a0d742c38051096a138c273803900820e9c37d8f510ed2156c33f44e3812a0d742c38e60896b02541ae858707fb14dc2718dc4860b0c141e3c0951c32164c70143858b26383a182c051010e00ec01c802b0cfa001c182845b092a0a1c24d8dea860b00ec0288087005619f43e6809506ba161c18284e713e20144043803b00560d742c38095060a139c01c867f0cfa12d2182c5f11bfd02560288095060a02246d64305812a0c141c283f919b10c1601d8305078e116c01482c2878f025429b85de860b0e1404ac35d0b0e014401c80950112021c041866107f2372204ac30508ba00ac028855f12e20fbc1fe802b060a11742af84950e0a1c6402883c700760d742c383f90129157e028845d060a0f1c01d802b00720b942de87c30f220d041de804f093632a21e3c02b007219f437f83a7102a0a1c24a87670da20ee41de829318d90c161ae858700a2157c2b9830506ba161c1e34573860a1174015803b0585157e0448dd281fb0fbc07e44b58f961edc2eb43c787f23402182c35d0b0e12d216ac00b001e0c141e38a2301f6157c05980dd05aa06c418a820681fb03f454f4247848e0d022acc5931d650d761ae802b0a6e386a246c5931a510d7619b855906b90ff627385730b790d7624680510a6e0d7434285f507fa00d402085d307720ef467f841307f2321c2f08c108beb139c2fa448d8d0a0d7429b8cd1091a164c1fc8dc28c23139c044867d0beb1f343db855b8e6211fc2ad45d787de0eaa271c59309190e3e273857311290d763428051010e00ec33e87cd0f6e0d74273878886bb14dc6e842c38cfa125215cc4a300bf103c3e5405180be01440158e15004a00ac19b857d057218b4161858c861f039c0bd80b28587003c1618ac1056d0ae62be800f06b9014602f8537061e0ae402885f519ba116c2f7405180be0c3c15c853700a211742f740519a3633342c3845d1a3a125413187191e9a014462c409599a6333c3308263039e0b6408e811f012a1f0c003812915750c3e02f830f071e) (q (ReplayFast.packedGroup 6 0x2c206bc1f716a202c45a880d706620054076810d1741035e5578b9b06ea035c0f38ba28163071c0e280b08dd30bc4159406585420192262c1f30da613142a184b08dcf09f4034461789be1c3430b46e5811a140235fc2f5029a06ba0d8c6bf029a06c221dc2af14590b0e21d8de705863ba221dc43b1df613ac6f4443b89ce13946f7423b84760812081c43b0205155614a85548503085c1404179810a05e236fc6df0dca139c2748ed68dcb3b842758ece8dbf37946ee84e51bb51b5e36b8db91b6613946d846d79c8a13ac2748e3a8da718ac08684548d9f04444ec810482731ec409c46c58c7a13fa361c4af095a131c1b546bf821206c2213c62b084d090e39088288207090c08142f38c3a115211bc2f3046e0cb235ec40f0f5104760aa801b0239069e0cc8a13034d1aee30e846d08a514ce2d985328d73146c262853b0af51ab63568f9c8d6f020c1de839e8d6310dc2f342a589ae0a9426046ad86b2088c22a46a78a7a15ea352cf9d06aa131453742d585aa395a34ec3d706a90d3e2c8834e83731b9c0dc428386660a0a241c623090508ae2d8822a81df00bc07741ff8c3a07fa1e4c5b507911a662cc8e5c8d2f0cc479646958b26325a07dc0fb0116107c20980df1e7a151c17c406f84161dac0378241848210b2298c5311d3d03c630d85af0b0e03c2349ce630b1e3972348ce770b263c3a347c56109f91a2e36386a682371b4408d42cd811e086420682cd01c91a1e0c986868d1313641844687811e0562342cf350f191a0604681588cff01043084445880e111422184d908fe19861b7888a8cb70ccc53442b5811e0ad232cc6c71f11190e0848d4e8c8304246c146398212351a302c1091ad517be2ca8ea48a5b16542c88eb688f73a64225c58f1d250e6e2ca8e1e86bf1acc1af438f80562b221afc1f70bd90d761318a1e8683165475b40ed8026011c7b880ec8617165c74c42dd8b223ae216ac5911cb90b4e012839a81db03b416982da81db0b4c0768dc885a7117401482d5061616542cc847b06be0b741438cf91cb20b4c752430b85aa1174014859508f60b740238013001e16d41858585081a189468142d582120d7407682d508ba00a444a87c30f220d047a887cd1ad60e7422e802901da3a3c67b8089071e0a1c1de880107de01046488c170a5a395a1aec45d0052042407680470026003c21e83370b6a0c2c2c2840b081a189430f81af095e0b9c6b5835d1e063454245819113890d7656d87cd073a33da16ac4e909ce3bc2161c4e91de103b621e80ec857f0e742fa40ed81da112c2f78121008e004c00782c300520b541ae8413057d03b622580ed1b95112e225802908ba0b5402380131ee2104c6eb8ccb010e04ca2f9c58f1a310c8622d813280df104c20f8a71043201bc1b584c706420e422f7c0470026003c08482c31ada0b541f785ee8be304246a045ef871e0fd22f2c86d1c9517862cb8e1e8bb700ec2e7c087097916a670f858f1c310c2e22e80290615169e363865a8abf165c2c98eb68ab7163c73a45418b2e3962298c58f1d4914962b784fe8a07164c65a4179832205e2271c0711d55137627387f9026d13562c98cb28997164c64444c389ce0fe2101c087040504ce0998970897b13941fcc67d1f921edc3c242bb88b60aea195c45d05aa04ce27283ef0ffd01c60238071026601c4076c0470026003c08482c280e304341fc80ed1d3a0fe4076832b00e20b541ae8413021200ac26140ed865603b4038802b0abe04246b780411cb50fe6195807100560fe41ae8225021a3a721fcc3f9021a04241958071005612f4261c2bf1ad912f619580ed1ade12f467d42258f361edc112432b808e130c099832a89870434261432b8656130e6e683f505aa104c6e58ccb097b0eec038802b0b4d12d620487ca8733021401d8191096a0e9a184c085007606442f283a681db139c1dd8071005603b41f783990f5a1ecc3c88f51067a227c22340ed86d61f2c1b8847f0fba0e2a038c07101da0c2225ac73d0271126e0848d4886570cdc2dc85b50655113e29288a887a319e42fb87ca8757122c7e44363803e13521a6c08719c90c26038845d1c2a0eec16a8805010e104c66c42d5805211744b842c3880e16d40ac87cb0b0a15b42b38575145d0afe1ce8cf8856f164c74f42ab8b2e3a92147c02507a101c608680711d510a0e2db8f768267004c099422587760224409407180e204346d9420b882608643028a7081eb03d4105418d8cb619540bfc29f140d01c6038810d001e2d4c0ac40b58066237a038c10d0052164c74e83bb01122034084807107f2354401d8cde80e30434705405580e2015405a89150a96275a0acc5b5056d04ce32c844f0a6d03f62c78dd480a3163c6bb40478072014408480471ad5036e27380890776091a023c05107ea042402340b5922a01c406d8054809b129c20f4047857e00ac0288283016a011c2f9846704c612d41a6835d06120b0c38c87050ff6047c08e8f4d1e5618e40bf828f009a089426181590ede1d0205ac0510112021424d863f197d011e15f802b097a117415584bd08ba0a0c15f802b00a2011c05a8503057e01442e78263069a0c240ee87fb03b2226413e8d94808f011c25e845d05060afc015805103c200f41a6867d0b9e1e6c0998540816b1174265404780a215f400780470c7e) (ReplayFast.packedGroup 6 0x1034069404b8e0e00ec1d386e3013901265b58049005600940258ac1038e070c378404b8092009400b81c70386050c05340498e0e0c7c193804b0126028c0248191040a0262024c0a30096012403580c1037e06ac004845900fe1c1c01d867d0f36071c0e2833f06e201d40f440c180d61c1c051803b009601fc191831f064e0c5c488867d0f9a030422e844281831c1c23f84890a6e2cba051c0a31651026e244809a8147012c024806b0e0e071c0e081b703860c9c18b81c50146023c54880c1025e048c075821d02fa21d445788fb12ae249c0ab8155032a0f041e182210335048e2ba856f08e903ae38381bd0aea159c0e081c3038a05f445788fb024a049c49a896104fa12b2060c5b7037a13e41d780c109f2101c09e84c48183101c13b40a3809201ac0df80a3018a2bba051c06b009216dc1d9840700d61c1c0518489018a2ba2051c06b009216dc1da84d9009602043838b6f0137010c7e4404b958e01ac02485b7011a028c27d83b30aea15e41c8804b080e059204cc09b013101ae0358b28813b06440ba86f903dd026e0e381c10386026c47b80971101026e0e381c10386027404d886e80d701ac1bd82d30f6e020402481c10386081c06080b716e62dfc5a483bd03f60c941cf40c1840e0dec040806b01820ef42fe8b82818315d42b7847d0102071c0e18ba90bba05f4233870f10e902de2c386588163137c339406b8e0e01045ad806b01621c1c01a8aab001201ac0e381c500ea01bc571406b8e0e00ec021804915d22bac56e80b700d62bdc0788af901820aa455c40c180120302035c707007600d455081c5038e002403981dd15ba010c5748aeb00d60dea05bc707007600d45508add00862ba4024831f064e071427d8ab9077a02dc078820f15ee07ec4648123013102de56e82a915f101ae0fd806b044902ce01a803b1541029e0158ac080932dac02480eb0e0e159c0e381c3063e15bc18b8ac7056602cc05b80a70dca1c2c08281f703062d245558259006a3cca1bdc1c703861bc456342ad89d63d2a024c0490a65074627583088093031402440eb863e0c5c07540c5811e2a62024cb2916d600940628707063e0c5c1598ae10d12012204cc1c70382070c4c088eb013221ea075c2b30a4902ce2b381c7038615bc00b802b1582029c37280b2818b0a9c2928049018a159c2b786e5022209ac082825903061364383850116d6023c5948ac715c2009401d839d073207bc3cd847f02da11645a48f33013a277a062cb6b0ace15bc15380490386149428081050c560cd40e38327018a02dc4a285570b620dea062c2a70a4a04440628b5b04fa159c2b780490a0200a40e880eb0b6a0ab20e8c2a70a4a044413e85670ade0124280810504b2060c26c8707158e05f40e8819315c207be01d81911255074638381bd0aea159c2588b6f02da010c22c86f6818b159c2b782a70092149428081d1018a00a40f740c5862e06f40828335038e070c19380b7128a155c2d88587018907be15380490ace15bc28082a70092060c38380410df61d3415380490306136438385b50766101c20681ef158e2b840be819102ed149602485670a491c9e0138fc8858f059416347258b0617b2390c19315c11c2e016870b09f51c7e30d85790ade161406c858707cd1c76008800d09211c562d7832f1ef11c4e2c38a248e1f026c48c470b81ae1242383c1bd160d1c0e04187328dfb02043ea42c7812615d42bc8031058d16ae22e838e89f7071c0e1802d0165037637e80dd16c506f608481bd09f616ac5ad46fd83be25e2051c1c70386124405180b28183071c0e180b70166023406046f1840e02da0d1c3d503451bae00e81df1e6d1a162d788d88bc700cc7e440af815e247a27dc1c1038a13ea2eecba90bfa2e422e8c5d11452049c4ce45d1825604944db45ab8b2e21aa27dc27f029110565c3858f16f5081e18f8327040e0304197858909f5030620a8327063e081410381c7038603042d580b3002213ee29985af09f616122d5c327063e08140168b6b012615d42bc83910ba2012a060cb6b082a0c9c18f82050126081c2ba8323038e070c2bc856f038a161c26f80c1016600b40fa839108fa09a402585ab16aa2ecc559826308ce233402c88c08b570c8c18f8269038607141bc8aa7156e119c1318a210b5623022e8cb7b06f22aaa060c327063e081c2c38b6b040a07dc19181c7038201f404585dd16922e0c57085d104d2098c2338f33132e030444645dd80522daa2e8c5750ade161c23e45338ace15bc28080a6882b035c18f8327040e08141f18b6a871300ac0e381c51006001c1b88761141201ea0c4c0370d0904b6310853281bb079c0f28b4681af0c7c19380a3040903167b286ce815b071c0e28074814f04b402440a3814e02b405183b9063e0c9c10383dd01ad028e19b81f7077215e42b7839307ce0fa42dc85d10bc6177405680a70312028c5a440b1838e070406240a38dd6024c0e381c10de202c405180c584320372051c579066e15d41c483930ace071c0e0841502ca211c416885d10b6031405146f989b20a9c02446f18b0a0e4c27dc567063e15bc18b86290c5613ec377c2b300911bae198801501da04345bb41898ade15e419b839307d202b41dc8b4903ee0c8c18f8327062e1bac5ae8aab03120de45bd46ed968e16645a746eb83ee)))) (q (q (ReplayFast.packedGroup 6 0x1b2c32a8ae50341105630d85af0d15103e1d7815f0f950ffe213811187a20442091c3fb0fc5029e053808f02460ffc4c243d18592153c03483d0813b043424f809d02d90b36166840d0a69100622b845507cf126423580b887bb117c1318700873f0eec4f2839e859b16d416643d1853a02ca1e5c00f0afe114c24c84550aa20dcc276837d01710f0e215843901bd0f061358398876315fc33b864904a50e9639e81348383103c0e043a38012050a1d0c4a70a6d007e015801f17e90e361998ff08717189c19a8f6e871300a4010801b179106762c78e9e80ff01fc0ce437b8b2a3aba0e4c7cb0fc607221b9c00906a60e941b5436586ca10fc1d0432d80160c9e24e832588ae0c8e22987cb11b614f428d8ad301710c7e2c183d08633188c24e850682b30b240ac43178a7a10a405c42f38a8605c2176c4cf03310ba61eb80c481b316dc06c42d3990a163c64542c786220c7410e42bd87aa35f2148c29106e6239a148c7d11bd50a362ca8da484ef180c11585fe84b7096c6ca849f1ddd096e24e84a11b0502c62bf80b108ad092627c84548487020400c83a684271b641218212848f0e041b542378b16187427a422b85f612da113c315096d089653882190ce21802111c35306a2002c2bf845484430ebc1d8857d00120d6210dc4070fc611ac23485530171004620383b7075e00441ec83cf0baa1f2c1b586bd098e02e2107c5870e4a1952103c523024f10c405c4125840e0494463813111850496092812713b9081e4bd88b7025625da0fcce131d2a07ec64841f185920bb405941ef8c4a28920f6c3590316086a069c9850b1207f406981a283d711a405c41c99eb2057c0e441e9803e00945e141c78a8a17fa0e2c1e118120dcc60540d597f203545fb41c38a86151430341c1880202e20dfc6bf036506f6233845f1d0506de22e8e88836b36b463581fb1ba106ae2f3823d0409067e75083bd1d0d00460088f6e833b00840be81ee813b052c0a884d10139066e01c8584832b07ac0f680b28327150c1aa842902e1012630e846d0092114a0c1c4f1017105d612b82530a9e0b24059404980921ab20b8c0490d490596024823682bf012435c4159809215520abc0490d01050e0248158825f012425f4123809211ba08cc04914ed0456024824881d7012411140dd809206d2031c04900c5035e02484ee81a701243a540c180921b5205cc0490af502ce024832c8007000c22d8246816301243e5853d11b6114c2a88318815b01241ea818b00120562053c08f0455028e024851b08ea127446d86a70f95027614c816281330e0417440938b46089a03dc38d126d0126024841480d700bc32d4049809215d4191831f0c4a01ec035810d012612740f986bb04d2041435180b0812701ec2d9807b00d60124383857506460c7c193813d013203640f882690306069c213847f089209ac37686f30126164c3dd8aa880d701ec024832f037a15d42b38579013a16dc7d186db01b21624035821a813b01ec2b3856f09fa0266024832f063e15bc7d1812d0b161624306407b863e0c5c3778049065e01ec2b3856f00961402049c1c3038a2ecc55980dd02bd01ee18f83170dde01242c5856706460c7c2b7831709fe09a4159810480d7069c20384aa809716d47b240498146024c024809907ba02740c9806b16d601ec565804b15e501ee38380a30126012404c83dd013a064c0358b6b077202e4053837100f602b454e8aa1009700940be804a80f71c1c5b58049077201ac05c8aab002e029c1b88707014602740e381c500f625ac1b5836d07de11fc059828d0f160e62059c0930e420272053c093013a064c38380a700762b82053c093009202641ee806b16d60ee4401802b004a2b02051cb6b0126012404c83dd157e0094383809d03262b6401d8a9300d60ee40e381c1036e070c0e2867d0dfe1e6c3b380a3154a029c03d81dd16420e2c4ef81cd071212ec23282bd04b6045408c81f9114e21a40cf819d084a1132053cb6b0126012404c83dd157e0094383809d03262b6401d806b0521028e5b5870700920ee403580a28133024c035804916d60ee438385790ade0fb4046870b01322a94051c0b9167102665b580930ade15e402483ed011a1c2c06b8029013a064c04c806b0772200c331873b102a124400580a306e2024c0c98b6b0e0e05540598191014e0f2a059c3710e0e227409a40a788b2024c0c98049025e0bcc1d1836a814701241dc806b01262dac06b85790ade0fb4046870b005202740c98099102a1164331873b0922002c3838aa10bfa11740c8804b156e2ac4089861d026a11fc229409d812601245b580d70af215bc04e83ed011a1c2c1638490813b2dbc035809300920f745b5809d004a1dfa04ec707008601245b583b90cfa1e6c5428b7a80d72ca40428ae1012601ac0408ac68127024c0518183014e2dac2b780490aea0274316847d07721c1c0e081c508ce05542e488e3117a05c459040a7954a022455740a396d60274049804907721c1c2fe8035155502762998b830af215bc02483e70b5e2dac06b83e90e3a1c7a04cc0b30e0d024e2bc8575038e15bc02483e9005a07145b5870b00ea0f9c299838700e60dc4045807d03ba2dac02483b90e0e03c4049802b0716200c3cd803b0e0a284457c409396d601241dc870715ba2c84014860e80d7) (q (ReplayFast.packedGroup 6 0x3aec1168109019a1624131845f046e070c08e8da0846f08b408480cd0b12003c0f3815b00a6139c0a18d90845b04340668589047237f42f881971bed04ee013886508fe04ea0cdc19b07ba170426e41a9810a00ec507413b88be098c3f8822d0f8607747aa81a9027508b6508876d0fe108a61bf82e281eb03341c080f510c906be51d81af0a961f2a0b9c2a11515053e2bf84a705721254026867902e61b840a7421387021dea108c3e106a5070e0668589011202140e18f0a840303342c48682838703342c480391dfa18fc69440fd81fa373a096c45f0c6613643e0863b1ce21acc35a812d1ce5033608682130b26033209ac4e7010e1f143e3873b0e9a1da4087878307ed03360668457019a011c6de81350072399c00781431cd208a41168109057e356a09ac0cd008e08da066c047038604d411d8e830212011c6b48229045a011c01d8dc70322101c14880cd0422076c135827d1d16122c3f08730819b0644042803b019a1c8c3d783f682ef15f40bb41c387de04d20bbc607038619c4361413584920804149410f8076064409a810f02ed0806023823b0f96080423f82911b8e1cc4114822d04760804148808700761f3433e8047053f009c70842938476011c6b480550b1e3a2a148c0471d0109260238e828473011c2e640d587de0352114c047007239fc11480470471056e0ad8632848b0efc01082fe847b0784029423b808e00e473f423980de395211bc5931cd508b60238cf4837306e43b8876682d71fbc319412989ce18ca08fc1091ad1014e013826314221d9c3888f5308be18cc029811f088604a40b586fe8453164c109411d90021b4408e421f87721372109c0471d09081e007814284030dac2be800f0f960edc07583b283e3164c74241e989da02e20f2c459001a06da0e9c3d104ad051617a8144839b0c6c18e86170cad071e2a18a56838b00bc432838101860bcc1b540c381861f8a0dcc1e7003a0732008c5b7002106c62c384248337117c237418588da08da0b4c6270491056601581e882a3004c0cd404b8666012a098c02b067d0496018869c822f188c19641138a3a0c5a081c4cd040d0396010842081bf009c14940578016003c07280df0206015c11a4103801e0f0c4c540d5801e086407240c18b221a6205ec1fb0f1901ee1df808309ca3d2a03bc1fb19fd01ce013839680c7165c62640598a86071a02bc43506a90116243848b1ad50036241842700e60b3c30d85870d8e195414f85af06660cc41978335008a015c006847f00b208f410085e702d2018c09684c080c715a42b883e880b30a7c30d80b302b20bc420a8679098215a434740578b5e1abc354853f09fa15a42b2404581aa10c4358400d8c361b1c21385870caa0a7c03983350662003419982cf0b5e011417780c1025e02cc11d823d048a01dc2f3897f00f615340d884c90261011630d86c7084e161c32a829f00e6003416785af0d1a054411c8057030a179c1ba823d016605640f882d705e2153c02c897f054a01dc32f8103017a011443088531092213c425853903a6087c1094045808a20dc41d8843107a12ec20e81b8808b0cd41978331022e018c089817d008a11742cc8ca6808b0cd41978331193e328464e80450835044e08985931bbd044e22e8dcc80c70cd4197806302fa370422e8dbc80c70cd41978c7d08ba320a02cc0130c36161c36386550292049442f883f022620ca02bc29f02a208e419a8013065e003419982cf08c605a420a806303ae091411d807712fe0524092805900ad05a628e84fd0ac60fa20a8c2b1025d018e17d806280e7186c36385af016e120c199833500e601ec2a681510d5e1b2427e415180e602dc2418333066a01ec17e85af0b0e1b1c2f4861b0caa109c14f81e480f7105428e8f7e80e7186c2c386c70caa02dc2d785e90866120c198833502d2004c213815100f6091435482f700e505462d786c70c3605440a584d7038a1aa43098158838b19ac4f54169899204ac20a81318cd208b2095c51d0a7602e203dc61b0b0e1b1c32a848300f6049619a8331095e13244868669082901ee095807a81ab134c1c3407b89060cd419980b700f6147427e407b8b5e161c36385e90c361954213829f094101ce309826480b3214442a81d31099015e198832f001a01cc1148465024a01ec02c8831105e20d402b816905210166198832f0452174402c80d5038a303a095c5870d8e186c32a8427053e158436e8679098101ee03d8357026204ac45344a1882a234c17881e585920792241c5af0b0e3eba088c48304fa0442248c6db0dd10c7e198827f0c4a0c7c2c243658cfa1e843db836508f109961328267016511f62db84f9075d068e1ea8589034613341ac44758f323d4c15d435f87ba0d7c237c6531e5511966b183310b223572001c3bd0005115e01480271c0906f62b185b5037911562218cfa85f3037c17c80e080930cd43118a248013003c004858b0091053e0d9814e881713fc1d7437586ea102c288851312b5102e1ba89570a32298a1bac50f0a2a145c4b24057865e0cc406a8057038a30aa02bc05700b220aa0f2c613016506f62058a7c81ab06f406a837906ea38ca0decbf71c52079470241b7837a06dc756444d8b263c2a21fc10b0c5609ec21cc11104a50da6201837d06d10f361e680b8884f186c2c385a6884b) (ReplayFast.packedGroup 6 0x323c6e38cf5004207ec797817d0d9a23ac48b80c90df50066203836b0666004407885b50c36161430a815701b214dc263847f028601f43438391150e15ac21b847d075e061c30185ff09b2059c34d8a751d060e240d780191b8e08247e4803318aa01dc0be80af065106be68485e31859068e22181a31929060e05c83ed0a760eba008c40706d614dc26385b50506004409183450b1229f41d786dd0305028601280a1067906b62c78e84803330ac2c78c3080230a0c2bf840706d614dc263847f028601f41b881570b1a004426c84f909ee13c405c838303ca00620d1ce831d56385c3228dcc832f00943ab41598b26311a093c5931db101de629807719b104661b587cb094a049a00cc687003102d61b583430231006600c8159067e1e6c3cb8f5108aa11146e68445016a306a00cce83191e33d460a80190bc504661b589d5086204640818523093215141f6841508e5016620385b500b214fc33040a7811e0f540d181fd06b218f40538476832b0eec2e3417583761464539414f88321b0207cc0050afe0e6407c830881ef325c0ba81ad01ee161c02984ca81ef03dc0ba8589192e06b4029819481ef065c64b8175035a03dc2c98053024a320a07bc02b00a6161c1ad85810afa116c2c9814f01ee0b7c0d9829b03720dc43af836d06d6314423f84070076110c0d78c808373116c0158131071e1e5c0dc847f1ea2050c0cc8c811f86323207bc45b178a03dc1b1874708fe107c62880870a6e320207bc7c30f22164c07b8bc4837301f42be879b0f2e19f47a8803b12de31442de82b5190106ce22d80050afe094c12c850905b219dc3e18a04829f197c630827f029d06be04387c8835b325c2c78c988163001405841a984aa095c3678295062209a20d3c4f309da07ac0b64175992e164c0ba8c868337116c24587ec832f325c2c8858f032e014c6574197992e164c2c88c7e832b164c63e414f8b0e322c630814f18fd05e618981b282eb014c2c78cb8808b0994022413593b615243e5412984fe053a092c005093a02c208ac365067211e2087c27b008d03d63cd8954819b074c12940cb832a075a055c58b0b4a15c40d3405384fa011e03480050afe05d414e8252808b10ec5158271016500e6002800b001e0f5c7ac8125007202ac0d28ad306fa1024202844f017100e60028115075a0722002c03901ea011470c800f0286001402280cd008e12e402d86430b261dec1c08053017604241b08bd71976117c00d8033050d014e00280450c71001600280451b59013e1bf849306d900160228005021a385a002c0cb001e050c0658045019a162c02780050076010401a8053026a3902029c045019a014c0878cdd01763822087c045019a16242be84e702d61dec1f7858f07021f2c5e68bf3044a3012029ce3d04262ffa027c0cb008a03342c5804f1c9e38f422f877b050e0e0400d8bfe809f0114066858b009e0e1402780cb008a0334240845f0ef60a1c2c9838100362fca027c0cb0176032c02280cd0b16013c6718cdd08be1dec143838100362f32027c04f008a03342c5810f00a639041228c78821f02140658045019a162c087845f1c8204a409681358426300a096c191010a05541d288008253117c02280cd0b1611fc43285f50f72300a087c191019604840d780cd001610f406180450b16003c0298e4109ce043c23f836d0f9621941a2837f068e22a437a89c6821f139c06581ad026a1102029c43d008a014c27386d7027a3df2029c0850196011406686330f8a1f1c3e68f510e761d3433e8801021e04d402940cb809e0114066858b0b1200e42bf8e371c6604346d78e3108be164c703812d1c5e139c09484dd0f8a1f1c1df858f069e1c8c3a68c731c72336c0bc86e704fa00ec0c880cb054e1682096c039008a38cc0868e310b26381c0908197025a00ec1668cda832f033401c8045001e15f42c58e371c6636bc0868e310b26381c1da83b309b20fbc31987c50b1e0d3c3918e3919b609f43ae81a8825b011406680390b1638dc22f8daf1c66013c2c483b906960d141e983d718e6061c0be86fd12a21f9c2ce81f90b8903d60228e1280a711fc4328bfa809f03342c48e1b008b03d401c860501ea03342c580391d2e03d401c8045021a3a42022c1c30336065c01380f50072014c0ee804f03b209ac13e81210ed63a6467b80450731013e02981e1087a117c131802701ea00e40968719073a3d3402781b8825b1f343fe812c838703d410041b998fe08f4653419b807203d4749419785ca03d6066858b01ea066c6e983f51b9e04ec0cb8be683370c1407ac10d001e066c07a81431d3903d608680cd0b16066c7568263004e04246b78ea9038602240dc8c1b07020dac1f781e703ee07ec64a80f519f600ec0c8839d074e1bec3db86e3090a032c7e641e7821a066c04480cd0b163ab41318ea9021235bc0dc8c1b004e070c7958f330ece00ec3848cfb1e6203d464a419b801e050c0e18109019a162c0f3836b07de066c3bd8d6c8337009c116813b033508b6751875f07ee34041ce87b683cf009c1b88381045a066c75a8c210ae605540f388ca845b35b46b88bd904c235d20cdc26308be014c1168c1909ce066a116c11d03ce022474f41c3819a16242c581c3045a3aec09d8c1e845b043406685891d55070e08680cd0b123aac066858b0b12))) (q (q (ReplayFast.packedGroup 6 0x2b405c4121821a18ac24f832303a904663158438820f127406441038c460c9a055c589015504060868335024a127432782df1eca1a7c06c40ff8db6066426780d881eb0f4412940ef837e052a074c0271c2d03766b58697197d03663398a130cf102a60b1815d053202a2064c62b021a0c92054c10b1eb5018611f84350152018408340af88da1874228407781921264249807707f60d9c1f380af044503263f18499092601dc1f380af0441031e01c8031071902fe2c5861d031a149c28f818480cb124c24f8499070202d405c80ff00ca03ba05ac03108d60842056c37d06a210a43f140a185f2041c11a8315124101de1e983cc80b31edc07a4011803a0622000c5b5080e0044000836b07421f2c2528059086e01dc216822714f901de20380010f96125c252836b0742016421b80b90b6a0f6420780ad00ee02360d68e8a80ef00a420380010f96125c252836b0742016421b80b90b6a0f641d7840f0a3e1364309815708fe0dc403383330eae01dc046845d071e3872046c4370b0e06842f681cd040901de20380010f96125c252836b0742016421b80b90b6a0f641d7851f081e184c0ab817f00ee083c0d8820480ef101c00087cb092e12941b583a100b210dc05c85b507b20ebc28f861302ae019c21e80110d0e04041888ae5017e02d2000c15700ee019c21e8011080e16d434383330a6e11fc2b6807d06d60dc40468001075e0ee405080c70076341466583950419031e203801100ce01dc29b85b5087a15b41b58371011a0ccc343807d00020ebc1dc80a1100500061b5837108fe10f426c853b0d8600047e480a1805600946384001800200ec020875719ca34040298140811b101c00885b500ce10f403b853706d60dc423f83331a6a318c6bc84e9041a00940cb87c31aea1e4419e83b9078a0ebc6b9853b0e1a1b0a03bc067087a004420385b50d0e02340918a3f00ee136429b847f0ada057c03e83730702111c7a880a11a6a318c5ec8cbf0066090a050c0a1007600d45e740a19f9200846358c53025a2f1a046c067087a004420385b51ad202844fa83c907b6023453e8289111502866e3868719ea021401d806700223a342748537191e11fc7e480231c21025e773858f1dc901de203853706d616d41d783d5014101ce2c98d0680cf101c033888b06d60dc42da83af0772023403980770d0e33ec64a8dcd004a025c3078d6e812f101c033836b0a6e131c2da83af086200441d084a50192025a033c011028601cc03b8537080e0dac1b8808d040e16d406e80670c1217fc02c89db0cde1b8412b80eb0565019e06c8e171d56325406383c500cd037606e80770286023400885370a7613fc28f83a901d2040629b8011040e101c2da8687066604041d080590c2608142f6857f021e02d4189827904d2094a080c36b098e1b0c7b2810313b604042ff41038c4a095c12984910a1219d2080c27302ca05da074c011028601dc29b853b09fe101c1b584c70a3e0ea410385b50d0e03a42f6857f01d6276c30382c700a6043c25640eb84ae0b2412940e980ee004429b853b080e0dac26382070b6a1a1c16782cb063a0c447cc824f095a09ec05a40dd8022050c03b85370a7613fc28f851b0ad6101c1b584c7075202342da833301ba161c2f385ed0c2608140e681b081bb01dc00885370a7613fc2b58207080e16d453e89db0c3e265412b82670922059a06cc02b0461031e0fd8c9480cf019c19e40598022101c2da86030bfe016411540b5896e0874303407380e601de05a840700ee0dac2b18011080e16d421884370766180c2ff836f093a08aa03bc0770da502be27981e880ef101c27984ed0172124c3e540738022101c2da8073075e14dc29d840b0a36036420385b500e60ebc00885370a76102c28d856b00ee0e8474184070b6a0ebc29b853b06d600441d181ed045612dc30183151f1501de03b8d6e80e714dc0398407015e0daa039c077080e16e41ec80730f96125c08c407780ee031c06e83d51d05037603b80c70022101c2da83af0a6e14ec205851b01b302b474140c78022101c2da836b0a6e131c24e849901920ebc27680c7017103261ec83cf017102d620385b506d614dc24c844902060eba03bc077016a086c1d1840706d6050c29b83cb01420d6205ac011080e16d405a83b3075e023427984ed06d614dc263849d0306031e21b8276816b02d429b4097812e29f205ac40706d6126407581030da501de203807706d614dc057ce83014303742a281bc812f08ac25b8603062a228a03bceab1d06101c2da83af00220ecc29b853b0816147c28d85210ad6048436186870a5e02341d182470d8a07b4080858b0cd2306c67d820900ee06446fd8c6f1bf206d407486b5110d01de0508077110226e447b89bf137a025c3178cb68143260c4c3898910f618bc0748cb680ef16fc2e089c3110a274c0638a79132101ce15e8d988033163c6074011880e055c1b581430a6e01f400880f1003201dc057837100e6117470b8c951b9a0f140fd817d014101ce06c807308fe0dc419f87971ea2068a057c0770032101c1b58333002203c42da861b0b0a18b429b847f06e23aac2d585de80ef14dc0ab8207080e05a405a847c8033101c1b5801101e216d40ab820901b214dc263814300fa1a1c00c838314fa060c54484f1075e0ee42948e871c22) (ReplayFast.packedGroup 6 0x16602c85970b2600140098fa31d6d01362c980091ae23a4c02680e680b3009c04f805901b601042c98009024a197464b80490106139c05b83ab1d66053c75b409f80b2164c2cc80a50012049405e809f009102f600b802b03261a5c765409f89ce0224020842f07561f343db8e85052e3a4c75b809f1d660cc434240a5824a3a7a02cc59900b1028e2c980d080b301642af406389ce012202cc5931d2635c40b38128806f0204649402f912a1f0c3c8813106e21dd2004c125009200240178599004e0494004805900c6054c002800b01da164c6878d07002200dc0ab8bd2813b165c05e4063801200140318593014a3bca031c009024a0164044803d09ce018c1d58593001200140098fa3014a3c02031c593000a04240528d8680b316640138303000a004c01e80850cc61cec02c8191014a3e8c774826d1ddd016600280a50c8100be002838a801b00140098f708013002400681250516164c2cb802f1a590026013859901b60024006812500c616cc0ef8085007a1bfc3b3867d0c4e0cd40a38593013a3e8c0178a111dfe175c0a08058813b02142c9830b014a02740b882591456041413582a701f20342031c009001a04942c98c3700c600be052862701fe12740b68627093a0c641768452802b11fc19240098b32003419a85d3014600bc00a80090c4e04042af40a3801a189c2af864f093a0b7c051845281cf165c75b40d18b2e369202cc0591cfd02f67d18f18801b009c2cc800c8157139c1f2400d801a05ea049c1a502fa1fa2006c30d001a174c09282b70126021401e867d0f6e139c1d38f510b260fdc1f780a5088e11fc2cb80ab1d6d024e09282b7010a00f433e87b70ab20a5c0f8407386620342008c28708b20d641dc82fe801b0044092800d02ee0494008800d024a024c039409f9d0a16f475a4073810a00f41d38f51000e1e442c98ed101e20aec786400d807a1944006803107c601ca006c651010a00f41d38f51050e1164006866d0b7a39fa049c08501ed01ce0d7818a8023049405e8073024e027c0498d0d1a2e348c62d801117a20e0469081e10e921d9c1b587b507de1c0a008c01118b5024e04f812700e604943188503065e08bc1df8093012203f40ac409f824e01cc092818d032a065c09280bd02ea12340fd83bf026e1eb438d8761013e072c07381dd05c2166a0cacd0b18ae34441df81370f5a1c6c798418d824e049405e8695007a1bfc3b3818d016e15620c6c44d0e92078474f417d88b2087a093c12700e505de2c480a4829f188438a41278c521c5207bc03d098502de1df82fe80e702dc09380b700e602dc09280bd007a05dc26185931da1036e09282b6816f06341988125016e00f406d8c5b1a2e0aa469280f70c8a120c69140f78552349422c80f7001a348c79887170d6d03de26d84e1055234941de8aed15e21a3422c8461001a348c79881fb0d9a1c2438d87630fce1eb40e785c5032a1c0c12f814e81b700f4092817d18b2117406d80f682fb05d427383bd0ea905d60928cf8816f02dc0ba8c9481ef03dc0524175831a02dc0be8125017a19f43db86b7024a02f41de8815100612ec33e87b7000e1c6c37f87e70d1a13840cf870303f6065421185c3082e3ccc160863502e9067e0f28eaa82fb049405e80070e360cc4658817d02e63c2421184831e0d02de09280bd016e226c1d340b789ce049426a8125017a001c3c8845d13be0a3c27384d9024a02dc0728ea2816f0ee4092819f0b5e234c2c386c7034602da0c6c18d024a02f433e87b7035606b465386b71dd106b605e83a70cfa1edc7a881ad194a16f414b8cad195600340d7c459050d06b605e867d0f6e1adc74741ab824a3a442738e8e83470abc0d540bd811202142cf406780ce1664748409383f6024c05e41a18002384a0ccc02118e104962cc8124832f164c62e41938056008c651418d807a33da0bbc5931d9505ce23380e4824b164c0008e92823b020c63540fd805e0052056c17303e901560ab8005069101266e5811d1b5a015407e80490cca34d40bb8dd7015a139405d8203199600ec01383f8815b08a41978dcd0c4602b424e8893024a036606c85f70b09014e0888052823b03f409e866481e704240a140cf86ee050a02ac66501fa01540bb407984c6047203ac03507f1019608681190192013c197802f07022864295836b00ea01e411f80cf00ca03ca024c0491b8d06260a881428093199402480fd030f03b40a141858066060e04383f882ff082c120876a80e3122c01a8fc8809337346e380fd05b601246e480711ba101260bf8005009105fe0818dc882ef0b6c6e440f5821218a413d80f50e9d05b6229864703310506197858b028103fe056849d01fe0434056849d0c46193c229846913ce14fc06c401183f6004207fc62501fe05b20b8c0370dd505a6084816680f7008c03d407180e2040a0b3c4a704fe0ec418f4165824a0e2a0afc32f01c5057619785891449055e01788650702064c1b540ad815a02ba0a6c0471eed052622c800c817f052453a814c80a709f4312832f00a6076437381c51eca07d418d829d054602fc12840459f0e01120a5c0531ec9050e312827d019904b6017838106da030c25181708253129c094831e82270cd40048a18817f19d435086e8815f02bc0ff804f02261f2a056c49d0932124c2c5846d017e)) (q (ReplayFast.packedGroup 6 0x3b401584e7009e00cc00180850c3e038c066827b0ef601846b9400389ce116c19082c508ea2a0c0018c9b1af2309475c8ebf0ff60ee4087828104ea19ec2d6812f0c6e17b2042c58f1d69013e2738182809700940ce401f8056007c01d8e8f009e3a6a00fc331007600ac0ce80870bb6066c76180e30aee3afa00ec01f01ea007200fc0f50cbe005c012801f091616cc01580f104d603e2012c5b50002009400b8337011a0214002810902a2012c1f8861f04963abc257848f1d5a06dc173835c810b009404280250b2a02360008e90810b050c75740599af203cc76240519aea03cc7604025804a005c2c880ed02860d02012c025002d011e274815a804b03b40a1800108f5007e0158e991b9235ac042803b091611743f64017804e007c1688016803f005c00f8025095204f4079855d010e0fcc25984890cce0b72012c0170a0a005c00f80ab0bdd007e012852c802f009c00b801f19ed009613e80470095007e00b8cf500a6143200bc017003e009473f8625065e09f40a186e7008e076c0ec804b1eca085c02482c30bf219d415180b314da247415383090c09009623d8017803e000400b8625014e09f402981430dce076c0ec82170bf217ec02486df0cea0dac1518181016624741538309023d005e1e3801700b202342ed84e5004a35dc3a9810904f60a0410a81d9010607740ad8ec0804b176c27281850b1e35c460e810f0389005e00f8051012e009400b8753021209ec087821503b2055c04f40258002021c01d802480a30004028401f816202bc09e80f5003e0f1c09e803b0a62021c01240b1800202be09e847a807f021c1f9803e815b0a1c024403f807e19f408a826e815702ac024408f845202e203bc015089501b600680150a5a11ea006c0bb001901861b8839e8087164478c400d808600340a1847b0086003405840438176010c538827d017d010e05d804314e209f423d4043818a01dc03684e5011e012404480610912010c393406180c216440848a7104fa0a32047c4e5018a01840248a71011209ac063849a80db01dc062806100da04246e584e9015e29c4135824d04fa12bc013808f091202b404d816f148902be0628e1480ef01dc03080c51d4e0424538804904fa1654057407794e209f403b40c78912199c056818f01a90316030821914e210342da816114b6051205fc37b1d2100de044803680c302ec0a180b100c2219c77c406180c202c474d8e131d1e3a6401384e5009201b40448a710ed609ec0ee8d6b095e056c24580711d2e27dc4318c170f8e038c43f86cd1d2a3cc464840b5911e38e2058c1430a5902be12e8da8811f16546ca40618cb6023c206821900c20312056c043091204e2030c0e100c2075a054c5630ae212b41b440a78662052a052c409011e01ac06380a080af102403580c700ad01ae0ab800500d501d62728074814713ac1f2409f815a02fa048ce1101da385a041c265132901de2ca8e5280df002c00780a701a5009633e8024809f139404383aa804b17d40244017809e36a2001c0250005005600a85d9002d019602080351825017e0418c7a802f005c2af8692803f35dc00ec58f1ae1005e00b8015082629c40bf80b1043204d409f401780de0056000805f0002005c00f80a9002a0aaa00bc01f002a01dc00b80911c11005e00f8077002a0d6c00b80a91cee032421f806504b6311400e80f7009101de0918077034e07ca00bc017002a156a00bc43f002a005c024802701ed007e000801e809f163c6d3401f802a013c00f81071c85007e00f809182223dea027c04f00bf005418380150222017a027c015009e024408681030d21024602780150a81013e00a8121021a18ac08880c9019a11fc135804f1b2a3b5401580f8809f0054315810d019a0324135847f0242013c01580f9002d017e2f98d1e80b3000429840519e26163c788404f8b1e3b4200fc5971c11005e2c78d8e802b005400b801f07260244052401f802a005c086862b003e044c02c80b1020e013c02880a2809f005400b801f0726041c086862b0192033409a8889009e1004073812b06a6027c0f6405180a2017a051c10d0c5606a202fc25301d609a418982b2803f007c02f80a28153188c24e8331015e036408140a3802a0266014829e803f005400f8c15003a384202fc381009e0dac05a81c080b3127c02f809880a30bac142831b0565005600a8051001205942f04015821a040c05480510bc2014402c812101460e4c3158049010e00f4086801504d6094c12b8259054e3cdc0e881e11e410056086862b009200541cc40a98602014204cc10b093e026402780ef015205e40b140598b2e01461c980d7021a048408180590092142c07b8050819702cc10a80ca81af0434081869281630e2c44480050162039c06b40f98732012206cc0050f9608a406c40f781920ffc23f83c081e30cc40a64057800a015a053c589014d039e23483e681a3022408e40bd82d204a2052c3351431027e21581c6813b117c1af40599cba04341c9843f0192046423f826b009233f41cc8d70809b100c3f140098b26002408680050026016404e40098b32164c026809f024a01240048e9f01123a4c0208027000e1c6c05e8f311d660294742814f01cd02f664b8697022e039a052c027011201040b983bd1d6a0524325409f80b23aa2026c5990099) (ReplayFast.packedGroup 6 0x60004030809500030004005802c8003000400380128003000c000800d03e20012000c003002600040068005001200542cb85930042325c06d8eb71d72189405e815d1ae23acc020807a8003000c00680050b263aa40018027000200c400680050b2e164c00a8021002e003c00880410006009c00a8021001a00142c9800901b633f42e78eb8802f02f475b401180060054010800d000a000401880091af2016400880171ad90006001800d000a07c40098015004200040034013800600340bd80048017000c00685990009001e001800d000a036c0018007001a00142cc8021017a000c006800508ba166401080090026021c2cb800b1d89004e001800d000a0ff4180400780060034002800908ba166401080071af20cac04383fd197d001e001845d001a00140158041015900160128001000a001c2c4801f00260064730801b18f60f8c2d6809c800f001c72f4019800e057c72f400b804e0062002ce590036007c72a8e5d18f6004c02b8379180e001403e800a80370cc400f80071cbe397400080690b1e39540258e628027018c72c400b88ba00ba003c025000600a472a8e5b001631ec01180011cb200cc34980bd1ab2001c73087f7003a399403a8c06800f000c72d80070276301a005c0291caa000c018800f1cb6000472c8693017a356401d80130016301a009c0031cb6009c00d80071cc21fdc00940298006396c0148e590776005401085bb1b7500b6000802080530004012c0150043000c024800d1cad007e0018e5a80370e4c019834d0062003a00ac003001a0302001c0150222000a00ac0c100a2005472b401988ba04ca009c4bd1cc9001600280728023001406e400f800a1a5a005c13b003a3982003c45f00f10016002810d0019001600382d5003e03b40038e55005a00e400f8007021a00a40378e5909ce006c005803702120014007801300220094208804d007e028402d83ef02d63982008c005000e007c00d810d005201bc72c800b006e00e401e80210126004401a801900c900f62738c8b012601dc0388bc48027007c003810d00de396427380050026339403f81ef05a500e608480071ab100a600381091ab2006c00f80071cbe31ec0108029007602dc0414029800e006c63d80211cbe007c08480050052301c01a80b700863962014c0250051006e00381091ab2003c00d8055003e03b40038e548037007c07680071caa007c00380391cb200b4603803501120014005800f0036055433182ff0d560ee41aa835906e2116402e830f00d900b60038dba805301ac0d2803d07d61fa200fc007021a003472d4007800a002c022810d005237340168e9d011203a41f88041003e002475882ad07720d6422c80070ec23d542758013008e325406f8ead08e2165c757804f0091011e02f80e51d56038c756402d8052043403340298c9a00a408480490b26011c33f8d708053009c00fc045021a0014009800b003e126c70b8dad00823dc471084e900520ba470a8011003601240168bf480530014005802918e200440408e1501360682022c10d01220214004810d01da3ac4022810d01da3734084805300820264002801301120ab42cb83bb1d5e07bc75540858212043402980410132371c74180490002184474040838002396203bc01b00422f12036c15502362002034c6931cb20ef403683310c321c4c21e833700d101b673080011cb2172c6dd40699cbe395472d81e31b7500ee01d804119c901860068e0280bf02242f5402d805a0cc402f80fa80af117444a8f570261012e2c481ee8087010c025805680bf022c79c405380a635a202dc3df08e20d6202cc0011ad5011602485930089014e0768d6e80a30054024404f84520ae444480b8809b0134208808e806f00dc0688dca8097151c25a40498b32174a023c59300023a7a022c0011e09010e09180a4807f0054061403d802a02a2019c05f1cb100a60138198804b0054096400380da000a006c00d0005007e04a80031c0500762c58156802f1394043803d07f1000e00e801700a6000c1198e12803b0094001801f003a1792012c025003e000c00a80b4804b000c1cd801f803a000c00f811119bd007e00f801d0006385c00a8e12803f0074001801f00b6050a00fc003003a007c0888e26803f0074001801f0726012413e80290089007e312801f0b6a062200fc1111c7500760018017030e384200bc5a90007000c088852d0006005c08880151d31005e03b8003800633ec0018025002e007c00e803f0066010c0798d8d1b3e033c01580a2807f007c0018025002e00ac74e803f04fa0124022c75d0c1500fe001837b003d00ce00e801f000604f4021401f80063a44001801d002e3abc05381430b5a138a00ec33b0007005c07681430a1a005c0158003007e0072001c01d010e000c00b80ed0056007c019814301da00ac02c8d771d3209ec140806901060c840284033805603b40a1801f1d8a176c74c401f810e03b47c3813d0b6603d46bb8e9900760cc407883a7000e09c47a8879105763b0475b804501c60c7475e80cb0f4e308a00ec003002e03b401281431d49000e2ca8017004a007400f80ed000635ac74d827b050201a40ec808303ba3a5c02380488007005c012801d003e012c02480870662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26732 : (runProg 6 (evenMask 217) (s26732,get4 s26732 0) p26732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h77 h82 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,Z5501,Z1137,Z1137⟩,⟨(R u119 Z2009 119),(R Z6801 u82 82),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7480 u77 77),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u1 Z199 1),Z4775,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1403,Z5866,Z1403,Z1403⟩,⟨Z2193,Z6963,Z2193,Z2193⟩,⟨Z3075,(R (R Z7644 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z401,Z5069,Z401,Z401⟩,⟨(R u32 Z1628 32),(R Z6236 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2345 u77 77),(R (R Z7115 u21 21) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3326,(R Z7785 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u10 Z678 10),Z5213,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1848,(R (R Z6476 u21 21) u85 85),Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z7357,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3881,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u32 Z1209 32),Z5635,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z272,Z4900,Z272,Z272⟩,⟨(R u96 Z1456 96),Z5958,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,Z6994,Z2231,Z2231⟩,⟨Z3146,(R (R Z7662 u21 21) u85 85),Z3146,Z3146⟩⟩,⟨⟨Z512,Z5101,Z512,Z512⟩,⟨(R u96 Z1651 96),(R (R Z6294 u77 77) u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z7152 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3380,(R Z7842 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z743,Z5257,Z743,Z743⟩,⟨(R (R Z1897 u33 33) u53 53),Z6602,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 Z2637 51),(R Z7383 u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4172,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1245 96),Z5724,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6856,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2982,(R Z7543 u82 82),Z2982,Z2982⟩⟩,⟨⟨Z305,Z4939,Z305,Z305⟩,⟨(R u32 Z1532 32),(R Z6046 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z7060,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,(R (R Z7685 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z545,Z5140,Z545,Z545⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6342 u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7302 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5287,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1937,Z6712,Z1937,Z1937⟩,⟨Z2754,(R Z7416 u77 77),Z2754,Z2754⟩,Z3684⟩⟩,⟨⟨⟨Z179,Z4672,Z179,Z179⟩,⟨(R u10 Z1326 10),Z5788,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u10 Z2151 10),Z6919,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u51 Z3004 51),(R (R Z7575 u21 21) u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z349 u67 67),Z5020,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,(R (R Z7089 u82 82) u116 116),Z2310,Z2310⟩,⟨(R u119 Z3255 119),Z7753,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z616,Z5172,Z616,Z616⟩,⟨Z1783,Z6416,Z1783,Z1783⟩,⟨(R u112 Z2473 112),Z7325,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3488⟩,⟨⟨Z993,Z5363,Z993,Z993⟩,⟨Z1968,Z6772,Z1968,Z1968⟩,⟨Z2778,(R Z7448 u77 77),Z2778,Z2778⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5508,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2016,Z6808,Z2016,Z2016⟩,⟨Z2840,(R Z7493 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z212 1),Z4812,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1420 32),Z5870,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z6968,Z2204,Z2204⟩,⟨(R Z3103 u116 116),(R (R Z7649 u21 21) u85 85),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5075,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1633 32),(R (R Z6248 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),Z7132,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,Z7800,Z3333,Z3333⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5220,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1866,(R (R Z6488 u21 21) u85 85),Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7365,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3886,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u32 Z1216 32),Z5666,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z6841,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7525 u82 82) u116 116),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z286,Z4909,Z286,Z286⟩,⟨Z1476,Z5978,Z1476,Z1476⟩,⟨Z2236,(R Z7003 u116 116),Z2236,Z2236⟩,⟨Z3153,(R (R (R Z7667 u21 21) u85 85) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z521,Z5110,Z521,Z521⟩,⟨(R u96 Z1656 96),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z7158 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3393⟩,⟨⟨Z748,Z5261,Z748,Z748⟩,⟨Z1906,Z6618,Z1906,Z1906⟩,⟨Z2647,Z7397,Z2647,Z2647⟩,Z3658⟩⟩,⟨⟨⟨Z146,Z4228,Z146,Z146⟩,⟨(R u89 Z1284 89),Z5744,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2110,Z6864,Z2110,Z2110⟩,⟨Z2987,(R Z7547 u82 82),Z2987,Z2987⟩⟩,⟨⟨Z318,Z4957,Z318,Z318⟩,⟨(R u96 Z1546 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2274 112),(R Z7069 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3190,Z7734,Z3190,Z3190⟩⟩,⟨⟨(R Z559 u67 67),Z5144,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1753,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1753,Z1753⟩,⟨(R u112 Z2435 112),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3439⟩,⟨⟨Z894,Z5298,Z894,Z894⟩,⟨Z1948,Z6721,Z1948,Z1948⟩,⟨Z2763,(R (R (R Z7425 u21 21) u77 77) u85 85),Z2763,Z2763⟩,Z3703⟩⟩,⟨⟨⟨Z183,Z4733,Z183,Z183⟩,⟨(R (R Z1359 u74 74) u82 82),Z5813,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2164,(R Z6933 u77 77),Z2164,Z2164⟩,⟨Z3031,Z7589,Z3031,Z3031⟩⟩,⟨⟨Z354,Z5057,Z354,Z354⟩,⟨(R u32 Z1582 32),Z6134,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,Z7099,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7769,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z622,Z5183,Z622,Z622⟩,⟨(R Z1812 u115 115),Z6448,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z7333 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3496⟩,⟨⟨Z1015,Z5375,Z1015,Z1015⟩,⟨Z1972,(R Z6783 u77 77),Z1972,Z1972⟩,⟨Z2782,(R Z7454 u77 77),Z2782,Z2782⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5580,Z1148,Z1148⟩,⟨Z2021,Z6813,Z2021,Z2021⟩,⟨(R u119 Z2869 119),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4854,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1431 32),Z5883,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2212,(R (R Z6973 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3109,(R (R Z7653 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u10 Z471 10),Z5087,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1643 96),(R Z6270 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z7140,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R Z7807 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z735,Z5233,Z735,Z735⟩,⟨(R Z1870 u116 116),Z6538,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7372,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1229 96),Z5692,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6846,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R Z7532 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z294,Z4915,Z294,Z294⟩,⟨(R u89 Z1505 89),Z6002,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2240,Z7009,Z2240,Z2240⟩,⟨Z3157,(R (R Z7672 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z531,Z5127,Z531,Z531⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6316 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z7293 u77 77) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3399⟩,⟨⟨(R Z773 u77 77),Z5265,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1919,(R Z6656 u116 116),Z1919,Z1919⟩,⟨(R u113 Z2713 113),(R (R Z7403 u77 77) u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3665⟩⟩,⟨⟨⟨Z152,Z4400,Z152,Z152⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5749,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2130,Z6888,Z2130,Z2130⟩,⟨Z2991,(R (R Z7555 u82 82) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z334,Z5001,Z334,Z334⟩,⟨(R u96 Z1557 96),Z6090,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z7077 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3210,(R Z7742 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R Z564 u67 67),Z5150,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1759,(R Z6370 u82 82),Z1759,Z1759⟩,⟨(R u48 Z2457 48),(R Z7313 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3451⟩,⟨⟨Z936,Z5306,Z936,Z936⟩,⟨Z1954,Z6741,Z1954,Z1954⟩,⟨Z2770,(R (R (R Z7429 u21 21) u77 77) u85 85),Z2770,Z2770⟩,Z3719⟩⟩,⟨⟨⟨Z187,Z4757,Z187,Z187⟩,⟨(R u89 Z1388 89),Z5837,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2179,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2179,Z2179⟩,⟨Z3044,Z7603,Z3044,Z3044⟩⟩,⟨⟨Z372,Z5061,Z372,Z372⟩,⟨(R u96 Z1602 96),Z6143,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z7105,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7775,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z633,Z5189,Z633,Z633⟩,⟨Z1818,(R (R Z6460 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3531⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5411,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1988,(R Z6788 u77 77),Z1988,Z1988⟩,⟨(R u119 Z2821 119),(R Z7461 u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u119 Z1193 119),Z5597,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2038 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z262,Z4865,Z262,Z262⟩,⟨(R u96 Z1445 96),Z5942,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,(R (R Z6980 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3133,(R (R Z7658 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R u10 Z478 10),Z5095,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1647 96),Z6284,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R Z7146 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3359,(R Z7821 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z739,Z5242,Z739,Z739⟩,⟨(R (R Z1892 u33 33) u53 53),Z6566,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7378,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1238 96),Z5707,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z6851,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7537 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z298,Z4926,Z298,Z298⟩,⟨(R u32 Z1522 32),Z6030,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z7029,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3165,Z3165⟩⟩,⟨⟨(R Z538 u9 9),Z5133,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1723,(R (R Z6326 u77 77) u116 116),Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R Z7298 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3420⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5278,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R Z6668 u116 116),Z1924,Z1924⟩,⟨Z2734,(R (R Z7410 u77 77) u82 82),Z2734,Z2734⟩,Z3672⟩⟩,⟨⟨⟨Z161,Z4536,Z161,Z161⟩,⟨Z1307,Z5760,Z1307,Z1307⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,⟨Z2995,(R (R Z7570 u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨Z342,Z5015,Z342,Z342⟩,⟨(R u32 Z1573 32),(R Z6110 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2295,Z2295⟩,⟨(R Z3236 u55 55),(R Z7748 u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z590,Z5160,Z590,Z590⟩,⟨Z1763,(R Z6390 u82 82),Z1763,Z1763⟩,⟨(R u48 Z2466 48),(R (R Z7320 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3456⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5342,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1958,(R (R Z6767 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2774,(R Z7444 u77 77),Z2774,Z2774⟩,Z3759⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4767,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u89 Z1398 89),Z5862,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2186 u74 74),(R Z6956 u82 82),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3051 u115 115),Z7613,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z379,Z5065,Z379,Z379⟩,⟨(R u96 Z1606 96),Z6158,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R (R Z7110 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3319,Z7780,Z3319,Z3319⟩⟩,⟨⟨(R Z644 u9 9),Z5198,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1834,(R (R Z6468 u21 21) u85 85),Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R (R Z7342 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3542⟩,⟨⟨Z1107,Z5455,Z1107,Z1107⟩,⟨(R Z2002 u55 55),(R Z6797 u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2828 119),(R Z7471 u77 77),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,Z5502,Z1141,Z1141⟩,⟨Z2010,(R Z6803 u82 82),Z2010,Z2010⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u1 Z201 1),Z4779,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1406,Z5867,Z1406,Z1406⟩,⟨Z2201,Z6964,Z2201,Z2201⟩,⟨Z3077,(R (R Z7645 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z403,Z5070,Z403,Z403⟩,⟨(R u32 Z1629 32),(R Z6238 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2346 u77 77),(R (R Z7116 u21 21) u85 85),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3327,Z7796,Z3327,Z3327⟩⟩,⟨⟨Z695,Z5215,Z695,Z695⟩,⟨Z1851,(R (R Z6482 u21 21) u85 85),Z1851,Z1851⟩,⟨(R u113 Z2515 113),Z7362,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1210 32),Z5649,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),(R Z7522 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z276,Z4902,Z276,Z276⟩,⟨(R u96 Z1457 96),Z5966,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,(R Z6995 u116 116),Z2232,Z2232⟩,⟨Z3147,(R (R Z7664 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z517,Z5104,Z517,Z517⟩,⟨(R u96 Z1653 96),(R (R Z6295 u77 77) u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z7153,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3384⟩,⟨⟨Z745,Z5258,Z745,Z745⟩,⟨Z1899,(R Z6606 u116 116),Z1899,Z1899⟩,⟨(R u51 Z2638 51),(R Z7385 u116 116),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4188,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1247 96),Z5733,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6857 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z7544 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z308,Z4940,Z308,Z308⟩,⟨(R u32 Z1533 32),(R Z6048 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),(R Z7062 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R (R Z7686 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z548,Z5141,Z548,Z548⟩,⟨Z1749,(R Z6344 u77 77),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R Z7304 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5290,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1942,(R Z6717 u82 82),Z1942,Z1942⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7418 u77 77),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3697⟩⟩,⟨⟨⟨Z180,Z4676,Z180,Z180⟩,⟨(R u10 Z1327 10),Z5800,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2153,(R (R Z6920 u21 21) u85 85),Z2153,Z2153⟩,⟨Z3009,(R (R Z7576 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z351 u67 67),Z5037,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1578 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,(R Z7092 u82 82),Z2311,Z2311⟩,⟨Z3260,(R Z7757 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z617 u74 74),Z5173,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u51 Z1785 51),(R Z6426 u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2474 112),(R Z7326 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3491⟩,⟨⟨Z995,Z5368,Z995,Z995⟩,⟨Z1969,(R Z6773 u116 116),Z1969,Z1969⟩,⟨Z2779,(R Z7450 u77 77),Z2779,Z2779⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u85 85),Z5511,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u119 Z2017 119),Z6809,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2864 u55 55),(R Z7494 u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z4828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1425 32),Z5871,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,Z6969,Z2205,Z2205⟩,⟨(R Z3104 u116 116),(R (R Z7650 u21 21) u85 85),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z5077,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1636 32),Z6254,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z7137,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,(R Z7803 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z721 u77 77),Z5221,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1867 u116 116),(R (R Z6490 u21 21) u85 85),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2556 113),Z7367,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1218 32),Z5671,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6842 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7528 u82 82),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z289,Z4910,Z289,Z289⟩,⟨Z1482,(R (R Z5982 u21 21) u85 85),Z1482,Z1482⟩,⟨Z2237,Z7004,Z2237,Z2237⟩,⟨Z3154,(R (R Z7668 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z522,Z5114,Z522,Z522⟩,⟨(R u96 Z1657 96),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z7160 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3394⟩,⟨⟨Z749,Z5262,Z749,Z749⟩,⟨Z1907,Z6628,Z1907,Z1907⟩,⟨Z2648,(R (R Z7398 u77 77) u82 82),Z2648,Z2648⟩,Z3660⟩⟩,⟨⟨⟨Z147,Z4288,Z147,Z147⟩,⟨(R u89 Z1290 89),Z5745,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2113,Z6866,Z2113,Z2113⟩,⟨Z2988,(R Z7550 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z322,Z4981,Z322,Z322⟩,⟨(R u96 Z1547 96),(R Z6078 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3202,(R Z7735 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R Z560 u67 67),Z5145,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1755,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R Z7310 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3443⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5303,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1950,Z6724,Z1950,Z1950⟩,⟨Z2764,(R (R (R Z7426 u21 21) u77 77) u85 85),Z2764,Z2764⟩,Z3704⟩⟩,⟨⟨⟨Z184,Z4741,Z184,Z184⟩,⟨Z1360,Z5815,Z1360,Z1360⟩,⟨Z2167,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2167,Z2167⟩,⟨Z3032,Z7590,Z3032,Z3032⟩⟩,⟨⟨Z356,Z5058,Z356,Z356⟩,⟨(R u96 Z1599 96),Z6138,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,Z7100,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7770 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z627,Z5184,Z627,Z627⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6454 u21 21) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3512⟩,⟨⟨Z1021,Z5381,Z1021,Z1021⟩,⟨Z1974,(R Z6784 u77 77),Z1974,Z1974⟩,⟨Z2784,(R (R Z7455 u77 77) u116 116),Z2784,Z2784⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1173 u55 55),Z5583,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2022 119),Z6816,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2870 119),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z247,Z4861,Z247,Z247⟩,⟨(R u32 Z1432 32),(R Z5895 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R (R Z6974 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3115,(R (R (R Z7654 u21 21) u85 85) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R u10 Z472 10),Z5091,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1644 96),(R Z6272 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z7142,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,Z7817,Z3351,Z3351⟩⟩,⟨⟨Z736,Z5236,Z736,Z736⟩,⟨Z1871,(R Z6548 u116 116),Z1871,Z1871⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7374,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1232 96),Z5697,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6848,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R (R Z7533 u82 82) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z295,Z4916,Z295,Z295⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6006 u116 116),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2241,(R Z7010 u116 116),Z2241,Z2241⟩,⟨Z3158,(R (R (R Z7673 u21 21) u85 85) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z533 u9 9),Z5128,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6320 u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7294 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3412⟩,⟨⟨(R Z774 u77 77),Z5266,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1920,(R Z6662 u116 116),Z1920,Z1920⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7404 u77 77) u82 82),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3666⟩⟩,⟨⟨⟨Z158,Z4488,Z158,Z158⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5750,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2133,(R (R Z6889 u21 21) u85 85),Z2133,Z2133⟩,⟨Z2992,(R Z7566 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z336,Z5002,Z336,Z336⟩,⟨(R u96 Z1558 96),Z6092,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),(R Z7079 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3233 u55 55),Z7745,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z565,Z5152,Z565,Z565⟩,⟨Z1760,(R Z6374 u82 82),Z1760,Z1760⟩,⟨(R u48 Z2458 48),(R (R Z7314 u82 82) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3452⟩,⟨⟨Z941,Z5308,Z941,Z941⟩,⟨Z1955,(R Z6742 u116 116),Z1955,Z1955⟩,⟨Z2771,(R (R (R Z7431 u21 21) u77 77) u85 85),Z2771,Z2771⟩,Z3724⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4758,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u89 Z1390 89),Z5849,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2183,(R Z6950 u82 82),Z2183,Z2183⟩,⟨(R Z3046 u115 115),Z7604,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z374,Z5062,Z374,Z374⟩,⟨(R u96 Z1603 96),(R Z6146 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z7106,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7776 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z634,Z5191,Z634,Z634⟩,⟨Z1821,(R (R Z6462 u21 21) u85 85),Z1821,Z1821⟩,⟨(R u112 Z2482 112),(R (R Z7338 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3533⟩,⟨⟨(R Z1040 u116 116),Z5414,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1990,(R Z6793 u82 82),Z1990,Z1990⟩,⟨(R u119 Z2822 119),(R (R Z7462 u77 77) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3878,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u119 Z1194 119),Z5603,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2039 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z263,Z4866,Z263,Z263⟩,⟨(R u96 Z1446 96),Z5951,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,(R (R Z6981 u21 21) u85 85),Z2228,Z2228⟩,⟨Z3134,(R (R Z7659 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z5097,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u96 Z1648 96),Z6288,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z7147,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,Z7824,Z3372,Z3372⟩⟩,⟨⟨Z740,Z5247,Z740,Z740⟩,⟨(R Z1893 u33 33),Z6570,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u51 Z2633 51),Z7380,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4152,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1241 96),Z5712,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6853,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7539 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z299,Z4927,Z299,Z299⟩,⟨(R u32 Z1523 32),Z6038,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),(R Z7054 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3167,(R (R Z7679 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z541,Z5137,Z541,Z541⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6328 u77 77) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7299 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3424⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5280,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1930,(R Z6672 u116 116),Z1930,Z1930⟩,⟨Z2748,(R (R (R Z7411 u21 21) u77 77) u85 85),Z2748,Z2748⟩,Z3675⟩⟩,⟨⟨⟨Z162,Z4560,Z162,Z162⟩,⟨(R u10 Z1321 10),Z5781,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2144,Z6894,Z2144,Z2144⟩,⟨Z2997,(R (R Z7571 u21 21) u85 85),Z2997,Z2997⟩⟩,⟨⟨Z346,Z5016,Z346,Z346⟩,⟨(R u32 Z1574 32),(R Z6112 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2304,(R Z7086 u82 82),Z2304,Z2304⟩,⟨(R u119 Z3248 119),Z7749,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z612 u74 74),Z5163,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1765,(R (R Z6402 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u48 Z2468 48),Z7322,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3460⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5345,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1959,Z6769,Z1959,Z1959⟩,⟨Z2775,(R Z7445 u77 77),Z2775,Z2775⟩,Z3760⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4769,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u89 Z1400 89),Z5863,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2187 u74 74),(R (R Z6959 u21 21) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3054,Z7615,Z3054,Z3054⟩⟩,⟨⟨Z380,Z5066,Z380,Z380⟩,⟨(R u96 Z1607 96),Z6160,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,(R (R Z7111 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3321,Z7781,Z3321,Z3321⟩⟩,⟨⟨Z671,Z5202,Z671,Z671⟩,⟨Z1844,(R (R (R Z6470 u21 21) u85 85) u116 116),Z1844,Z1844⟩,⟨(R u112 Z2487 112),Z7353,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3543⟩,⟨⟨Z1114,Z5459,Z1114,Z1114⟩,⟨Z2004,(R Z6798 u82 82),Z2004,Z2004⟩,⟨(R u119 Z2829 119),(R Z7473 u77 77),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5505,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2014,(R Z6804 u82 82),Z2014,Z2014⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7491 u82 82),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u1 Z205 1),Z4782,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1411,Z5868,Z1411,Z1411⟩,⟨Z2202,(R Z6965 u116 116),Z2202,Z2202⟩,⟨Z3078,(R (R (R Z7646 u21 21) u85 85) u116 116),Z3078,Z3078⟩⟩,⟨⟨Z404,Z5071,Z404,Z404⟩,⟨(R u32 Z1631 32),Z6242,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2347 u77 77),(R (R Z7117 u21 21) u85 85),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3328,(R Z7797 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5217,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1853,(R (R Z6484 u21 21) u85 85),Z1853,Z1853⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7363,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1212 32),Z5652,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7523 u82 82),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z277,Z4903,Z277,Z277⟩,⟨(R u96 Z1458 96),(R Z5970 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2233,Z7001,Z2233,Z2233⟩,⟨Z3151,(R (R Z7665 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z518,Z5105,Z518,Z518⟩,⟨(R u96 Z1654 96),(R Z6298 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z7155,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3385⟩,⟨⟨Z746,Z5259,Z746,Z746⟩,⟨Z1901,(R Z6608 u116 116),Z1901,Z1901⟩,⟨Z2645,(R Z7386 u116 116),Z2645,Z2645⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4212,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u89 Z1281 89),Z5738,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6861,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R Z7545 u82 82),Z2985,Z2985⟩⟩,⟨⟨Z309,Z4942,Z309,Z309⟩,⟨(R u32 Z1534 32),Z6050,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2269 112),Z7063,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3184,(R (R Z7687 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z550,Z5142,Z550,Z550⟩,⟨Z1750,(R Z6348 u77 77),Z1750,Z1750⟩,⟨(R u112 Z2433 112),(R Z7305 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5292,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1943,Z6718,Z1943,Z1943⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7420 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3699⟩⟩,⟨⟨⟨Z181,Z4720,Z181,Z181⟩,⟨(R u89 Z1337 89),Z5809,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u10 Z2154 10),(R Z6926 u116 116),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3026,(R (R Z7577 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨(R Z352 u67 67),Z5053,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1580 32),Z6130,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R (R Z7095 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3264,(R Z7758 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z620,Z5176,Z620,Z620⟩,⟨(R Z1787 u33 33),Z6440,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2475 112),Z7327,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3493⟩,⟨⟨Z999,Z5371,Z999,Z999⟩,⟨Z1970,Z6774,Z1970,Z1970⟩,⟨Z2780,(R Z7452 u77 77),Z2780,Z2780⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5537,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u119 Z2019 119),Z6811,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2865 u55 55),(R (R Z7495 u82 82) u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z4831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1426 32),Z5872,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2208,Z6970,Z2208,Z2208⟩,⟨Z3105,(R (R Z7651 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5078,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1640 32),Z6256,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),Z7138,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,(R Z7805 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z723 u74 74),Z5224,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1868 u116 116),(R (R Z6492 u21 21) u85 85),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2574 u82 82) u116 116),Z7370,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1219 32),Z5679,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6843,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R Z7529 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z292,Z4911,Z292,Z292⟩,⟨(R Z1489 u25 25),Z5990,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2238,Z7006,Z2238,Z2238⟩,⟨Z3155,(R (R Z7670 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z529,Z5116,Z529,Z529⟩,⟨(R u96 Z1658 96),(R Z6310 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z7161 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3395⟩,⟨⟨(R Z771 u77 77),Z5263,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1911,(R Z6632 u116 116),Z1911,Z1911⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3661⟩⟩,⟨⟨⟨Z149,Z4292,Z149,Z149⟩,⟨(R u89 Z1292 89),Z5746,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2116,(R Z6872 u116 116),Z2116,Z2116⟩,⟨Z2989,(R Z7551 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z326,Z4984,Z326,Z326⟩,⟨(R u96 Z1548 96),(R Z6080 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2279 112),(R Z7074 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z7738,Z3207,Z3207⟩⟩,⟨⟨(R Z562 u67 67),Z5146,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1756,(R Z6362 u82 82),Z1756,Z1756⟩,⟨(R u112 Z2437 112),(R Z7311 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3445⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5304,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1951,(R Z6734 u82 82),Z1951,Z1951⟩,⟨Z2768,(R (R (R Z7427 u21 21) u77 77) u85 85),Z2768,Z2768⟩,Z3706⟩⟩,⟨⟨⟨Z185,Z4750,Z185,Z185⟩,⟨Z1380,Z5816,Z1380,Z1380⟩,⟨Z2170,(R Z6937 u77 77),Z2170,Z2170⟩,⟨Z3035,(R Z7591 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z357,Z5059,Z357,Z357⟩,⟨(R u96 Z1600 96),Z6141,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R Z7101 u116 116),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7773,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z628,Z5185,Z628,Z628⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6456 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3515⟩,⟨⟨Z1023,Z5389,Z1023,Z1023⟩,⟨Z1976,(R Z6786 u77 77),Z1976,Z1976⟩,⟨Z2785,(R Z7458 u77 77),Z2785,Z2785⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3875,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u119 Z1181 119),Z5586,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2025,(R (R Z6819 u21 21) u85 85),Z2025,Z2025⟩,⟨(R u119 Z2876 119),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z255,Z4862,Z255,Z255⟩,⟨(R u96 Z1440 96),(R Z5930 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,(R (R Z6975 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3121,(R (R Z7655 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u10 Z475 10),Z5093,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1645 96),Z6274,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z7144,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7818 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z737,Z5237,Z737,Z737⟩,⟨Z1873,Z6552,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7375,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4104,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1235 96),Z5704,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6849,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R Z7534 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z296,Z4920,Z296,Z296⟩,⟨(R u32 Z1520 32),(R Z6008 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R Z7016 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3163,(R (R (R Z7675 u21 21) u85 85) u116 116),Z3163,Z3163⟩⟩,⟨⟨(R Z534 u9 9),Z5131,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6322 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R (R (R Z7295 u21 21) u77 77) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3417⟩,⟨⟨Z775,Z5267,Z775,Z775⟩,⟨Z1922,(R Z6664 u116 116),Z1922,Z1922⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R (R Z7405 u77 77) u82 82) u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3668⟩⟩,⟨⟨⟨Z159,Z4492,Z159,Z159⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5751,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2134,Z6891,Z2134,Z2134⟩,⟨Z2993,(R (R Z7568 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨Z340,Z5007,Z340,Z340⟩,⟨(R u96 Z1559 96),Z6094,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R Z7080 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,Z7746,Z3234,Z3234⟩⟩,⟨⟨(R u10 Z567 10),Z5156,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1761,(R (R Z6378 u82 82) u116 116),Z1761,Z1761⟩,⟨(R u48 Z2461 48),(R Z7315 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3454⟩,⟨⟨Z967,Z5309,Z967,Z967⟩,⟨Z1956,(R Z6764 u77 77),Z1956,Z1956⟩,⟨Z2772,(R (R (R Z7432 u21 21) u77 77) u85 85),Z2772,Z2772⟩,Z3756⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4761,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1394,Z5852,Z1394,Z1394⟩,⟨(R Z2184 u74 74),(R Z6952 u82 82),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3047 u115 115),(R Z7606 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z377,Z5063,Z377,Z377⟩,⟨(R u96 Z1604 96),(R Z6148 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R (R Z7108 u21 21) u85 85),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7777,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z639 u9 9),Z5192,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1822,(R (R Z6464 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u112 Z2483 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3534⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5417,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1992,(R (R (R Z6794 u21 21) u82 82) u85 85),Z1992,Z1992⟩,⟨(R u119 Z2823 119),(R (R Z7468 u77 77) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u85 85),Z5624,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2041 48),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z267,Z4867,Z267,Z267⟩,⟨(R u96 Z1450 96),Z5954,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z6992,Z2229,Z2229⟩,⟨Z3141,(R (R Z7660 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z5098,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u96 Z1649 96),Z6290,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z7149,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,Z7825,Z3375,Z3375⟩⟩,⟨⟨Z741,Z5248,Z741,Z741⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6580 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 Z2634 51),Z7381,(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4156,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1242 96),Z5720,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,Z6854,Z2083,Z2083⟩,⟨Z2978,(R (R Z7540 u82 82) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z300,Z4930,Z300,Z300⟩,⟨(R u32 Z1530 32),Z6040,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z7055,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3179,(R (R Z7680 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z542,Z5138,Z542,Z542⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6338 u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7300 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3427⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5282,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1931,Z6680,Z1931,Z1931⟩,⟨Z2749,(R Z7413 u77 77),Z2749,Z2749⟩,Z3677⟩⟩,⟨⟨⟨Z163,Z4576,Z163,Z163⟩,⟨(R u10 Z1323 10),Z5782,(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨(R u10 Z2145 10),(R Z6895 u116 116),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2998,(R (R (R Z7572 u21 21) u85 85) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R Z347 u67 67),Z5017,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1575 32),(R Z6114 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,(R Z7087 u82 82),Z2305,Z2305⟩,⟨(R u119 Z3251 119),Z7751,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z613 u74 74),Z5164,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u51 Z1773 51),(R (R Z6404 u21 21) u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2471 48),Z7323,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3462⟩,⟨⟨Z989,Z5357,Z989,Z989⟩,⟨Z1960,Z6770,Z1960,Z1960⟩,⟨Z2776,(R Z7446 u77 77),Z2776,Z2776⟩,Z3761⟩⟩,⟨⟨⟨Z194,Z4773,Z194,Z194⟩,⟨(R u89 Z1401 89),Z5864,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2188 u74 74),Z6961,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3073,(R Z7620 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z383,Z5067,Z383,Z383⟩,⟨(R u96 Z1608 96),Z6168,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u77 77),(R (R (R Z7112 u21 21) u85 85) u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3323,(R Z7782 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u10 Z676 10),Z5203,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1845,(R (R (R Z6472 u21 21) u85 85) u116 116),Z1845,Z1845⟩,⟨(R u113 Z2507 113),Z7355,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R Z1119 u21 21),Z5463,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u119 Z2006 119),(R Z6799 u82 82),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2833 119),(R (R Z7474 u77 77) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3862,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5507,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u119 Z2015 119),(R (R Z6806 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7492 u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R u1 Z207 1),Z4811,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1419 32),Z5869,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,Z6966,Z2203,Z2203⟩,⟨Z3101,(R (R Z7647 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z405,Z5072,Z405,Z405⟩,⟨(R u32 Z1632 32),(R (R Z6246 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),(R Z7131 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,Z7798,Z3331,Z3331⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5219,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R Z1865 u116 116),(R (R Z6486 u21 21) u85 85),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2553 113),(R Z7364 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3885,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u32 Z1215 32),Z5658,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z6839,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),(R Z7524 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z283,Z4904,Z283,Z283⟩,⟨Z1466,(R Z5974 u82 82),Z1466,Z1466⟩,⟨Z2235,Z7002,Z2235,Z2235⟩,⟨Z3152,(R (R Z7666 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨Z519,Z5108,Z519,Z519⟩,⟨(R u96 Z1655 96),(R Z6300 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z7156,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3392⟩,⟨⟨Z747,Z5260,Z747,Z747⟩,⟨Z1905,Z6612,Z1905,Z1905⟩,⟨Z2646,(R Z7387 u116 116),Z2646,Z2646⟩,Z3656⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨(R u89 Z1283 89),Z5743,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6863 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2986,(R (R Z7546 u82 82) u116 116),Z2986,Z2986⟩⟩,⟨⟨Z310,Z4946,Z310,Z310⟩,⟨(R u32 Z1535 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),Z7065,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3189,Z7733,Z3189,Z3189⟩⟩,⟨⟨Z557,Z5143,Z557,Z557⟩,⟨Z1752,(R Z6350 u82 82),Z1752,Z1752⟩,⟨(R u112 Z2434 112),(R Z7307 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5293,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1946,(R (R Z6719 u21 21) u85 85),Z1946,Z1946⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7424 u21 21) u77 77) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3701⟩⟩,⟨⟨⟨Z182,Z4732,Z182,Z182⟩,⟨(R u89 Z1340 89),Z5810,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u10 Z2156 10),Z6927,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3029,Z7588,Z3029,Z3029⟩⟩,⟨⟨Z353,Z5056,Z353,Z353⟩,⟨(R u32 Z1581 32),Z6132,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,Z7098,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7768,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z621,Z5178,Z621,Z621⟩,⟨Z1796,Z6442,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z7329,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3495⟩,⟨⟨Z1005,Z5372,Z1005,Z1005⟩,⟨Z1971,(R (R (R Z6781 u21 21) u77 77) u85 85),Z1971,Z1971⟩,⟨Z2781,(R Z7453 u77 77),Z2781,Z2781⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u82 82),Z5541,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u119 Z2020 119),(R Z6812 u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2866,(R Z7498 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z233 65),Z4848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1430 32),Z5879,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2209,(R (R Z6972 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3108,(R (R Z7652 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u10 Z470 10),Z5083,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R u32 Z1642 32),Z6264,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z7139 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,(R Z7806 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z724,Z5230,Z724,Z724⟩,⟨(R Z1869 u116 116),Z6534,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7371 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),Z5686,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6845,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R Z7531 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z293,Z4914,Z293,Z293⟩,⟨(R u89 Z1499 89),Z5998,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2239,Z7007,Z2239,Z2239⟩,⟨Z3156,(R (R Z7671 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z530,Z5122,Z530,Z530⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6314 u77 77),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),Z7170,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3397⟩,⟨⟨(R Z772 u77 77),Z5264,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1918,Z6652,Z1918,Z1918⟩,⟨(R u113 Z2712 113),(R (R Z7402 u77 77) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3663⟩⟩,⟨⟨⟨Z150,Z4396,Z150,Z150⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5748,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2125,(R Z6886 u77 77),Z2125,Z2125⟩,⟨Z2990,(R (R Z7554 u82 82) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z330,Z4992,Z330,Z330⟩,⟨(R u96 Z1556 96),Z6084,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z7741,Z3208,Z3208⟩⟩,⟨⟨(R Z563 u67 67),Z5147,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1757,(R Z6366 u82 82),Z1757,Z1757⟩,⟨(R u48 Z2456 48),(R Z7312 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3446⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5305,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1953,(R (R Z6736 u21 21) u85 85),Z1953,Z1953⟩,⟨Z2769,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z2769,Z2769⟩,Z3716⟩⟩,⟨⟨⟨Z186,Z4751,Z186,Z186⟩,⟨(R Z1381 u25 25),Z5834,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2176,(R Z6939 u77 77),Z2176,Z2176⟩,⟨Z3037,Z7602,Z3037,Z3037⟩⟩,⟨⟨Z359,Z5060,Z359,Z359⟩,⟨(R u96 Z1601 96),Z6142,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z7104,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7774,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z632,Z5186,Z632,Z632⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6458 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2480 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3528⟩,⟨⟨(R Z1036 u82 82),Z5410,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1977,(R (R Z6787 u77 77) u116 116),Z1977,Z1977⟩,⟨Z2786,(R Z7460 u77 77),Z2786,Z2786⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u119 Z1192 119),Z5591,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2035 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u116 116),(R (R (R Z7505 u21 21) u82 82) u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z261,Z4863,Z261,Z261⟩,⟨(R u96 Z1444 96),Z5934,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2224,Z2224⟩,⟨Z3132,(R (R Z7657 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R u10 Z477 10),Z5094,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u96 Z1646 96),Z6276,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z7145,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3357,(R Z7820 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z738,Z5240,Z738,Z738⟩,⟨Z1886,Z6562,Z1886,Z1886⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7377 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1236 96),Z5706,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z6850 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7536 u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z297,Z4921,Z297,Z297⟩,⟨(R u32 Z1521 32),Z6018,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),Z7019,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3164,Z3164⟩⟩,⟨⟨(R Z536 u9 9),Z5132,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1712,(R Z6324 u77 77),Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R Z7297 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3418⟩,⟨⟨Z777,Z5271,Z777,Z777⟩,⟨Z1923,(R Z6666 u116 116),Z1923,Z1923⟩,⟨(R u113 Z2724 113),(R (R Z7408 u77 77) u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3670⟩⟩,⟨⟨⟨Z160,Z4512,Z160,Z160⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5752,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2135,Z6892,Z2135,Z2135⟩,⟨Z2994,(R (R Z7569 u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨Z341,Z5014,Z341,Z341⟩,⟨Z1572,Z6106,Z1572,Z1572⟩,⟨(R u112 Z2287 112),(R Z7082 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3235 u55 55),Z7747,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u10 Z569 10),Z5158,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1762,(R (R Z6380 u82 82) u116 116),Z1762,Z1762⟩,⟨(R u48 Z2462 48),(R Z7317 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3455⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5312,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1957,(R Z6765 u82 82),Z1957,Z1957⟩,⟨Z2773,(R (R (R Z7433 u21 21) u77 77) u85 85),Z2773,Z2773⟩,Z3758⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4763,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u89 Z1397 89),Z5859,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2185 u74 74),(R (R Z6953 u82 82) u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3049 u115 115),Z7610,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z378,Z5064,Z378,Z378⟩,⟨(R u96 Z1605 96),Z6150,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,(R (R Z7109 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3317,Z7779,Z3317,Z3317⟩⟩,⟨⟨(R Z640 u9 9),Z5196,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1828,(R (R Z6466 u21 21) u85 85),Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3536⟩,⟨⟨Z1095,Z5453,Z1095,Z1095⟩,⟨Z1999,(R Z6796 u82 82),Z1999,Z1999⟩,⟨(R u119 Z2827 119),(R Z7469 u77 77),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),Z5632,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z270,Z4875,Z270,Z270⟩,⟨(R u96 Z1452 96),Z5956,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z6993,Z2230,Z2230⟩,⟨Z3145,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3145,Z3145⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z5100,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u96 Z1650 96),(R (R Z6293 u77 77) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z7150,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,(R Z7840 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z742,Z5253,Z742,Z742⟩,⟨(R (R Z1896 u33 33) u53 53),Z6600,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 Z2636 51),Z7382,(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4168,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1244 96),Z5723,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z6855,Z2084,Z2084⟩,⟨Z2979,(R Z7541 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z302,Z4932,Z302,Z302⟩,⟨(R u32 Z1531 32),(R Z6042 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3180,(R (R Z7681 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z544,Z5139,Z544,Z544⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6340 u77 77),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z7301 u77 77) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3432⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5283,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1934,Z6686,Z1934,Z1934⟩,⟨Z2750,(R Z7414 u77 77),Z2750,Z2750⟩,Z3680⟩⟩,⟨⟨⟨Z165,Z4652,Z165,Z165⟩,⟨(R u10 Z1324 10),Z5785,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u10 Z2146 10),(R Z6918 u82 82),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2999,(R (R Z7573 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u67 67),Z5019,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1576 32),Z6120,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,(R Z7088 u82 82),Z2308,Z2308⟩,⟨(R u119 Z3254 119),Z7752,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z614 u74 74),Z5167,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u51 Z1775 51),Z6410,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2472 112),Z7324,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3465⟩,⟨⟨Z992,Z5362,Z992,Z992⟩,⟨Z1967,Z6771,Z1967,Z1967⟩,⟨Z2777,(R (R Z7447 u77 77) u116 116),Z2777,Z2777⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1402 89),Z5865,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2189,Z6962,Z2189,Z2189⟩,⟨Z3074,(R (R Z7643 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z392,Z5068,Z392,Z392⟩,⟨(R u32 Z1627 32),(R Z6234 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2344 u77 77),(R (R Z7113 u21 21) u85 85),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3325,(R Z7784 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u10 Z677 10),Z5211,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1846,(R (R Z6474 u21 21) u85 85),Z1846,Z1846⟩,⟨(R u113 Z2508 113),(R Z7356 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩,⟨⟨Z1121,Z5480,Z1121,Z1121⟩,⟨Z2007,(R (R Z6800 u82 82) u116 116),Z2007,Z2007⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7476 u77 77) u116 116),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26732 ok26732)
