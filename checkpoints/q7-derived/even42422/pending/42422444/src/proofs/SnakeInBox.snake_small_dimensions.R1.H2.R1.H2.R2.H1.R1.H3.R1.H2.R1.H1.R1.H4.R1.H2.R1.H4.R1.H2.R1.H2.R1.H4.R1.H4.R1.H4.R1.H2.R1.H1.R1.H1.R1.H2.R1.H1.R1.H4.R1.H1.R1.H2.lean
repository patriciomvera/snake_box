import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s42071 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 9445881521099734106302) (lf 9224110711864247484442) (lf 286731)) (node (lf 34637770711055) (lf 819754091852234787) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044953874766045382) (lf 7600977387255553949740) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1827033) (lf 1157560355171254308) (lf 1827033) (lf 1827033))) (node (node (lf 13892837519) (lf 3440925) (lf 97867675353126) (lf 13892837519)) (node (lf 134702591025331) (lf 9150404794865009737744) (lf 134702591025331) (lf 134702591025331)) (node (lf 131406606491791) (lf 9150485880549023481910) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846250187) (lf 1157559257941311558) (lf 16846250187) (lf 16846250187))) (node (node (lf 50031738740763) (lf 3244363) (lf 16375513196) (lf 50031738740763)) (node (lf 12416622745) (lf 7896026204447548293148) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 9298122895628379537484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867093) (lf 5682272792713718054926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 9371873817837565493278) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 891801246435426318) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905641238745) (lf 8781541969884674048014) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 145140367032344) (lf 3219847) (lf 134150754304026) (lf 145140367032344)) (node (lf 1450033) (lf 1080976068271767587) (lf 1450033) (lf 1450033)) (node (lf 1053962173398221003) (lf 9150404811357684154414) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925349) (lf 1157562554328760358) (lf 1925349) (lf 1925349))) (node (node (lf 936836693155233932) (lf 3309863) (lf 9002902911963730853926) (lf 936836693155233932)) (node (lf 31339772796951) (lf 6198817661073102192664) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448525) (lf 7527172404258653405242) (lf 14027448525) (lf 14027448525)) (node (lf 1648386740367253550) (lf 1157559258746617938) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 51129237069837) (lf 3539287) (lf 1071954575231909938) (lf 51129237069837)) (node (lf 138001394393267) (lf 9371864809538799108124) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002144061571222) (lf 9298276019115222040654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205941) (lf 8559982882616152113166) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10846928735012546469922) (lf 3359103) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105535) (lf 8855220874082240544808) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 1125988427059118094) (lf 6241869909) (lf 6241869909)) (node (lf 140204713140459) (lf 9003056021156922195982) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 42334217805837) (lf 3211529) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 11879686289) (lf 1135043453861691427) (lf 11879686289) (lf 11879686289)) (node (lf 7315496973) (lf 8855364992568851546158) (lf 7315496973) (lf 7315496973)) (node (lf 16040911015) (lf 17248698450) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447000599) (lf 3424565) (lf 11946262578) (lf 47832447000599)) (node (lf 101717107957927) (lf 9372080980121890029592) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505580115) (lf 8855419042361449857082) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372026984762366017742) (lf 1157559260625666158) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 52228882915351) (lf 3309923) (lf 9224480053213180903534) (lf 52228882915351)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 9298239996915272777818) (lf 14564384969) (lf 14564384969)) (node (lf 69826975031351) (lf 9224110705267177717774) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2751782949) (lf 1080943082922598416) (lf 2751782949) (lf 2751782949)) (node (lf 21743960136) (lf 7822320299542938452008) (lf 21743960136) (lf 21743960136)) (node (lf 14832803997) (lf 88520753250326) (lf 14832803997) (lf 14832803997)) (node (lf 68727732084845) (lf 738672809508896790) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 43431850270731) (lf 3490065) (lf 801730900873592868) (lf 43431850270731)) (node (lf 133053122248883) (lf 7526983229984559317008) (lf 133053122248883) (lf 133053122248883)) (node (lf 61029271330887) (lf 8043618184630142189620) (lf 61029271330887) (lf 61029271330887)) (node (lf 132506789388489) (lf 1157533967831318578) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 963870386419859607) (lf 3522881) (lf 130855440597066) (lf 963870386419859607)) (node (lf 9076653869361651826838) (lf 9371657643955939688476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 9298113886230101524552) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153054011731804336) (lf 90169349013516) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 8191075032088930599054) (lf 3441009) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 7600896314765679738910) (lf 1564735) (lf 1564735)) (node (lf 67626341195851) (lf 891801246301208588) (lf 67626341195851) (lf 67626341195851)) (node (lf 9372063017957968363734) (lf 134149948997646) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1044936279962468516) (lf 1134993975837745182) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430101703) (lf 9298239969427482083368) (lf 14430101703) (lf 14430101703)) (node (lf 14967070927) (lf 801725404724740122) (lf 14967070927) (lf 14967070927)) (node (lf 2089087) (lf 137449020801046) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1630351) (lf 2105473) (lf 7453232287984164061210) (lf 1630351)) (node (lf 91277957943850287122137102) (lf 1116991671687872547) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 43435877294091) (lf 9298086849239174463532) (lf 43435877294091) (lf 43435877294091)) (node (lf 1810649) (lf 17248337958) (lf 1810649) (lf 1810649))) (node (node (lf 1187857) (lf 3408159) (lf 127554489745446) (lf 1187857)) (node (lf 12148170917) (lf 9150485859658302554128) (lf 12148170917) (lf 12148170917)) (node (lf 8781650092566125297806) (lf 8855364996966898057270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 1157562556476244038) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10404369013426501156891) (lf 3457359) (lf 135255903092846) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 7527109337371195686940) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748119) (lf 9372026965513663807564) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675407239156768852) (lf 7305586271203111387150) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1315079681447600162) (lf 3187075) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 17114325151) (lf 9371909846634584522782) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 945844441963970574) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302812229816) (lf 7748542316153569624078) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1812062219) (lf 3285391) (lf 801725403315453978) (lf 1812062219)) (node (lf 7583703087) (lf 1135020364117164067) (lf 7583703087) (lf 7583703087)) (node (lf 128657491869899) (lf 9297996778346138517550) (lf 128657491869899) (lf 128657491869899)) (node (lf 1990891) (lf 17248436274) (lf 1990891) (lf 1990891))) (node (node (lf 12147990681) (lf 3457325) (lf 9076707902657212792870) (lf 12147990681)) (node (lf 34638307680279) (lf 7895963151853741735960) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432137) (lf 9298059835337991585850) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090831) (lf 1157555961688080488) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10478164998020239958028) (lf 3318163) (lf 1126008766681940038) (lf 10478164998020239958028)) (node (lf 138001528610971) (lf 8855419025868775440412) (lf 138001528610971) (lf 138001528610971)) (node (lf 1777753) (lf 9298239993616737894484) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 9076491716680959082510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1324087980348203042) (lf 3473791) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 2105533) (lf 7379517376979811090472) (lf 2105533) (lf 2105533)) (node (lf 6241820749) (lf 747686058896179222) (lf 6241820749) (lf 6241820749)) (node (lf 140204578857179) (lf 1125977980356362254) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 9887797121271134789642) (lf 3358987) (lf 108862657576996) (lf 9887797121271134789642)) (node (lf 16174686353) (lf 9371630615761105649680) (lf 16174686353) (lf 16174686353)) (node (lf 114362968260748) (lf 8855401021365870575662) (lf 114362968260748) (lf 114362968260748)) (node (lf 9076870068535266164902) (lf 2105452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1252047979033067543) (lf 3424567) (lf 137450899849266) (lf 1252047979033067543)) (node (lf 105015642841255) (lf 6641539521041959993372) (lf 105015642841255) (lf 105015642841255)) (node (lf 1089990970954121427) (lf 9150666026733141884986) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372026984762097385646) (lf 1157560360539963508) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 34636696838159) (lf 3309929) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 7379481342685233922078) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 9372063014101892137072) (lf 16711885013) (lf 16711885013)) (node (lf 1684415537855774774) (lf 7748380186566983991310) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7046766631) (lf 900803493189935128) (lf 7046766631) (lf 7046766631)) (node (lf 1468220762757857351) (lf 9371846801737359360040) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826911) (lf 1098966829831716886) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 91269531746326) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 25840603750411) (lf 3293463) (lf 7748524313849688014884) (lf 25840603750411)) (node (lf 31339638579237) (lf 6420223621556246741008) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858300615) (lf 9298077846437966217268) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803273) (lf 1157559256599134258) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12416393367) (lf 3227973) (lf 127557442535506) (lf 12416393367)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 8855419050058031251528) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 7453232280287582666764) (lf 16577896691) (lf 16577896691))) (node (node (lf 1318945) (lf 3539313) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 9150422816960100646942) (lf 8523341883) (lf 8523341883)) (node (lf 50033349713947) (lf 1157559254048997388) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372063017957162926262) (lf 7453286324582622838798) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 59926672416805) (lf 963862685005709347) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 7527055302971760164908) (lf 7047028807) (lf 7047028807)) (node (lf 17114587351) (lf 1157559254988521498) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227999) (lf 8781559988681230073878) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 108862792450190) (lf 1056881) (lf 9224119719063502241818) (lf 108862792450190)) (node (lf 131404458746023) (lf 1144014369366392867) (lf 131404458746023) (lf 131404458746023)) (node (lf 12175256455500821782538) (lf 9372026947921477763116) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1777873) (lf 1044926379994693665) (lf 1777873) (lf 1777873))) (node (node (lf 5435957263) (lf 3195173) (lf 135251071254566) (lf 5435957263)) (node (lf 134702591025317) (lf 7896134284241535614992) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 8855401025763917086774) (lf 5436465229) (lf 5436465229)) (node (lf 1639371844329504812) (lf 141300801044554) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 120409073885339) (lf 3277139) (lf 137455463252086) (lf 120409073885339)) (node (lf 67624059232307) (lf 8043618171436002656284) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804653068499) (lf 8855401038958056620110) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641320629) (lf 675618016679084046) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 125906229502117) (lf 3277179) (lf 125906229502117) (lf 125906229502117)) (node (lf 516145) (lf 9371927861033094037534) (lf 516145) (lf 516145)) (node (lf 138003407855771) (lf 88520216379406) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827377979483) (lf 9002920913168100835342) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1155085) (lf 3350935) (lf 8781541976481743814682) (lf 1155085)) (node (lf 3288670225) (lf 1080981565829988387) (lf 3288670225) (lf 3288670225)) (node (lf 7315497035) (lf 9150485876150976970798) (lf 7315497035) (lf 7315497035)) (node (lf 16443547813) (lf 17248600134) (lf 16443547813) (lf 16443547813))) (node (node (lf 12080873624) (lf 3162419) (lf 8781596026274342125606) (lf 12080873624)) (node (lf 34638307581975) (lf 9371765728147973521432) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 8043708259921224646714) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735727) (lf 1157562558757945448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914386186381) (lf 3473761) (lf 9076743951245441122378) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 9372026939125384740892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401625) (lf 9298140915524447191126) (lf 5973401625) (lf 5973401625)) (node (lf 9298276040563618382004) (lf 7305649321597894688782) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282306727) (lf 711647908310794256) (lf 12282306727) (lf 12282306727)) (node (lf 1450145) (lf 9150404808059149271080) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 17248206870) (lf 6241755165) (lf 6241755165)) (node (lf 138004481663163) (lf 6125012669280108625942) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 112711552966797) (lf 3293453) (lf 11006738468) (lf 112711552966797)) (node (lf 1378131176279400482) (lf 6862891436130552741904) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1695823) (lf 9150566940944269787182) (lf 1695823) (lf 1695823)) (node (lf 62129453998121) (lf 16375881844) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118208171548823) (lf 3391803) (lf 13288439878) (lf 118208171548823)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 133055538446547) (lf 8855355999663247949896) (lf 133055538446547) (lf 133055538446547)) (node (lf 62129856946225) (lf 1157562559697469558) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86441664369572614550798350) (lf 3244397) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685107357) (lf 9371729702649489375262) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 137449759055994) (lf 16711884953) (lf 16711884953)) (node (lf 140204444672183) (lf 9224119712466432475150) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 101716168335525) (lf 1116978477548199964) (lf 101716168335525) (lf 101716168335525)) (node (lf 179226167328839) (lf 7896134297435675148328) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087583) (lf 1125988427595989014) (lf 6376087583) (lf 6376087583)) (node (lf 114852675792889672121417788) (lf 108861718052886) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9961593097067841052682) (lf 3490073) (lf 8781559996377811468324) (lf 9961593097067841052682)) (node (lf 64324987412517) (lf 6420241635954756255760) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405666967695) (lf 9298239976024551850036) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150666052579048063176) (lf 945864784204152902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 17044376608779) (lf 3162439) (lf 135254024044626) (lf 17044376608779)) (node (lf 3825541145) (lf 6862972507520915324956) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 9298276015816687157320) (lf 1761367) (lf 1761367)) (node (lf 16846348531) (lf 115458116829196) (lf 16846348531) (lf 16846348531))) (node (node (lf 270353) (lf 3309941) (lf 270353) (lf 270353)) (node (lf 4228243487) (lf 8043681222930297585694) (lf 4228243487) (lf 4228243487)) (node (lf 104575551798932480008470554) (lf 1157516373229092878) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393817) (lf 8781451897892126474254) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 97318390243469) (lf 900814488306286627) (lf 97318390243469) (lf 97318390243469)) (node (lf 729161) (lf 9297942734051098345516) (lf 729161) (lf 729161)) (node (lf 17114587295) (lf 11006910500) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186097745982) (lf 9076743922658138800150) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 4899282969) (lf 2105585) (lf 115459056353306) (lf 4899282969)) (node (lf 1071953480082833550) (lf 963880277192015907) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120410416455883) (lf 6863008546213539004462) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712289) (lf 1157555957258895398) (lf 1712289) (lf 1712289))) (node (node (lf 97316511015053) (lf 3162407) (lf 801732000385220646) (lf 97316511015053)) (node (lf 16443154597) (lf 5829873772398985314328) (lf 16443154597) (lf 16443154597)) (node (lf 7583965261) (lf 9372026953419035902006) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 1157562556744679498) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 981886983952629915) (lf 3424597) (lf 909824988512075826) (lf 981886983952629915)) (node (lf 67624193450011) (lf 9371783744745506291740) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164759) (lf 9371927887421373104206) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028069) (lf 6125012664882062114830) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125356406538405) (lf 3416479) (lf 125356406538405) (lf 125356406538405)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 1098966829294845966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1702429936701104218) (lf 945833994321805326) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 42334217674763) (lf 3514795) (lf 9003056027753991962650) (lf 42334217674763)) (node (lf 11879702697) (lf 1117012562409111587) (lf 11879702697) (lf 11879702697)) (node (lf 7315529805) (lf 9298077843139431333934) (lf 7315529805) (lf 7315529805)) (node (lf 15638257863) (lf 17248632906) (lf 15638257863) (lf 15638257863))) (node (node (lf 116560313417880) (lf 3309875) (lf 108863597101106) (lf 116560313417880)) (node (lf 93696104730989123407855654) (lf 8855401009271242670104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033618231379) (lf 8043735281518988918842) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773452495) (lf 135250735710316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8117414157133615939724) (lf 3162467) (lf 9224471026222716846154) (lf 8117414157133615939724)) (node (lf 4094124085) (lf 8043537107742221467678) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 9372026971011221946454) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 738668411462385678) (lf 2023543) (lf 2023543))) (node (node (lf 15503646887) (lf 819734300642795536) (lf 15503646887) (lf 15503646887)) (node (lf 5704884297) (lf 8855274917277769089064) (lf 5704884297) (lf 5704884297)) (node (lf 16980353243) (lf 1157536164975558678) (lf 16980353243) (lf 16980353243)) (node (lf 9372081034554964132026) (lf 90170020102166) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 112161730035853) (lf 3375377) (lf 137449960325156) (lf 112161730035853)) (node (lf 133602945179827) (lf 6198817656675055681552) (lf 133602945179827) (lf 133602945179827)) (node (lf 52232104534087) (lf 9372026949020989390894) (lf 52232104534087) (lf 52232104534087)) (node (lf 1621357445551554600) (lf 16510099574) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 12282224791) (lf 3408193) (lf 137452242026566) (lf 12282224791)) (node (lf 135801968320663) (lf 8043492070646436053020) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433491) (lf 9150512912042392404040) (lf 7852433491) (lf 7852433491)) (node (lf 132507192074449) (lf 9002650696090946486284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 122606218076311) (lf 3244399) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091061) (lf 7896026205547059920926) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978123) (lf 747686058225090572) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204310323415) (lf 115458251046926) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 128105521160357) (lf 927828389891694622) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 8855401018067335692328) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523604047) (lf 10805788698) (lf 8523604047) (lf 8523604047)) (node (lf 1153060609606975676) (lf 10067214358) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11745239183) (lf 3277083) (lf 1071946878650515492) (lf 11745239183)) (node (lf 11363716797751741530148) (lf 7527055287578597376016) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 131406606491851) (lf 8855274924974350483510) (lf 131406606491851) (lf 131406606491851)) (node (lf 9150666052579047833768) (lf 108862456561734) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 50029725442059) (lf 3293511) (lf 134155988795496) (lf 50029725442059)) (node (lf 12416639145) (lf 8043564128240474112028) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 9298086866831360507980) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315699) (lf 134149814779916) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319057) (lf 3309943) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 9298077834343338311710) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 17248141326) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955257345633878072) (lf 7453376396575170412558) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103365905588364) (lf 1135001672419213347) (lf 103365905588364) (lf 103365905588364)) (node (lf 1044953874766045382) (lf 8043618180232095678508) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1056857) (lf 1157536165915082788) (lf 1056857) (lf 1056857)) (node (lf 140204578824383) (lf 90170288537626) (lf 140204578824383) (lf 140204578824383)))))) (node (node (node (node (node (lf 17314365450) (lf 9445881521099733975230) (lf 91269800181786) (lf 17314365450)) (node (lf 61026049777679) (lf 900818886352863267) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557846040777) (lf 9150503889449974857772) (lf 127557846040777) (lf 127557846040777)) (node (lf 1827025) (lf 1157562554194542628) (lf 1827025) (lf 1827025))) (node (node (lf 13892968591) (lf 3473693) (lf 108862791794726) (lf 13892968591)) (node (lf 103915996995749) (lf 9371765723749927010320) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297862) (lf 9371846809433940754486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 137454927306954) (lf 1107994370789785670) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 50031738707979) (lf 3293515) (lf 16509747308) (lf 50031738707979)) (node (lf 16711622837) (lf 8043600157037493141532) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 8855419052257054507084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867061) (lf 6051207674188580175886) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10773132750418941878306) (lf 3473785) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325175) (lf 8043735266125826129950) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 909805195020738574) (lf 138003676356819) (lf 138003676356819)) (node (lf 136905641238713) (lf 9002902898769591320590) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1006739467) (lf 3227907) (lf 135250265948186) (lf 1006739467)) (node (lf 3288719405) (lf 1135019264605519907) (lf 3288719405) (lf 3288719405)) (node (lf 119860593524939) (lf 7600896323561772761134) (lf 119860593524939) (lf 119860593524939)) (node (lf 1990885) (lf 11945787425) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252850316) (lf 3326247) (lf 7748542329347709157414) (lf 7674638256168252850316)) (node (lf 31339772698647) (lf 6862900447727854010392) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448521) (lf 8043681238323460374586) (lf 14027448521) (lf 14027448521)) (node (lf 1648379043718479918) (lf 1157560358258262098) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10478020867438799962124) (lf 3359067) (lf 8560199086184591867974) (lf 10478020867438799962124)) (node (lf 138001394393243) (lf 8043708243428550230044) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076770979996205891734) (lf 9372062995410194464846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641074869) (lf 693632415188598798) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10846928735012546469922) (lf 3383707) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1548473) (lf 9150368779262130241576) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 1157562552718147598) (lf 6241869901) (lf 6241869901)) (node (lf 139105067229371) (lf 9076842997451894620174) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 9887652997286160605194) (lf 3260681) (lf 7453232293481722200100) (lf 9887652997286160605194)) (node (lf 16174686381) (lf 1144050653250650147) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082829) (lf 9150512897748741242926) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 15570575464) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447049751) (lf 3506485) (lf 130853829984306) (lf 47832447049751)) (node (lf 101717107957911) (lf 6198817663272125448220) (lf 101717107957911) (lf 101717107957911)) (node (lf 185823505596499) (lf 9150566947541339553850) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372026984762366017710) (lf 1157560360137310318) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 34636696870927) (lf 3342691) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074909) (lf 8043555122140730982430) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 9372026973210245202010) (lf 16711885015) (lf 16711885015)) (node (lf 1684415537923154006) (lf 91268994875406) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 57727112241189) (lf 1116971880478433296) (lf 57727112241189) (lf 57727112241189)) (node (lf 21743960140) (lf 7896107275837910876200) (lf 21743960140) (lf 21743960140)) (node (lf 16980353229) (lf 141297311383574) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084797) (lf 8781388851895389683734) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 25840603766799) (lf 3162391) (lf 8781451909986754379812) (lf 25840603766799)) (node (lf 133053390684339) (lf 7895918111459421437968) (lf 133053390684339) (lf 133053390684339)) (node (lf 52232104501263) (lf 8855274923874838855732) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835899593) (lf 1157540564901183538) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1253401) (lf 3547567) (lf 134153975529546) (lf 1253401)) (node (lf 3825655861) (lf 6862945485923151052828) (lf 3825655861) (lf 3825655861)) (node (lf 14564368595) (lf 8855401035659521736776) (lf 14564368595) (lf 14564368595)) (node (lf 1153054011731607728) (lf 7453223273088327909388) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 8191210140627843104918) (lf 3457393) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 7896044219945569435678) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 945844441829752844) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372063017957968363702) (lf 135249460641806) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1044936280432255142) (lf 1144001175226703902) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1035945575865450695) (lf 9372026945722454507560) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 17114587355) (lf 1157522971104264218) (lf 17114587355) (lf 17114587355)) (node (lf 69827243729007) (lf 7748434234160559046678) (lf 69827243729007) (lf 69827243729007))))) (node (node (node (node (lf 1368215) (lf 1056895) (lf 7748380193164053757978) (lf 1368215)) (node (lf 97318524477583) (lf 963870381587218467) (lf 97318524477583) (lf 97318524477583)) (node (lf 50032947060747) (lf 9371873825534146887724) (lf 50032947060747) (lf 50032947060747)) (node (lf 1810641) (lf 1157522971909570598) (lf 1810641) (lf 1810641))) (node (node (lf 1140973581) (lf 3440927) (lf 11140956198) (lf 1140973581)) (node (lf 134702322573477) (lf 7600977371862391160848) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092566125265038) (lf 9150512902146787754038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 945866983227408458) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10404369013426366930954) (lf 3162451) (lf 137454926381166) (lf 10404369013426366930954)) (node (lf 9150418326558640242840) (lf 7600896313666168111132) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415303) (lf 9298276018015710412876) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675407239156768820) (lf 7453160223793056235534) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 99517413531813) (lf 3195259) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371806279240076607646) (lf 8855419026968287068190) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356763) (lf 1157540562485264398) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445854497302006923448) (lf 8560199055398266290190) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 5033287691) (lf 3293443) (lf 8781451904489196240922) (lf 5033287691)) (node (lf 3288703017) (lf 963886874261880867) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 9371783754641110941742) (lf 1679437) (lf 1679437)) (node (lf 133056612319460) (lf 13288128545) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 14295474329) (lf 3359023) (lf 9224281855247157641254) (lf 14295474329)) (node (lf 30239992635415) (lf 9371702677753190219800) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 9371846811632964010042) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 1157559260223012968) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537361549) (lf 3375457) (lf 9224471024023693590598) (lf 10537361549)) (node (lf 138001260109979) (lf 9150566931048665137180) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973401685) (lf 9372026969911710318676) (lf 5973401685) (lf 5973401685)) (node (lf 134705544077493) (lf 6125057700878335901710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100617059377319) (lf 3506559) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 7600878305864728363048) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 1157516373765963798) (lf 8389369941) (lf 8389369941)) (node (lf 140204578857147) (lf 9224443971639603740686) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 95118293082253) (lf 3522827) (lf 111061680865316) (lf 95118293082253)) (node (lf 1466419) (lf 5829873768000938803216) (lf 1466419) (lf 1466419)) (node (lf 990906280989769868) (lf 9150548926545760272430) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1908841) (lf 15973228654) (lf 1908841) (lf 1908841))) (node (node (lf 1252047979033116695) (lf 3473719) (lf 111063962566726) (lf 1252047979033116695)) (node (lf 105015642841239) (lf 6715326497336932417564) (lf 105015642841239) (lf 105015642841239)) (node (lf 119861130461395) (lf 9298239979323086733370) (lf 119861130461395) (lf 119861130461395)) (node (lf 9372022478413690945710) (lf 1126034058066739316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52231030431767) (lf 3342697) (lf 52231030431767) (lf 52231030431767)) (node (lf 8389107741) (lf 7600842271570151194654) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 9372081028500401651824) (lf 14564368537) (lf 14564368537)) (node (lf 136905775538391) (lf 747675610717143054) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7046766629) (lf 963853888912646168) (lf 7046766629) (lf 7046766629)) (node (lf 1468220762757857351) (lf 8855355982071061905448) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087639) (lf 1157559254720086038) (lf 6376087639) (lf 6376087639)) (node (lf 68727329366077) (lf 7453232285785140805654) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 43432789794827) (lf 3326231) (lf 9076689887159191650340) (lf 43432789794827)) (node (lf 64325255864371) (lf 7895963147455695224848) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967755) (lf 9371864822732938641460) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905372803241) (lf 1157560356110778418) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14563877015) (lf 3260741) (lf 14093746258) (lf 14563877015)) (node (lf 3825639465) (lf 8043555121041219354652) (lf 3825639465) (lf 3825639465)) (node (lf 16443449557) (lf 9150566955237920948296) (lf 16443449557) (lf 16443449557)) (node (lf 16846332147) (lf 97865930522636) (lf 16846332147) (lf 16846332147))) (node (node (lf 270367) (lf 3178869) (lf 270367) (lf 270367)) (node (lf 4228309039) (lf 9297996769550045495326) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694811) (lf 1157507577135939598) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372058511608756486326) (lf 7748434229762512535566) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 59927477723173) (lf 1116985074618007587) (lf 59927477723173) (lf 59927477723173)) (node (lf 598087) (lf 7600842279266732589100) (lf 598087) (lf 598087)) (node (lf 14967038111) (lf 1157562553523453978) (lf 14967038111) (lf 14967038111)) (node (lf 69826975227967) (lf 9002920917566147346454) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 2751668241) (lf 2105599) (lf 97866870046746) (lf 2751668241)) (node (lf 131404458745999) (lf 963872580610506787) (lf 131404458745999) (lf 131404458745999)) (node (lf 1486230763086635018) (lf 9372080991117006307372) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2105561) (lf 1157552658723962918) (lf 2105561) (lf 2105561))) (node (node (lf 5435957261) (lf 3260709) (lf 137450094542886) (lf 5435957261)) (node (lf 16443187381) (lf 9372026932528314974224) (lf 16443187381) (lf 16443187381)) (node (lf 5436465225) (lf 9150548930943806783542) (lf 5436465225) (lf 5436465225)) (node (lf 1639378441399271468) (lf 1157555959674814538) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 120409073901723) (lf 3293523) (lf 8560181060790966075442) (lf 120409073901723)) (node (lf 67624059232283) (lf 8855274910680699322396) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631447) (lf 9150548944137946316878) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664576213) (lf 9002686725987477143566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 98967590600869) (lf 3309947) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056831) (lf 9298239963929923944478) (lf 1056831) (lf 1056831)) (node (lf 138003407790235) (lf 141296774512654) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827377979451) (lf 9076707889463073259534) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 15944059559947) (lf 3416479) (lf 9002902905366661087258) (lf 15944059559947)) (node (lf 7583703081) (lf 1117010363385823267) (lf 7583703081) (lf 7583703081)) (node (lf 5167996941) (lf 9371846805035894243374) (lf 5167996941) (lf 5167996941)) (node (lf 134155989721252) (lf 13556596769) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 14228357272) (lf 3195187) (lf 9076743931454231822374) (lf 14228357272)) (node (lf 65425170161703) (lf 8043618169236979400728) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948497) (lf 8855364999165921312826) (lf 16174948497) (lf 16174948497)) (node (lf 132507191861423) (lf 130852689133676) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 121506572230797) (lf 3490145) (lf 8781695125257353756746) (lf 121506572230797)) (node (lf 1126004373065261210) (lf 6715371534432717832222) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 9371927891819419615318) (lf 5973385289) (lf 5973385289)) (node (lf 9150688575524852891828) (lf 7453223274187839537166) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 127005875314855) (lf 756683904920084496) (lf 127005875314855) (lf 127005875314855)) (node (lf 2105521) (lf 9371765736944066543656) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 1157522970835828758) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034555501134042) (lf 84672461881366) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 94568470151309) (lf 3326221) (lf 130852890460196) (lf 94568470151309)) (node (lf 1378133375302656034) (lf 7600761199080276983824) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 61028331806795) (lf 9298140893534214635566) (lf 61028331806795) (lf 61028331806795)) (node (lf 66527500509225) (lf 16375619700) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282175639) (lf 3277119) (lf 130855172161606) (lf 12282175639)) (node (lf 135801968418967) (lf 7600770212876601507868) (lf 135801968418967) (lf 135801968418967)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991998988336) (lf 6051171644292049518604) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86441664369572614550765582) (lf 3309933) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091067) (lf 8043591150937750011934) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 1157503178955145228) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775308983) (lf 97866064740366) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 128104447402149) (lf 783713199668355102) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211393167559) (lf 8855364989270316662824) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054863) (lf 1157562553255018518) (lf 6376054863) (lf 6376054863)) (node (lf 114852675792886373586534460) (lf 111060741341206) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9961593105863934074890) (lf 3522841) (lf 9224281854147646013476) (lf 9961593105863934074890)) (node (lf 64325255864357) (lf 7600833256674315042832) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609439695047) (lf 9372026952319524274228) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150666052579048063144) (lf 1157540566243360838) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 32437673631771) (lf 3211591) (lf 137453047332946) (lf 32437673631771)) (node (lf 8120639529) (lf 7527055294175667142684) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587207) (lf 9372062992111659581512) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 127552744914956) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319071) (lf 3211639) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 9150485867354883948574) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 9529729038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393785) (lf 9002812826777043746830) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103915460010125) (lf 927836086473162787) (lf 103915460010125) (lf 103915460010125)) (node (lf 860233) (lf 9371729710346070769708) (lf 860233) (lf 860233)) (node (lf 778329) (lf 17248321572) (lf 778329) (lf 778329)) (node (lf 115457138711701987074490430) (lf 9076843001849941131286) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 145138219417616) (lf 3162371) (lf 127553684439066) (lf 145138219417616)) (node (lf 1071961176731410574) (lf 1080973869248479267) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 129206509478091) (lf 7379517380278345973806) (lf 129206509478091) (lf 129206509478091)) (node (lf 9445732885817342951584) (lf 1157559255793827878) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 114908697059469) (lf 3211559) (lf 9224173768856100552742) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 6862891440528599253016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 9298276005921082507318) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 1157552661676752978) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119859250954395) (lf 3359063) (lf 8781560004074392862770) (lf 119859250954395)) (node (lf 67623924949019) (lf 8043681221830785957916) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116066455) (lf 9150666037728258162766) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 84671925010446) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125356406571173) (lf 3473789) (lf 125356406571173) (lf 125356406571173)) (node (lf 1564857) (lf 7600842277067709333544) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 1157559254183215118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1702429936701104186) (lf 9002956941965119864846) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 9076870025646728658970) (lf 24740957921293)) (node (lf 11879702673) (lf 1117024657037197347) (lf 11879702673) (lf 11879702673)) (node (lf 5436448781) (lf 9371864819434403758126) (lf 5436448781) (lf 5436448781)) (node (lf 15638257831) (lf 14093533217) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 3326259) (lf 111062620389426) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9371909843336049639448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1522266157846528083) (lf 8043744288718243676218) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773452463) (lf 141303753916524) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 3195235) (lf 9224416987425234813010) (lf 1302559)) (node (lf 4094124077) (lf 9150341752166807830558) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 9298276023513268551766) (lf 5973286937) (lf 5973286937)) (node (lf 69827109511255) (lf 8781388847497343172622) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1035927981531660455) (lf 900799095143424016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 178126521466952) (lf 9150422822457658785832) (lf 178126521466952) (lf 178126521466952)) (node (lf 14832853149) (lf 1157540563022135318) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 6567779563046216957974) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 918828892453732493) (lf 3408145) (lf 7305712384087305895972) (lf 918828892453732493)) (node (lf 133603213615283) (lf 6346391609265000529936) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028197556295) (lf 9372062977818008420398) (lf 61028197556295) (lf 61028197556295)) (node (lf 1621361843598065704) (lf 17248993398) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14429708439) (lf 3440961) (lf 115462277578826) (lf 14429708439)) (node (lf 7010591510958326464662) (lf 8855148809891132719132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852466261) (lf 9371873840927309676616) (lf 7852466261) (lf 7852466261)) (node (lf 132507192074417) (lf 82472767504396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 105014032031887) (lf 3285391) (lf 105014032031887) (lf 105014032031887)) (node (lf 12684992669) (lf 8043600158137004769310) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 9395511308) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204310323383) (lf 127552879132686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 828759099802173604) (lf 963857187447529502) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430052551) (lf 9150548923247225389096) (lf 14430052551) (lf 14430052551)) (node (lf 6375989279) (lf 10335821850) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513900345000124) (lf 130851950936086) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13892722831) (lf 3293467) (lf 1107975676206350372) (lf 13892722831)) (node (lf 11363716799950966136868) (lf 7895990169053459496976) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609439694991) (lf 9150422830154240180278) (lf 122609439694991) (lf 122609439694991)) (node (lf 9150666052578913616040) (lf 141300532609094) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 50031738724379) (lf 3342663) (lf 135255500439656) (lf 50031738724379)) (node (lf 12416639129) (lf 6862999529118679597084) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 8855392030659290234956) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 135249326424076) (lf 16309182643) (lf 16309182643))) (node (node (lf 303139) (lf 3375481) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 9371864810638310735902) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 801718802353233934) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 7748524301755060109326) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 846773498580074636) (lf 819750793317302307) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 118761216090310) (lf 8855274919476792344620) (lf 118761216090310) (lf 118761216090310)) (node (lf 729121) (lf 1157540563961659428) (lf 729121) (lf 729121)) (node (lf 140204310388959) (lf 7453223280784909303834) (lf 140204310388959) (lf 140204310388959)))))) (node (node (node (node (node (lf 1237135) (lf 9445881521099197104318) (lf 6567788572444494970906) (lf 1237135)) (node (lf 11142112670088899641358) (lf 954862082686615587) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1663051) (lf 9371864818334892130348) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 11140382753) (lf 2105567) (lf 2105567))) (node (node (lf 113811198828687) (lf 3490077) (lf 111061815083046) (lf 113811198828687)) (node (lf 12685058227) (lf 8043618164838932889616) (lf 12685058227) (lf 12685058227)) (node (lf 8191291231262545068174) (lf 9371864823832450269238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 1157560357452955718) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10404224882845128286218) (lf 3342667) (lf 16778215532) (lf 10404224882845128286218)) (node (lf 12416524441) (lf 9371765730346996776988) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 9150666036628746534988) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 6124994650483552600078) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1315075283132653602) (lf 3506553) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12819226783) (lf 8043744273325080887326) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 909805198712061966) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445854497302812360920) (lf 9076689875064563744782) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1812045835) (lf 3252619) (lf 137449289236506) (lf 1812045835)) (node (lf 3288719401) (lf 963883575726948387) (lf 3288719401) (lf 3288719401)) (node (lf 128656686547147) (lf 8043618181331607306286) (lf 128656686547147) (lf 128656686547147)) (node (lf 1925351) (lf 11946696754) (lf 1925351) (lf 1925351))) (node (node (lf 936845490254913678) (lf 3391789) (lf 8781559997477323096102) (lf 936845490254913678)) (node (lf 65424767508519) (lf 8043492068447412797464) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948559) (lf 8855337977568157040698) (lf 16174948559) (lf 16174948559)) (node (lf 1648386740299874350) (lf 1157562557281550418) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10478164998020239958042) (lf 3391835) (lf 9076743949046417866822) (lf 10478164998020239958042)) (node (lf 105015911276699) (lf 8043735265026314502172) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061472918) (lf 9372081009808703979598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 8781343811501069385742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1324083581899038754) (lf 3408255) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1548465) (lf 9297942731852075089960) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 1157509776696098838) (lf 8389369947) (lf 8389369947)) (node (lf 139105067163867) (lf 1098956382189486094) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 9887797112474236461066) (lf 3293449) (lf 7748380198661611896868) (lf 9887797112474236461066)) (node (lf 11879653521) (lf 7600743184681767469072) (lf 11879653521) (lf 11879653521)) (node (lf 121509793849485) (lf 9298086850338686091310) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781927) (lf 17248878696) (lf 16577781927) (lf 16577781927))) (node (node (lf 1252030385236410391) (lf 3522869) (lf 134152364916786) (lf 1252030385236410391)) (node (lf 135802102669491) (lf 6346391615862070296604) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410953392339) (lf 9298140900131284402234) (lf 120410953392339) (lf 120410953392339)) (node (lf 8855513644349823500462) (lf 1126030759531855982) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 52228882915343) (lf 3178857) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107765) (lf 9371720695450234617886) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 9298276025712291807322) (lf 14564384921) (lf 14564384921)) (node (lf 1684415537923153974) (lf 7305658328797149446158) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 57727649128487) (lf 1134986279256350736) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 8855337967672552390696) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 1071945232067444758) (lf 14832738461) (lf 14832738461)) (node (lf 68727732019293) (lf 9076536757075279380502) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 43432789811215) (lf 3211543) (lf 9076599815166644076580) (lf 43432789811215)) (node (lf 133053390700723) (lf 8043492064049366286352) (lf 133053390700723) (lf 133053390700723)) (node (lf 61028197523471) (lf 7527172400960118521908) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835899561) (lf 1157552659529269298) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3825410071) (lf 3178821) (lf 135253487173706) (lf 3825410071)) (node (lf 3825655849) (lf 8043537106642709839900) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206611) (lf 9150548940839411433544) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445818464106941382832) (lf 738667311950757900) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8191210140627843104910) (lf 3482023) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 8043618172535514284062) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195803) (lf 1157540562351046668) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372063017957968232630) (lf 137448483930126) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1044936280432255140) (lf 783718697226534947) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1646665) (lf 9372062974519473537064) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 1157552657918656538) (lf 14967070879) (lf 14967070879)) (node (lf 69827243663455) (lf 8560199059796312801302) (lf 69827243663455) (lf 69827243663455))))) (node (node (node (node (lf 1630359) (lf 1056893) (lf 8781397861293667696666) (lf 1630359)) (node (lf 131403519221927) (lf 1116992771199516707) (lf 131403519221927) (lf 131403519221927)) (node (lf 50033081278475) (lf 9298113870836938735660) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105565) (lf 891803996489564198) (lf 2105565) (lf 2105565))) (node (node (lf 26939175854093) (lf 3490079) (lf 130853024677926) (lf 26939175854093)) (node (lf 16443154611) (lf 7896125277042280857616) (lf 16443154611) (lf 16443154611)) (node (lf 8781650092016033906830) (lf 9371873831031705026614) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639378441600868428) (lf 1157540566511796298) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 10404369013426501148682) (lf 3195219) (lf 135256305746036) (lf 10404369013426501148682)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 9372062994310682837068) (lf 135804250415255) (lf 135804250415255)) (node (lf 1675405039931916340) (lf 7748308128972945932302) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (node (lf 516157) (lf 9150566932148176764958) (lf 516157) (lf 516157)) (node (lf 138003407855819) (lf 1044923633766301710) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854496202495295672) (lf 909805197302775822) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 5033385995) (lf 3318163) (lf 8560181047596826542106) (lf 5033385995)) (node (lf 3288702993) (lf 1117009263874179107) (lf 3288702993) (lf 3288702993)) (node (lf 5436448843) (lf 7600959373956556062766) (lf 5436448843) (lf 5436448843)) (node (lf 16443580645) (lf 13288874054) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295670937) (lf 3457327) (lf 8560235097389424853030) (lf 14295670937)) (node (lf 65424633258023) (lf 7600842268271616311320) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 8043699252721969889338) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735783) (lf 1157560359734657128) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12684861595) (lf 3408225) (lf 8560235117180634153034) (lf 12684861595)) (node (lf 855787295844221082) (lf 9298140883638609985564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973401673) (lf 9298276022413756923988) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618513108) (lf 90169483231246) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745435815) (lf 3539327) (lf 11745435815) (lf 11745435815)) (node (lf 1515681) (lf 7896026211044618059816) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 10066599958) (lf 6241820701) (lf 6241820701)) (node (lf 140204578791643) (lf 9076897040647423164430) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 112710479126669) (lf 3178765) (lf 115459727441956) (lf 112710479126669)) (node (lf 32439284441139) (lf 6198808649475800924176) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960038027404) (lf 9298122879135705120814) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528037642313) (lf 17248927854) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671562903) (lf 3506487) (lf 115462009143366) (lf 10671562903)) (node (lf 135802505322675) (lf 6862900449926877265948) (lf 135802505322675) (lf 135802505322675)) (node (lf 133055269994707) (lf 9372026955618059157562) (lf 133055269994707) (lf 133055269994707)) (node (lf 1974385) (lf 1157562559563251828) (lf 1974385) (lf 1974385))) (node (node (lf 86441664234464075638292494) (lf 3178861) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685107381) (lf 8043564129339985739806) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 9372081032898448162936) (lf 16711885001) (lf 16711885001)) (node (lf 136905775538359) (lf 9002758783581515202574) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7046897705) (lf 1116976278524944408) (lf 7046897705) (lf 7046897705)) (node (lf 179225630408775) (lf 9298077839840896450600) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376087631) (lf 1107974029086474262) (lf 6376087631) (lf 6376087631)) (node (lf 114852675792889672658419772) (lf 7748380190965030502422) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 43433863536651) (lf 3408153) (lf 9224263839749136498724) (lf 43433863536651)) (node (lf 33538661834789) (lf 8043537100045640073232) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858300559) (lf 7822347327737772490804) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789159081) (lf 1157562555134066738) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 972878685320454294) (lf 3293509) (lf 130855977467986) (lf 972878685320454294)) (node (lf 3825639449) (lf 9297933718055750565916) (lf 3825639449) (lf 3825639449)) (node (lf 16443482325) (lf 9298239987019668127816) (lf 16443482325) (lf 16443482325)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547))) (node (node (lf 270365) (lf 3228021) (lf 270365) (lf 270365)) (node (lf 4228309023) (lf 9371783745845017919518) (lf 4228309023) (lf 4228309023)) (node (lf 67626072629275) (lf 738678859104550926) (lf 67626072629275) (lf 67626072629275)) (node (lf 2039929) (lf 8560090969007209201678) (lf 2039929) (lf 2039929))) (node (node (lf 59926403915789) (lf 1134999473395925027) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028807) (lf 7895990184446622285868) (lf 7047028807) (lf 7047028807)) (node (lf 17114587343) (lf 11006148641) (lf 17114587343) (lf 17114587343)) (node (lf 115457138711704186634747966) (lf 9076707893861119770646) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 4899151889) (lf 2105597) (lf 108861986488346) (lf 4899151889)) (node (lf 855780697969049742) (lf 918844280247222307) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1486237360156401674) (lf 7600869301964008489006) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1777825) (lf 141298385125414) (lf 1777825) (lf 1777825))) (node (node (lf 5436219409) (lf 3309861) (lf 7453286337776762372134) (lf 5436219409)) (node (lf 12685058213) (lf 9372062961325334003728) (lf 12685058213) (lf 12685058213)) (node (lf 5436465169) (lf 9371909859828724056118) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 1157559258209747018) (lf 1957999) (lf 1957999))) (node (node (lf 102265185861787) (lf 3342675) (lf 7748542335944778924082) (lf 102265185861787)) (node (lf 34638576115739) (lf 9150422815860589019164) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116164807) (lf 9371909873022863589454) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 9076473702282449567758) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026919682631073957) (lf 3342715) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 466993) (lf 9372026940224896368670) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 1071945231530573838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727731871803) (lf 9224281842053018107918) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 24740152582155) (lf 3449251) (lf 9076689881661633511450) (lf 24740152582155)) (node (lf 7583703057) (lf 1135024762163740707) (lf 7583703057) (lf 7583703057)) (node (lf 59929625469003) (lf 7600977388355065577518) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040927463) (lf 13557309514) (lf 16040927463) (lf 16040927463))) (node (node (lf 14228553880) (lf 3227955) (lf 9224317884044176670758) (lf 14228553880)) (node (lf 65424633159703) (lf 9371846792941266337816) (lf 65424633159703) (lf 65424633159703)) (node (lf 8855378520966094717072) (lf 9298086856935755857978) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773485263) (lf 141303216980076) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12684861581) (lf 3514795) (lf 9076843030437243453514) (lf 12684861581)) (node (lf 1126003273486450842) (lf 7379454321087469649950) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901717) (lf 9150666042126304673878) (lf 8120901717) (lf 8120901717)) (node (lf 9298262528114529304756) (lf 7748371179367729233934) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15503532199) (lf 774698303698001936) (lf 15503532199) (lf 15503532199)) (node (lf 2105505) (lf 7379535391378320605224) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 891801246972297238) (lf 14832853205) (lf 14832853205)) (node (lf 9372081034555501134010) (lf 8781343815899115896854) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 112160656195725) (lf 3211535) (lf 134151425392676) (lf 112160656195725)) (node (lf 1378133375436873762) (lf 7895909104260166680592) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 44535523139599) (lf 9150666020136072118318) (lf 44535523139599) (lf 44535523139599)) (node (lf 1621361844068098120) (lf 17248977012) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 14429659287) (lf 3350935) (lf 134153707094086) (lf 14429659287)) (node (lf 135802505322663) (lf 7822131141761518780444) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385299) (lf 9298077857433082495048) (lf 5973385299) (lf 5973385299)) (node (lf 111225898279995991730552880) (lf 78074720927756) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87421577519247) (lf 3342701) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685058221) (lf 6863008537417445982238) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 1157507577001721868) (lf 1794139) (lf 1794139)) (node (lf 140204310421719) (lf 108861181181966) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 128104984289447) (lf 819741997224189982) (lf 128104984289447) (lf 128104984289447)) (node (lf 127007486189767) (lf 9150512894450206359592) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523604055) (lf 1157516374034399258) (lf 8523604055) (lf 8523604055)) (node (lf 139105067245757) (lf 115458787917846) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9961593105864873598986) (lf 3195163) (lf 9076743930354720194596) (lf 9961593105864873598986)) (node (lf 11363464596172608782372) (lf 7895981161854204739600) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 131405532717255) (lf 7896044233139708969014) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855486620552901755048) (lf 1044943976006484038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 50029859676187) (lf 3227975) (lf 15570141288) (lf 50029859676187)) (node (lf 8120639513) (lf 7600842270470639566876) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 9372081006510169096264) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 9396125708) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319069) (lf 3252619) (lf 1319069) (lf 1319069)) (node (lf 96114251522628260181950494) (lf 7600977379558972555294) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 121510733439179) (lf 10805690382) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950812216) (lf 9076599803072016171022) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 846773498580074636) (lf 963864884028997667) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107132035271) (lf 9297969755648862617644) (lf 128107132035271) (lf 128107132035271)) (node (lf 761945) (lf 1157522971775352868) (lf 761945) (lf 761945)) (node (lf 140204578889967) (lf 9224480004834669281302) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 145140366901264) (lf 3187075) (lf 10335649818) (lf 145140366901264)) (node (lf 8781505959783715618958) (lf 1117002666804314147) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 129207314784459) (lf 7600878309163263246382) (lf 129207314784459) (lf 129207314784459)) (node (lf 2900002) (lf 1157560355305472038) (lf 2900002) (lf 2900002))) (node (node (lf 114910844559501) (lf 3227943) (lf 7453376409769309945894) (lf 114910844559501)) (node (lf 1499191) (lf 7895909108658213191704) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 9372062982216054931510) (lf 5436416017) (lf 5436416017)) (node (lf 69826438094895) (lf 141301337915474) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119859250970779) (lf 3424599) (lf 9076707909254282559538) (lf 119859250970779)) (node (lf 11585104751533025091610) (lf 9371846795140289593372) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061571270) (lf 9298239990318203011150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028021) (lf 7305604285601620901902) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 7895990182247599030312) (lf 1564849) (lf 1564849)) (node (lf 9224362949183415074970) (lf 1107974028549603342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1702428837122097210) (lf 9076743918260092289038) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 91270471270436) (lf 42333143965709)) (node (lf 16174686383) (lf 1135039055815114787) (lf 16174686383) (lf 16174686383)) (node (lf 7315628109) (lf 7896134300734210031662) (lf 7315628109) (lf 7315628109)) (node (lf 16577847527) (lf 14094180434) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 3375413) (lf 115460666966066) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 9372026936926361485336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522266157846528083) (lf 9298122885732774887482) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 131407143362735) (lf 137449758998636) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 17044242358287) (lf 3228003) (lf 9224480049914646020200) (lf 17044242358287)) (node (lf 4094124061) (lf 6420241643651337650206) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 9372081014206750490710) (lf 8120901657) (lf 8120901657)) (node (lf 69827109511223) (lf 9002749776382260445198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1384489) (lf 927820693310300176) (lf 1384489) (lf 1384489)) (node (lf 178126521466952) (lf 7527172394363048755240) (lf 178126521466952) (lf 178126521466952)) (node (lf 14832804045) (lf 1044923634303172630) (lf 14832804045) (lf 14832804045)) (node (lf 9372076526007534436538) (lf 7305649325995941199894) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 1171471) (lf 3440913) (lf 7453286336677250744356) (lf 1171471)) (node (lf 102266796671155) (lf 6862900443329807499280) (lf 102266796671155) (lf 102266796671155)) (node (lf 43435743043599) (lf 9372080992216517935150) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835915945) (lf 16778535034) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118209782210711) (lf 3473729) (lf 127556905664586) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 9150296715071022415900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852499029) (lf 8855392028460266979400) (lf 7852499029) (lf 7852499029)) (node (lf 132507191877809) (lf 6567716507153875517452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122606218076303) (lf 3342703) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091053) (lf 9150404802561591132190) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905995) (lf 10805673996) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310192311) (lf 9530343438) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8560118009301034123428) (lf 1080950779503992862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503794375) (lf 8855419032465845207080) (lf 15503794375) (lf 15503794375)) (node (lf 8523603999) (lf 17248239642) (lf 8523603999) (lf 8523603999)) (node (lf 1153060609606779068) (lf 134150485868566) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 113811198713999) (lf 3375389) (lf 9076870031144286797860) (lf 113811198713999)) (node (lf 101716973740197) (lf 7379517363785671557136) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405532717199) (lf 9297996782744185028662) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 1071965573770756166) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673615371) (lf 3162443) (lf 137454523727976) (lf 32437673615371)) (node (lf 16711622839) (lf 8043591149838238384156) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 9371900864724097204300) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 137448349712396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 3408249) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 8043708244528061857822) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 801729253887852558) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 8560181040999756775438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433647) (lf 900815587817930787) (lf 1433647) (lf 1433647)) (node (lf 127557309112518) (lf 9371783753541599313964) (lf 127557309112518) (lf 127557309112518)) (node (lf 106390194915959185433296928) (lf 1157552658589745188) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 140204310388927) (lf 7748371185964799000602) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 1368207) (lf 9445881518900173848766) (lf 7305658335394219212826) (lf 1368207)) (node (lf 11142328850567662002190) (lf 963869282075574307) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 50033081294923) (lf 8855364991469339918380) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 11141390374) (lf 1826977) (lf 1826977))) (node (node (lf 927837191354318991) (lf 3359007) (lf 115459861659686) (lf 927837191354318991)) (node (lf 134702859460787) (lf 7600959357463881646096) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781587041621250719886) (lf 7896134305132256542774) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727060930605) (lf 1126008769299300422) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10404368998033204142090) (lf 3359055) (lf 134156391448686) (lf 10404368998033204142090)) (node (lf 16711622825) (lf 7379535384781250838556) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 9298239989218691383372) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 82472901722126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1315079681179164706) (lf 3539321) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 17114325167) (lf 8855401012569777553438) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 1157536164438687758) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445854497302812360888) (lf 9224263827654508593166) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 5033271307) (lf 3260675) (lf 7305712378589747757082) (lf 5033271307)) (node (lf 3288719377) (lf 1080977167783411747) (lf 3288719377) (lf 3288719377)) (node (lf 128657491853515) (lf 8855274920576303972398) (lf 128657491853515) (lf 128657491853515)) (node (lf 1990887) (lf 11946434610) (lf 1990887) (lf 1990887))) (node (node (lf 936845490254913676) (lf 3440941) (lf 9002920926362240368678) (lf 936845490254913676)) (node (lf 34638307680295) (lf 6715371531134182948888) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 9150485882748046737466) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735787) (lf 141302814310504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85837127663781805736280076) (lf 3490139) (lf 8781695123058330501190) (lf 85837127663781805736280076)) (node (lf 138001528610995) (lf 8043744272225569259548) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798001593970114710) (lf 9298122900026426048596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 9002704740385986658318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1324087979945549858) (lf 3441023) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1548449) (lf 9371729708147047514152) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 738678859641421846) (lf 6241869853) (lf 6241869853)) (node (lf 139105067032763) (lf 1107963581578444814) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 9887797121270329483274) (lf 3326217) (lf 97867541135396) (lf 9887797121270329483274)) (node (lf 16174686377) (lf 7895891089861657165840) (lf 16174686377) (lf 16174686377)) (node (lf 120960239378634) (lf 9371873826633658515502) (lf 120960239378634) (lf 120960239378634)) (node (lf 15503777959) (lf 1319020) (lf 15503777959) (lf 15503777959))) (node (node (lf 1252047977422454807) (lf 3359031) (lf 135251876560946) (lf 1252047977422454807)) (node (lf 135802102669479) (lf 6420178592157042720796) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605361361107) (lf 9371927876426256826426) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372026984762365821102) (lf 1157562559160598638) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 52231030431771) (lf 3211625) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094009373) (lf 6862972508620426952734) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 9298276037806919712880) (lf 14564368585) (lf 14564368585)) (node (lf 1684412239320891446) (lf 7453232281387094294542) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 57728185999399) (lf 711652306357305368) (lf 57728185999399) (lf 57728185999399)) (node (lf 47834058006599) (lf 9298059825442386935848) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353181) (lf 1157555956185153558) (lf 16980353181) (lf 16980353181)) (node (lf 68727732019261) (lf 9224110709665224228886) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 43433863553039) (lf 3277079) (lf 7453376408669798318116) (lf 43433863553039)) (node (lf 1482805) (lf 6346436645261274316816) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 8855355988668131672116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108474212521) (lf 141299190431794) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573028833030774806) (lf 3195205) (lf 137452510462026) (lf 10330573028833030774806)) (node (lf 3825655833) (lf 9371702679952213475356) (lf 3825655833) (lf 3825655833)) (node (lf 14832804051) (lf 9371909869724328706120) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011328954544) (lf 91268860657676) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 8191210140627843072142) (lf 3506545) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 8855274911780210950174) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694859) (lf 141296640294924) (lf 67626072694859) (lf 67626072694859)) (node (lf 9150697582724241866934) (lf 7305712371992677990414) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1417261) (lf 900812289282998307) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 9372080988917983051816) (lf 5973286983) (lf 5973286983)) (node (lf 14967038159) (lf 1157555956453589018) (lf 14967038159) (lf 14967038159)) (node (lf 69827243663423) (lf 909809595349286934) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 1630375) (lf 1056889) (lf 9076545766473557393434) (lf 1630375)) (node (lf 131403519221903) (lf 1135007169977434147) (lf 131403519221903) (lf 131403519221903)) (node (lf 1486237360290627659) (lf 9371927868729675431980) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1810593) (lf 1157540564095877158) (lf 1810593) (lf 1810593))) (node (node (lf 3288473615) (lf 3178789) (lf 134151559610406) (lf 3288473615)) (node (lf 12416622757) (lf 9371864802941729341456) (lf 12416622757) (lf 12416622757)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 1639378441600868396) (lf 1157552661139882058) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 102815008792731) (lf 3227987) (lf 137455329034356) (lf 102815008792731)) (node (lf 33539064487963) (lf 7896044218846057807900) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631495) (lf 9372081008709192351820) (lf 122609976631495) (lf 122609976631495)) (node (lf 1675407238955171892) (lf 8559964868217642598414) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 125906229469349) (lf 3244411) (lf 125906229469349) (lf 125906229469349)) (node (lf 516153) (lf 9298140884738121613342) (lf 516153) (lf 516153)) (node (lf 120410684874907) (lf 1157552657113350158) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 8781559984283183562766) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9814001127880497659915) (lf 3326211) (lf 891797395863027738) (lf 9814001127880497659915)) (node (lf 7583703085) (lf 1135023662652096547) (lf 7583703085) (lf 7583703085)) (node (lf 59928820162635) (lf 8855337970971087274030) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638241445) (lf 13288611910) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295670941) (lf 3506479) (lf 945847188461338662) (lf 14295670941)) (node (lf 65424633258007) (lf 9371729699350954491928) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 8855355991966666555450) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735759) (lf 1126027460996972648) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14832345243) (lf 3440993) (lf 9002956974950468698186) (lf 14832345243)) (node (lf 1126004373065261234) (lf 9371927859933582409756) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901719) (lf 9372062998708729348180) (lf 8120901719) (lf 8120901719)) (node (lf 9298276040563618513076) (lf 6567779558648170446862) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127005338443943) (lf 684626310546522128) (lf 127005338443943) (lf 127005338443943)) (node (lf 2105529) (lf 8855256902879259574312) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 10805755926) (lf 8389369933) (lf 8389369933)) (node (lf 140204578660539) (lf 9224480000436622770190) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 112711552868493) (lf 3244301) (lf 127554355527716) (lf 112711552868493)) (node (lf 11289668611578937106466) (lf 6420169578360718196752) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 120960239378572) (lf 9371909855430677545006) (lf 120960239378572) (lf 120960239378572)) (node (lf 66528037642281) (lf 16375513121) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 100615985504407) (lf 3522871) (lf 127556637229126) (lf 100615985504407)) (node (lf 100617327796375) (lf 7379409283991684235292) (lf 100617327796375) (lf 100617327796375)) (node (lf 133055538430163) (lf 9298276008120105762874) (lf 133055538430163) (lf 133055538430163)) (node (lf 62129856946281) (lf 1126035157578367094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86441664369572614550798358) (lf 3195245) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107373) (lf 9297942726354516951070) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 141303619682337) (lf 14564270233) (lf 14564270233)) (node (lf 140204444672215) (lf 9076545759876487626766) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97318121824421) (lf 1134990677302861848) (lf 97318121824421) (lf 97318121824421)) (node (lf 179226167279687) (lf 9371864816135868874792) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523604059) (lf 1157560354231730198) (lf 8523604059) (lf 8523604059)) (node (lf 114852675792889672658288700) (lf 97866601611286) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 43433863667727) (lf 3424537) (lf 7748542328248197529636) (lf 43433863667727)) (node (lf 64325524299827) (lf 9150341744470226436112) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967751) (lf 9150666023434607001652) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835670185) (lf 1157536168196784198) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1269787) (lf 3342661) (lf 134154512400466) (lf 1269787)) (node (lf 8120639541) (lf 6715398554930970476572) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716114) (lf 9372026963314640552008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443662515) (lf 111060070252556) (lf 16443662515) (lf 16443662515))) (node (node (lf 270361) (lf 3277173) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 7600959365160463040542) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608357357961290) (lf 747686058359308302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440393833) (lf 801718806245687310) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11068532865974057410572) (lf 1144006672784883747) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7047094345) (lf 8855220876281263800364) (lf 7047094345) (lf 7047094345)) (node (lf 14966972575) (lf 11007172644) (lf 14966972575) (lf 14966972575)) (node (lf 115457138711704186634616894) (lf 8560235088593331830806) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 4899282961) (lf 2105593) (lf 111061009776666) (lf 4899282961)) (node (lf 1071961176731410598) (lf 927851479636181027) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1486237360290619402) (lf 8043591159733843034158) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2105553) (lf 1071947981584711718) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072140) (lf 3326245) (lf 8560090982201348735014) (lf 82209907429036952849072140)) (node (lf 134702859460773) (lf 9372080975723843518480) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448841) (lf 9150666024534118629430) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 1157560357721391178) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119857371906203) (lf 3391829) (lf 8560199075189475590194) (lf 119857371906203)) (node (lf 67624193450035) (lf 9297996768450533867548) (lf 67624193450035) (lf 67624193450035)) (node (lf 118211661586583) (lf 8855419053356566134862) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 6051225688587089690638) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125355869667493) (lf 3391869) (lf 125355869667493) (lf 125355869667493)) (node (lf 96718788214909369626001440) (lf 9372080983420424912926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 1157555955648282638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243499579) (lf 8560235084195285319694) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 42332338626571) (lf 3482023) (lf 8560235090792355086362) (lf 42332338626571)) (node (lf 11879702701) (lf 1144031961552699427) (lf 11879702701) (lf 11879702701)) (node (lf 59928551710733) (lf 8855355985369596788782) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 13557047370) (lf 16577798375) (lf 16577798375))) (node (node (lf 14228553884) (lf 3277107) (lf 1107976775717978150) (lf 14228553884)) (node (lf 93694038668630720082395158) (lf 9371864807339775852568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 9371873833230728282170) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 141303619682412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832345229) (lf 3539297) (lf 9076897073632771997770) (lf 14832345229)) (node (lf 1126004372998078618) (lf 7895963155152276619294) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 9298239994716249522262) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040562678857908) (lf 8560027918612425900046) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282355879) (lf 783705503086960656) (lf 12282355879) (lf 12282355879)) (node (lf 9445588753034933305504) (lf 8043618178033072422952) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 1157533965952270358) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034555501002938) (lf 9076491721079005593622) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 112161729937549) (lf 3244303) (lf 135250937036836) (lf 112161729937549)) (node (lf 102816619602099) (lf 8043483056850111528976) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523106831) (lf 9298239972726016966702) (lf 44535523106831) (lf 44535523106831)) (node (lf 1621361844068098088) (lf 16509747233) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 118209782161559) (lf 3375425) (lf 135253218738246) (lf 118209782161559)) (node (lf 135802505322647) (lf 7895918118056491204636) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820755) (lf 8855365006862502707272) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279994892218925104) (lf 639588120148426764) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 105014032031895) (lf 3211631) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685058205) (lf 7379517371482252951582) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978131) (lf 1157509776025010188) (lf 67626206978131) (lf 67626206978131)) (node (lf 135805995245751) (lf 111060204470286) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 128104984289445) (lf 900806791724818462) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 9298113868637915480104) (lf 13893181639) (lf 13893181639)) (node (lf 6376054815) (lf 10335035418) (lf 6376054815) (lf 6376054815)) (node (lf 1153060609606975708) (lf 127553416003606) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10671497359) (lf 3244315) (lf 9224317882944665042980) (lf 10671497359)) (node (lf 11363716799950966136882) (lf 7379481334988652527632) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 113813078204559) (lf 8043618185729653817398) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150634525732254580904) (lf 1157552660871446598) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 32437539397643) (lf 3260743) (lf 130857453863016) (lf 32437539397643)) (node (lf 12416639157) (lf 7895990175650529263644) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 8855365009061525962828) (lf 52232641470487) (lf 52232641470487)) (node (lf 16846315731) (lf 130851279847436) (lf 16846315731) (lf 16846315731))) (node (node (lf 1319065) (lf 3277175) (lf 1319065) (lf 1319065)) (node (lf 12819325111) (lf 8043699237328807100446) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 9530515470) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 9224173755661961019406) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103365905588388) (lf 1080958476085461027) (lf 103365905588388) (lf 103365905588388)) (node (lf 128107668906183) (lf 9371765739143089799212) (lf 128107668906183) (lf 128107668906183)) (node (lf 761937) (lf 891802896977936420) (lf 761937) (lf 761937)) (node (lf 140204578889919) (lf 6125057707475405668378) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 145140367032336) (lf 3195139) (lf 130852219371546) (lf 145140367032336)) (node (lf 1071961176664227982) (lf 1135017065582231587) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 129207314800843) (lf 7896026214343152943150) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892581) (lf 1125991177113255974) (lf 1892581) (lf 1892581))) (node (node (lf 792721505079378060) (lf 3260711) (lf 8781541983078813581350) (lf 792721505079378060)) (node (lf 31339772796967) (lf 8043483061248158040088) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965201) (lf 9372080996614564446262) (lf 7583965201) (lf 7583965201)) (node (lf 1648386740367253582) (lf 1157555960211685458) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1286173) (lf 3490135) (lf 9224317890641246437426) (lf 1286173)) (node (lf 103916399648923) (lf 8043699236229295472668) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191327264458147414166) (lf 9372026966613175435342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641205973) (lf 7748326143371455447054) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 30239724216359) (lf 3539325) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564833) (lf 8043564134837543878696) (lf 1564833) (lf 1564833)) (node (lf 9224371956382669815962) (lf 1157560353694859278) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1702429936633724986) (lf 8781695092272004923406) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 42334217707533) (lf 3178761) (lf 6567788577942053109796) (lf 42334217707533)) (node (lf 11879686313) (lf 1144046255204073507) (lf 11879686313) (lf 11879686313)) (node (lf 6241755149) (lf 8043708253324154880046) (lf 6241755149) (lf 6241755149)) (node (lf 16040911047) (lf 14093918290) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 3391797) (lf 127555295051826) (lf 47830836387863)) (node (lf 93696104730988573316399126) (lf 9372062965723380514840) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 185823237144659) (lf 9371909862027747311674) (lf 185823237144659) (lf 185823237144659)) (node (lf 140203773255855) (lf 141304022384748) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 34636696870935) (lf 3260771) (lf 1099009158747635820) (lf 34636696870935)) (node (lf 8389107771) (lf 6862963501421172195358) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 9150666044325327929434) (lf 14564384981) (lf 14564384981)) (node (lf 66528440148023) (lf 9076536752677232869390) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26940786663461) (lf 963849490866135056) (lf 26940786663461) (lf 26940786663461)) (node (lf 21743894600) (lf 7600959370658021179432) (lf 21743894600) (lf 21743894600)) (node (lf 16980353237) (lf 1157552657650221078) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 7453223278585886048278) (lf 2072701) (lf 2072701)))) (node (node (node (lf 17043571204107) (lf 3457297) (lf 8560090981101837107236) (lf 17043571204107)) (node (lf 1089973376620331187) (lf 7379409277394614468624) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61028197556239) (lf 9371765743541136310324) (lf 61028197556239) (lf 61028197556239)) (node (lf 128108608430249) (lf 17249026170) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429905047) (lf 3506497) (lf 13556875338) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9297870667660967264284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711230546) (lf 9150539933640156676168) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153054011731804368) (lf 84671790792716) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7010483411371519295630) (lf 3408241) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091037) (lf 9371765731446508404766) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905947) (lf 17248124940) (lf 52232909905947) (lf 52232909905947)) (node (lf 135805189939383) (lf 130851414065166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1044931881915957412) (lf 1116979577059827742) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 127008023109831) (lf 9150666016837537234984) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070935) (lf 801725399423000602) (lf 14967070935) (lf 14967070935)) (node (lf 1153060609204125884) (lf 135249997512726) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11745353871) (lf 3391773) (lf 9224480012531250675748) (lf 11745353871)) (node (lf 12416622771) (lf 7896026197850478526480) (lf 12416622771) (lf 12416622771)) (node (lf 131406606491847) (lf 8855337975369133785142) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040943819) (lf 1157555959406379078) (lf 16040943819) (lf 16040943819))) (node (node (lf 50029859659787) (lf 3195211) (lf 15972810860) (lf 50029859659787)) (node (lf 12416622761) (lf 6863008536317934354460) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 9076599801972504543244) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 3424633) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 8855364983772758523934) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139035) (lf 1157522970298957838) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 891790798793261070) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26941189316623) (lf 927837185984806947) (lf 26941189316623) (lf 26941189316623)) (node (lf 127557845983430) (lf 7527172396562072010796) (lf 127557845983430) (lf 127557845983430)) (node (lf 1827037) (lf 1157559255659610148) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 9002749782979330211866) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p42071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc30f863523ba474c30686050b2e391431f863d23c547968c48898a3c7067440b86130c0a0ebc1d091831caa1dbc0028db105c2149415a84ff19254786412867d182e1be440a88130f66155431a91dd23a639142288e39005a105c47f882111e6477e1f483cca3a7477441286350c7e18f460b867d102a204c37c87b30aaa05f430986050b1a14748ef91d31cb613e4261890d1042226c47981a5079e391469ac819102e34d28e9c819102607f4363845123a6396a8efc8250cfa20544098c170df21ecc2c68e40a3bb209431f8e30905b000c415c82d1055476e41888a2a3b3228c1e88e61906223ea60bc8250cfa06740be8819102e2054409860d0c0a305c378863d0f661ed48cd86c10ec21d8c2aa830d0b2e1144278829d08ea398412a91a9116639cc41088f307a1398673191d11cc1305e412867d102a204c1d483a1182e188c8d551c3827a043403a887510ab263442a4c178742209433e8819102a204c1d48c172385472622e9164a33305f48cc81a8982f0e84412867d102a204c1d491c9182d475e0be8819102e19c433983e5037a0f340d291d591f224a445051c988a247240ce83a1075e0b744128819102e15548ea858d08ea38c48eb8ea323b2208447983cd07ca0fa475686350ce1476640b8815121a130426984d91d921bac39651d78cfa05f440c8817102a204c15691d7104222cc12a830d0f6a189c36181fd0352228441688f907a20f3427c83e50ce20fa474d51d782fa206440b889b11e6069c1e883cd037a13e41f28c970cf63a6a8eac3a1104a19f440a88130c1a18141d491d50b2d325e40c88170ca2194c64b4d358ca2194c69a51c9904a19f440a881307520e848e48e6323ab1bdc8d551c99cd620948eb91c9096e1834302855523aa165a8ebc67d1032205440983a90742470e8e186c0a3ab114423a8e6123a713e48e8c3d1239f130c8e6c8f32397263448651c9904a19f440a881307520e8460bc32d0f7124064ba8900904b205440983a90742305c41287b90f661be419651ad804a463e1e1914d91ca207440dc81b0005326e0be918e904b20948a68c9a912f20c444b514d9c8245348e4515f89b239528a6c6230aaa05f431686311be6453449fc817102a187449c893f103a20a44478911030e130413384d30e61326e8af8c9b182e18ac37c8e28a2bf209472088150c4e46b430f881722be472672a855502fa471630e893f105224448e251c7a2d6242a8e2c4d9098146b660b88151026189c8d65155800645540c451c38c4e46aa8e0c69d0d3232228d2c17d234946fe27c91a8a37b24a448951bb807e359a8dcc705236946c68d8861ca36f1c1c8dac61d098246c649f91af92b6244264dc825235e1bac3788e411caa46c40ce824b07420ebc16e817d0aaa326c414918c9937205c40a88b71222094464d84c0a367187444d898d127546c61568e5aa35f092c60b8815102646b61d483a123570cb43da51a9898609548d3c913125222e28d2c2030351468e26c8ec8904b163441251a1931a22ca8cfc1c3034d46760be82ad230318748c08254a337205c40983af07421d843b1851905b5326e38287071935466644d8821116609528cbc61f1032205c30b86130c720fec33d5195a2a222ca8c9c2511166208444d81a6a3230aac6e7518f855a09528c6c93f0c39462e45891899312223a8c3d185230218728c2c27104a521364c4884ca2af455c4805183902e2054274872ca30324fc8bfc95b116d45f64ba8822a2f71d0462d51798e7e348a8bbc817102a0a2c3975165987e105a5f8c819102a45945f849039252240a8bac431082945ce0169171886245be61f841497bf206440b881317ca2f7c34c8ba2987f3a044804c17902a204c3148681182e1edc412ce39187e24f441289010aaa39346ee802d082e117c22d8d79001238c28b6d16111fd45ae4c488e4a2d3205c40985150ec1459640c88150d121a2c62b4bf197e21a145f74c178d021ec460b91650c52189440988170ec606741d083b3042e18840be8e551cb63934724861d1276208444d916b0c52189440988170ec645a472d516b9032205c0de86731c8a1b3c3b78c97033e31528b4ce4d02fa06940d38203056a35e48b3c0051b614596310862907520e841968817102a457e146872ea2ab223c4c4881a987f05f430e4c1787520e8419686290c4a188412b8c3f1bba204c40b819d075e0e8405d82e10ec213c440a872f053a0ecc10b915f22aa145472a8e391c8215a460b515f9026205c3b084f11c9a080c6bc800922ab05f440c881722aa20b445081a7037a19cc0cc914c987f18a41d483a1065a095c0be8c3f1b62457c268915b09e2393471891530c3a0f448b1c93b22c32634479515f9bba38e42b48e40a2a7454c7184e81904a314649e861c982b205c40a8c1518861c0c6224c3f8c4218a440a88170e5e06741d083b3042e185c3028c510906457c60b8c3f1d023a5422d8ec0a2bf181430b84831c9a20644098e311c72116c68c86991a2d45763b082d30a3d31460ce83af0742314400682e0a2b718a48acc51709a1305e40b8815182d455e4ba893c98a30b4c6d84c1798a2314c3818c16a2ab38c447c83d11c9a454e22d8e38a2a3263444d514f82fa38228a6ce45038637ca8a5c17d035145263228762a28f05fc12851458c2e184c8a1c3d307f1) (ReplayFast.packedGroup 6 0x189c3978bb317ee08bc34383490dae257c41989970fa616cc0578b0497672d7c3168817102a20640d086710c4e1cbc31d867b075e2bb2093c0311026206464c8817193a0684641864d0a72205464f88092576049c3428a83009e32125afc6ff1042204c40c8c99102e32740d08c830c9a14e440a8c9f0c2e183475386870d0a2fdc642844f0062013c0288a83160a049c17a82ef156223960568c5e904320544098c9f102e32746478701103232640d08c830c9a185c309860d075e0ee4642844f0062208440e8eb70d0e2fdc027805115062c1496192c89043183430b8813102a327c40c8c990342320c1dc8c85089e00c440b8c9d0c9a0ecc1d78ea70d0e2fdc027805115062c1496482f305de2ecc9348c5e903b206440b88150c5a1cb431386708343184c30b83fb1026206464c8815193e068464286850c0a0ed41d983af07520e84004800d07b6059c91f8dc3192a2d7c05f8ab08343204c30b8613076a0ecc1d783a9074206845d9928900120034052923f1506004c55841a18c2e184c0d0864b0805068696292cb1d6e10ac753866703420f944098a11102e205439b872d04ce1bbc733825111620ef640e88e5077d068696281bd08560f9430984d325120ef447288e7103a208444c884107ca204c5088009001e0f5c00f8d931c2a323403381a0a597204c40b8c9d102a327c30b86130c1a0ed41d983af0e021c0c6478c5f251202bc2278009001e02945768052a58b204c40b8c9d1032326440a8c9f0c2e184c30683af0d0e4b145fb92b51506113c20183fb006201443258b052596049c3818c5f001e2bb2965c813102e327429783db1929049e40a8813193e0d2c2d988191932127c11a8171102e327440483b5024d4b2640a8813193e0d2c2d988191932127c11a8171102e327440483b50e0214d4093c77912fa25fc419883510fe21744978127012e17f4077814500ba4a145af524d8c2e184c1d983af24994b1e00781e2829702ec40a8813193e202430283b5074216cc1a585fd024e0e5c0a580ef02c62d7a962c8131032326440a8c9f0d0e2fdc40b8c9d0c260ebc961c2f305ea0bbc5d98ab118be2bb4960c00b24214afe8b588f0a57b029c54152bb869616cc3bc87d3257325f495bc999132d4ad630b83b507664ad28cbd1970ce54ad602780a6a5671c0429a85ab0ef2245e26f891712f94ac61dd88ef112e06228c1c6ed23054abe44a88ed925223b2956c55509e21342439c83b10e54aae3148621102e205414c872ea553001490852a78b6604a2952c3bf2547187447286c9931224e2363c6c90c4a1b1a949c6f725254a8637c832b04c94a7e3118264a53b00ac20951778c621bbc8bb529b89862446001891112b6209a94cc63d0d814a5e1958114907f262441f5295a36606a2949c81510261ecc2c888249cc3228c73083cea5230ecc1d0800f00120852947c3b30742002c0028214a51b204c2f6861a95db08fc0c581da95d32ba419f833b15d92ba65748349162d4a2e92f88daa51312a41fd5287a4ba04a292ac1e303c208fc92a52678c0a204c9335285874218140b252838dea0b6a940c5fd0fde2684495527f917e09ea93ec37f047206ac10a527b82ea0d441bb83b6a4f32dbc2cb52778c5e066293ac6f904c149ce11b81f8a4e306b40ed46e790321b9a937c419090949b646c8396a4d71b3c3514b6f8996133437b859a96932dbc033806516912dbe5b780631859494e9298396a4d3062c0f2520d8eca48343b186f307b6147a933c485091619fc3615265a41a1d823b2c7650c4e1da2931c6f504c549863788760a34320ec49b4865a342219292fc83512fd49762fe887f133224b2452c9991149496e0d68214922f266448b4933907224cc2fe52598c02121292bc3d700214956318819aa4a7235c4d0c9a3134121d643a9251931a2192839d0770ad241ca927c999117d49360f1800f0801492e1cb88bf13322362924c10d121e21de4ba8876a48f003c1fd52458cde1e32921c23f06aa062c0fa52418d02111a91fc1772422184c1db523d825209ec440923b9302230291cc6f10c5548de0c5923586aa0a6a919c63b0c5548c61cc922f873a07da0afc17302bd48b62a384a9080548ae7148e25076d48a63fc86c2a44f381c70483b6a44b0bec058522386ee0cb2910c28f03a2066290fc0b1243202da90ec3052431486e1448262a433152c9085217851202c290ac6f90c55484e0bb854f01d948460bb80eca41f05cc1bd815ea41b19143218010a397472c44d520b9202243a904c30501d9481e1a591f6a40b18f43155203913a48064ba8856a3ff1fd431e876aa3fb145426851fb8cfe10a28fcc67d0c551fce40587f2a3ef20342d98397025223648fac99910fd47ce40886d5072e258c4b288dca3e3243c8f7c975131d47b6318862aa3d71bd4315491b9346246a8f4c6f50ecd241e4d18906929b26244a651e7903a253434651e38532066a8f0d1b3034924ee49d861ca3bb227c433c95b10cd466e40c88151026349434c8d1c977720545f88c389773080c6bc4bb59032205c5dd8bb50c9a2ee260bc6f3233520960ce881910260ecc1d088250cfa305c36086c3010608528e9c92911f1208e4118002982f305c6ee48319146130c4188914982f209431e8e5b182e209433e881510261be41d0819d076620648f086c7042a)) (q (ReplayFast.packedGroup 6 0x59c9088a97172e2b0458e895f24ae0f6c6928d3d00ca02fc6b54b1d902a204c30b86130806005467a4b05902a204c40b8d4d1032352c30b861307f6257c5e78cf495cf147c3b04961902e20544098d4d0e7e34f240ec817102a1cbc057872c8e2f1a2460941fb8e2e206440b88150c2e184c1d983af03f60a64318921f0e5e0664006800b0c4e078c1fd867083f72a3c40e805503f5207640a8813102e353440c8d4b0c2e184c1da83b30e6e02945f3800900f201ec32783fb18ba1b1c69286790d363aa20fdc815102620646a58617076a0ecc1d480a703f62a5c609803f0d12359a38bc6ff151e205c40986170c260ed41d983af07520e8438b80b3016e1cc414c923f03b6003400280d501a60fec0528127103a2b9c67983b91a5d1c5e547871712c202c254ac81910262c124b0c7311032205c40a86170c260ed41d983af07520e8491f800d000a035406983fb014a049c54a862d12c12a56309861707f61bfc40b8813075e49545738cf317ca005c54a4ae78c26185c1fd881910260ba45738bcf17c6005c5494ae79032204c4048cef17922c7467386850c9e14bc95d473187660ebc1d483a1001648fa38bc4e90dfe2a3c40b88130c2618141d983af07420a64395828d015a1c5c573800f0016001c28f926505be049c3988ab703c91cc6309861707f6206440b8813101219e45af868516f60ba45e78bc9163a1cc455a4bcf8c9a2ece1f58e7696f7205c309861707f6204c5bd4ae79032205c30b861307660ebc0ed8ae7232e100a573c3af0766076c40b881316be1a145738b7b99e62afc00c8be495cf0ebc1d981db16be206440b8679102620245738bc9163a2ad417987318c9e1cc2573c3af0766076c40988090a7219346fe8e1303822b9c55582f525752d7e40c8813157a2f8c00c8cee964339ac8c88e1c960b1a143458c1092bf18b440c8817102a207433880af12bd2ade40c88170c2e184c1d983af03b60fec31d86708e6f185c1da83b3075e1cdc0ed48bf8e060d1413b8779117e26644be4ab185b21d9242dc3c3255e061a119c3b30466204c40a8d0f103234241d481fb10b52a3e11986d71026205468788191a12216e60286871c9108ce40988171a1a205468788191a12216c5e7864f046630140cb86870c5e3a9a1e4c3c90cf7458c30e423384660a645474233902e204c68688191a12216c5e7864f1c8a204c40b8d0d102a343c72a870119fa2a3c0c8867b1032342442d8bcf04660bcc01883b3075e0e8454186730c6a18dc10b8c3b1c921f2c14480af05ba2c84093816d06d647da547c8171026343440c8d0910b62f3c32788151a1e31ac0cc87030c6218bc75549618ce2257e313872e90b719ec40988171a1a2054687885b0e061c046358cfd03162306057805890b719ec0188181102e204c68688151a1e216c54788c1164201642d9834b031631ac177816d2479230633d8813102a343c40c8d090096257a42dc813102a343c40c8d0910b6062c602868705323ada42dc8191026342424f823502e219ec0188181102e343440a8d0f101231ac1a282ef12c22adc13d88bf118220cc41a885b11b2220404b839715624a9c5904ab180ba205c40a8813076a04ac0559285045e2dec0a18de892c3205c4098d0d0a7a0bbc40a8d0f068a2064684849f046a05c433d80310302202430283b5074209ec45f883310b621b446c809701ce0e5c02e80bb0292059c5bd467b87660ea40fc867b1026206468488151a1e257e60286871d6e208631891e28cf7204c40b8d0d103234244af864f179e258454788151a1e1c0c3808c6b19fa062c602867b1041258630b83b50766029a4afc8171026343440a8d0f103234244af8c6b160a25840c58ab1180a2c843438eb7015e1c0467e496192c218bc1d983a903f2065a582c81312be0a646354ab19026257c63588151a1e20646848617076a0ecc0c58c05014e19ec5474a838c5e206440b863b03a619ca4afc9610c5e205c4098d0d102a343c40c83af0742099c381895f1d6e45dc3978e670c4e1ba43398ebb03a6258c70a495f9026205468788191a120ecc1d4895e92c70b74156812692c30ea41d988131032342440a8d0f1d4e257e34381f9180924e649c861c91cb18748ab8412904302bc59047d3906e258a39bc00701491cc629e92ba8daf0ecc1d481f68cf7047c0f386870076016c6b346798cf6187c33c422f8e6e188c39841a18766052e1d781e2824f052c0188813024e2ac40d08c830c2e0ed41d980152579052e409881919320684641849b102e32743268815193e23945fb8687101208bc36b8963106e24c446e8961106a21bc4af883310fe1f4c75b870318be049c55882f502de208429c80af01ce052c58248e59026206464c8817193a0684641864d102a327c1d983a915061c0c62f88e5190a1a1475381f71032205c0c8818b0cf52a0e40987d31032326440a8c9f1d6e1a1464288e59026049c55881a11906005495a8a82824f208440988191932205c64e81a11906193429c8815193e20241d983a916be239405680ab18be2c141a282ef0ef2049c4be81fb1066060493f48e59042204c40b8c9d102a239464f4b5f8fa6208440988191932205c64e8815193e2fdc3438eb711cb1c0c47247d39042204c40c8c99102e32740d08c830c9a126c40a8c9f10121bfc5af862d0ce2) (q (ReplayFast.packedGroup 6 0x34004800f02ce078c0ed8b950c7218bc73586711a720f5c05f8d1f00ca35aa0a1c813103234bc55e88151a960ebc0a1834b068a0d245988c731822012c5498015002633bc5f1924d15da062c333800f156d050e4098817103235246978abd05ea14f401888151a9620241da81430bee16cc2d585af166234ac547812b015e01440268c7318222a4c381822d09324a145ca86bd0ef2192c00a801319de49345f146bd82de25fc4c288351072217446d8871012e0e5c0a480e68933204c40c8abd0c260024944801519dd050e4098817103235246978abd05ea14f440486bd0286002400384910c9612643bb87790e721bfc2038df48933204c40b88191a9234bc55e82f50a7a05bc01888151a9620243098605076a0ebc1d0897d130a20cc41c887f10e212640738b310256058c5ca80bf017a34e4093851f05b612dc12592b3117e34ac0578c728923185c30983b3075e078c2008b5e880f206440986130c0a0ebc1d0852505c2051669c80c1024d050e35e8813102e20646a48d2f157a14f40b780311012185c309860d0c0a0ed41d08167172a05140a18917017e34e473584850a3e347c4cb8c59098a350c2238a8f080e12447488d87250e1c5c0328b3100962a4a62ccd2f102a204c40c8d4b102e352469580b30e0204ac6f4813d1b35265e30b860d088e07ea48bc813102e20646a48d2f157a0bd429e816f006220546a588090c1a18146dc80e71bea21b437f883310fe265c24c87cf16621e3c095859b1b4a15b46a141439026206430286bd07420ed40b38b95102e35246978abd05ea14f40b788151a96202470a89171a7202fc6b580e710da21bc41988351a1e236c598812b00a201346d28c111526050c1168396922f204c40c8605102e35246978abd05ea14f440486131cd6147c29284b70e72316437f84e90eea245c6954c598c0a184c40988191a5e2af41d083b502ce2e5473585250c2e37d405e81271b861d7c62c9267036e004262cc815102620646a583b30742347c21486810cfe086c62c806f1b36364c3e08da29cd720644098617076a0ecc1ed80a51ccf33bc00a8a929c2b204c40c860507420ed40b38b951a5e2af440b83b3075e07ec6fa80bf1a72385421184251b861884312800f07b62d7c33881e29c2b185c30283e11b86122c33f84269beb204c40b88191a9234bc55e82f50a7a05bc01888151a96372c07387010e0621b46958c73106602bc43f84991661370e40988190c0a0e841da8167172a20546a588171a92184c28f84c50b1e34ac3808de91b3604f46e541459026206430283a1076a059c5ca88151a96205c6a486170c2617442ed85d71a86347c69c83e10a3e1214262858f083234ac0fd87011bd205146cd46bd9026205c40c8d491a5e2af417a853d02de00c440a8d4b1012185c3098605076a0ecc1d780bb0016001400680e7014a21b44378a93106620d443f88db125e1264598812b250a2e546e185fd0bb6175c68f8d390916037c093836d072e0fec1138cef16be316454a81db0d7a18bc3384dc39026206430b83b3076a02945498613093a0fec6774d2f8062205440988191a96205c6a488090c2e0ed41d98d4d18d6034c06a800501522e540938d39014a2cc40b582e906da14bc2eb8a930b660d2c9038095250d233e40a88131032352c40b8d490e021c0c69580ad18e520ee4c382bd1076233a463c9a3118d02a640a88131032352c40b8d49015602a469587011a5d35361d983af07520e8491f4d2f9026205c40c8d4901a6035409387651a721cfc7644d0f8c2e183443f84990062113a686c9851a1324d44384cfd87d638c2673cc33188e0f1c6274c9d800e085a524c0d7242112661a581288923206440984990922347a4afc81910262924326895e949320644098a4919dd32661d983af24d1323e61d892a990b185c1da83b300f6028a641c86f130224ba41bc83710bd31ae30983af1825317e37984ce9877268c4434c13819a48424b9c98d12e5301618d918097ef05ec0bf8df484a305fc40b881510261ba43b087630e5e13c414e8267097e469c1284bcf904e000a5d9c2af024d2dee40b881505322c76318872e960b205c40983af07420b6c16e86e90c86146c3b04abf82fa464a54ac3f317651c5e40c881510262a5438b8d4a9557029c549495f8ca62f8a40ec631033107ee54788130c2e184c1d983af03f62c1440e84030152257c00781e316be1a147538e1503920fcc5e4495f83f602a440e8b05151e0ecc1d7895f15560a640f2495f903a07ec054895f160a2a3c40c8817102a185c3098605076a0ecc1d783a1045e13a455581e503c606d40d681b1255618c400580070c56499c093851f02ce1ba42128b1d1d762ad62188e969557185c309840310262d7c5bd8685179e3a9c524c64f1791257e30b86130806257c52440a9902e205405580a9045d292630b86130806206440b8813157a2afc5e78ab492bf204c30b8613076a0ecc1d78009001e003405281e3242229245558017156920760fd8b05151e205c40986170c2618141da83af074218b44af881d07f60f6c37486ef0012003c00682e102ce48440938b21163a2afc39f8aba963b20644098bf7171234e405e8b1c97ef206440b88130e7e03046a48b1d8d0a370a582c8151026185c3098605076a0ecc1d783a1160a0024007800d014a) (ReplayFast.packedGroup 6 0x185c1d980a489bf08d424f80968467149411944999cee36fc27d8e9a89231ba4316838d8c6e18aa0a8c819102e185c3028489090a18d41eb8670824705c403285db012e216442f89a312ca221c4418151071a048a119c815102625841198d3c880f05bc17a853d01ce34343bc4395926a2212127c6e90c5508ce0608dce815302a45978b1902022b82054c0a916da03d466341fb9bce1b3c6f2414582f64ac20a1cddd1cbe0c6c71440a981f603cc5c840a78c7e1b02048ce131d5a0ab4732408d828618340468617089d023640988190c2e0ecc1da8143014e2a4c0468b310c260ebc0488be300262af405492108123204c40c861707660ed40a180a71526024440a8d4b102e35249218c730e06050c0fd8d69151e110475b4091951e050c40c881318221c5c8dd408d8286205440988191a96205c6a48617076a0ecc1d783a90742023405d80a7247e2a4c55e8091151e00f40098be303f635a43818c7324861c5c6b340918c2e050c048860d0895024604683951032204c04880ef049e205c6a483b307420ea41d7808d017648fc55e82f50a7a185c1da8143014e2a4c1198d430b1e164c40a8d4b069616cc0b688090c261814009812517c621fc419897d249a192c3bc87770dfe1c0c39c8c730dfa148412c8144849f204c40c83b307420ea41d7808d017648fc55e8617076a050c0538a93012208cc6a1858f0c2618141ca801317c6493424c865f0a3e093c69c80bf17290e56409881907660e841d483af017648fc55e8617076a050c0538e668467023405d8813103218141da83a1046617342e88d1f172a02040b342338aaa024408f811701de10140468815102620646a5834b0b6605b4092887d107a248c2b884b704661894314824f8c0a02ec1d083b502ce206440b88130c2631ac0048007157a147c3b084068467181404680bb07420ed4048811f022e059c040842881270ebc1d082db0c8a0b7a048c08d0176050c40c88130c0a0ed41d08163172a02446a180f50ba2355c1198abd1026205c40c8d490a7a20546a5834b0b6605b40a188090c2e0ed41d9812510fe20cc49685fd01262aaa119c81310320e84302808d01760ed40b18b9501ea050c30b860d049d024640988190286185c306809104662af4127c8cf156e37a2119c091102620641d08605011a02ec1da8163172a20546a588171a92184c30680bf017a34e40938233049e34ac26285990a421a043ab87b4849f0bd429e834b0b6605b440b881510120ebc1d084d30e0237a4092822f051a21fc12782de8467023440988190742181405d83b502c62e5405e80bf102e352429e80910aaa20546a5834b0b6605b451f830d072a34ac3808de9024a08bc14688811bc620d48d4891909bd024640988190742181404680bb076a058c5ca80f3199a08cc0484395902620641d08605011a02ec1da8163172a20546a588171a922024309860d0a7a0bd405f8d39098a14842cc87390f1e0e5437f84ee872b0d2c2d987cf25721dd2127c8330e7225f43ba423387520e8434083328123204c40c83a10c0a023405d83b502c62e5409e814307660ebc1d4824f04662a3c2128c85152600f46a98007247e076c048424f811a02ec30983af072a484440c8813147e0234078813d0006209c41488b701e6047c55e80b1017a099c144824f1afd0e5605d881910260ecc1d783a907420024003923f157a124405f80bd080e18bc69c81270c6e1d5c315409181222af2119c1430c2e1834227414d8a320b4c3b2409180262f8a047c34b0b66023a046c8131032185c1d983b50286029c549808d106621fc40a8d4b069616cc306808f007a113c119408f82da04a2046c813103205b440b8d4910da023455e853d05ea039a046c3b3075e0ea41d0923f0286204c40c8617076a0ecc5558813102e20646a4897f1a7214bc4968889102a352c2d9816d101202341c782e9024e033c5ca85d70bfa02440a9408d92fa204c40c808d18e6205c6a4897f1a7214bc047892d11b2222440a8d4b069616cc0b6880907520e841cb88cf0eea1cfc09380cf172a175c1b385fd199a095c19680ef01220532047c81910260e54118822d17c6304440988171032352440488cf011e1de24bfc81310320234639897d11b220546a5834b02da050c40b8d491012185c1da83b301a2035c5ca812705d20db41cb88cf015a029c6958a930a6a08c4116877917c63044047c64b1931023646c888910da205440988191a960d2c0b68143102e35244048617076a0ecc177897f157a265c2f9852f1a72353406880d7172a049c1b6839702a601740518a93011e20644098613075e0e440468153172a0344908408f9026206440b8d49132e14bc69c85f310da25fc55e82ef11b2222440a8d4b069605b40a188091aaa034406b8b95024e0db41cb808f02a5265e40988171032352417788151a961c0c404897d0ef2205440988191a96205c6a487030286185c30689971b962ade22781fa932f192c4098817103235241d983af132e257c00581e2932f185c309840292ff0bbc0b6853d01cd245e40b88130c8a0b4446dc6f50ec521be4c0886e917f236c1cb48719c3607046ff485da5160e5a41cc8191026185c93386c68d7b206440b881307660ebc31a86710c4218bc93886c28bef0ecc1d0925a8933206440988170c0a0ed41d983af0742)))) (q (q (ReplayFast.packedGroup 6 0x26aa5efc7c1127b18743ce91ef12792f768ec914a950f20544098a8712fe32fc3c88cbc92b325d44ac4bdba2a2239a5ecc685151d2ebe1f281bd0cf12a1e40a8813150e32ea4c7c79f1d02263a5d0c17f23012e7e40c881719d234fc3298bdc9703206440b8ba0963338847588b1916fd2d2e0be9294965f06a4415c00310562282590c64f194d2c6673682ab1ba52a5e0bf8c0495271874001882b128129e653c8a971d0929e653c8bda812720644098a93187902460498d79000e002440986270c4a20543d983b307420ebc1d49227104a164c71c87b50656185c3028e31012218f410b8e4d0906116c0028b4a8123204c3138625102a1ed41d983a1075e0ea4913882506561ecc2c9914f01222cba560cc870e7a344a54bce7309fa36da53cc4f909fe36ea47cc8191581228e2598eac812318fc31a88130c4e189440a87b30aaa1ed418683af07520e8416e832d0b22265c0d0809116fe00143afcb811b562c841578e0a8123399473b8ead012246fc74d4093952e2c646bc80091cbe393440b881307660ebc1d483a11c6229e431b86451c8a453c10b922701261d7c3b2829d05a636c44518e4109f620644cb81a111f2257c34c8ac09147453c1d483a11766265c0d0833312be2adc34b869911452ade4af8819102e28fc3c98bb51992194c6524a3f9032205c40a8a3e8ebf191431b8625102e184c30283a9074213c43af8baf0666001428f89970342163c4af8b7f085211441e888f512ea256455b8b9f174a1a8a55bc819102a067c34c8be10f222f72049ca79102e204c55b8765000a024a55bc75f07660ea41d783a12456191491386371c8a265c0d08b7f0556459a53cce4d1cbe396c3f1808d14f218ec55b8e4494f3393472f8e5b0fc638c440983b3075e0ea41d08217244e258c5ef8be3053a29e472084f917b129e61d483a117660ccc53c4be3824e0ad48b34bdf8c261814002852497b73a8c27d8dce97b3023462787490d3625e45ead1d307a12b065ec8d3519c5257e40b8813011a257c560865119e52f4e3cf91f1098523e65ce8819102623e44518451078e339c34b8c2e91f336ac27d8e0e914706a445088a31252235447c895d079a1a8c326865117bd2e7640c881717392e96327865118612e7e40a8813174e2e943c88b9e974331545d08653185d2ece313858f09a12aae5558eac973b312c5ce864f18912ec64b08819102632cc34c8cb6975f189c1324ba987a22e5e00188f3131a207a58ccb191af12e568d884c296ff206440b8b7f192e31fc3278c809723244c2614b8196420ab415a8db296ff206440b8baf176219345d44b5f8c7e18d44cb4b31a366069a54bcd791cbe2c647268a970c7619147228e5b0fc6023455bc6cf1c912a5e7268e391032205c30b860507660e8410b8b310c6e190c7228e310906116c0d08997152e2ada5a5cdb110320ecc1d783a9074248ac04982ab024e470460e4b3180122cba4b1ce5b07660e841d783a9244e258c9154b2f9cb60ecc1d083af0752489c7268e390c2e184c3028e310906116c0028db10a4a0b8415a84ff190d2c66320863f0c7a18d472281a1000a38c472d83b307420ebc1d492271032205c30986051b62149417082b509fe32445d6864f19252a5e54b869917a6346c3298cd695c32f4c5ea864d177d2b0640b881312be2f9255ec7e30d4912ce40b881309652ade40c8817188631043268c2c95573aa46df8e650fc62eca54bc8171026257c6914a939a2a1a6468844b389662a4c39e873b183d2a4e40988170966049c39f8c4e92af26344ab4a8b8c9a2f6a543cd310f2634ca53cc627075e0e8453c49439286187253cc265000a0b8251fcd4717c2194c67649978c2e184c200497f8f2e1e54076497d97de1a5c5f548898c2e1814444848892c31a7434d808c924729e4545806f14c124660be91e091b320644098b8116fe1a645a548cf9bba38e4409860d0c0a397c2cd856d0fc6346245bca8f1032205467b869718021a1c67c48898c4a185c30288810c7e1212443cc2d19b61a6466b48858c86396a441cb49150d215e09e8075000645f442b48819032204c1d983a10d8e1b0432082148e271c4c392862a81470904051487f8bc6201a259cc2122f6312a1ffc4b3049202921fec3fd0c220ffa436c4a124dd218625485b70c351b5640886d481a305dc068816690bf2054181871d0f11216612081f8907b1bd426848358a82179c251861a8b6317f46478152825305c401e85b1025120ce37684e9099d20a617a853d0bfa320c07340ed81da205440986170c2600241fd8cfd19e9209e37887b48d7b39840d342338c861bcc8b440ed902a204c1198cf5076a185c30983b3075e029454b86bd001a03b400a8ac08d7b209c40988150c2e0ecc1da80a5152e08cc40c88170c0a0e8433c86bd091620a40d6821c905320544098d25011a317434d8828904f204c40a8233152a33d235ec819102e1af433c423384660f5c30b861307f508ce40988150ae22a5c6928233104e4a3c414c8151026349440c8c5d0d8e019c6cb4827902a204c69282330ae22a5c40c83b50c2618141d783a101da059c5608b9700ca365c00986c70bee2f9a398c9670e2f24d44304233902a204c04688170c2618141d983a10d2a1a6c62e821d0e6206dc005800f1582327c90682328cbf0f5c2454571876a) (q (ReplayFast.packedGroup 6 0x101e8b088b287bb024440b88130c2618141d783a105b6147c3b443d58e0e34ea1dac091102e204c3b18761036b0a742788bdc834313fc1e8414d8dea45743b1414b904a257a048c3b3075e053404886390c8e078a048c14d036a02441ea83b50c96052a06bc3a1075e0b7440b86130c0a1d7c292812718ea1cec63d409396b2019453f4091829a06d40a683b3075e024431c81e28123068446780910342181430b805d09160ecc049814d0c4a0ebc1ee8c1d080e035c32581e2880f189c312881510260cac3da43dd812206845af86050c2e0174245881507420ecc10e8c451026311c1d483dd0666308c203879317d612ec75f44078c4e0ea41d083dd0666098c0a6818b0dad0f7604986251101052e1d9814b029906860a686350c8206820d4c817102606a48bc812683531cec3a08c8a829b053431d8e45029a2c8432386050c2e024402e86410916222446c414d8126024402e83b3075e0e8410a81a9029a0f541da863f0c72190c5558b5f05ba228a1eac0930c4e189440a881307520e843da87b30b220cb21dac091076a2d7c302861700ba122c1d983a1042a024c312881510260ebc1d4832f07aa30745c08c47188a308c1ee87930c6e3b4416e8bb487ab0ea41d0832f01220ed45af86050c2e017424583b3042a050c4678c22829b06a40a686391c8905360d48093012201743138625102a204c30b860507aa122c0a68c1d01ae16443d940d78c0a185c048805d0916204c1d983a1042a2d7c5c08c47102a31141ee863701ae396a1eec89b1c25035e3028617012201742458817188620241d783a10e722ed45ce8ba705c2221461e80bb04ae035c60a84071559053604883d516be181430b805d09160ecc1d082150c4e205440983a907ba2e6c0a683330c6e099414e88cf188e311461188850f263b42467c091111338c42328e4c910b20544098c47188a308c5d387931c422f7474443dd812618941ee8881a52638221eec09107aa2e045af86050c2e017424583b3074208540a686371c9a233c72d43d583520ed631a8e44835306a444283b30742024402e821503520ed45af88f90c96265a1dac63d1cb506a639c864b07660e84048805d042a18940d4888116be19241ee88f883530ecc1d0809100ba085444481a90c7e0f545af88f883532e6c04987390c2618140d48bb30a4a397c06f80930c96265c4af858f16fe1cf454a8817102a33c43c88cea8353192c1d983a10122017410a83b50c2e0ea49428333132e397c05288f9102e2adc570864d0ca206a2570cab712be205c40a8ae117c92c86323863b132d2b86590864f0f262f1a540cb5d00ca2a02544c76f0e8d23ce5b980651511236640c8ae111b2194c3278cd691b3206440b8d1b0ca23362412c825111d226e0488b810126189494988171026192473b8ea91d623a3c3c8802b082e23fc4c688f311360f448d284f1053a1d920a6c6050c2e024402e848b076a4a140498817102619244cb88f91d5230146f288d9027a05346df4c1d8b1e10a25dacc1d173b205c4098c470e7a310a5cdc0930c4e189459dc815102616343d94a6f87a226463a388f712ef256c4bb418982f60622489c95b132120963a08b7e83532cec0318a6e812706a404986470c7206820d4c0930c86396c04986390c8e190c048805d07420ecc31f821d03522d7c4128913183e205c4098e131c3a2e6c5da8b9c9737206440b8b9b1886193c6204c1f904a024404986470c7e2d7c8a781a909e201741d083b3043a12cc14e8c11a36646925dac819102e1cec34b8c54974f205c4098c470e76310a5cec08d18b6193c5d349138122024c323863f16be01741d083b3043a18e41ea8bb4904b024c31f8e4c8353024c32383b30c720ebc0f181a887b3164c41241a98122024c323863f16be01741d083b3043a18e40d483d9176906a6048805d0c8e0e841d9863f043a190c31c86270c4a205440983af189e2e747098ea91d5a1f8c2598eb112260b72049c1a90c8a2e9404881a90c82181402e86130c8a14741d983a1043606d4302861701220174320848b012618ec60286130802223a049c6450c8218ec40c88171026344468a8d1301263b0c754873d0c9e321c0d98bd0980b39dc2328ea895832b0468a4bef80ce01bc5314bc38d323b0a0d4c091035218f45af805d07420ecc10e8637132e06845dace4511f3205c47c4ae19032205c5704ba5980a396a5d1c5930f652c8640b8b2117692a2e7448a8b1da12e065f78bc31cfd06a60d48e5a92271ed4195882491f32e045d28ba30c9a2e620d4c6130c0a1474048805d07660e8410a914f11f22d7c60281a88977206440a8c410d0e31120d4c4b3053a181430b809100ba122c31386250c3e206440b8815102630f46248c4f189a312c34b8e191cfe3a7c0d4845d11423a4c49484291226155425d84d30e021cb47604b5f9c12080c72648f98c26181428e863516be068447c8c059c8213e471848f99c8a223e40b88f9111d30063e080ec97df117c2328e6e97cf29fc0318b58951713e475248f9902e23e469a8a8a97cb2dcc618806315112f0e22e8e9284ab05fc12a4b19931a23cc1e6488f91f233943278bc28d93062430e86c9111d216e0bd885a9557190c1d083af05ba18e431f83d90a2e1d7c58c8b7f15552f8e40c8815011a35043c98cc097c315bc3f78927126a) (ReplayFast.packedGroup 6 0x3a241f48eb092fb302c4be8bf29817258440c8813180e1a64605516791f2258446c516387d245761df9157a57e0f3270ccea90392386275fc3b3075e079274fc6bf100d3a5e09c835701693a4e30486010a96151493c4e918b6a166a742c6f924353a061ad81f89cff003c10c4e738a8e14fc1f14e6f8d9e343c3484e6b8dee16442674e678ede195a730c3e50ce938763b687469c2b46f42614e0b89f20f426dfcdbf1b7a0eda704c7cf256e49b26fac4fd097d379e21883c3082a37962698555099d378e15681a69b970ad40d34dc389e236ee26984cc9b7318d43154db78b223432639c1e718e536ce22886ca9b4b0abc12a4d9b86aa08dc1db4d658f7a1ed42dc8d249ac735946b183b69b2719f410892289b0f1dbc32d4d7f89b21c3a6b4c2ad228d359e25586e6989b1be41418c4c9aaf090c3714d5584ce06626a9c2ad19e7069c0de8cf29a9b25dc44f4cf399e606626a5c6cd0cb1352614e81a69a8704ec0654d418f96169447047b989fa1ee269fc4f9079d34f692987f09a770fcc60f4d399202105269ac28b04c10a460ec82911039028e25680a29a6713c41e84d3188620f0a697d17f179d34ae3de87b306a61f7a692c3590fbd348e17e87889a3f0efc68dd2af030934660e481a69a2b139c267472b8e5618ca689c5770b06186a688c7bb0fbe0e644034d0f929a24e2686c6f709a133f604c8052974f04ac5568117016602dc191832902e62e9a67ad14d077d33ce1339146826304c408d4ceb86562ab2674c4a50dc5339e8e983ce99cb1b3c32c43f187e24972099c11702ea04cc30d4ce38dd6336e316862a99b30abc64047b9856a032a3dbc7b90c521eda66bc1c10309333622d83d0998f116c1e54cbf80ee03340b34cb7856a452a659d2510195329e8d784c2994b22341cb493f92ee24fa64fd16d082d326633d83ce992710c44724c8f8cea19c41838c858a861e22641c55509852346468926c990309c48a34c7f8382246263dc7470ca6069a63ac3ed079d31ce0de819692eb25d430e4c6b88ba104c8b683d098bb0f3c62dd1cd097d31660648867179d31564168c4f9172451a626c32104c5310e1918c4298971bac33e87bd0f761fe43ea83b698930a440e8881c988f12b40524c4386520eda620c551016930f614a819a9863188c0cd4c2d84ce064a610c38102cd307e21883be982f022c0234c1587d60f3a602c28d13012fae27c84fd1f792f960e58184830706f40c14be1897e469c8a34bb583fa1b343624bb38116208c4278046974f0c041db4b9d92e61d1a5cdc4d9097d268e49989aa93331efc366868c931b22b44244989825601624c0c6f90656098a4bad1bd097d25be40f9161079d25ae905841492cb12fc4add1c70785254637591ec90cb451c43280c8928f10dc209494588ba0f424a0c12b016d24fe3a484c30fc215543de493582f624fa364c17b0d9105b60b6928682471254091482982de20a2494c09124cd249e04891d687bb2b041ee48e3902e49123bcc80f0ef11dde4078776824b05b409247ef90161fba3f8c80b0fe11fb640587ec8eeb203c3ba47cd901a1f320c2c17b0309061e0bd8186830705ec0c1409782e2025a073c16f01cd1f3e40687ce8fa320343e846d390221b4a417c8e3105d231647188c4923f24d449348d5926a247a446c9351119000e46a80029177235445d486b91aa21aa429c8d510a5211e46a884690f724a443d4869925221a2428c92910a1211649488449213259448448ad92ca22b2454c965115124764c0891c91932604464492593322492468c99911a100be4d1802e86eb256c1ba493792b625ba43cc95b10f124c64ba8950909f25d4427492f931a251a420c98d108124b64c4896a925726244a2461d928218722fec9370bf9237e49885fc91bb24bc2fe48d3925a17f2425c92b0bf90e5e46f8396909323741cb437591a60dd2017c849005d20be425802e800720bc001481f903e000a5c8c8190122204c3604b73901a173c3c885a517c1053e0b5814e96bb05fc8c2425382fe094a0d3c17d034d068e0be81a2834b05f40d2415382d6054a25dc681097503462f580d090db1784436487f902621fa051c17901452d661a7927289bf05c426f4839812220e2590c54725112bb617f8aec95cf0bfc91b4ae192c2466a050c1790141027e0bc809e814b05e4052413982ea04e2560c091182d059e0b9816682c705cc0b146e590321b92371c8190dc51b8640c86e08dbf206436f47df902a1f7a3c6c8170f19201e40988068f17205c3c54789902e1e223c3c8170f0d1e1640b878482c305cc0b0416582e60592402c8131009200e40988029003204c40047ff90261ffa3eec8150fb91f6e40a87da8fb320543ec47d7902a1f5a1ffc17907fd23861cb85fd23422382556c12b0235235e46b839695570e5c47188e0891b05f48cf44878406420a10fc48d0c06121a10cc219073a087a42bc02910ad265e01591c8931f06a44b084b29157268c45548cfa2c22242451c17d0d79226e3b182d915cd22260bf91a8910b05fc048881710261d8c14e8884829b024440b88130c2618140a641a98352205c4098ac0910b18744a09181125225fc5c8482782fa221441383d0910b05f433d48818fc6263a413c9612529209640a8813104d1da63e08eaa8daf1f8c04644bb902a204c2c986f10f65))) (q (ReplayFast.packedGroup 6 0x122c0418e550c5a3912041c8150f82020c6144b458c5e3912028c6211676035c55b8e5f07420ea419981fb02761d7c40983b301da1a1434387c1151e2ff420c81f703f2014431880a91bd12cf63108b3b16da1a541198c22956f188459d83a107520ccc5b6869518f1035e0fd813b16da1a543af862116760ea41d08b3d0666035c20c8c79011a206440b88150c2e184c1d983a919963324657868b17f607dc0c686310c5e064463187031d9a3aac3f18ab71d9208cc1fc40d782762cf4046837301ae188459d91c30119035e31184cf09a2188459d83a107520ccc5b686950ebe035c25b84050c2e184c30686050766122c2928739084e113c5a2814304c60a2405781f700f6014a5a2c08d103220546658b7319812cf631086170c1a24a62c792b1256507ee3af80d70c0a0e8495381fb12522d143108b3b103220545c98b3d0b1e2e2c3c88e5e967b206440a8b9307520e841998deb0f262d9a494d2a71bba07ec5b68699256a1d7c06b86211676188c40a86170c26183430283a90742163c9598117023a24a4268832f08ee149448b844f104a01445a7868716794ad63af80d70c0a0e845a241fba54e2db434a875f01ae18141d0808d01da1a14547841903f62d16040816683f702340768685151e1a1c40983b307522d140fb81f900a218bc08b81faa54f188459d83a1075203bc19980d70c0a058c5b6869510324a9c63c8b66a54f0e84077860502c61a543678e5f07420ea4199881518f239145b5862d253f1f0472a51c396da1a54119917c9253188449492b296db1d7c95a85550c422db4959845101ae2cec1d483a1254e01741998e4d08ea20e40fe88252386050c0db929ea38736c46ee802923854ad63108b6d084d4ace2c7842696db1d7c20c8b6d1252020430b860d2563113c949c12b022d24a630b86230ebe106426880d70c42024440c88171026184c30283e10a4a24a43b181b710492db63af841901ae188459d8815102618141d483a102c60ccc94992b1254e397c6ee8db1027a2db2958c0911032204c0a18917104a1b0c72652a79c9a1d7c23e8d78a5274a4c06b86050ebe106431186130a4a13425aacb6316aa030455152938c4248dc726520ba2d60f0a5b6cb6516d61e445b6475f8c422cec1d483a1183a0ccc3108c1d17222cec3af8c798c46024440b881307660ebc1d483a11c9a050c94f829d184608cc3b089171c6213c4413922698473924726917d1802023460cc62d17631b3c722475f8ebe2ec41d0862117220ecc9054c019cbe45f46008e548ebf18845c88e4c81af188459d83b307520e8406b8b91183a0ccc3af8143000a086c7268bb19762308a3afc0d7000a1d7a06bcc190a32035a60cc6230122205c409876101ad2f0e27484cc81af188440c8617001a035c005882512511d7e3108b3b07420ea460e8333253e188c13186170c1a0ecc06f8425014a133422780af051207dc02940d78c422cec31180911032204c3098605075e0ea41d08007000a209417085250d8613442c78333253e1d7c0a180d7024e31e45e18c189abf185c306844699ab185c30683b3075207e42258d5f086e22dc7264cd38f96238258cc45d16324a72632c4f107952a1e1f98e490c2e183422386130c960fe45438e391caa10c440c8817102a0ecc1d48cd119aa334c94a87030c9e2ffc9498c64950f392471c83f30c96206440b88150c2e184c30683b307524a9c22383f9086233446698bff0c9e07dc5de818b0e5e1bb454352a78c96185c30983f9254d09460a68250950f184c306860507520e8437486eb0dde14745d28e5f0b2a0cbc54352a79c720fcc95352ab925e24ea953c6170c1a111c218929590322054668868719a94a4e66f8bbc87931cec1e448db8122205c40988da91b3192c94288d8a517002424452899c9237cc0f68d5ea307460c28f4e9988623a62943c6f5065d4a161d983af258d49fe3f18742a4f3343c3494cdf831607da5eec2ad17b933760e181a49783206440b8cdf1782193c66e527383561d8a714c9172455094640b88150dd21cb426980911c8209447145169a2d2094a8f2d1e5034949c60d2926fa3b6252a934c0070435499e14e826704c135560de8d54a4cb0f34718517da2fa393292ec17b2391496e8b583c0a4ab10ac1df525381061212922cc5b07a12096048881910260ecc1d08217042a11f436044bb87520e8441284bb06592cee37b8b3aa48704f403a523f877e48f69578188a46f024440c8813245311d4360520da3a60f32905cc9d0435481e1d983a10012003c10e4e0f9cc6245c70751f7912a06128f6c0910c55478e26c8974a3c3244c3cf51d9840606928ebc0291059473626c84bca3934a8c1e04c53902a2f8c34c8c531849470695b88d2a37f19c47224c538d32314a8ddd1db229546c62b384c2a3531a5c62b51a192ee46328cfc17d18a1466e90880b498a71e4c629519788321652613ce9b09b23aaa611cc231032204c6138c2aa3270aac5d05191914223b41df51858046305a5d9c0231765460675187e31d492ee61d983af07520e845dc9226a2fb397c3f18e5a984f1a5c613517b9d621f8c7565179801e076a4b1ce5b1c8a1f8c5418962a2d3469c2604e89912245440d34c0b92762e06497865a96bf20ac0d349279702249a58ccb1911fd249e5af892692fb2064409897c97e7) (q (ReplayFast.packedGroup 6 0x1da2438c8191442205c68287010ed324e48b583ba87b3206440b88151a0e2f343278d0a83f74a545ff414d87660ebc8bc405193ea07ec0a680510c42184c30683b3075207dc318862f031a13bc3b48a3107b2393404888191026185c3098605246e1b0c1fc851d1c8a223c9478a788ed318840a681fb13ea0ea41d981f70c6218bc0c6860d0c2601442778ab70c46024440c88130c2e18143b488710aaa48dc36086c307f2114441288850a3a4a3c53c888f23a239da55bc6170c263ad475b8ea7246e13641fc8e7b07d22f02518c6170c263b1c7668eb1246e13641fc8bf3178121c640c8817102a3b0475484d90f8234a4696864f17ad1da64fa83b30752188421484511026205431187b30c1a07dc30980510c6213bc31781fb029a024440c86171c9a392472a915f1c8a397c91b86c30f8238c41fc8a95104a1da4517887093eb014431186210122206440a88130c26181455b92370d821b0c7188451104a3924442851d174a0f448b0893b146a27d43438a30956f053472643d98c46188440a881307b21eca51fd1890311226e68d83c0910b024440b88130c26181444d487181da188c0488817102a204c6788ce10792193c8d19273178d1da63258819102a185c30983f9152a33b20a6c14d03f70144720414d8c4239240fd8871029a20643678815147a3144498868d0856188c51f80911026205c3b084f1110a0ecc1d783a90742109c2aa8769245528fe0fd878f0d2a308a4a7c5550f3921c60fd8e49029a1e3c34a8c230d9e02343c886230122205c409876109e21da46538ab68ed3205c04888130c461d842788917229e2e520a6c1fb1c923914316929f03f603b43f1860d1c8a18b4309805109de18bc3b48e49103220540a68ec91c0213640bd8d2912721a24905414d83f601443118091102e204c1d983af07520e843b084f1110a21c40a6922a90e307ec31180911026205c3b084f1110a1d8c14e8e450c5e18b44a78dff1cd205ec48b894316e621c48dd494f8c46024440988170ec213c4317894f17ee478a4a7c6230122204c40b87610c42245c43883e1104a24d60768819102a46a4622487195c211dc5dc476983f639244a78a3b0ed207ec0288e49129e023436780ed0f8228fc31180911026205c49a876109e218b43178dff02f6221449c8e692312245c4388184947f3a6c3168ea0929f014472481fb147e24d44a78b4f1d361b3c34787c11d4218c45458dfa969f014472481fb147e24d44a7878f0c42184c306860507660ebc1d483a10c5a18bc2778ea11bf61f040bd8693127210ac2209189084e358c0c48599167b099c4a0494f80a2253c8a88931102e024440986230ec60a7459e8e631c1e05348d280091b152cf60bf8c50947f24d40fd8e49147e2cf43c886931262188c0488813102e1d8427883b3075e0ea41d0888518a238a48a74b3d902e024440986230ec213c459e8b6d169d2e4e4988690969f205c04888130c461d842788b4f0d221a4c36787c116e52cf648b8b3c96e7384c3168e1a96db05f45ca4b4f9c2a254a59ec6230122204c40b876109e2130c48791af12621a4c55bc8170122204c3118763053a1d8427887c10f262224734863117ee463251fc621085607ec0288427084a188c0488813102e24d43b08e4907660ea455b81f70c6218bc0c69145167a2ec4306861309de206440a8d29147e309a59ec555102e024440986230ec60a743b084f10f821e4c4448e6907c2053255bc621085607ec3c78051084a24d4724881907520e8455b86850f262fec1978917029a209423b8bb917e12ade310842b084e155431180911026205c49a876109e220544fc8b94926b07ec72480510f1e24d451d91810fc62054309860d07660ea455b8ec90f822cf431784ef09b207dc6064b3d9032205475686cf0d1e28f46874ab78c5a18c47568e01151705ec49c918917c928ee046868501d924d640c8817126a1f8c07687c10ed218b43178dff02f624e48c4916b030a2ebc1df4769811a1b3c40b88150ed218c46fe817b127246248b581890786099c269822e926b3a8c49a8ec90c6238040bd84ba926b1f04349895311da13641e14769811a03b43678768897724e4737894d1d5a1a4c31687c11d9107ee3118813102a18840fd87b31cbd07ee25d81fb1cbd12ee54584bb0aaa392402886230c422054409860d0c0a16643da8e410c46396c51d862d0c6239146f981cb126928ee55b8819102e205472a8e450d9e1dbc0468a3b1a8e24ec8c691b7125e46bc6378e670caa130c12b8741192d2ade3178e551be613640bd91b4951701443118621102a204c306860507520e8454591ab0b312a2e25d855500a207ec7528ed11cda05fc8c691af09862a2c27e800d1ba512ee2aa80510c46024440b88130ec213c41ec8ea5097639b43afc17f172912ee02888170122204c3118763053a245c0a68e2102fa00246088da287b3205c04888130c461d8c14e876109e215540288621102a184c30287b507b207ec186875f0a3e12ec48b8dd51b5621d40048d7090eb04f4014810d10ea032a3afc6230c421d7c25d492982fa30423afc091102e204c169876283f7188c310881510262e8a06bc7e317a5020e27e8b9480a3392431086170c1a07ec09d892916da035c3af862116760ea41d08333156e2cf472f80510d321a5436786050c2e) (ReplayFast.packedGroup 6 0xf660be8b3083531b3c36b4151839206920a5c81710262ac2049ce3900a2024440c881707660ebc1d483a10126052c5438e311c92489c72280070ce62a0c0a885711af206b40fb845d107233546af80568297024c1d983af07520e84093c00f244d024e71c80510122206440b88130c2e18340ce80930ce619c40a5800d00120f5c1ed85710bee111c1ec86c7024e367c75d8ec3156a080c22f8c34824f0ebc1d0819d07b20b8440c88130d8e18140b381a90966263c6e38d97056a049c5f3414b80a220640488817012619c41f28673037a06740be8e31029600146d884531cb60f741ec88db09e20a7435e445382fa13fc15a86bc829738c440b8819012201440498673033a17dc6bc8839124d024e0288093150e3912049c19d0c2e184c30283b3075e0e8400680092422059c05281e302960f941eb83db07b20b8404984531ad6367c0e482b516662eb405f8aa688a706741ec845303922cdc5e8806514d5114e1d783a1033a0b843099211102e12ec2978dcf03921cfc229452f818603040e48aa08977206440b812719122eac3278c8a824f049c40b8a791501024e1d783a1033a0f64170860502ce205c1d983a91b1e36fc75681a9056a049c049873b1501052e722819d001a052c1ec83e10766002440c881307420fcc25d82150d8d12ee46c83b3075e078c0048605074200340b39207169e23e470c8d9700de2cd20a5c3b3075e06740f186170012029400683a105c2052c1f08e4507e623644af8b7f1cb618141d08167102e0ad439e88f31ad5052e1d983af033a078c0048605074200340b38e45075e0e840ce82e107e6223c0a58b7f1b9e030c0e48b3489130aac8a343d98122205c40983af07421d949418760877b33140798b2c85e700a4921414d90aa01ca028c6211032204c048814d0d861b0402886170c0a4a4492941fb97ea1a24638418f8f8239220a6c14d05e6199c926414d80a238e417980510c2e183430283b307520e840c7862f088e07dc7268737029a015c241928912fa06b410b418f831e18c41de418f877a2d1417983bd031e185c028860d088e063472a84891d6a10c41ec84bb0c9a07ea25dc817102a342c3438c028913395417983bd031e06f424484bb0c46024440b8815102614bc3b78ebb0ec213c4368861d23a6331c73d823323c63a72368ca030e06287a297c65b143a4aaa25dc3e9250a39ea244ce5505e60ef40c7861700a2183422386cf08620f6640c8817102a341c682870318cd0ef675f82f2869315a426042f39032205c7268e4907b21b3c17986791c890bce72482f308620f9472483d905e61a2472683bd0d9e2584518834900a2188c40b88151bf23a3c0bd862d1d2a2db430e894311da225c1e0818909b21c147468d2107a61332179ce4d077a03b41ec86991c921b3c368896114620d2402886230122205c40a88131012185c30288b7144233e461c8bcd1a16288c24483d3010a0bcc3b08d0116f21cec29785d502d60dcc700877712f6261c4d08aab0fde07ac25d4a2180a2357a45bc819102e19e47268e4917620f661de89611462014440c88150c2e18149458d1c877b25845188e490692393402886231032205c30b860d088e0f6451086330cf20ef404688b70862341467b83d319fe29e639d8e5a916f024440c881710261d841e9843119ed0ef61f2861700a2183422386230122205c40983b307521a141de876107a607dc45b43bd8d0e1a1430b80510c1a111c5478ba3077a3b345458e02877b188c310881510261ecc2aa840f077a23f2510ce4d1c92306455b8813102a188c31087b30aaa0f6430b80510c1a111c4b08e49086220645108a78956f023431683d90c2e0144306844712c228c472483491c9a206440b8ab722f62e7c5d1c0510fc61e447008ab502f629e255bc08d0c5a185c028860d088e206430282330b2a2adc75884310f22340a55bc60d00a2181411985950c46024440988170ec2023430b844710322adc3c88b9f9d3234145e58ba30ca60efa55bc8191a2e0f4c5cf4a79987e103a4b0ce4d00a2206440a86170c1a111c53c8a8f12c21a5c6834a7994f210c472449619c9a392430b80510c1a111c55b8961146220649038c36974728849514b73a4be237253cce4d12c211445188a79240e24d25b6c051069237e40bd84d323912d3e903916694f3392472680510c2e18342238a79156f1a5c5ec4a7980a20d246fc817b1c92206440b8a791d2a18cc33c83e5254a1a2c545c17b128624e444b916b03121c1c1e04a7980a20d246fc86170c1a111c0bd8e491032205c3168e8f14f21a2c5e58d050ca64a9253cc051069237e4028862d15163a3a518c0511c9a454c1a483a9076607dc02886170c0a120c7248819102a18345188c091a3a1a242238cf894630d241d483b303ee014430b860509063924726860d14f21a2c5184a7986920ea41d981f700a2185c30284831c92393440c860d180e1a14518c447116d27d60bd8df2910b13641e04871a34249fa3f5d18d0ed345fc8a3434986923922229c9eb18150d261a483d980a238e21a4ce4d168a10c4367808d0c2e014430684470c5e18c431180911032205c409880907b234145e58a2105e6194c66888711a9e1da467d85350b560d2476487750ec226148a28cf70bb2114c499434985e61f8c3f58e6f069208ac704476989a6))))) (q (q (q (ReplayFast.packedGroup 6 0x346d8409180a2024c0428681102a204c1d483a10f661ed42c9832c80a3024c042868100a2024490a408d812602143408051012248e2042c0931cbe05143148085246e2e44228808d12fe38c40768e5b0de639048e8814501da396c3798e410c52024c04292371c62206440980910d86209427884fb029636c2076c093010a05143148b91246e38c472f808d12fe114439c80ed1c822e948e840ed828a18a40498085246e38c45c88e491cbe02344bf8451102e205437686fb1caa197c0a187c11276163c07691611a8a1cec1e8408d830639240fd808d031e197a046c1fb030639241d483a112764584046832f031f181430981450c52024c04292370dea14741258e5f103220540c78ba50f8234da046ce5f1c92060c0468093028a18a440c8813012202143618825172248dc40a83b30752332c3c88cc1083232bc3458bfb03ee12cc5418a9483f739240c181451cbe206440a83a907421bb437d832f253e332a0c1c18313ea014440c8091102e07ec33883e512764584259c093010a05143148b9108a248dc93241fb8306024c04281450c522e4422892371be638c40bd893b22c22a541e641839c92060c30986170126051431488191026024404286c3104a2a0c91b83f900a220541d483a1152a32a4197825b035a06620c1c1831cbe024c0a286291032204c04880850d8620945418b9108fa48dc30b861307520e843c886850f820fe472a86ef065e07ec4368a95194507ee1d483a1028a1bbc19786130c2e024c31488191026024404286c3104a2a0c91b83f9152a32820c1ce5f0126051431488191026024404286c3104a2a0c07687c10306063e0a283b3075e0ea41d0922b0dde39520c1c6130c2e05143148093010a48dc1fc881307520e84125832f152a32aa042ce4d028a063c377865f1286187444b91bd1c92063c04280ed011a205c40a86cf0d0e07ec269822f04ce051437786e91cbe01440488819102e258c7228df3030619ca0fdc085011a03b434386cf07520e840a2818f0dde0cbc37489271cbe204c1d9896303ee13045fe85550965063e72a8e5f010a063c07640859c9205148be86f50cbe249c72f8757010a07ec4bf8499893218723abc14522fa1ba494f8e5e8cbf0ecc1d783a9074205fc915449989e2385215ec42b0467114421241fb828a45f437a80850dd2395472f897f1c9a249c40c8817102a204c1d983af07520e843b2829d03f639143678a3d1a8e250c30e88bb237a48ac8a38705098107ee8be8813102e1d940a286f51c9a0e8402880911032185c30283b3075e19c40fd821705b608cc002865e83f7205c40c809100a219cc8be88130eca051437486f5010a395472f897f1c9a0ea41d0832f124e024c40a83b3075e2a0c0d581f717ee0a6c1198c5308322eec0fd86992372351a042ce5f1c9a1f9c3f283a9074205148be86f5065e249c25b809300a2024440c8817102a0ecc66586990d2e1b3c6148cb5042e086c0ce805d08ee02145b582bd0eae06ac16c8cbd0ce6126215ec815102e333c39c88130c2618143b28c7d0a3e0ba405d82bd02a622344664927924e051472086f322f9249e0a28e5f01da249c37486f31d421f0474e49279c8239240a286ed180107ee40c881503f631a248bc3bd171d23e607a8b1691e7008c4164145828a3922413cc2918561e4461244b3902625fc3c98c0e87b70f0c1dac8ed12e1094638784c1035346f44b84145828a23cc02891ec828b397c0d482510f821e440468a3b0d9e1a1c02880911032205c40a8e551c8a1cb4397867109a6099c1f2814516f637ca128ce5f035225fc34a80930122206440b881510260ecc1d783a9074203b48be87610ec613c414e82510d322b84665832f122e489c5dc8477104e38c2128c69501da45f402880911032205c40a83b30742094410b823318ae114436783b5237d094634a80ed04a245f21dac0911026205c3b0869507660ebc1d483a1042e489c11983b507a638c2128ce5f035225fc02880911032205c40a881307520e843b18917053a0cbc6148ccb03561b3c3398ba11cc908ce5708934835301440498091035218ac34a881307660ea41198c0122fa45dc04680ed096607dc34383da846702440d4881710260ecc1d783a907421d843b1891709e20a748a79227104e38c41198b951c8106a634a8e5f0122205c40983b3075e0ea41d0832f03521f04076917d24561d843b1817f17be050c278817f1cbe024c4a1861d23b6474c8de825117c6163c2618e4084a30a7427880ed00a2024440c881707660ebc1d483a10d9e1a6434b8e450ce619c40de83e503460f2c9138e3103560f4c49a41a98122205c40982510ec21a5472f809300a2024440983b3075245f472d808d01da12cc0d4868712c618ac0fb83db883a303a128c6951cbe01440488819102e20541288e550e5a45f472d84b30352391433883db1641094672a88170122204c3b1805111f22b04582825091f3205c04888130ec60b6400780510c2618148c148f3812619fc72648db878223669578186916f19646398690911f06f40cc48398df61342404c5dd06e64a0239bc4d912c90f761ee83c28daf24ec4978ce48da32b5c05e8a9c8ccf26843f8460d963e2ddc0798cac8bef164408b4571958a2d0c07d8b3e8a5f102c54944bb933a0e5409244b394762a3a1eec17b2545) (q (ReplayFast.packedGroup 6 0x150c3c24047974605fc16382fd13fe431a021cb05008602840bf90b91746011c0cb81d307fa011c5d18b05032e073c0bf81d3217e0fb449a89af079a23c48b589b3a4aa015a4d7cba3160a073c0bf81d3217e0fb449a89bb1ea6019c0d689fc926b05fc1ff80a5096212b450d8a1513e21a24860404782fe3d4c5d18b0503e2011c513804f014a42fc25884a707da285c22e90bb0cfe1092023cb0503e207cc0bf8ba30c822f2c915821100163f3c02381bb037a074c0c590bf07da24d441f89c111e226e44dd83cf242603044d7493582fe2e8c0058fcf003e26f4010404782fe2e8c0058fcf14d60a740d8838105aa011c4d890c71366114427f8935137e00641d780ed1375279641f801e9383211441f894911e219641e686cd08a22d141c486c6937b05fc5d18b050c82084402381d3217e0fb40718ba3036202d44de83cd079e019c06089fa937b134c4b1d25b11e11b8627d84be808f2e8c0bf81bb00160a741c082d51f9e2d1486384ff126a257c009806313c9010e050817f1dd62c145d186e11ea6022c85c8bbb137a258c0f383e50c8206644fc8267179607e4121820d0016270486092130532431402188f1079a114422e86c50cfe42ea021c001109a24b402380430d0a047c3878bcd89a602ca5e5cba324422c124dec17f21723d4c7758b0517461b845dd81d307f9258e0cb8b048dc3027c0e78241032d02860bf8f532172430c2328963137a1b845e580a10962129c50b4bcb97462c140bf83e507da42fc0e9863b07fe19d2370cba3160a05fc51390bf07da2c145d18a2702fe3d4c8618465079a23c4495894d0dc1289e0e9863b032e0ffc0f88675116f12c405246e182fe430458290c3217e1b3c67288b7037a10ac0cb81f100961b8450d84b1074126f64b1817f1ea642e48618465160a188431790c1217e0fa48ae842b086242ec2128427094e17842454963960a26f40bf8f532172430c2328ba30002258c0fe83eb079a23d400581ad240225647e780750d4604f409d8a272026065c0f8821b06f22f060958114944f2c140bf862f21821b3c85f4963937a05fc7a990b9178242fc1f6817f21723d4c4de8bc1218611945e58a1702fe42fc86190c112c6289a5e5c17f21723d4c4de8bc1217e430c86086cf07fa286c5e3c4a50dbd2f06582817f218611945d1862f03a618ec0cc819713f206ec00582f703e20a747e7922b07020b544d890c719d213fc339876d14dd26f60bf8f532172430c2328ba300023bac5dd83e5079a23c447a883f2402022c00e89bd00e2128c24585e7137e02fc0058fce926b13fc49a4bbb81160fac4dd4bb9871217c40b24bb189a602d25d7c5b90fb9289e3678a2697570e0c40249ff8ede28724dbc08b135e26ec00c89b2936326dc4ec8b45136126de4ff89b700de26f24ffc063168a27fa5d3c2e305d228225d2c1d30c5e0c0c0cc4ba382fe05f48404b9f8c62093a5c8c3e9077d1dfe3bf867896ff13645184b7b8bc61ebc4014a0f946a1cfc5074b798f6e1ef437587de96ef1b045b6c6cb047a1b9a5a7c433077d2d16033806513a52d0e3e0870e967f47043e74b3b9082239c1e04b3587e60efa590c53f0a4927163e0879a936b26d44e2868713812c7e045801e956b2ad400f4a2987d6444a302c2950c0927e60cb8355033127ce00783fc889b27cc513868714511126226860b089127de4fb86890d0a27e24fbc9f70d1628f2582c17b02fe411a570c7630ed62b062a1878c956f17b44024ab5908e23ba558c3eb077d2a762f68e9e94872834519874114852a563b7897d92fa196a547c51109a12a2e2c68d0c926b0f4449a80c893df27bc3278a42950f0be454140dd870203742f58166950708fc1a7808c9503074c31d867694f3074c0cb4a6b82f637bc0bf8e25147705d40bb92169463287c1e14a21922a12fa50fd1c70981280e27d91d093eb0cbc08a498f82ea05dc059497f8df613324bed1d31291258e25786de92c317ac0b0495f81960f4449ac86b11f5249e29f88e38bce0242466c63d0fea1d82452c6f904c521861bd85e50226058a41ac56d082d20968a89161079e1cfc0d3481982fa0aac5af48178d02109a40ac5430f15204e29f84c50a411f9e33e863519c517ee2fa85f90bf61e4c1b48e088eaf146437984cc8e2b0c1c47146ab914a07ba32fc2ef0e061dd230dc1c90cb649bc0d346178d561b8a309cce30fbd181609a80b0896715443c643d58e2a0d64315867d0fb90ede2c6842687671bc490243af8c1618242ff8007001e149428f86f307520e842dd85c1099d0ea62db85bd099d0e8602c80550482029219bc609026e0cd627381fb816e02cc1809210831f19fc222842480a301446cd418380a22e9a0a5c051189504ce0288132828b0144689414380a2310a093c05110c103b602888348127014493d409180a2186a046c051076d021619a8399066d01460288085102a204c1d983af07520e840468e5b245603b42aa87b7061a0244718919d024d024604980850d0203b42aa805107520e8440a88130f6e10a4228830d01221bac72a83af076648ac59d8e41011a396c3098605078a13e428e814311ee0f420a1c817102a45fc8d78253097e1c141ea40ed810a024c3408b3b1c82014432f808d01da2e945ca40ed810a024c3408b3b1c82014432f808d1cb618748de84c309fa) (ReplayFast.packedGroup 6 0x183c1d3878f0fba05cc0ba80a90f2e1e445888cc506962d942ee837302f22a14405861907621a543718cc10d3208d44138177156605e4542817316ca05a41d8839f042e086c02e891718ee06ac622c013176d20de41b8848922f02f41738ca502a51e5e0b981750f2e1e4c48b479182e605d43c888f991f22daa621c71f0f19272616886f504c21bd4168867d0fea2724320876323fe0c0c6258c430f660c9c6298c450e4218aa629c5df0606150c32081bb001e002c106851f011a13144c74c4b8c8219f43fa82d10dea310c19389c90ec61c7462281bb041a02343078d24988b190416886f50fea1d8c8ff85430f1a19f4332862a98870b4461fc6f504c9272619089c906b2097a61cc2f705c130de60488fb07992f9e1d883a717cd30d61c386bb043a19144034c2b863e098a614c5df0a3d041e43b8106984f0fa464c4c238382072c70845358a6a1c043ba45bb8b7604e260cc8030fce201a60bc3030e461e32607c0b701622074606c54b09dd302e0148002981305f40014bfd80562ff2603c9bd0ad64922601c427094210a2600c7db06a60a0c1314bff925e22425fec45f22c922d645a890f04a613041338bfb89a602da5f8cc1d0b1e2f5e31484d097a3098c17b826497771a046954a8786ee066c543881c924f128437b83a90dee343449384ce972b1bcc2c08515012239cc2664b8989c6142426549bb898247c43ce483198a2256493540338aaa183c3038bbb096e00cc2cb8595106205d40b992971c4a05d40028daf02e6045418680070012381c4dd8e2c970f074c33a4abb8c32183c2238bca90632f44019c17902ea00cc20c8055157620c2580c1ed03092aee0028abb006611445dd855523a213ec6d740d789fa035a55dce2d0066106420f818d179620c255cc7f5253129fe1338123861a094a019c123084a10ac01980011c8624e48b58b34824705e40ba841d0cfe03c402a883081e305e40b983b1073e32740434033977612dc30a8607073e15545ff8bfd006600c472c8bd70a422fc45fd863b0c7218d44038b9509fa130c486916124a2454455d80f10342321c15a8e0c81e318641d886e309fa2ae40bc81750d2e385c65b82b50f7208a453f8b0101e2048a55cc17302ee32445c380bd15712aee0b98177192a2e2405e8aba972b00046da8c0117292fee5fe862d19c618ac377860f0c0e2eec25b8bfa97e318b41d6839f05be0b84377923297af2ffc5dd84b70c2a181c0b98177148e2ffc72c8bfd17ae00146ba4bd7801600a431683ad02e605d41cf80010aaa0b74377862b0c6a37642c98115061a39744408e4a948f0384006851c80672eec0bc81730aaa20c4004808703fa001c019483197e23572019c0051062300425b86150c0e147401984c3121a45840bc8177079e005c00c8a4690630e7c1d682e1096e1854303851d02f205d46b08e831b6a383427e82b517ad00ce25b86150c0e14740198e831b6a383427e8831034900ce1cf83ad05c205e460084c3121a45849289151034a35646d48033079e29fc00a80c8980313e427d8dcc97fb10942158bfc97ff1094215849117fb2eec2aa8b7f1ca12fee5f9859897ef0a6c05c4bf58f8209425f9c17502e60e9c1cf89f497e3008c6ba403382f205cc0ba8177006526ee27d82ab11111b461f281bd0ced00ce368803313752f6630c860f089d2f5e53f803316012eee5eb8d7517762f6471e4be783ee2f8e0bc817500a52f662c78dd9004a35740bc8175000201542158009142a4a925ebcbbb005237642c78e3c97a338d40158d74979705e40ba80549777286c0bc817500aa298a5d1c1c11b4d2d163bd872e960b18f4379862a94c73574513c0271c69286e30c860f088d285e3e09278942b0fac716487d824a053c61d887c90df039c43788be93ff0d2c3e749fd8c5a1dec33b49fb8dde09824f8cd2f04a9279e26980b893931be419087b4839b0fcc3b783c1039a196a4e0c28924ed26fe1f58452937b15ac26149bb94c602f452349b988ba2ea24d9c3ab07460bdc0fc8192935f11948ef4527846a127c36a45238a4e1804291493580c60dc40a948c585f208e40d581e28be30bd43ba45138be2059a0b2c93b12e61d2206ec6fb01ba0994907837b02ca144c46240dd8df60e0406e8165118b179426847fb8ad6130226ec76b0ec6142c3c6446383e207cc04640439746003c0214457897e0b668e383c0839b23b44a4418d88ee1092021cba3000e010a050c63b0ce9011e33f847d0849010e0bf90b91c4e388c582817b1ea6028402186230c6218bc86290c1217e0fa402383fd13e20b6447388eb22c224bc49b83cd08c6115c0c6865b0caa073434387090e16136c26e834104ea23142fe418d82fe1db43b7818d218d0b664f8817f077e11043448eeb14360ffc4d9418d974619040bf8f5322c221041e683cf09e21d843b387fd0ff60b647e7816713ae019405f801c808f05fc58280430c5e42fc85c83e921823d4c00081e7008e3bac22083bf11d2213c60b404780862c140c6862f17460284320817f217207cc0f883fd008e48ac108800b03763f3c16a8934808f05fc582862f217e0fa40c689e7032218c4862862317461904023800b1f9e24d44d78309143a1d8c3278a1b0d6206ea4d7c9c9002626ec02580b0926b05fc582862f217e0fa431890c5218e13fc3b78a19143a))) (q (ReplayFast.packedGroup 6 0x189466f86728627181c1cf87a10922306215dc17302ea2b641b3817914ae209c30c87bf067e0aec59582f50a7a0c4c3db83910c960f241168227046a2bac57c8b290d62355a1e4c7bf0f6e14f417a880d02ea05e452b817315b2181c0b4839f1556235c4c3896911561ddc39c88070d2a314c8f98b290d5e1ac45918af900ca081a1c8c7bf05ea14f418987b7101a05d40bc8a570c0e05a430c83b1073e1b9c5948235093e2aac1cb89871a120e443bb91f30e721a544034391933e05d430c87bf0f6e02540b9860f07221f343e8876f0b5e3ae430686f124821eea1c8c175076218643738b290c9a2c6c4c3817914ae127c29e82f5101a05cc56c81690d0a18341c885fd0727050407343918a7a185430386190c1e0e7c3e485f10e72201c22383f908ea47ea189c80d02ea05e452b817315b2025430381690c320ec41cf8ebd0626200c05485dd0722192c3738b29046a1b3c69e439182e605d456c85dd101a05e452b816907222ca411a849f155623844c387c90ef10e460b9817515b21774406817914ae05a430c83b10dc61a543f889a7135626b492f8aab0ef2089c3e48af912661acc24a8b22862720340ba817914ae02540b981690c321ce4189864b0eee25ec4c389a1155608b4113823515d62be45948d570d621a543f680a886271ce404a8ebd101a05d40bc8a570c2a05cc0b486190c1e0ec43738eaf16521b3c11a864f0d0e2aac5728aeb135a261c3f687750a6a197c05486ff164a2bf457384ef0dea09943ae883c85770cfc40687bf02e605d456c836702f2295c41380950c2a0eb40b4861907620aec3db80a91d7a0c4c373878b0f1a3abc59487390dfe1b3c11a87ed134a26b495b8aab0f9e0bb42d58afd0e462c92189c17502f2295c00a8013163619bc57242bb8f7e185430383ad073e0aec40388030f1219f437587ba857705cc0ba8ad9104e05dc3a8874f1606038405e8dae812b181c0b98175073e05dc3c783c910060aec3a8874f01c202541898827072203cc5938b03018636ba1c8c17302ee03845ad8b85018236ba189c17302ee038430783a70f1e1f740bc816902ea18641d88b65150a33145888ab3197631dc40685b30696030c29885d705ce0db46e087c11b921dec3738cc1046a127c47040958f1e181c1cf88030e72201430783a70fba05cc0b481770ab615ac2b2831306321e44406809501ea0e445aa8b630a62237448e8500812b20340b9817701c205e40b48175159a294457f8b0f017a0b9c1b685310a02370448d87c711ae0254425431382e605d41c942bb8792183c1d3878f0fba05cc0ba82bb06260e4e08080fb0f2a2b7a189c78f0c0e0e7c4018739100a05e40ba87c506260e4c1c880f514a2127c24a8b130d5e2c2a1c9c3190a7a0bd430783a70f1e1f743c8880d0aca156c0bc816902ea18641d887971266192c4c286e70eea1f0c470839301ea294411a8b12872705e40b98a5d046a2d9a189c60f074e1e3c3ee87910632181c1cf88050d2a200c39c839306251f160b9817516d203d458a479182e605d447c439382f205d41c880f506e22944578849f0d622c4a1c8c17902e6297424f849516ce1abc5b0431982e605d40bb8a9b01ea2a8a189c391071e0e4c2b2855b02e605a40ba8619076214f43cb89330c9626144b386e70eea1f043698b6701ea2c4a15dc78f0c0e0e7c1e488050d2a200c39c860f074e1f740bc817302d218641d8817705761b9c4c1831316ca2a146628ab319863304406834b05ea14f411a849f0f2221cc555813f01cd0c4e0bc817302d20c4c18c882701e62e345c78a650f8a2e2a4c1c17902d205d40bb8b11165a2cac52b8a9f16520c4c18c87c5901a0bd429e8235093e2aac3c8c98712d21dd43e086d285771e3c303839f0792200c39c88050c1e0e9c3ee817302ea192c3c8831b06260c643e282bb165603cc5c642bb904e1ce40bc816902ea203c17a853d0eee25ec4c18987118e1f4c5558c570f2e318c07985db0bae050452b8b23164e0aec11386bf0eba2bba631c69502f205cc5328527044e2e2c3588b4c98af1a540bc817318a603cc5328527092a2e2c3578b7c98a71a540bc817514ae149c24a8b290d5e2c8a3e2c60f074e1e3c3ee817302ea2a9459687c51c8d2a9607985b3171d209e0b9817502ee2a940798a9e8f2f203c17a853d16e61dda3c8c69502f205cc0b4817502ee2d945428cc516222acc661880d0b660bd429e8777130626143e9852719821abc65885db092a24ca1e4c60f074e1e3c3ee817902e605d430c83b102ee02a43cb8791150a2acc41383c9046a08c46608bb70dce19b400a8ca2879305d4588860f074e1e3c3ee8cc50b660d2c0b98b650bba0dcc0bb8ab302f22a1440581690c320ec46298397155626b44c387f30e72315c66086e70c960f2466186691946127429d88e0879305d4588860f074e1e3c3ee8cc50b6605cc5b285dd02ee2acc0bc8a85101629ac0b4873b0a7a32ec4998779093a12543e08ca3079232c41e98e7898af05a4555896902ee2acc0bc8a850c2a0eb424f852711c2192c29e878b1985314e0b98b650bba0dcc0bb8ab302f22a144058615075a05a417882e705ea0bb45db8c77198631846258cc1093e314c3c58c170e721d4c65c87f3197614ac4d14c538c9619bc36a8ca312ce14ec4994c4b8c320ec433586e6904f) (q (ReplayFast.packedGroup 6 0x18540bc8173074e186430785a5162e1f7409f87a1028218fc35c80871b1a1934090414781e603d40ba812915e203dc0bc8a510ba20c6430383a70c1e0e7c4038805028e1ce43e2853d0346169458b87df0f421bfc0a085f10eb21d6c4bd8b0f15fe30ec0618934825303dc07985d101ea0c643038175074e183c1d8839f0252201c4028739028e1f1429e81a30b4a2c5c3ef87a10dfe05042f88759186a1d6c4bd8b0f00ba2bfc61d80c302a5068e07983190a7a0bd40bc817501ea294424f8235102203dc2e88169074e183c1d8879711c224cc327898515c61dd437f87df0f222ba41a28cdf15f5051e303839f100e05e40ba80f514a2127c11a88110ba20c641d6817302d20e9c30783b102ee16ac2eb8aff01c22c3c05e82e71b8214c46e286cf1b7e1dec3ef8dc91a821e42094c17902ea03d4528849f1022174418c81690d2a1adc35d86bf161601940a081290f8a16ac2eb8aff161e02f429885b0825314f4094414182ea0e9c30785a50b422c5c58687130fbd04a60bc817514a2127c11a88110c2a05a430c89331096259c48386d508ce192c32683c50243100458340f782f205d407980f514a203fc18c809514d605cc1b9837106da02a45788aff002620b457188a1093a06ac0d1855b1c3e1adc3fa85ae81e705cc0ba80f316ca048466080f706e60dc40548395184903de0ba80f3162205cc5b286190762048466086e30dce04fc1de834b0b661a540bb8ab301ee330c29e82f5025205e4542809502d2050405485dd0fe226ac4d68933155612541138cb10d6630920a0c61907621b8c0bc8a8502e62d940b483950d5e309465882270bb61254470413f874e183c3ee87e70fbd04860bb80f3156603dc661853d05ea04a40ba8b1102f22a140b98b6502d20e9c30783b1027e0ef43ee87df028204841a1834718c22fe40098cdf176d05060bb8ab302f22a140b98b6502ea0dcc1b8836d0152309463b8313002623145db41218282127c11a88e1072e048438b8d0909be04f40734141846a050209fc2350a7a0bd41a5813f0283051c0a0886e827f0d2c2d9849f046a14f417a88e1027e20a207bc12901e605dc5598175162205e4542817316ca025430a83ad02d20e9c307823101ee0bc417382ed176e31dc6308c4b0b563304054849f0bba0aec3ef87890e2a0ef439c8ca30b6614ec40442bb82ee2acc0ba8b1102e62d940b486ff0e461c7465c83bd0b5a14dc59f412981e605cc5b2809502ea0e9c30c860f07622044405880d1aa2330405483bd0f421b8c37386ad0c2503de0798177156605e45428c4501e60aec11880f702f22a1404a8c4b0252127c66042bb82e62d940ba837306da02a42d58c76846305d40798b1102e62d941d3860f06860d2c63085d9077904a60bb8ab302ea2c440bc8a8502e62d9430a8169072e49b468492b7002a328c38a8129197216b429b839311c104a637f871b077a16cc3e740f782f22a141188235176e312c66040f3812a05e40b9816902ea209c15d80f3067a299407b85f30bf217d429b85310a7614f45c18b8516e22e341c785d7015204a43068aab046208d459c85651715183630a817305e20bb459c8b530e461c52094c615075a05cc4d6899f0fde1ce43c486ff0e3604a22ebc6150c0e0eb41cf874f0a6b1e2c60c8788871f05cc0ba836306d22d6c2d580a881ef05cc15d80f302f2299441380f700262ce207bc173057603cc0bc8a65104e02540b48175074e183c29a80f7071e0b9c17a82ed16b62e345a98c4b1716127c2d580a90bae1ce43a98b850baa1fbc4d58933154a176638e87de8baf05cc0ba80f30b5602a40bc8a65093e0cf430a83ad02d2217c3c58d23154a2e3c3db864b0dfe3b3c3e7899b133a1f4c49987e90a4d16ae30a8607075a0e7c3a8878b1832348a07bc2bb01e605cc04a817501ee0d941b18369169a2d6c05481ab093a156c35b85ab0b5f181c1d6839f10060b7437c87ba8b571fd472e455b87620e7c10b449d8356181c1d683a70c1e0ec41cf87dd0fbe1e84189855b03ba201c3ad8950872b18641d886b10dc503de15d80f30a6a05e40b98a65012a05a40ba83a70c32183c1d880f7044e08d45a68b8b0c2e1b8c2b286950d661ac45b88b7d01522de424e85d90fba1fc455289a282531f3c5c740f7857603cc0b9882702f229940b48535067a0e5c00a839501ee29ac0948cf48acb18641d8866d0dcd14d60b98811101e2e2c6258b8c86cf05d40bb89e6857705d41d3860f02ee0aec59687df06ce0e4638e871b01710d9e30783a702ea0aec59687dd0fbe05cc56c836702f2295c413861907622cac17a853d07221b9c59485350f42159419d833915d62bf42d5801315c916ae1d383b119bd15960ba817914ae08d429e82f5101e1bfc0b98ad90c0e05a41cf8aab11ae261c45587790be21934327873916362b9440385650b56018c0328af9153a2c8a2d5c69502e605d456c8169122e081c581855b15f115960ba817315b2185430c85db0bae2c8c8a18b268ab70eb41d886bb035625440ee453582ea0ec430c82bb165a209c59582f50a7a0e443738b290c1e0e9c3ee87df0dd61ef433e83c99c96390c3678e46872305d4595880f0c1e0e9c3ee87df0dd61bfc0b98ad906ce05e452b81690c320ec432587e70c5a1de43718987165208d4555833b06722bac57e83130f7a) (ReplayFast.packedGroup 6 0x1bfc325878d15b904fe07c8695024205d407980f7020205e40b980fb149604a456d849f1022040c0b483a70c1e068c09f81530a4e259c49985a50b422b7c56a87dd0fbe1e84389415381e603dc08080fb034603e4090817502f205cc525812915b6127c11a881102ee2a6404a8615075a05a41d3860f0762192c0a987390fea1f7475e8adf0b4a0cfc34388d311ba24cc2b892b724be1f3c37f878d15ba0bd4327865f072e2b0c564836303162b9c56582d103b9054e325817502e618541d6878b15ba193456786150c32100a09fc17502f205cc5258a6b0c2a0eb431a863f0c8218f435d86b90f162b1c0438ad315ba019c6ce8d811b1a35bc326864f104a207a07cc17302ea03cc07b810101f604a456d81771532181c1cf813f0c4a03e40a988070eb212443ad80e115ae2b2c0608dc51b821b3c6de415381f21bfc09f8625024205d407980f7020205e40b980fb149604a456d849f046a20440bb8a99012a29ac0b483a70c1e02a45bc83690fba3af47628adf0d9e169419f87cf1d5e26744cf863b0c7224cc5558e1f1d0e14c429d82f105ce1af207cc13f0c4e1894090817501e603dc080817902e603ec525812915b6127c11a881102ee2a6404a8615075a0e9c30787df01f22b7c3dd80a90b4a0cfc75e8ec506d21b3c0a98eaf0a7a18dc3c48adc827f04840ba80f301ee04040bc817301f6292c0948adb093e08d440881771532025430a83ad074e1864307813f0fbe2b7c2d2833f01f202a43db83691d7a3b1434286970d9e2b445698eaf02a614c429d853d15ae2b3c56e87890cc61d2c223841b0c55054e0b9817702ea2a6430a8169109623844d082e705ea1fbc5658add0e72348a07cc17501e603dc080817301f6054c564860f074e1f7c56f833f0b4a04840bc8a4b02522b6c24f881102ee2a6404a81690762068c46992b70fa21a1c2b881f7031603e20a9c0f702e603cc08080fb02ea183c1d387df15be0cfc2d2812102f2292c0948adb093e08d440881771532181c0b4839f05da054c403873903462374470925f06c6197c56585ab15b9068e0ba817302ee2a64298853d15ae175c56e415381e603dc080817302ee05d407d8a9905da183c1d387df15be0cfc2d2812102f2292c0948adb093e08d44088103012a29ac0b480a90f6e0da475e8ec51d960e5c47086850d2e1c1c48f853112ea23942b7413f824205d407980f7020205e40b980fb149604a456d849f046a20440bb8a99012a05a437f813f15be169419f87cf133a24cc29b85310a7a2b5456b8add0e46175c56480a905da17ea09fc6ff024205d407980f7020205e40b980fb149604a456d849f102205dc54c8169027e1c743948add15aa0bd429e85a111ba497c3bc864b079104fe30783a70fba04840ba80f301ee04040bc817301f6292c0948adb046a20440bb8a99012a05a430c83b1073e2b2419c82ed027e02a45bc83690d020e5c5558717135a1fc434c8ac70436017426f8031089607e4568803f0ae104fe0ba860f074e1f740bb87a10e2602e2090c0f301ee04040ba817301f605dc30383a70c1e0e7c2e585cf0ac6157c2e68ad701522b4c09f8807100a1d543ac81210d0218ac3dd87df0e4a1c9c05c413f82ea03cc07b80fb020205cc2e68ad30b9e02a41d3860f0d7204fc19f833915be2b243ef81478e4e0f5209fc0f701e6040407d817302ea173c05485cd15a61afc56383650d2a05dc54c85cb15ae175c56e82f502f2292c0948adb093e08d430a81690c3247cc325864d22862b3a094c0f301ee040407d817302ea05e45258177153204a400a8ace825305cc0ba8179149605dc54c856501f3004c56140f782e603dc0798175159a03e45358a928243181c30c84830a2a3a2a07bc0f302ea0e9c307817701ee1f7c09083910f8904860ba80f301ea04a458985d102e60484054880b0c1e0e9c07b87df0dfe1f745bc868106320bd429e8147027e0f220a3c17902ea2944589849f02d21864307864b0ef2261449985a3088e2c2207bc13f02f205d407980f514a204a4589849f046a05cc09080a9101603dc2e88319012a05a43c887b70b4a3af476286cf1d5e051c3e282f50a7a238449987cb130a1de20a3c17902ea294400a8013160e19bc571413f82f205d407980f514a204a4589849f046a05cc09080a9101603dc2e88319012a18541d68169074e183c34a87f1135226ac3e986d50c9605043ee87910b4a24cc29e87c5027e1e320a0c3a70c1e19f45bc413f8dfe269495b89ab02d205d42d287cf12660d1429b8afb0e462c32094c17302ea0484054880b01ee05e407980f514a2174418c80950c320ec437186e70d2a192c09f87f10f221edc4d389ab135a169475e925f02521f14625801315c504a60bc817514a205a417a853d0ef224cc3e5849515562c2c11386b315e1048607b817902ea03cc07a8a510ba2025430a83ad02e605a430c83b102422c4c37186e7072a1ab435786a7027e2bc4585808702821e441138063092a36446d0880d0fea1f9c6ce87891b321f143b8877319a5048607b817501e603d418c80950c2a181c1d68173073e05dc094814702421f142d585d715fe038405e8dd10fea14d2090c69502f205d407a8a5115e2018c24f8235102203fc2e8831914d605a429e81211266212c45789671876082436a89350c9e02f45af412182ea)))) (q (q (ReplayFast.packedGroup 6 0x12f44098621105205ec311894307ba10ac21384250aea160423a8d8101221f1c78485091103138c26648138c4220a430f8d9d1f5a3e1423a818f08523e9c2c0858d0122204c7d744bd8c4212f44408f7b08ea109421583c3001a239c78681c122a2372a440c8811e0e00347aa48ab84e23d9a440c2b5097e24348a887c4897b3e147ce8475085210942aa842b12b612f2437c6211052187c7a78d6f1e8a11d40c78429084a18cc21583c3001a23ac78291af10de13c427e83e31e920fdc2c0809090df15547a58f4d1ade12f47a485810b1a02447a888138fae141473987c11a4d1fa679682270f6e204c3f4486581c602d241ac8350a49217e2c684ce907b18748e98c149027134c40948358a8a02d2414c46b104f110c212482591e20f3a3e3d1db0f8d204e0bd861d108a0fac0e080b51013038c01047f187a21fb622887eb990610a23f4c4d3078a188c7a684d91e92133405a84cf0a8a177c06a85248fb709847ba47d187d21f3e8ab83c08f9b0f043e5d2bf079d1f263d188e722c230523e3c2b50f8b07040d347c38e623d5a3dbc17b0c3a23b43d1c3eb07811e861f4838e8f2f16341db892708511e562a484cc8ee323b41b947598eda1272297c17b07ba14bc8da4713a31222c45ae42278e26089c79687710d72134c3118f550eb23d623b8c17b0ee21ae23c8cf910e623e9235ec6bd228d1de67bd800d1e191ca67b38f7b0eae13343948f088ee74944064477189a613647c88fa508621dc44a08f268ee315a4016916e8817102c260448984e212223acc51509991d2e016896e8e3b2f6c1e047139ec2089c389871d1e861ae4269817b231a250c30e917f23b6474c3a58f590eae3d4c13884891e0d1d2e26986230c42187c130829d229607f47ac897f09e21d746d983d08e6310c41ee4729816a13c415582710e4b038c432472382f646344a183dd126e225c387868b03111c767958f331e7205f4218871b8c3a23b455847178862134c26780b70aaa04ac8b7802d1e2d1c5660489428e273d8426c86d50d7305ec7ab86b91eb91b567958f331e7205f435c46bf89e2127a35cc4310c3a23b41e146b783fa3372342c3e9239116b62b391b4844f089c35b86b90daa1c4c342871504e218847aa8475084a10ac38b84d30d7e16b47ac47178382216a38acf831b3216b47cd47139afa3dac2d68f668dab35bc7a285ad1e911ae635b82270d723d82369c1c307d2236a35ccf2d0086188c31086330c3a474c7a982710d72134c35f8f59099a13c4288850707a21144212818f0886024235cc6210cbe1ae421246bf82ee05d405c46bd853a1d9a35dc4f1053a1db43b346b988a2188c30f918d1286187449b889723a61c340c383d1079a1db40de84f107ca1d8435786788d6f089c2fc80430bb23cb22fdc6230c4217ec21346b387d6070446d46ad863615ac44446a7888a0242350c599012906a60d4870c8b6313ec2d84687863615ac8b445f38476014a113c5f3044e3d0a342cf311ada16b479a42278c46089c26992630d0a0c340be8623231a244c7b28f611eb23d7426787c1129d089e311826124c60b3479682270d0b1fd430b8f58844f188432f8427044e0ccc2c78f58844f0e941a78351044d197e21583dc844f1884212822700b5185e2c683b70bf711145dd45f38bf6185c2f9464d9ce613ba30bc2f50c46187c26984d91f0611d413080b5058a184e90892130c1b15141f145f39e8605f42fd85d90c4217ca2fdc2f50bea17e626c8f608beb16c427d8f068bb318842ec45b18c4216c22f9cf311e7a11d42f8c425085210ac2aa8b7e8bbb24543fd45ad8c42187c23a851507c610940c78429095216b22ecd1b507ba175e2aa842b084d173e26c85b1897e2434485916122d60f0c15e83d08b5f244426045ad8c7a2e522d5c17f0fd516960bf929a89bb190c26e459f805626e22cec17b230d051e0a38d248ae305bc3cb456f82fe302a2b2c6fb1801158e3188a868abf05ec8c6455b82f620b211ac02b18d5052e04a814a812f08d404b453d85f226ca1d9c67d07650ebe00583ae81f318dc07c40f78c6e03da0f0c5b313fd077e0f083ab03bd14de33e8ab88a6b177c40945278c5e29e2289c02d106912ce3178a80876f1a041db449f8de247fa24ec6f1119912563208d9289071bec90d444b82ee4822104c37d0411106e2a48c1687130e2428943d58a9a1c521e4c30909650ef61be8b7a872f1bec13243958df6098a1c9c8250cb50e462158424871f136469f84f918b505963f1826304c20c3414e8881255a05921b9c3f307810db61ae833f8b7e1f72090c39d07560b6a04bc49f012e1cc4090433d8b3e17fc2ce431989fe0f3a189c95911390bd637a82d304c10bc6377873285cf08dc10a42bb86a61e8c3ed422984521b52118cf7d1f3e116c7c54227894e0292104c7af03bb178c40241a3a32a069a0b4c92d0e1d054e37991fc828311f48fd413f88fa10a2094c3b1073e0854320821a824308d436941198fc61d2207dc6ef051a098a04ac17302ea046404a8dd881f318b43bd867081ef18b43bd867281e7255c35040a989f22f7204ac615075a05e40b9816902ea0e9c3078177012a03cc07b810101f62a64525812915b6204411a849f024203e434a813f015205041b487dd0fe22b7c4d289a91342169419f92b70fa6212c3e786d50a7a) (q (ReplayFast.packedGroup 6 0x3e0c00582d91e2516c613385b11e621c8c7bf45b184ce3cb400587231f3216c478842d98dc20fac16c4985930a26844ce49a986660e5a4d3c4ad088d268e3e0879c93433d5441ecf2d09a6188c266817b09e220f24cec99d1ea910f621e8f3092d325a43c8499f8e463e340bd83dd127210ac8c4818903ce05ec4a180590cc204ac791499d81da099c796899d01da099c359499d9e9a1c8c7a5499ba2d624b41e1870f08561f041db8f40930b21bc4c247798c46187c3bc498581da17662ec86d50f22099c4b4c7231eb917667968f5902f61762471cd691157469c25f436787d6236a0b2d23d078503b60b2836701d904de09b8058910323ec1e7436786ce134c311894110de133426780b7016a003c4b481350fbe15142ef80910c66188c30f800b089614949088227130a0e6c1d582c7043606ea3f4c6110a491f0e22383a08d4f016425680528beb0ddc046452f88861a9a076c165001e17d40b2800b01da14bc31184cd09c613444b389690c4216342c0858f0122110c21284a700aa015c09a81e70f860e5413082c906651f0e31080430fd218744a188ed112e0f040c483eb0f851fa679e87e91e711f0e4558f8281db259c4b4862101da138c262852f0eff10a460188e281db18cc4b389690c46250405b80b5099e04d42a285550bbe1f7c2928091044e010c4c280ed043e1dfc440879104e23d7c3e18c6c8eff3ce478b91731e6503b62a286210886109422580ed094a1dfc90849858c46188441486d90b361fd424a91aa93071fd43d9497b8c42187c0b38389070a1b2a4b7c5e502c11f0e21e87c308b63e324b4c4e7026e02da4b3c17702ea02c24a7c23b014924d628380909127016412080548ed3061c3b48892923b1b642548678922f16e43eb46b9890a17842f388388beb05940078f5902ca3cb42fa86b89223002c78345f58bea3d52457ca1f078117d600585f491033da43988f6e8fcb45ac1b947798fea1d8a394c6230c3e1d9c3b185450bd2147a128c6210856109c2aa84c104a2242c3458a3e84e713ec25f890b22d609ca38bc2cf04c114263fa85fa844f0b441304165844e059428487290e2e22043f283c502f6134c31184cd0a2a145c3bc8941016a038c78d862309a605ec8c684cd09e2219c457890782f620d2457cf0b056a0322440c17b09a63d1c4a088351e311f960bd84d30fca250c4a088811ef2198478e488182f618748e98623099a13c46668f568fcb134c3118f8f1f0213344a0861d099e13c479291d3120615541e7802d0772105238bc7290a12188c7958f3302fa1c5c79c47298a12134c394817b0fca3e444a08f27106b00b454947e582f6134c26c894312823c7c7c4817b0cc11ca679e84d91e6914261b384d31e5a21bc28486230c42133405b850f0a0a04dc1f08827012114267a1817b09a6188c284861d23a613347c1853989e23052284c4d30c4613340bd84d306ce18748e986230c42133c2ba85810a1202442218539084914262848507106914e62788935096e05ec26986230c42114429c83d104961ca4457453989e211442f3848b07a2300c7bf8555122d05960b2852f8d723cb221ecf790e623dfa139cd311e71059629782271e5a2474311862107ba10ac21384250aea160423481651b3222020b2cf43123a24448cf91ef0c420f74215842508d2109c2c085750aaa0edc0bd918d22fe188c319864b04e636447d48907001a3e9c788816519b23dba139c3dd02f6187447683c1092e463449b86230e4610f41388273129e2f7c3e0830d0f321c241ca880b0fc61f9429c87771af62dca4a7cda11101244631186211b2a244249ac6230c42185c2c684291806247e2f6848a923b05ec30e88ed078224741f58f82923b05ec30e88ed078224741f58f7e923b18841ee842b084e15540bd861d11da0f041db872304e20fac48bcf871ece2f7c186839492230f742158427084a15d42c08469110302442828880920f145431186210c3e109c21283b70aea160423480910efa1d8447ccbab0ecd1fa621392b3076e155478b8f4117be0c3418d83951e5d14be3f48f2d1eb214bc7ab48dd89f225d23f4cf431e5a3d640be85d88fb716d42de8426844f089c31187e91eaa21bc1b384d30fb52336218840e90df3d8426c8f588fb7133405a80b70a2e143c2828137012218cc1fa86d90896484418486788ef3134c7d68f931e9e3e1426c8f9d099a02d405b84f10a2e038c0958f151e5200b462c829d05561f6a113cf2d044e1ae23b8c771114119860168002897b003478342278fd23cb411386230c42187c41484bd09a621bc33088af08ea063c214863306ce204c1f184f10bbe23343bc48138c42187c40948cd81221414266477989a61de40e0800d016a3c4c07182b5034e4774064477989a613643bc81c1056a069c05a88a101c621a406448af89a6188c7c184d91ef6133405a84cf0a8a03542c085248cc3134c31088290c4635bc7a68f4509b211d47a4818f085213342c0866090df18844148d9d1f5a3e1445784d908ea3e740c7850f0cc3141404844bd8fd23cb4113886f097a13c44578f550c42187c23a8429084a00341f1863308560fdc33083c30d8a1b0447381fd0bc645440d28127196e2e8a462c2711ad122be31088290c3e36747c28475031e10a41f1863310270fdc33080910f8f178c36044bd90de) (ReplayFast.packedGroup 6 0xabc0bf8bcf0b4a219c8bf80cb02023692689c6cd0d450fbe0bf881913e2463c67a85a5038a071c18a830f07de343e27b88e09a1b3d944a88f609a170ab48d24d0780463b6a682c4d906e5340e27e84bf19970aac6654d0182062a4a67fc5970129043609e810c99f705fc2d749f182fe27c2650d04b1942421267cc31b220930ee0bf8823179e1694598c87722fe30ea2ecc02b0bb12bf61338afd0e65246e0bf82ab03822cc2457c91b0a051a862b588ae86630e7c30783a706621a8267bc569215533c626c87fa90bb3a240c2477590ba1dd2676c5e9100933a6129914706363f84155909299130abc6444c7d8cfa31f2670c2ab055e42ca5d9cbb30f71337e014813d198a2f3a49ec7bf127933562b5831b186b00a409e8c35179d2ade55b876099a71dec07c8cd18cee091c6744ccf89fa0abc0bf918d1742219c8d787b90202130a665c90d122a454445d81a71aaa35a2664c7b9196e01a400148e189ae13544704cc590ce032a661d18d12ee0462660c5bd0b820e8265ec681085132ee3058603095216642114cb989fa22ac6d247e58fca24e265ac02b1e8532ce3748cae99631a0491c4caf8ef61cca656c77b0ec132ae37c91f886db1dec0cd873306da1cba654c52f012215f42114ca78d024852447c88f034d32961c182da994705fc650d1b3192d32761be88068b87170c2274c9980563d6264bc2ab0b5635540d34c958d02312a648c17d160d322e33e90e099133edc155900e990f0c6c82c4c838d0231f637b862a965f0aac5974c7988622992415c17b038620aa5fbc1770c1e0e9c0ba83ad0c2a13bc5fb4651888207b43284c558556315263bc20300e927c615589f098e70fcc67a4c7187ca134c1e04c6f805a42ea636c4d3078531ae01690e2899302440a284e5099131a61f78439077d20ae41591d898cf05ec583440b91da46f420583c294cb29941e14c6382f62a4a630c593084d02e607180b898b722840d347278e4e1ed262cc4410046463a552caa50785315e1ae87b498a713648624c4b935a161c2bd8790988f00a467a4c458ad245ca61dc10d0186095261ac879021926b621489ad084d309610a86c498330dfc10a4c1787e61b5a600c6310c5e43e25fcc4fd12e92fd61e18bdf8bae13025eec2ab23492eee18d90d8976703fc2614baba1aa18b48674ab78ece0e0c55b4ba388822e525cbc2af02312e560f68bb2972700b42b4917492d710c44b54b8f85fa1e325c6c37b02c52e2e22e8c9f12890c4e3678312881b13ec549861d23a646f4543840d09852e16300816695f32be412a485788ba215a5c1c3e910dd2df6828863122012dee87a862d22012de65cb886e96e7413c316905492d700b42b4896b09b20d225b8c85111292db68e9886e963704f458d499193220c625b4c4511a652d9e3fa87bc95f72bec3b546e189b21b825b2c44123592d8e012800296bf05fc2b5831b17bd2d6e12186e696ab175c2d24b53a316094a5a6c44117212cfe012882c9673422c0f68ee6965b1224595d19515d12ca642a8070964f22e41294b2589fe0abc4af4b2383c6064a58dc4ff01952c5e07180c4962b1b3c0e492710cb12c4e2c9842896230aac68c4b0fa5462e42586c2ab16170704584ce89030d2c1e0148a92846710ac11983cc96070fa447d88ef079a0af45c84aff89c2132257ec76d0cb52ba60e18ae895f71f843524af9996622ca578c42707d24952577c7c11afd2bae3fa86c295d30aac0d34ae581c60322571c8fb122a1fc256fc7ed07952b7615688a28a1b143424e4adb89f6473c4374ad987d6457256bc4d915ab09c43914acf89b20f72566d05f039240fa457c4d9115d2b2e1f981cb1a3d194630e8c51127223b44989189077e1a443288184911324344449251159303f40654ac786361672344cbe50d120efa561c3eb09b2267a55cc3eb07992ace26c85af8ad200b42d74aa5972623a2551c3eb0f9d0c4e351831319b92a7e2b591b4953b0b443b34a9b8c5a2a66310861f0fea2db429b4a8789f60f42542c4510f9d2a068a6837294f310a42128555085628c235bc6b70d95299669c88e8933f0f0495f886e93370fa48c4916b125606145c886898d121962437c4fb079d1c6638c87b484e717fc304851e81db09cc00780ec8dab178474845d9805a3c6a076c27301da176431186d509a6133427885150a2e133c2aa886f133e05ec13389691336134c7a58f4722e200b478c8a57825602ca4cfcf2b1e723ccc79f8f0302fa10c415a8939231a250c8b5886723b60efc0d38019019121be31184cd0a0a143c28b84cf0c4215d44b4879102ea02ca3c8c52f012211a421246d584ce21bc36a899f0f2121be2ec826710de05ec7a1899b94ae24e2437cf2b1e7a3ce40be899b1271176643785d894af4624528c1c1030d263e277898e93ff182c2de83a093cf090c1248056937310a421285df0b6e16624d9cf4d09b23d224d6c4730a5d26160298c4700b120f61aa81f684e703b4139898486af0a6c1ab80b28bf30c0c3c642739eaa09cc41e85f892d30c042a2921091b70fcc0e588da8f6f047c08547918f223cf2353c34d072d16c61ab83550d4e16c22fccf550f6e3cb22d8c3a506ae0d540528052887b211444a42739eb217e42d8843d0b62099c4b48f351e6609cc0058f0293430b440dd499d8ace2fd22d8c5b11f36))) (q (ReplayFast.packedGroup 6 0x217607e8109199e435c87d80091ec600a449e44f7962e02d2081c1c310b903f60bf80fd09ee040c54f8621001240f43188f43005215bc48a908f09b22f7c8c74a9f820613dc3218cb100123d0c35e9092820713dc32180fd021205fc081862100122a7c3c7837f00523d6c7968d0d09b21f92564cf2d17ba414a54fc2ab0e3224f40148a971ec924f60e48818820713dc3218cb101fa13dc49e80290012040c7b2493d93e21aec40c8d55190d1c667ad86bd21f913de84184f701fa0aac824863121aa136468044f7a10603f4651904889bb1aec6aa881882070aac54b40fd81fa00240818f4300520dfe0bf8a9284d3187c31080090c4609a2081c0090212040a134c4750fea14dc365823d042a0e6c1bf837909ba1c643bc410382fe040c0c6d1b315d1040e5838f5a81fb420c07e862102120aac49e8ac9175638bc71590d1062a0c3c57481c31142226444f881910ba21a447691bd231245fc08181e9031a31a4260818709ee09a207eca9f01fa2d563218cb0965700a47a140fda10604241558ac9219e2ba40e188a11132206443491bd231203f408180c50982061c0718af989a6099c05a4a9f82122be454f909302122a7c35e80091e852a7e59590fd03862a7a595c2ab06361af412a88b3001245445748f5a95f3042486c831b21062b2615582551656433a444c4af1aad04065aa8c4681ff13ec15581011112040c07f8af882030aac27d817f179e169408089f082130424559c17f09f60b641f584d3079e2b6c5bc88fb020603fc43588bb04a6031c432c26710c9063656482548213063400781088d7b05fc66a46ad8c762aca084c17f021213f41578cdf031a09460038f548213042486b418d831a042412886bd09fa333c3568d4121091ab631c8ab3199e13f415786ad21251af60bf86bd21ca19844828b9322051af631c86bd22222ace3408ce28d7b05fc2b5831b186a00247b142518212435c6679082831b2dec35e84d904a2042467d818d1876346c8258ba32109063626c817f0d022fdc27e82af197212fc4b28cdf121a10ac928818d15663d0a61dc17f1b252fde84884d902fe00247b180290ade207c48a91510ebe2f74884493d89b224f25d1c62f1a052dee35e84d90212435c27e8cb9097e2434841925115671ee407e8d168d7b042486a910d02fe13f41578cdf00123d82128c25109b204240bf86bd17f2444235ec4d9021215ac18d89bb1972464c3e090b684a3042488684fd055e1ab488741099566042437882510ef618b4016863702fe1af2559c25102fe2acc0bf8661120a2e4c88049b3a422182409c46bd99f6134c6578267105a350427888b90d791aee0bf8c5484a3042412886bb001e26cc5bd862f20952dee4d9817f194126ce007891b21091aee084825121951a1e26c82710e1a12fc35d914684a309440078251187618bc32580bb049626cc5bd80090d0e13645b946878d0205fc3438bf493671bc431b86110a160fdc3be87670ec2127409087f713652dee1288c3b0c5a18bc340864b049605fc25b80090d0e2fd426c8bf718962dec7b08ba31df1238647082da93670b6c37188e185f219e2343cc0b0d0235d46258b631da90946340863719c6192c61d862f0d0e0942134c26911c109464d98bab2092001c138817f21a23d540148251231d26ce34089b297eb24544778bf498771a0445549b3a1aa13648419049127b122445c890f91da46f45fa475f88ea130427ac55523f505b626c90e2821305b4084862d0c5e05fc27a8009160e3d9227ad12b20da2b5c894416d821218b432584f5001e05b4343c4d9175513d618d91930ad61d7c0b641098212134c26c868709ea436488786e9195e099c0048f65005202ec0bf8bcf22fe33a2343c1090d0e003c343831b0ad61364269817f000e30d449e8f828d0f0c6c8c9856b09a618dc05d824b0d0e13c43af86e90ef632bc3b3876105ee32923afc4d9096e428400489b3005230ea343c56b0ebd042668e8c97021213d600790d8821313dc27a817f0ad60c6c3fd86871376243c4858915101a0d1443b916b117609540618b63021134060bf91b51a022e8264bc16d1b2e41640bf894323b6325c8494d9782da246c8494a9f903200a40048f6482db05fc54f4109821216cc1e183c1092e05b268ec17f12e92d163748b449a27344c68e4233a3a608ca6c9c5af21c9363e27c90569b17476c6a9488f89f2223a68ed16122a20f3468e81a49aff10a43d486c09afb136462e4c618d023182589c681162535ee30e840b15252bc61f48b8315b623c42aa916b15e1040643381010195222627d88890985258e1f48963170535e626987349ae3228468c4d6d83864122455c6372471223e45584bf121a24548a888bb111e35a209fc555027d33ce1558cf2911f099c126888e915713e44558c9a9ad714fc3b34d638332066c0e884629abf432c6acc0271dd935460b5816f0189287e2b38a1e9a8b12ac6a24d4f901620343cd4cc990d6476c6644d478cee351612386e2943f287c6984d41805a15a42d24d398cfe093e31e824e927b24f469bc6e90ef61cb23e3c4190f8e1662697c8a123b134b627e8cc297672ecc4164d29a34a3c6a693c245014934962f487fe9a431bbc3154d1f82fa3f2268ec1bd1cc12afe13381bd157d2ece27e8869237a2eca68dc4fd09b222ac66c4d1789fa) (q (ReplayFast.packedGroup 6 0x292617d8a488cf705ec1f4867b079904de5f180910a5e04da681c1c907da114a2fac2f70be931ee4b9915122c213e41568c7b1a7d0b16162827f04c10fbe42288ed00420fbc1e04d01816202d42e0813895bb13e456e4cfb8dde098a67bcc31072a06640cd82c305962a0a679c6fb099a270414480b503b230c4524c545149133a62da85e3012133560e091e5030d334e10681d503750436014810c99a333448008ffd0ace3fea668d0730ada15ac83749cb82f6272c5f584fb20d5333e09e89d513be1cf44f14ccb999642d4805856d2145332e665856b0ace4022665ccf7202132ee37d84ce92eb1f6c4ba4cb985120bd2657c27d058a30c2508c7570a320b4c17a80ad01c11cfe13f8c308e77290c39d873f1421329637a82d10c8a1daa509ca35146e1e4c5094c39872e30e41ca4ca1850a010a380c7070e02282264bc2890085322e36586c70c6a1b9a634c11518ab0e041324c0f8672303a618c6fb04c1305e618826298231bd437c8800981f0bac46b49cb9396282c05e89da97471bbc1458b7b84c2158c1314b318dda133a358c77b0dd2191400381b7035a1d8c07b86b1070e08f410d4ac9a28e22cc8b08318935b074c93b407b80aa129c03d83a08d0b05ec34249838c4e189421384cf09a216f44bac53f0efd24f633e898291b316d429f85df01211fae62087328ebf009c21984148e4b0cbc1bd811688af136422b45a5a546307a27bc8d9077d09ee10190c2827f18b4690405f82fa04fc02f8621128618748ed91d315d22e0c651867f135a412202fc13f15e2017a127d0d500d313645fa405f827e24f409f82ab00be16940348f5508fa1094215810187e6464468c4069831a017c2d28101202a0aac25b80231dda093c86a84d917ea21ac8ed88bb0256452c0d3914704aa01a40de826709ee1f6c607424f8c62093c86b84fd0e4a340a02fc18d027e05f402f90d303920fcc36b90d080bf04fc1558d1923b62fd426c8009027e0aac0be805f04f630440be8f5d0392305a13dc101203e392c883879102560a6427580b680bf04fc155827b0ebe469410188a1113e476c8cc884510d245fc5fa81c907e6007c8a384d300be13da3afced503920fcc68c88a1108a23b400f8037077d09ee4ba8ef6838f0a6440e418d827e0aac0be818d0d76000c5e789f110322c7c19c8867038607140e383651aa237c49368bf5249e136413d418d827e0aac080818d0b4a412480a81c315d2040c3b488a123b6099c4768bf509a6250477680391669169609f82ab0c7e11d421484250aaa10ac5d18d70893311dc824418d827e05f424c818d2091126609f817d0012250c8ed8ae9159104fe24c813f02fa13ec8f1894323b622ec6008cf2827f04fc24c84dd8c42328a1c8c081023904fe26e8391027e136453c847d0ebd04fe26e83910932433c31780bb033a2dec27e8ccb098604fc008439188ea0e4424c8c0108ea169427e8ccb0fd5169623a863f020216923afc0bb033a00421c8c4d90ebe242c8b58391078516963158c55085210942d28555006616242158b3109e20f8c5bc90fb0dd243e262ad0230dd24082487c12b1309137624c84dd1442433a26ec009055631a426c84dd18aa469448788a098ab12647ad8a218c5e328a26ecc6909b205f47af84dd09fa332451044dd893243dc31786391c96040480f910918aa3bdc01184dc98d31264155817d18d230447ad8f610c7212446868d2d1ec531a60be90f71ebe441c24891091992250a62ac7910a160fdc3be83e319a219c2625c0231dc130ee2788d4292eb008c7af4499893213ec0be897512852b268ed8ac895670fac0e088a292eb2acc269897497ef18dc6694b9582f62e52264c6f70991128e2518cba971700ac5c547978d021e5a30bc6f70c2d2d163168b4497bf18b469b4bb18de6089a414c67f1051169621484250aaa10ac2d24499923605fc82484990cfe250c4d6d1db00122b2224cc0fd02fe26b431f8475085210942aa8ff91bde413c2c48b7909320f8a4d6c00902fe46cc56447918f2216244d64ba391da46f41df8ba3098518362a7860c8b4b05fc2d28cf5174713c41f283e29727008c7b04b7ba19e435c24890d496f30fdc0934b318986259448a84d315652cbe180829a957f155408e4791935a15f43c84ab3855621ac45d8865819221948a3472589a60aac80a8eed0256250405982670e49217609580b08e33164c55643ef81c62ec207ecab301f9040607e84fb02fe309c080410980523d6a080c3ef01fa13ec084817f000e3d6c38c83eb00521a0408043ef81fa13ec0bf8c2701fa042407f908886ff066c55f819681fb03f41f7800f06fd10b611f835d03f10dfe216802d06fd02e608f80b8885b10b48428ccf21c910b6084842d210a1af4873817f0052207c8a882ab13e2469418690e119160ecc37880ef096e1fd43de87b50b72165c301847f153116be1a7832c885b00247ab43ef87de15bc482842d172643421f7c25107dd10b607e90ca87df03f4084817f219600b42b4885d062a0c3c84190cf1c5e38ac35d881907de16bc6a082eb038a10b46874b1f82fe2cba42ec569005a05fc6a0882316622f3a3b8c7711a3103f607e800f10b913de133824d09ed2c1e1f981cb163d2a7e01f801e90bb21741bf80291ea9217600380fd81fa217454f80091656345c8484a9fa106) (ReplayFast.packedGroup 6 0x18dc3158839099a1ec42da909301ca1d843bd908f0aca28d43e0908a81cb02ec02185c7107221844ed801302fa05ec81e862f0df6424431b862b0f62424c2aa8093053a0c3432580010fc21d44104879f146619fc35a898b1326422c8428a2524a2240c20a842f0bb6032421a85708127010c0be817b002640f42e38075851230c2009c0430b8e1bec535817b02fe05f46a0873f0372192c31d801303a607540058fb900ea02341b082c918620e5c1be832506f60de40038ff91e5a04f44e389d513a6278c07280c113b60a34049905705721d8c465866f0cd61f4c4eb89dd09361a6411440938e723214667407580260754021873f1a820a141ca8c31012602c2009c00f03ca05ec0218a6b0c76106c39f8013011a087c82b800b1f724124098905300ea001c7968ca103760a7408c413182f60794824804314d618ec20d873f0026023410f800b1f72001c796820b0261087e16886a7176104c60bd905720b23cb40219051209202ec27f8131209619fc09f90550f82087c48b858f1ff2057c09e89e0843f19fc0218a6b107225d465d4131808605ec11a8b8b086e15542b68ee11ff20c7c098420b80861bec0bd88d3064219f44e4800b06b21eec82b8fb90aaa163427f8b8b209501d6021863b083649a4009c1e51a8205ec1d2869f03fa08dc106820b047a08ec8298f2d0f2a39fc00590491f7201d482b86b120aa087c0bd905920a21f443e089b5139e004c4f6421f82f63cb4829904908ca010c535879720a21e2c10f844c80eb1194021817b0002068447a920112b201d455e895e8f2b06dc34fc1e50c76010c0bd800b134206ec7dc9057000e003c14e8f2d209213fc021817b20a20fac60a88f111ee45ac43383c1183e2c6c269904b1ff2163c65d41e5808618ec20d873f14d618bc5d1819713f206640468051048626840dd867503ca19ca20dc2c90d3e0e5a0f2c54d1a4506e62e381b90086106c0e78795046e2684120839d14d61cfc23181e51a82001c5d189f3136d27be2f18838934319144d049b7936e27ba0cac2890329276641c8cbb0a7e179c29249b793b220543b78f5b136e3bca505ca3314161cf451b479580860a243ca49ef9ec626dc77d49d99df226dc7b04815939a270c00989ea8f171f643ef85770f151e5620d81cf03251e2e2df8cba8837325c0218c31072a1cfc0498d41016109160d8819283cb1bec2fc8bb108360a2c560897e8373171c39f80430df629ac0dc85f90c8a0b445d88245072e0d340f2808c8d3f0de40dd45f98f1620543ca4245874a0e74021817b0c8a0b445d883970836001c0078cbb12fe3cb4824855509e2150c5c585f920961c84658858f066506e60bd904f0b8e1cfc02186fb14d606e434f82d1176245243b383970fc213c428c85070a2a0d341be9049011a001c796838907da0f3c47888f5107e256412281bb03fa083482989b188ca1a92122c17b000e3cb453581bd047208fc122801f1362022c77083af00ae1284946469f82f6171c34f9057209e010c14690550ede05ec827800f13e641241f68a1c83cb0de40f281ba92bf416409e92a11ff11a7e0bd869f10eb003c82447d18fb22ebc27287dc8d3f05ec02186fb0e2e3ee4618829d072a0ddc82b904f000213fc34f83d114de1f4447888f50ede18848b5890120aa2df41f4915d1bce1f3c215904b09a64acc1db822f06a60cca34fc17b00861bec38b90570372413c34f8621000e11440bd8fb909fe010c618829d072a0ddc1868f2d08ba412c60e8ff902be04f443a89df0aaa1dbc65d84e920a91a7e02186fb02f618ac0038f2d08ca1174829867f209506e6021869f037230c23e8c04318620a740bd8a6f0ede415417884d30fa1046627f804302f611941e8895f11ee04f44bb8ff90232260482c469f82f61904829864520ae191c824904f008629ac0058fb909fe35440dc8007072e3cb41f68465079e23d44ac8ccf1b261a7c3f190590f2e4a8410f8ff902be04f44ec469f93de1a7a667c04302f60df4192837b199e3fe26c9c80710fe17a441c4d5182f6002c7dc864520ae191c82481bd09fe010c0bd83ed079e23c4495865b0ede0a3482a473f80860b0439f4d418086350416083011861350e2a2854b099935060218d41059e48640218d41149225fa6a0c04318621bec0058969015a13322e3c04302f6413414485c69a3b1bd48a48ca50f0f150c2fc45c782fa421c0bd904d1a3a074c87481d10b8e010c5bd82270f0e43ba68ec17b209a05f484380431a3a0b0469bc1991a5b188c1304d1d82f641342e3817d210e010c40e819921de188c317826121d20b443c3d0f10f0e1dbc50445c782f641340be9087008629ac1338d1d21de26b4874822721e21dbc2e381990326188c130826305820b241a7878708c6216477889c3000e022c7ac45c784ce05ec82681bd1a3a43bc0be90870b8e26b48748043044e073487842278dea089a690ca8303353476133817b209a2dee02186ef14d62dea2e3c26702f641340218a6b0b8e1bbc5bd45c782fa421c0bd904d04ce26b426980b5016e43bc1af83c90e0a1c1c520435f8b8e0d7c3ef492585c6093413b48d3864222922b9c8d3124a15ca68dc23b0d8d345e1bb82e086b70d6c0464c5b91e6316a60bc23f1d010d6e049835b182d343e12082450325343612b8cbb015e046a272c4e51661)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ada098c17d2126423c5358a83069e023484587d904861f0451e864f13d9039631780e4812705f4021817b207a0a245bd908f002629ac848876f211218bc93b819b03ae076426c809324ea0974849830d15060df419281d5200613c42b58bd313761cf43818a008127004c0be804302f640f41448b7b211e136484884b7053a024c16583770706347c90f8e8509fa0d7c8498a13097e243492880c901c602d42e0853f09dd024e0be804302f640f41448b7b211e004c25b8a6b05c2489c2318093189a0d74773908b016202dc84984410f8203ac27785bd1445012e00a804b00860a241138131135a004c53582290366098493a825d0c4606640cd820b150643ec888832507e61a8481141b3802608a426c80430512089c09889ad16f629ac16482cf036606640c9862308c6098c1a78859000e27cc90f89b706be02ac5178703140908a60218289044e26b45bd8013096e443487c820b0c461c5c7ee84fd0575082e0218289044e04c400984b714d606640cd81b304ba2a0c1be800f0016148c0eac73b141506ce0e78043051204c4167820b243d012e00a8043002612dc0bd82b7044e415c0ea861f0c4e18ec323804b04c21c5c82790490a462fac82a81b31f7227a4399865309a6267a0eac17b0086005415b822720ae004c25b822920aa1bbc67d82610e2e0ddc1608fb909fa07543168b730577003c4f9852307e628620eac17b00861bbc38b8fb9002629ac399872f09a60d4c25f808d121645ac1e083e503aa19dc827896310e907560bd81d506e6413a114c17b04520ae60058fb88453010c15b822904ba49d4113826102f6415c00984fd01761bfc25b8007001e3cb42918ccf1416281c40187030bfe0aec507422982f6010c1678228856f05ec0218235851a4154005817b04533ee4009800f15864122025c17b0c761914827876f20ad0056021817b02fa00545048289207a012c0058043051208d44e6817d02f640f4021822912d219148f4423582f63ee4506817d207a010c05e89df000e08a41c486f52291012e0218a09051205ec0be903d05a208a200ac267002a27441a1804b016e02c411a827581a60bec90c423582fa05ec81e82670026010c535817f04c249d412e8a0d0c461bd48498ba70332066c8488275060a2a0c45e836106fa0c9446382b71486400c05d85350ad628e2025c01504ce010c0258131016e02c42a592c08097010c1338227045100561338043002a089c025822982f6415c00984b70016003c2918beb1465012e0218267002a04c45bd835f1482089c02580ab145a1c048868229039e343c4f581991386188c00b871724262872114c013096e010c535820b04ba0d44046837d001e290c005852282630b0469692208097010c1338b7b06be29041a2801502f605fc4e680b505da09d44618d09009604c411482c103a20c2a114c04314d6082c12e8a0d06a202f4046837b13bd082e02182c9012504c60e78d0f1029024e0218a6b06b5012e2e08b7b002612dc073852909dd00561338043002605ec0bf817d207a2dec847835f14821c041a28a2d015627341768275117a230c4638d09002a347c07382f50a62424425f890d12e61d1c3a1836f056d00560be908f02f640f41af8a410e0228b42e08013096e012c8418015143a151c27740158b82004c25b80151386343c277861100120292025cac30027010c0bd817d0b8e004c81e8093211204c413e8caf1862424417e82fb05f2082c847876f0a7a064c058804b1029082e0be801302f640f4021813104fa2dea098c17d002605ec81e80430262423c1458b7a826305f4009817b207a010c144820b02fa004c04990890086171c61882f5053a42443b782350416010c17a85c7072a20e41de817d0026024c84483f3002605f40bd903d14d6082c2e3804319ee422c310861f072a08a42698131012642241e088e7125e196c32a81bd0d9a1b3c0c9908d08c62d64361423582fa004c04990890b8e13c428b8a89210625e41f48ce68453082c0be8013012642240bd903d0086171c37d897f0eae13c428b90910bf2420c1f483cf11ee25dc11a908f15120a7403a420b82fa05ec009903d0086171c03a801302620b841058228846b0a2c31882f0845304c4049817d02f6004c81e80430b8e29ac144848316f602c405a835109a6138c3c6822910720444680833308c61ebc0cd861f24c108a60be8013012642242e384f10a2a420c1f487cc8417010c2e386fb03cb350c90841b988662992098c17d02f6004c81e80430b8e01d40be801302f640f402185c706ee120a08cc6fb06f63152049c17d02f6004c81e80430b8e120c00980931a3e05f40bd903d0c5e010c2e38a6b19ee010c0be817b00260a2481e40938086171c0be817b002640f403a80930086171c0be817b002640f4657862f14d60b3412b80e59a4249da049c0430b8e1bec04984f1099a20e40be817b002640f484883bd01ca09f4145825702621cea049c119012504c62a48788823305f4009804302f640f414480e58e7202ec0be817b002640f402185c718620ddc17082f91381024e0be817b002640f42e38043212218dc6578093059a095c07285150ea6420c08c8cbb09a61f340be817b207a18bc53583e51a4219da08cc17d02f6004c81e80430b8e131467940e5802605f40bd903d0c5e010c84885c70df6) (ReplayFast.packedGroup 6 0x181c1d6861907620e7c42d83f90016001411481e30f9a0ecc372848b043a05fc6b78d951b1a07245e28b990d362efa3e6c24b06620f1430386190c1e0ec41cf861f0c4218c437387cd17ce0854227842515d6122a42dc24b0c6e18b41988cb10f990b761d6839f00160b7211ac00d02ea05dc0598881046a37dc4b384d302f205d4133800b000a38346c081c110b6061c215889500aa1eac6b0488380062452440c6150c1e263a438c2b71171208e5f983318c0e0cc2037c003110101960bc817310460194438804114b601bc538487182f205cc0ba8a4f00de292a032c17302ea00fc032803d1589208e438803d104521c60bc817514e60104529485987d6358242bc60702e605d43078595022d20ee0e9863b037520d61f6861b8ede186a418ca89105b25dc1af482382e605d457a806315a5207e1e6881b800623ea3f2c607074e183c1cf87e48f9b181c1d3860f073e1f3240ac0091ae9201e0b98175074e0e7c2fb89f48fcb0ccc2cd80948fb30e9c1d88abb03f11f4e26280b28f9b0cb467f47c7856e2252000c00118b51eae00088f28f2b00048b845a5800216923c2c00111b91d6e00091e28ea300046bd474d800233223a5c00116c51d1e0008cc28e8700045d9473f80022cfa38ac0010e2916b600085ac8e7b000441a473b800231ca38dc00118891c5e00087e48e2300045b2470380022fe2380c0012389020e00080828daf000466f46b180023162353c001188d19460008650881b000420646a180022c3a34fc00122a91a6600088568cdf00048eb466b8002302a330c0011501195600086608ca700043a5464f8002309a30ec001142d176e00092788b8f00045fe45a180022a4a2cfc0010b3d15c600091b48acb0004418453b80024592298c0010dad14a600088708a4700048b745178002239224dc00119251136000881e886b000440d442f8002208a20dc001179d0d86000894286bf00048c6435b800224e21a1c00118a10bc6000861c85db000449d40038002000a16fc00117510b2e0008996857711941e842b7800220b213ec26709a6216a13cc001186909a61f5817c84b31bc449e42358532259a10dc3b1074e04a40fc417f82f205cc11a417d800233d2094c1b3157605f409481d502ea05dc51d8967016605fc133819109a613140198419098e18ac10d8005075a0e9c1d8839f244e389435d8dae843700041cf82e7043618e43f28e42848f00048c7421b875a05cc1cf81770022038416e8b050c6e1d6c10541d58c2a05d4307817712ce02cc14c84ee8253001c0d981d504b2091c55d83b1073e086c30c817d025209a400786e70c0e05cc0ba83a70c1e18ac0d6819904f221b43608d7f0f8e200c943811484f3025412d817e84d3185430c924703a618bc0cc862b0c2a05d4307817709661c4427780b284b3075409483b1073e086c0d98abb02fa18541d6861904b2003c31783fb0c562c1425986ed0f1109660ea81b3157604a41d8839f04361864373800f048e05f4303839f0c56320c58286fb100605fc43686c083ab003c0d98abb02fa0754123c19112cd082e123822907621864373861507f6082c13c88871b1a119473a422987e60fac73a417d8c2a181c0b983a70c320e7c20e868102f9075630c861503660fec0f383ad07620e7c0ea8d570dce19040e984b30c5606640dd800b0e9a096416f41d58c3218541fd842b0c0e0e7c0ea848b048e09a431d8645100e082c13c8d8d1cea11941f5822884f3186430a83fb07e61b3c4438c2f0d3a33ba134c6190c2a0fec5c38269000239e47378e7484d3000438d42478c32181c245861507f605e40b98e7d1b2a0fac11acb49045229dc0378a5e845305e40b9888284171864303848b0c2a0fec6c88e791d660fac232888683ab181c1d3839f0c821b14361862b10da02543d5832f23d6200a0d9c3a7076207da0bfc6150c0e05cc1d38619073e0254099832c82fb0254099833282f703ac27580b2826320ec3bb41058dea0982064c307009708fc0f1404386fa0cca00ac6ef1a69004e0e8827d1a6d00060218001002a004c1448b7b01261e143c481d924ed004e00080150086004c25b817b02fa40f402580c907360e8c160830924ea097419980b1021e002c0078fb90a46272a064c17b02fa40f443a8001009600540bd90571be237b40be903d0eda010c00984b702fe0f1427c81050dfe1bbc1308717053a3ee4291874714de281c4bc91d310d246f443780cb0192130c25f853b0926174417685a11266230c13c4105809600543c480938a923102025c01502f6415c0be903d0026010c181828d20aa32143c48549001e412427c84d91455005600a817b008605f481e8235044d005602186f5058a29ac1448b7b24c609841bb80e507921e342a480b480030054025817d14d605ec81e80430512024c93186f5058a09841bb80e521120c3417a8d1f16f6423c00984d912c6420c09888d306560234801800103ce2a0c23181991dce422c220896b154a4214367826921190006009817d008605ec81e828916f6423c26c8d1f0002064c0de8247243e422c1f98373023e0d7c47388e913ee210443b8965004202fc0824131812605f4009804302f640f41448b7b211e136417a8d1f14d6498c37a82c504c20ddc072908912c6420c32190930262066c310908b143e421453c847507c2)) (q (ReplayFast.packedGroup 6 0x23622d3c0170be9039600b80e48b2f005c5bc4563802e1e42297c0171ac5146e00b8ca88993005c2644463802e325220fc0170f2d106600b852e881f005c40943d7802e118a1d3c0170ac50e7e00b892685a7005c5414051802e01420a2c0170289050e00b8142824f005c0934091802e0242046c0170119082e169904b041641642aa8b73073e00b45bf8ff90b2241321cfc79520a10b4e10583a720b1082e2aa820b20960e7c1788903081d082e5b990510f8215541d8904d05a64124105905720a2188430f835b06be2534489868d0f321b343f087e32452414a169c3b1209a188c1cf82f123a623b41e184d305a50ec63808b72874f15545b9858d16fe41321cfc45120a22dcc310861f0f820d6c1af894d12261a343cc86cd0fc21a5c360905286cf0fac2d242d39a661332105c6f30a2a13442aa85150de61334269820b09c607d2105c0091e5a188430f820b07c611a4237904b0437171c829420b80123cb41eb84a907ea10948278373209623bc100c02b000507d600b85b50c3e024467485e10ed603d41f182fd0cc6310a0eac0170de610a460184d108f224d20bfc2d3187d05e61e18177a2d60d6a0bacb71230905ce3fa863d0d9504de22e929c81eb190c3b040f18a2a36da01fc823150d00f622d8512807718f433f91ea802f00ec00b821b0c2a181c30c81370c1e186422780168077286c00b40338df613a41468734802f005c1d383b1007a05fc018803f01e204f401d81f503aa00cc51d87d281e300cc01e8c611bb100fe019803d18c237640bf8025006600f434083b7084a114401f8d89001239c4020c00311f62ae201fc815002e00fc27d8e2c807f00f40198681084e15540bf8025100d00f607880f5144e05d40bb8bcd048d00ee01e817902e605d401f8ad10076298201fc17902e605d4020803f149503d62198e34806700cc0bf40f182f205d43e68d5c806700cc3f280f5006200cc42b8e350866298c0788555006638d4219803114c6148a078ccbb012b134c123403382e605d404a81170066168204ac0f5012a002402380f108a208041b380330416005c1d3839f066638b41cb82df05a213fc72c4201874e0e7c19982008417025407884511bb200243a588fb04162ae4706420b812a03c4228820b0e7e22840d3874b11f6025407a8009083228541e64419947607046fb420b81ea0e9c1cf829d135102566ec820b002e0e9c1cf83331aea02542aa82788803159c1d6c4fd100d00f60bc817302ea2d04562803d14b50d9e1d3839f012a10041994229947e23f2105c0f5061a08041ca8267012a00cc5e58a3b1bde357434f81ed1c8d041e09e8107085d080604a860702e605d430781150b3106ce001806881eb0e9c1cf832f02e605d408a80f482ff2f2c6ae412989a6299207ac3a7073e0cbc71280950066155400b83ad074e0ec41cf8e5d1bb20c6c13c89f11aea001c91340df912e0d8200bc0171b5d018e0138946802f005c03187d917c6357200bc005002d01968a8844c802f35d403280630fb2005c05d83ad02f205cc0ba83a707620e7c005821503b6489c6f781c1011629b45268a5914d2299c2d3834701ea1744100887c80cb28ec1054063841628ec30c8017012a0e7c1d3817302ea045c1998681084e183c0d98be3089d005e002801704160e9c1cf80630df600342c7858d06660994716812901be0192094c00b1c0d01962c7839f074e1634199839512fe134c13386b3147637ba031c17702e6082c03184f1001a03841698e3d1cb213e4716406382ee1854303817300c60a7452380e10a3638b4005801702ee1854303817300c60a7452380e10a360ec41cf8215025205fc1e783e500c905fe019881a825300cc6c083eb00dd018e105800b002e0d9c169800d1aea185430c83fb07620e7c10a806300cb04a40328229083e05fa031c17902e629f460d806316ad05fe30a860f0922263a032c3a7076205fc42c8bd903f201921b3c1290762082c1d38367147607d21b3c1770c2a181c0b98367148d01960bc817302ea0194491841917d200ec579441980c6019c5ba436787620e7c0058215002e05e40b9817501be35d46ae836701162fbc52a8a751522010420c8a8c86cf05e40ba8af714f600ec5f640178416181c0b981750c1e005c2cb92970b29016e8d7835e802f38d400687d90416002c0198555075a05e40b983a70c320ec41cf81771c5a489c00286b9042a35d422e805b08220d9c47f84f122c2454407083cd053a069c00b80191489016e0bc81750856019402d8d5c90474584176420b84163892094c17902ea2f8c0948054900f220c26147d3874e0e7c2c68095100e0cb23d8c4d3000623bc1e046e5856e313a105c6e5041605cc0ba81770f620a744b382670b551f363ec805a8f631f4c07046e584960e9c1cf8095065a10060b98175022d0d9e22e894522da1042198c1c105bb1f1c0c3423589b20d9a105c20b110108764388b5c8417092c30a860702e605dc16e8331046a0f1430a860702e605d430c83b1073e002c0028115022e1b943d787b10b26085424884850802082c1d982290439082e1e286191536082a372c24b10450fe60e081a4843b18641d886e5075a078c1cf821d02fe35bc6ca8d8d110e07245e2869717910cc612586150c0e05cc0bb833105bb0b74523433184960cc411a83c50c2a) (q (ReplayFast.packedGroup 6 0x2fea514c1ed086e4612513c6010c12465a512c2110d95288e23c8b768633208c18c480b901634f250fc2031e0d287682684d920a9286e138835b125a1c2a333c80b06d2199c60747a78f4e2eba28fc6030c22147a50cc0270a45285e742828905a649d250ac1c31611159610185649427160430185ff089e108a064c2991042071c064873294231d9c3b1837d19d9283e14288d290ff1f0443f4a0d8cfe18fc1f180c308491cd637687a70e69282e30f86270e6528261cd83a304fe0cba503c2f108ca2f52502c3e9136e31d217ac60b198105be0b7817107d60bd400e486388a22ae220bc3eb0796105c27885550782134c26547e58bd61fba3dcc927084911fe23f87e4818b11743bf406d818a36b4036800b1c0901b60628dad02de05c43dc8e4f00da37b40e0801b05eb2104176406d82de05c40e381bd0036210422682f502de05c400d883f11e2211445081a5157201b40028d728f7305bc0b884d90f7238ac1f58b3b00391ee6062800d1b590bd60068e2a80fb129c03e416b851a0bd2063c26713f503163dc8ded0176031c71580c5089a003c0048e051ae600ac01480231c66375c6ad805f0256388c144921f01620bec18289f2818b05bc0b8816b1082494400d80c5037a0a744f9800f1c460aac7024843851a27ea3dcc16f02e205ac5028891018e38ac0078e050382006c0c3884304ce219c06287b9053a0aac72b81051c45031e0b7817102d613ec1f580c7003a20fc4314a0582de05c4420801b003a07041f58e05001e38aa500c4d90b5908f633e85370d9608f460c49f98512498a3fec7fd05aa2b824c8c28d044d25ae57381ba8d7322cc35c925115c91ca61e4872892c70a24113435da4420d7243fc13d16d520561bb838102290e164638385022920061f4881486bb14bc14a808c848b0f5c1224321855e2b2211bc7eb2335085e3b784ff055e26420d7c43112c506ae1f48d3e832b1bdc31a91f8802b00540d5838700260834046834f118e06b40c94015846e005430f81af0329005611b83871822004c10b880519da200430082d1153a149c00a878c842f0e1c0d58217047206dc4f941ab870e06ac608921a83570e1c009820d011a0a0c13183870026083404682830c460c840d5825c8643004c106808d0506066212fd0d12196433480a896b21a908de1c38013046e02341ae83d716b20144608825f05a206ac43f880113f218843dd42178642023410b80138582004a4fbc61124b127d6011808b16521132371c6e70fce1b8a2d3c34d0b4d17862f084a1012115362a6878893e70a2469b486590ce45fc43243d38ef618b43748637156e0f4c5fb49ed8c5e48ca169c3770336066417c82d293d715246b549e98c6e32b2441c883097d278e1cc83a50429245e31e891693c30d7c48989a2880f06842038da493bf1bcc26784cd0aea141c04849dd805204f427d8c0693b717ac2f78bf0929f1104558407d80fa253a0edc23903b60e6c10a49d78ede2e0417649d588be10cc94e4933926606924e9c2c705aa0f5a36ec7f50cfa14dc5bb86dd1acd078e18281e2887b10f400f49d188821a824e7c3eb07e640b21abc357016927361f989ba9397045c3f7811a938f04ac55680090fde045a4e1c6c51216029a4ddc2ad0c3526de2788dbb078104a62668555025126d61d283ab053513de1f581c109ed26a621886a0933f10c458c499788b620524c9c45b0935263e22081ed247d262e1f981cb09ed260e0e1818692f3474c4768975879a0af41df49398c46163c49c84d092cf138c0484965813601524b1c45d0a2d257e2bc8d14928f1c34496835a928713a4735493d9d2e02ca49dc969016524e631186210b1e183c26747cb87d21f2c5a649358a8a02ca412c3f30396266c412493380ce007a493c12b00f51c9e311862104ae1c9a492c8390c1e32ea491c1a109fe23dc4bb8b9683ab19fc21386f307520752089c11301ba2842060c5d50181245e3fa867d0d851f4e34087d2921b03646104309800a0c22485c387100523d61bb82d291e71bb45e142498492346a184c3090aa248423f7c37b02cd1d060668388818716f4254809081831d043f740bd818202f455480c3154d02f605e80bf1759030659b8aa101822cca472d04921a207b477648dda19e434436790d291b31bcc54748cba0763ed415a900c918f0d341bc808c9187159c29148bd830e2be41e048818c421894647487d904634fa42dd1e106bd1cd6262873490b32b340e081cb212d215e19c892490370fcc514481590460f32409c2ed22c21c5420483cc8fcb11bc04847d983124abc1e047d38af6109a3e6c43322311e6621990de82ff16449508d0d1301044e508851902fe044c41c47978bca17ac41c40f38d9e03cc17647918de219f45b346d5899a1b54268477f8ace14ea35cc0b10166099c2698be08d1b0fa41dd4663905215ec04843b183920732105c3b120924144310820b0862412c215842508a22dcc331904d09b22a8a331c3b1209241443118621041610c4825842b084a11442aa8b730b1a163c82c8ff90f820bc41ad835f23a624b448989a3061a321c823826304ce1c3c26983b90c33319426643b1a0a2082c218904b00123cb41d8904d0b1e3fe430ac0290b410ec62aa83b0802f005c5d1460f802e25d2303c0170efd17d600b89828ba3005c67445c7802e) (ReplayFast.packedGroup 6 0x200c4e190e89447178c51149c38cfe18fc23a842508560fcc59a88e722a224bc49e88031333003c843495b9f9a3fbc1f98b3511ce4544497893d82a22ed432c44038c02177c20183e2921704e423a863f0cfe1b140538b19121521662c08a70900711d433f8425027211d431f867f10b20f8c25491fb0b02165c06189df10062dda42cc13908ea18fc33f85150a1e14148fd89990956270a401c90b10061b141ce8d668b770ad42dd8cb68fb70ad46e585bb9a9a1d22285c177077d04e623a867f084a11d431f893d08c6180465e800f0cfe0024285839b075604e410a83e30d8a165c6b3450b8b7604e649e84630a1613c423a8b13027218fc00686130fb602cc08f8009197a003c215841f0aaa21644ad8f591e0e0eb47b1495b8aaa099c4ad88071faa42f467086e492b71554146895b1faa041c80c495b92b644341d68fdc92b713644ad91cc90b31ebc1468859005240645bf902090b33d645bf8f608f5f1b740148b2b1ea63d6402f8f068dbb404c7d9901900be400a2ddc4750c7e04e4006893d197a15542318601001e107c414842b04ce19fc1f183e50b2e2ddc36e87f90f5e1ea4170826502fa11d4589863f0cfe00241e283bf11de225c599885912a2291c85e85bb1eb1291e5bf8fdd218a017c8474859948e2162599c3bf11de225c0c381c116532cac8014a479f72411c0c6903c90b321643c3904c90b3042481b40bd90b202f232cc1c90cb124f631f8475027200343098b130fb632f42bd893c8c270c043094a0d9daa291c796413988ea18fc09c83a30fb602d4306800d24211f6e31f84751ce619fc3ed413988ea18fc33f81391ce61f6e006841f197a10943ed858709de283429087e70db916ee2b79018884342fc0a89080827311d4589867f016a02dc3068463027216ec2e28420963311d42f191fa961f073c0e8808c852f073c0e886310a5e0a5c0464b0988621a4a3eac6eb0faa1cba393c6210df20c9c1cb839507061c9c6b2494589f2251257dc1c315e909e631186d7255a09e2117c4e9045d06a626c81a917352be626c870295ef499c0c34af586b60d848c491db15e7061c0d38267053a30c2575c4d909fa220a572c787119e31d2571c62323a623b44db83ce8f17188c310878b0f652b4e01582b695a300ac22e881e91a706f44f947a789e223ca117c623099e18b413187a7045d1e2e3c5835911a52b3627c8ac985e246f44de4ac5850a30aa406c3971a1a0e52179c4f915c50ba61018bdd24060bca098c70d06c60ba409844db89b60f9c1e047c7901a203c38447538056010622e8040882312e420845f996a6062217ec7c719ad08be37d84cd186208bc17e87530bf10eee21882f111da0eea560c42f0006240455dc8ef1bcd151627e873685ff15144cc40a385fe231a027c04f01452aa63d7804285f30be417f8c30954f00a42ad4175888207b40ba8b0089eb114427a4aa58e2629ba551c62305f60c041304aa189d218ca087c087000a2e3408780548e8b1dbc4168744953b1fd424f83b30e421d8a54dc47b0121101e18684068d4f0f943534a9388f20242548c20106c12a3e0128a7c951b497c3bb41a3855a068a544c4fd055e032a351c9570d452a1e3c3855b11292a0e14e8afa8347068c6404a81855a2c2a53ec1ed0d3d29ee2b3805a94ef19dc6a2867094eb07248ec4a739a8e19c2143c287016d29c62ba809081f310c469883bf09a60f9407c41dd8ef6217c3b3838303b929be138878694db190c1f1875d2531174628583e287270fb40e4892f0725151e2a385d094d73b7c775831b1df927e613182d3020923d6317828913f2270408288f5033512be3bd862d0c6e03dc33b84af07f529a601384330e751a361f4868d1b860f3a3c3c1cb030d1c863908786870b0e741c241f58c4607d2083c029020d1fae27587ea941b11d450646dd8c7a1b720d7c02b035d299e1688d1c94b3189c52c451d817632221a5c6030a3907861a581e08cc7161c3314a63864a31a2513cc0116e527a651385e090bf1ba44f4436f8dee217a060c36f01810e9e14c83a694c318ec6694a5f8c5a32ca47ac2f911e91e9e1a987a68bc316dc2f040c38a8e030a52dc06d1c7505be0b78e2a94b319fc6bf440f87ea103a52ac77b0dd218b439683591965294e27d864e8a3f147c2e34a4f8ed61d8c139851f0bd6150c0484a4d83da335a026c04d089d292e2f385e90d95016e02d84c2948f07b47ae44a5894a1b2a49ac7f515c11476308851f05ae14722e9c1ed21fd16ce29f8934878f174c1e344bb936a487a0f0c1e10b6612ea522cff1055a3f8a521c92b0cad290680a84f9203122be1bc89e306590f1e29683c70926212e457884a947f17a464e4a3d86f201424ccc5b70bbe024207ccbdf133203e251dc6430a2a0f8a51cc585012128de3fa8042946b15e427384ca927704b418f8114850f24ec266428185020a1c046446988e611a4048854913bd28ce1ad86cf23cd28be37984d084670fa4350823305e128b62188b7e9447180c33f8a22818f069c0c3829d018d22f61f48ce4906f009c219851689bf04ac02942a38b1e4acc211862908e611a426784d1139614fc2e08090804320fc8c4916b0042038c45e422d83920fb427d886f114623c415882a3107e4624495801f17ca061c32c822d09be0d0441b4a2b909a45ac02483c3023e)))) (q (q (ReplayFast.packedGroup 6 0x2942391d02316d6400c80b8ba7172a405c7fc8723171e238a391cff910861c8a471d01509f2408480984d904e2238a5cad017172a2e9e80e901b135240525d1d02d2066409c1388982973f2b8c44a4b95a02e3fe45bd8b8f20262e1c8104b6796ce0d7a5c7c7e7171b405480e901f171710c422d8ad8970f09c45c0c2ad0b552dee80c8af583822bd25bcc2b507b12dd6809901b16e70ab45b8c1c307b12b3e2188ace96db408426c88c51172102c15b4723a4ea099c80e902109b21c8a462d021118a404a5b5cb5720452d9e8bf8c8096cb07045b1c2ad07b12d5e7fc900316ae2d660e083d89617099c5854b57a006003415a8fb290cb0abc43288f696a70fb443e4b4d96da0bc257ec36106b6497444b892b09a62bf40c34b4986c2497444b84d3030e099c52f4b4189f2305259fc4fb0556228a54aca951a7d293606f8a4c967718c46514b378eda1b42599c3a3243d0cfe52f833f16892cae2208178871f0fac1c74b198382031e176835b22a24624063438d8c5e0e323b9c62f05a51da624887ad10bd1ace0e087a30d66239c13391511a9230c200cc271055e13fc66c83210ed222cc00c8772962b361c5ff8186957720ec51e85268da345848a883cf0da2069a467cc15119e294254dc29d10850b4e14482d2952701948d24a7186e62f6c0a84a6d8a2a23ca169cc3105a60e52527c3f31629291e2708802947f117c24d493d88a224f2518c63d0fea12742a487608b87109c60185c28e3b069c1f4871c846308c4518913308ba449a518c46508be448a511c2ad1ec5277e15682ab1fd9270e2b38a189373178c3b5497b88b620da4b3c39d074a0cba407c34d065d1dd6407827104da1dd24adc31b1e3524761f2925c8c1f1bcc267860f145d04a637981288e43430467c901c8ccb1994390490b9fa2002478347618ec22e3c3b548e98c861bcc3b08547145d200e37989df0b02133a3eecbd7256511ae2358a92867f0d4c19f47b78636094a236c46d15351d5684382031eb10a8e2c792b30846456c15144038c06100a3a7c8970f0d1cae33f8425084e11ac42c46fd894216f44b343598c4e282c1ac872c8cdb16dc33646a7810e001408c81628c1b183485c435986b21f72234c6430de611a455b466d8b7a132a309c6ed19b518365dd90148beb18a421442a388ee0a8a2e8d26f0cb116666958a3f1a21165e3db80b68aef107c86544a3814e128a2b1c1db219914d631c8ce28a431bdc2bb8d148947145451f448f9176369223ac905157504a628a812902a50e1e178846524190dd61c48a4e8443163c2fa41db801a04e20c7d0591dfa3d94882817d88822e5209cc0a7096e04e423a863f0cfe00240be91fb084a1554215818f1e0e28c42698345025626e47d986a707c5063e23a867f084a10ac8fd8555014e2dfc05384750cfe05f4212842b23f61554007863f0012063c7a18a3109a60d1408f812b020e400a0c7c0a708ea05f40c784b70c7e00241ba81db1ec21934648822120410dd605384750cfe05f4212842b23f6155400784b70c7e002451885a109a61ebc110c12b0689076e23a867f02fa10948fd800f031e029c25b81390c7e002409f8a230b3210641ba8e7314ad05f60be80a708ea47ec2aa863f07ca0f8c278880707e6076a0bec4750cfe1094215800f0c7e00240be81db077e239c8a8892f0442008c49e8f42844324f477341db814e11d48fd85550cfe10942158b7f0012076c7ad80231de5076e110847523f615f42c4867f084a029c25b863f0b2e113c1f186110a421d540ed8c010c5505f623a867f084a10ac0be422188ea04e405382210cfe12dc4dc43758c7e1834908809107360eac2558c24868b02dc30980b28563134c4324221814e12dc09c84750c7e19fc1f184a323f610942db844e82930a24082412d9eb219ac80c40a788ea029c8fd40ab84ca0d3413040a7900611d431f867f001a109421585b70ac639cc27780a7092214d433683e2814f200c2b1863f08ea39cc33f84250b6e13bc2e884d3085600340078555027200244ad922d07c6177c4dc85c70a6a106424784ab173e34e436280a714da1cac38f897b0fc20e1c1e188e711d245448f7812d01560454186879f223e44ec85a8ae920ed04b61e188ef112e23a449888eb03fa077c34a80b1061604b404690eb209a42f411086fd02ca06143488693068a0bac0e58c2323e644ec8568f97062e052415883748dfb07b477845d188ea19fc21281390c7e04fc37780fb051a48b413083e3149226e408880b08ac7270c2b186fd03b711d433f84250b6e003c401863f00122c642c485d10b2e113c1f184ab0d8a029c0ed874f12391bf623a867f084a16dc40181390c7e242c255844f0dfa0f8c4dc82ff14ad1bf623a867f084a10ac336c3e50a15158e09c8803138611d433f863f0c5e18ac523875512161bf42b189b907c619b40e345638cfe11d421285b7138618fc317862b0eaa242c255844f14e2158a3aac4750cfe10942db88030c7e2c642c485d10b2e113c1f184ab0eaa029a58cc4750cfe10942db800f027218fc00489b90b320f8c2f186cb014e1b6c3348c190ec9174623a863f0cfe16242b185970ba1291e31f867f138618bc09c880308ea10942db803b121612ac2278a470b320244538c60d14ad291e4e1862f0076242c31f84750bbe0f8c33689c09387) (q (ReplayFast.packedGroup 6 0x7042e98b7694473d84032910691cb0adc45081a7178a23945118f52974f3d6c03290f68ba7070c32482b71dee174c8fb4b77904e0adc44a8a0d030923960e18649056e442486188a59142378a413c02500523b5236fc4a3175e2e9c4728bd9175e209c0ce81df194e0ff434090cf03820fcc36f8829008e11f40a08a9916ee10ac1de88a513151c4e389818897c309c41984bd98d02209c67184a317b2435485c8ad721a12f6637c88c491cb239417e80251dd92f1e0e18bc5856e0b744508bb384ce069c554c29d24e9209e55484a28dbf23745e28bc7104e1b7a554cbd915512ebe30a8f5495532aa45d3d0b901fa2db60028fd095ff0fcc2984aa999223d52553c0fd1fa11eee55486c68f6700247ac4649805220aa2dfcb6521e113260148a9287bf189c2c685bf0d0210a460183df08e613222dfc50515fd128e324841f219a00247ac8aa7038234ba1b7c36f15161bdc2c6868102a6143c2514065838201948ec4599a19a076c87644a38b3216fc3dd84a30f65192632481db083e43b2324c41f2199191e2d690248c332da43238b6d06a62da432486470c322e9c809901905da31ec5d79022974f191c30c8b690c923fe40e18ba7176640c431e8b6320692ece5b486470c323fe431f864316e640ea5d3d02b0c7e409a5bac3532031191e32390170c321adc80a464796d2191c8018ff916d2190c324861906c2476c0e190131bc6408a324cb69174e19245b648a584ce22925b6d0030c82407a324cb69174e192432290028c932db45ba8b690d2a192480b835305da458480a9019204625145d94b75974e2dd25d7c63d203d2e9e7fc8bd916d124fe3138625235e24fa5bacb690c8e400a1a9d01716d23fe41a98b6d16ea2e7e1e28ba696eb2e7c81190150c8e2dd4801461996da406a1a9c3531ff22db45b4901720360fa43138afb2006190480f82f10d0a116c8e984d30c312e7e321901486a740545b4864720063fe45b68b9e806700cc41980fb06a62eba5b6d01716d23fe45b68ff90c76400c5ecc62711892db65ec86350c6e18ec5ef900d16da40ea5efc45b17b7208c55c4bd98c7218dc31d900716da40d25ebc0271dbd0c0e3c48d23060609825eac2af0b55025e04b801e97a70abc5d04bcf89fe167a5e6c4fd23612f2e22e8a070a7613c42aa8a2e9793003c80a4bc39046333251fc02b147d2efe2788c74845f0a341174bb3800e3c6a5d4c45d15712e8e1f58318973b2e741764b6997462da45d49016975b00ac5604ba997520bc40038ad31e452e8e0078b68876b34c41da870e97230a742d54b69818e400a38fc4cd0e3e1272593d15122c21fd433e81a7034a0a740fe849f16d21b2a585c0df14dd2b8e101891894230a741ec49978bc61d82453c6f5146225fa42bc29d16151ade1f68996832b0adc59341298dea284413240c78d6e04a45d680c7032a405c5d98bbf15c60d6c1b08ba322d630244008409172106560ca81290d6e2eb480b8ff9204a159c1ad835f231246bc80d81c313062dec0c291b109e20d040e182f112061d7c17691510dd21bfc66e83d904460a740f7876b114e1f8491d885710b52efe17682f122a200345df8ad317862ba48094bc380123c025dfcad300123c82063c19502521adc0638bb3176b1bd44624bb3896e33443808ffe818f2eb40638ff8975b04a435b8195202e2ecc812856717592ece7fc9017204a0d6c2d6918909a6238c52f40c5805603125d4c367202904a680c8195202e04a480a835b22d640742188ab0825304a480b4b9f95f6406a36ac45b0cf5100e28a86f302a61b5426684031d212e36274875692af255c1764b7b86b645ac69d46b78d6e405c80d835b22d634ec80e4ae396ae40e235bc1950d6e405c5d4834305e224c447680f920391c8e26c81771a611ade35b90188a6f0fa45c8916311ce11444978d4b0a6d1ade80b819516f63fe43918b9f171a1fd4310901b03862b8c21890151336458c44c84510d6d2b8e81783e915c60bc25d1c0df17452e7e63e8b8da03a10c480d9015203e116c8b14b7ba0322dec0ca90171ff21c8c5c68bb3202a40848098271173d2ece37888c4973f0fac5cf8a50971b31f45c64723a02e0654094d01d08621c8c0944b7b96f640625a2c26716892dee0ca87a58c5a22ac27488330f4a2f7a4abc9571a252026420880896db0bb48a88bb4918b0d8444b81c115ee2d620cac195204509de1f48b7a832b065446284b7202e09dc8088ccb14f6401c0048f1900560eb40068fb084ef3fe40ca82771189031e80d81c3018d09de80b902517660d848ed835b23122db437f81c116b2294466b8de312320a94159834104ee088c6f08ddf24952ed60e08de320252ece2b38b19175b1c048104a7b89f229ea462c8c520452dee40986a096d747bc4b64137886204da3c3c3f30f0e072c567c26707dd247648e83e2918b23148014a4183ce0622462ca41159e0d8445d88c51ff12b3e5bd8ff894833fe45ac82ad1632404a391c0090bb11b461338a14832b06543918ff920060a741769151091a406a0cac723032a408c80b8ff9203a1b4456790208da30a7431684b720060bb48a8897316d6405452086d096d71f9c0048b6a975340845abc4d90ea11b4670e86d0832b408c80c901716ae40545c68195172b0bc41f58ae2971f134c2aa8cba96d734a480f48e384ce) (ReplayFast.packedGroup 6 0x19425186190ea2134c26c87911282099c7b08f5d05e20d6c2d588ed129a0ab407c8f628f232f8c251878f1daa009c0248f5c83c31e4405cca9101720194251861903c2436c2b9c12b0b2236dc2fb8aad01b61f920f0c0650946186405c8be30f1e38cc71b857304ce250426981e1112a21320f0c8ed237a0f0c1e084bf03c21302426ccd704e2438c133894109da079c4c489a709bd15ce2b990cb14a222448b0884122a21eba2b9c00d161a3f4a21bc13b157d07862e585a30a5a125c2b940b980ca02e40f0441188ba00ac3a8800315a2167c48283b9082107865488eee82eb00347ea4049886a21340018955086e07b4349869f009209c40f040b980ca05d40118435109a20fc219824709a6070404583310036011413380b882eb07040ba90de97d3117c2aa853a97cf19f437887f518ae1d525f1cbe71ea62a445f14be780ca128c4a2c8570c31208e4118944836b18dc0da4be380ca128c30c8ad990ae42ea56bc45b0a75123622f929c827312348e98138953f1bdc4fec3eb000601bc47784f11b761e8a4f2c02d0dbd04e609c8dc318e91cd641988f3045e03ec1468734881f103c51d48a78a2a229a189c313217527568638dcb1f9d129633e87f50c7a129448b42e988be0ba24e7cd0b1fbd24ce7e9848921c520ae001847521a11ed68e58dca8f2301947ab41b58ef6217c0da87628eab1fd4378867d0f2216e63da85b90fbd12360e18895114212340c346dd826e43aa2f6c63713f916fe01687148947019423bc6150e7a3d5a1cfc00d1fa50c4e5e390dc84fb2754480919e81ff0aac36b4065883e0192053c681014e14d41b7406581fe0194826418d81160fb40e489e5086903fe0c68593162631841cf842b01fe11dc2288065062503fe20f80650946406407f8c6108562c4c228868104fa0c4e56c90cc84fb43ac0ce80a721da1d541898cd50b7e43a4138849121dd03fe07f9018831b128c032841f203103fe06c90bc80cb03fc0a8806501fe2c4c0c6839108ee001482d805f1f7906360c6806581fe01940a8cc6108562c4c2288ad880cb03fc0328005162611dc1c88be280cb054407f80d90b262c4c0328be308e6271a0a8c06501fe31842158593038204ac08b80cd10ba09f452b40ff81fe3fe407f81510bda12dc0ce800512661b722f6c82b02a303fc2f68f1b093224cc8098ad7078a1a040a889cf153d2b5e56b901c82a3054480f48bda02a076c80f45eda02a076c78d901f0933080c63f40658bda12640328be716261144002803f1f711fc602f874a8bdb12640328be7162611441e28f2d1dc2008c16f85ed1b1d126603287f117ce126458947f180ca063607f8681117a411c0c687f097cf03fc0328ff8917b03647fc482b81fe20aa032c8bd16263184228806508562b62032c06517ce22f21c8c59316260cac1c84be7962611dc42b800517c5215e4c0885725412f8e7e8805f217122f603280ff117a12dc0ce80050db922f649980ff202a0024032482b801240522f6cc61162612842c98681089e170c2ff8259091504e60e1871d24ce1b4a032c06501fe3b7c09c806598c210ac589845115b2019209cc0ff027105463f3902082733c6c0118c6281b3164c589868101b217b2032c06502a204e22f6c6f9065606cc2f687bc83674a841958c21023905466308b130942164c0a889cb0b8a113a0a8c4a10bfe113a09cc06501fe405476f80ff02723c6c3408023000601a4340901f204220ac29a901a80cb0544630842b001a1a047aa8eed004606cc032873b21aa434c3f390ce82a303fc0a84587801a42e206cc59325420cac06c811c82a3003480a40ff896e161c0a884a317c6002445e80ff1f712f961f6865897c712dc002858697b329e4542c3eb150922f607e8fbc8b0f22f425185871e592f1615e881e974f41240ed9052917b054407e84a30fe341243e9c00d1f7105462518151208d1eee1788781a37a474c27c87f08e9700147dc415182a2128c82645f187d625e20a8c7d3174e128c07785f10df21a0482783e9039225e4450894902a2346432c81fd053a1b3413280ab0e96414c23e87bb02811d2e45e90508be31f4c5d384a30e9611ec32586f90d020fac3c09057115612445138a1d150a17c23c0c3eb0c9613e41c78c5d144e41542698781051a1cca3a5c7d30946192c3408ee10e960bcc82b88ab00d2289a3e9c7d3174d2ece00490488fa700243e945878d0200a42c34ba7894618547964b7788ca2ae23e9c4a32091161e1f58269057a30da23dc68108f610942148587083111ee23d846d08321f4a3acc7590cb50d5e1d58356964f1a04554c3eb153f25e417844a3953a128a25cc4d30972165a54ec1c107d600841ad4a9990522a62511c0051db524ce34081c107d625e444a88a117662942472c44d108207041f582fd153e09a2452c63d153915962328564891b099c554848c8da30a74368455b8382156c4524393a1e20e4c87447af83822ae41f589328dbf07045e245d38c7a2c9a251c4a30dbe070400481db0c2a2e9c7af44a389461b7c2e988e500121a040068ce303b612dc0ce80ef144600a43d780ed194d288e00180691445239636f80090c72190c0ed81c116ee43dc7af802911c92dde0e08b77174f3d6c1f985311eb92dde0148649174d174e25186df0012209c00181db0d0201a45118535174e))) (q (ReplayFast.packedGroup 6 0x13342da812124ae11fc354877d0ce104860a986f30a2a133451d83f50a8e23a43b586690242306436340f58a2a1bcc0a984cd0b6a103c92b847f0efa27ac07a83830d5e2382207c1530de6145426685b5081d1b5629b86d505560ad486346d5952216fc7a9466d8cda1b5236fc7c116111876218861c8dab111c25484a107c51b46013802b1da90826368851512fe054c32186fb09c61d843d6820923d63a1431946d18a2a25fc321867d1956229c4a88aa08cf725fc37d82c511e6138c3c688f90ec1186e4bf8c7107c517de29e82e08b8f0abc36b45c18fc61d122dfc5ab1ec209c4796451f801a3f82148c6f30a3e133211bc62f0dda0a6414884e9046d14de00785368a9f00347e44537996a1682234c1d7121d0db60ed846883bb18dc0ee423d8fea08f2117c6e906d904be304812e831b008c0c64033845e00ca28fc6f114610d6630f835889ef1bc445244ed8dea27e221ec64508790e161cd838483eb171c0fa404d8b8a0132053c4b7014d13960168bd6898b163c3ee4391898a147a11cc54f182503661c880d8814708e405142c58dea0b1201ac181006908f631e823c86db18bc1b640c98c62032221ec39b0ff90ed63e083b487ef0fd41fb843c88a722043614335855e1d1a097c12f066910f60488579099617044e543698af21392189c6030f850bf6016822d8ad214ea0e2c2ad0b562e84418874507b209bc13583690baa0714405417380ca412a081c03520a501268268035806a012403290dd02e608b40818db71cd613c426987c8845b040c0328619005a00d402486f7158243d20b9c0351011040e17e80358fca00d408180651fa504e614e88a2806b0254002822d006a040c0e1813907da05cc7ef82ad0c36228c3d38fdc82e7040c11686d50cf62d247ed845103fa05ca116c7e5020602540048fd0806b02540028103006a3f52081c1c30272025403280bb10322cb457488a1113e45fc081822d087a0c4c30c443d8b2220cc4994313a3a6002463590cb177e23ca116c22d020704e457488a110d20aac50a82670206079c0e18819165a00d404a8065005a009c30c83131b6e13c4065813b0bee04ac4a18ef8862743bc778894109be2624276809b088d04e609c8313131a012403290bb217e070c1f486d508a6430c8638537086243020b9c67d02e504e60328313087a05fc30c80490272279486e443d806a012403290db0da243a2189cb372172019404a88090da224fa09cc6f702710bf601a804921d108b601a806521b501b60138ef2806b0bf40e1822d006a019403689a90b7e1d4430c84d31dea250413380df81be061a036c2fd038601b442682ab07b10bf611680350092019440485bf0ea218642698ef31282099c87a843109ed08b60368049012a01944ab90dd15d2228400491d31706432a01ac03514d2009c02482fd03da43d201ac8e5038601941f9822d006a2b2c0c28037087900d601c8035156a0efa116c73b08821e62036c98d00920254032831300ba01b471390bf2176070c00490b90dbe009c11646df89f602ec15b844d05be228422d895513a90c4e03283130dbe00b44a2431380da2634024809500ba019486e8e370626215c30c8025045a24fa4c6c957131a02540028fce931b1b444c6405b89f2016a55fc0051fad1b4603286d1005a2f1a368c61913021b44950498d80921f947eb495780ca1f947e948e58092019486e45878b0e3f3a467c00d1fad213604a800916d9202602480950012433a103c98d040d03e607c90d08bdb116c4ab41e18bda222407b404983c202540248db71cd613c426988090f9200244a18db721aa09c45408b0d21ae14647e84809812a01240f08db702fe39ac269800909e21f2485c45a5804e3b6a024c84d03c2025403288cf0092070400490cd07d623947788beb085613dc1df826711ce202442e404983c20254004804907d61d442d284d311ca3bd45f589410856099c27b404981de0124776875109a625041b082671567225c52840498f1e009c02490d0919f436c0e0800921960fac55f8add156521360f08b3d03c22b64467884c97d70704095898900aa079c044843d19ad233e42b8095119e3bac472c02711c9233e42b80051f9e13ec16c88f1119d21360f08095109a07044c08267051a294444a82dd0816136400490d495b307840328ad8967b215c85e49558ba6430a478c4d31679213600490b883c3019430c884d005a078437b89fd12a921360f0895500ca186404a88f1153e31bc0e083eb109a439400287a512660084458484d838226fc4264be3804a3bba478c1e112aa1bdc359c1c107d6008435984d311e214e629c84cc96930fac0e08cd5034a099c1f788a083c3019430c81e10e7a436a59bc0090129255603286190e7a2552568c003120a10cc3af8de5048d21360028fd283c3019430c85bf12aa213403281e1157f438c13881c10469078631681c107d60784559cb4921c91c4e138871292ab019404a893f8012432a426c0650c3202543f2873d21763f4c00490cb09f6213456190e2909b210c14e8ab28fcb001404a479188662dfa251c4fb0b3d078627c82ad233a0bb41af8b9d061a24fc59b40b9840611944ab40958172078404a8f5b07e616947ae4307860e1d8a04ac1e10172019425186190f2202542b98f58812b3b547ac802708660254735479197c6) (q (ReplayFast.packedGroup 6 0x100e269817886a7190c28a815303eb160433d4121813e412c007809f00021bec462908481ff027c07f40f5813e4392000c09f093200040ed90ba8003027c24c81db1eae000424c809f012b076c1cf40018932076c04f904b012a02ec24c81db0c7e027c0fa819d0556000409080f50347145437984cd09a61dc486e412183b64392000c1db03822a040d1800104ce438c0908eee83eb126404f81db01ff003c8424095813e12640ed904b0932076c1a980950a9a00d401481db013e0adc07f88b909e212244799138812b12640ed8353012a1e3c04f80bb0c7e003c2df90a901ea100a04ac0290932076c04f800f215607d404a90a909e2171a25ac09f1ead126628e90c30a3a3d4c28e90470a3a003c25a84990a8d18ce1fa88588a8f18542a390048a3b003c25a83c50a3a2e9c796903d08de1f4a2dfc0290636103a28ec00f096a0e0c28e8f5f221642342a385bf0b8300347ed45bf878a22f42a6c029063627c228fc95b23251476007851d001a3d0c17691510a3d151e2c782a308560f7426984cf099618a41f08c1c8a3f3c1c15587c48a3b003c25a83830a3e1474006854709323f222a3c2a30856163c0a9846f21220bb41ee87e3055e25cc269874909e2132a28ec00d0a3a12646338fb08a3b147432185150de6054c266857509a60db448e451d98c600a428e89292005147e00784b50706147c2a3858f02a644445b290928043072c1f980208a8f424c81282ab099114de2c788328a53153433944b5801e027c25a852920e241747718f332086008c1018b1f001a3efa294c00f013e14a404f8f570a6e027c00790e1013e003424c8fca8a6f027c25a800f0a6e246c7a34537813e438404f83610b42476c0118bdd1dd112d604f904b001e027c25a8529a12a446c7b48203013e31fc84a4521856a24a225ac4b5097b027c1cf44b58062003c1c1809f096a3d1c6c28d831f2a0aac2d58ba10b420f6418d8317005e06fc60744b5801e027c842847fa1c211be1558928881f21c46d243f780523d5a04ac2b711720254854909511e633648534383801e107c04f904b012a4212175ccaf05d6054a019c735006507d60078643001a03d40fa4339855a06ce1ec8d550b55032637684e90191027e54884bd152202ec1fb809f0b4200b478d85911b6e143c0d9409f87ee027c29b819d080a0ce41b2c38304750ce61fb80bb013e101431f8339013e0d941fbca91013e14dc1ad916b07ee103c15583d903923d6a207cf6f1a763db21fbc62f19463d4a104c0170ee608221eac6f70cfa0e340fa404b8332012c0cd43838ee60f521b2c537033a08ee37d82d30512120c006823a867332bc0a9877305d7100c14484830222487a174c2d30df60a24241823b84c20ddc17083a315460ccc42e853c8207273c7ed40f182ee0f02063c199182e066a05ec28f24ed027e29b80bd006a3cb404f80bd0a6e00d43e9409f8a6e101405e80c702fe0d4c09e802b085e4804148809f0205031e0158537013e02f401a86f7080a031c321851501e200341a9823b1f763f0c2b7845f04062a4c4ae8a82847710140788353005600d409e842f24020a4411d9062852300ac22f8c76847710140788353006a0ba482940c78a6e027c05e803500561bdc063823b1f8a41f45f49158847700d4823802b055a08ea063c537013e02f401a802b018e0ad411dca9320a5031e83280c720f9027e05e8537013e00d47964207844a0d9419c82eb040d027e05e800d0a6e00d404f8fb903ea00d456988a120ae413c15a8d1883eb18fc63e86f70a2a1c7c148409f817a18fc0068c7d0a6e027c11d863f18fa14540a9840f12fe11bc27181f4847710140bf83530e4e00d437b819d18720c347dc802b0cd609e423a82b520f5027e05e802b0a6e003401a86f7070614dc05e8405006a1bdc1fb84f10a0a143c29483530cfa18fc290857308fe024422483f50db212d4362823b013d14a6015866b01fe11d483043f7805600d437b84051b6e0d4c335847520a10f5628a81530c86100c2c2867a871323bc30d40bd95223cb405e86fb118a14da0e6cafb21f502f605e8a6d03990e0e5608fc0839b07345488f52839b2a447968537001a07345b28f14839b246c29b412189d22502063c203163d02f629b80bd0c4e18fc3218639018e2a447ba8f6d1eee3cbc7b98f710ede070c29484f1099a134c0e640c7817a190c31c863f0a6e2a44063836102423cfc79d8f3d1e820ab42e04121a3b6225c29b81c3030e09c46f18fac818f3e8c79b8b871f4102f605e800d15223c1a05ec5370daa145437980c7017a04841c1829d0ece1db45488f6d1ee23dbc797835b03861b3c52143838a6e2a447b68b711e5d048605e80c70daa14dc15581210a6e0d841ec91db0382346479b412185561bcc1c140bd818e1b543798515017614dc0ce86330c56048414e82ab0ece1dac1e483890d6a28ec1ea80bc8243031c29b8121217e0f640e1904682432a442df40c78daa1bcc28a8537018e0aac5488f6f1e5e36ec39840c78daa14dc09080c707ee2d6479743f78daa048406386f30a6e00ac5498ac12241031e37980bb0a6e0e0c2d0819d080a009c01680c70a2a1bcc0a984cd0cda134c2c283f71476249c76b8ed915aa3b4a1c1c02b15a62a4c45c8ac1227e320483c41218a6e02ec0ce80f58de603d4315851502a6) (ReplayFast.packedGroup 6 0xbb48c99251061a0c6c7fc858f00ce28ba281c3eb09eb0bb48b083cf1b8603c219acfb920ae13fc19a44c994ee108a262ccbb164220e225ec58f099e134429f85250bce284a25ac58f02562e2408b89db01b61064262449989a61554598447f82d64152140c28113f50b7e23282de87bf0f7c82943f587f629ca1efd04d06da3ee41eac3eb16990db65ed846506d90e7e30089ca87230fac1c343898a3228ba1c0c3910a4a17ac08b436f89be01dc5e0436d800a3cb20a6c08b029a11321b2c0271dc10d4e0ee8422867b119470542a38df6350c271827f0169039e07382a320ce0cc634a8ba68227001408942a381ce412c81e82a305e2474c1988b4120ad0cc6827836123b60d6c495867f0c7a20041f4893c85d70bc48de84fb007e13d426142a38546411a15ec67f1052183c523885885470a8c82742b590b2138c40142a3a09a19fc37d8801057a0bc48e988ed0d1909362328029103d08ee56d874a81cf40f4827905301ce4122104c5d11a3105c61f580f081cf07241f6853120a101be1f6806e803708241e2823b001200345b281c1006a006c7d78ff50056206200dc75109aa07042b3835b16b20bc41af8919107e462415382ab053e46f44898a5119ae46c4136824d0446216c6a785d50a0624844398aab01ce05c400d42798ace00ac1d6423b801e0824004800d196a42440d18fc8810715a40414225804e1682104c001209a000487580010412421c112800104762934778423b800210c40048c99066223c412342258002413420286190412000401684050496421c5f08035038243bc19e90f3010a000c20d856d063626548bf879d176e326c3db87bf03be2d148784209833a00044cc41f58fc613f43ed41a3855e13f420d82b1110505fe007900282bf10bc480875e82a7414401a9104824f070c57e41219176362a08ecce1148a3f3208cc2250ccd0006004800081bb43940138efa817f009c77340a7998a106a04fc1ed207902560e4891880cf30ec08e40018002027c04a806703b6029a000c00f013e019c11d800080cf00340338f5300ce048408c80dd1e0e025405f8f650a3e3d0a090c12100ce046478d412180ce3d4c03380dd02420c6c0938f15233a3c12093c31b01de2f4c28f8f4e8243019c04f8f6481bb019c0ce80dc80cf049c033800d0241049e0078067001a32447e4412182323eca033c09f012a02ec08c812100ce1bcc28a864302a613342ba84d306da28ec739885907ea1c5c80d40678176046409086430a2a1bcc0af809503b6027c0078219010a000409e8153099a15d42c084d306da28ec739812710b210941fa84b10c42019c390871114d6015447980af0ec2012c1cd880480cf2d1c5b0806714b9057e5dc815f07021daa090c0bb02320484811809f001e04848638029012a076c15b88a1212215345ee9140824302540ed800f0176046409090030a42407a090c00f0176046404f809503b600a415b88a10242420413d8cb682430abc2df83532125046604a858f054604645f884cb08e61bf208cc09512720a8c2c780010a0a143c20c89cb0b8a181c31484cf01ff02bc06340f580463b7a04fc09f012902fe28a8a8a813f027c05f40f380463b9a05fc1db096e0dba04fc0950d0200041ef8950812b12d425e8001012a18bc16980ff0002025404f8a212175025604f839f01e618fc05d80bf012a000408c82eb01e9046604a80ff013e439485d82ab034503ce07f819d017e00041b2809f01fe0254872847f222e09ec3798515099a134c53840bf812a000404f80bf01e60f540068fec81e7027c05f80ff001a3f9c7f48fe50406293a05fc0950002027c05f820921c902fe04a8001013e02fc04a809f01e6190c87240f3813e03fc37b809506c2476c08c829d0556447488d911704f6446428a876b0fc203ca08cd1a521c1025607f819d00021ce4090823b013e046404a809f023218fc090817f202e31f407f82b5033a1ce4006872718720c3413c41cd851e0232090c09f073e027c07f8001039a027c09041cd8c62328c85d4121a1ba42ec4e690e2823303fc04f800d1fa60ad449490e0817f0f548724001817e3cb40008af5017e03760078f42817f04840e680bf01ba163c0a9905681bb000409081cd093202fc82b815300ca15d482b8ff90c8614541b6866b071102fe1e280010242076c06e81cd093204643e980650e72151c05f8ba682330734090849900ca4162053c6430a2a054c05381f481bb1bec06e811913b6163c8ac8166817f0ad40ce86fb04061f8c8d285bb113a13c48f7883912fe15543cf830d04c602b410c8aaf017e2d4224cc0010242073400782f111da18547fb858f054632ec2158c6c839b000437d88c503990e0e30a902286a74094264910a839b000409081cd06a6029c31c800d03b61bec2c782a31272003c65d88390a0a143c4e580c314ee02bc40683030f06098419282e0814f029c31c851502a625fc2ba836d147639cc3194353801e319c80141cd800204841c184990a9e0d4c2c7815303990d4e0ed8353221243ec32490228a9f12640078383024200042a7858f02a642422a7d0912006190c28a81530cd615d4477836d0c3512660008121001e1264007854f119e2bec00045479a4a27bc3ff449983b612642908afb21ed14762c7892489330d8433590030b1e0a8c65d84898856))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5a098c0f902fa2a4487190db033a04c20bec02101f205f4050826987d630749598451085645720bec0f902fa06747ac81311ec105f60be80f9033a04c411ac3eb046a2aa2127ca61121d08d633f838721d904c61f58271046a1f6c26c8ac3071e115c0e588ef11d613cc45d893716ba04c4640417da1de05f407c802107d60e1c883867f049e2ac421587b8849f239c4759161235e2b7c27d824d80163f720a8c02102a203e210ec02314f907ae15a860e8043008480980210c2a3d4a0c7c66b07bd0286314850280830fac47d88ef12e900860108f1b004203e40208f570bb210d48b583eb183e3d72020c0f901420104086c6ed0a0501060108040814303e40108041078a3d8413883eb021a3d9418d87b7043a2a9438988b3117222c44138f5b03ce2104476918901da1e8c1df818709a610ac0de805701120ffc00e80a101c60d5c45b410d821a3b545478f5c821b163434080ed0c2e300c21486fd123d01067ac80fd1221008607c80210c320104086818e83d3297c86e418f81f2008430c856f11de063c20883eb183e43aa0c7c61921b603f408fc00b1fa5010607c80210c3201042b78029031e2a7c08f418f8052438c22e83de823f00a413882dd037a19bc45c8c81053a1edc44a90e714de43f431d81bb001607f434c8fe080fb002c7ed404181f2008430c866f117215bc4778029078a05bc020827116ba320434f82dd062a0c3c11582e50fb6436c71f83eb24da2d3c60f86aa80830104871402180fa008407c818f023e19fc127901d20361e9c412418f80fa008407c9021023e002c7d98019204607540c780f510520ad20c7c01904e2376c1e2816f150e1b9434f841b086a09a480e82a1055207ac0f4868b126e45ac45f870b09b62a3208fc3eb070e407a03ec0f9004201f4086c6ed005227f203ec56f005209a421583b711f62ddc20d887910ce19bc45c8895001604341388c8114de061c0c487b7053a06f40f390fd221618ec33f818f0376109403e8056821b107c7ee910f220e145408687ad2219041e320867f0c5500860109019004203e41f5800b1f6613ec5619021070e407c33f81072046124480e88252035041e16c84d309f621945a0402181f2002c010807b80523f541f58269027a093421590ed0cfe109c212855508a2041c4fa811f00f63bc2010c00b0ade23ec01484350fba1f1407e83eb168209347ef8fdb0cfe00842488fd68fbb15bc47787db89b21e8a0bed10102fa3be23e2c0fd1fb91f0e7eb86ad1fc103e607c88748f5b15540ea437b822e0dec30d40f9801e03e485c478d89a61bcc143478394ae2cbc4a040f9801e03e47aa408f934a1e748fa808e8d7b1bb4274828681f3003c07c85f99522432a1bac189030e079c0de87c509bd03e63c680f9001e1bb427488330aaa163c0058287023e40540838fd081f31e343c1800f01f24364866800b1fa21eb435e86250c52405409587c302563f4435c90d70bf20c3408d8bc10b1224341ba45f984a617e445881e70042262426f90cf0886349c3e2c3ff01ed1eb67e886bd202a04ac3dc842b0f5a1f0e133921f07560e8c0fb890e8f5b1ae44c590d70922433a35cc2af09fa1ae48a34667855e199a3cfc11713b6272a3c6c00f0f061e3480a812b001612ec487879983ee20f459944bb875612ea3c6c0f9001e2eec014821d21a91e0e00787491dd900de1f9884511da007c01b8b348efb13f45cb474980461682344c1cb07e60bc41b0835b11da225c49586888e6325042a5885c8d0f10cc2188ee481f303e400790b881f303e443a461380463bc2127c63b0c2503e60078731049e3d548668eed00163f4407e9015025603e486581a38b262c4c08b85ef139503e60058fd100562b4c21a8003034622e44a9897122d6245486b86450de21a1c86a802101f2433a127c00f0e623d548668023089a000c4208b07219e1d2486586810d5a093a3a4c023085e213c51490d08773134c05b80b5023e038c02283b900391cc63988745800215da398c7310dee0004415473b80021cd60058fd08e630004393c02b1ea91c7e00090488e0b116c55e46fd8c8231f236ac17716691b3e4a48d868d8f20b43a446b595ca4372037c06f21ed1abe56190548d531b3c347406388b6018a351c06720b51a765a091088d3713e43c285ab0e0a2e7234bc3eb178a09a2346c33306a30d4490f467b805a2f8a33acba321c919b62158669966a433a333c4fd0e8d19267758027217518ce8628ac31f9d186e197834d1665181e03390488bdb072c57f45eb8d460bb22eec4fb06be00fc8d787ec8a5314a433a45d18ba230bc6198697110d17460fe88870d3a1a6c67742fd88be0bf221bc4fd014e10dc1d645c78cd617722ddc56d15ad153e2c7860e89eb163c60e92b31806122c2ff89db2561101e20384f48a9b080c2f6454789b22caa29fc45b05e2240c466451f85e621ac5444515855e2c6a024c0492089143e30486010b290536011814c89eb280c21b8b2480cf019c829441787d213d21efc8fb120a23bc20b406787be019c1b6c6f70a05019e1ef836d00ce141637d850280cf3ee482c904700ce3cb4232892320ae1414825802b17951416232892320ae281c17884f110f628bc2aa858f1ff2043618d810c80cf411c7dc8007207a019c825845b1246415c19ac6f30a05019e7dc82ab066a) (q (ReplayFast.packedGroup 6 0x2c0a037c03b080e00ec0348ba30ac501a601d8f59007605f401d803f801e433201dc03b00d200fc00c806f014e1364076807d00163f7c168810504ce1e8c47589370e1e1f047ec40ed89f219fc2e740a78cfe1904126813f00163f643448fd680fb002c7f0406f80760bac01f403b807e076c7aa8069007e076c39a867f03b6006403782d1020a00ec133847900fa008c776849109b2236c13c90ce80fb000c212406f83b6435c0ed867f0c82115c80a806f00463bb403e90d509b2151453c842b124d01f609f90d10d12433a037c003075a2bac477855521aa109c09f866c80d300fc33f864100322724655800b00d201bc00c80d91e363d8c7838af11eb61ab47b080ed104e2baa037c9c90cfe002c06c878f00de3ecc7ef866b09f223ec48a81ab17361f0c7ee406f81b213ec0378af10b9e0ad2037c66b06ea23ec48a8b830dc243ec356910c80d3076c7aa81db01b227240058041a1ae40547e88029027a13f45758461014d00fe02081a9003200fc034864500160b44082812904ce3c1c56183df0ef63d82034c2051ec500fe0d48019007e002c1c88fdb15862644883403f835201a401f807c80d306a401f8a0709f20f2a01fc03f1746442201fc465007d01060d48019081e0b440828267001601041ef8f070d5a2b0c7b0404180161a0406c80691f6619ac02040698d02036427d848f0cd600a403482df00de1ab4883448f95862644810440f8352103c48886810bb9103e00c80d9072244241ba901e8353006420782a905a2191424781290eda003c86c81a90923264486a41a9801e0b4437a8265061a041413384d903521c34278896d194a47bc3f089c521a1123e168810504ce003c32280d90d0232c423cd015005219ac212ca8700d22eaa207c2a9084a003c00c8735081e003c86984fd21b21d6c3a384619536435222bc4fd00521b5c4038aeb053a15ac00788432255109621280188873003c39a442581b216840148bc8881f003c86b440780163f521efcf5b1e0e13ec57243cb80163f7a037c2df00dd0ede5a98f0e86eb1a0433582f28553003c7aa41678bca059a13cc01914c2243c0fb834f06aa097210ed0d921ae432c13c8fd083ab008c77640f9801e17e2035c6152029006600c904700323cb400c81d500d603e410e904a83ab03e400c80670cfe01ac13480f9003201ac1548ff900ce1bcc083856f03aa0f7c10542a986ea00640058ff9190e00a41548fc7081e41fa154d0570b7e3ee2035c01900d60aa407c406b81f200641ba83cb00d641321bdd0591ff228742e3406b8572019c33f806b09221aba035c0670cfe0dec82b83b7080e147c157830d00d610da1e5c0f900320f2a20dc7cf08a229e21e5d04d0572019c33f8af1209d0dee05d837a876f123c179437581f200641db83cb06e90f7e47788fb14090f2e20f83b781f200641db83cb079f1d4c82543cba09a1ab403383cf18c20f2c215905709f21cdc82a43cf9ff203f415c43cb8b2619f445585090b8609621dbc3b701f20064154c3cb055216821e5c41120950ede07c8019076e2c4c63084510856458c82743b7803203e47fc856f11f60ae48268b83209d0dee82c904d1ff23ee418d89dc86eb1bdc115904a86c70dec556435789f626f21a9d0e121ca0cf486d433b8f8228ca18ec6810cc6109c214847908310c567af8f570d6e3d6a187c4fb09f23fb2172c02920250ad681086ad20350aa601590da83d3438c0f490e4854300a480c424f8b42008c775401d904e3c6a00cc019003a3d4a0a8cc532179007607c8753003242ec00e806101f1007600c80f917b6119486140198032007407c802186ce3d7200cc01902a2007407c80211eae01847af4021803a008407780f9078a05bc7ac8d7706b60fac17885a122d60efc92e91d30b5213547ae8ab9129e10e4230882f0bf908ae22e802b0b3e4ab429d401d803200740a8c10d01f104c63bd86ed0e5a29543e840e39272041a059ca2b11f9007607c87530039007e0d790ea803b03e400c80210262054486d85a1003e4374115811f07d6008c77784fb05b2134c52f812b04ce02cc1ba80e3003a2242115d0e5040b0fac43e418780463bba0a8c01901f20544030c67f1551007e17891d3108a007a00ed16110820f2c030801c82a316840a8817d872243b20a8c15102fa191437482f123a623b40c3845107d62ac41e7842b09e20d4a0c3c77b0c5a1ba41e883cd09e20f940ee8ab7099105f617891d3108a007c5bb90f682a30bc48e9815116ee44220a8c33d0d3904c607c801902a2436c2d082f123a6211400f90dd02621f9c870413188ca00fc08f401f83960fb400f80610799006600c817d004203e47b08f5704e203bc1e2835b0b3a16ac8c48363053a06240c381e704560cec1728131040a2c2c2d08f5f1eb6093c368420584e216ac1ad9189030e0b942ce8189067608ac1b182ed22c20d0c4ac83c5033a116c0b78d771eca2aac4248b0b130e22b45e183cd040a14b435287050eee1e4c50d41318f1e0c740b78d7711a1006607c80190262087622e802b00060f7a00cc021026205f407c82a104e20aa410e80231dde0fac095800b097626147e981e700321f643c690e4843b09c4543869f0dca079c14e90e121ba298486f821d121e3bba154c39101f10a860be90e2826304c47ac8131122204c407c817d081a) (ReplayFast.packedGroup 6 0x32c400f40c78c6a19f431780c70822017c65883de882318bc20890e308420ce48864421817a18bc88082f30e36028c81089170db6050a208c62f0496136444784110ea24392208c62f05e61fd431a867d017a0dd405189170d961b6c2288143248a488c35f42f38fea1bc433e8d6517ce066a063c6350cfa18bc0638cb101ca0bcc88640e589b22f62063c0c721c63d8422e802b09364402063c62f09b2223c06390e508223d8a063c6350cfa1fd40638a850d95031e0ce89e30eaa028e05e862f06f203940518a3d032d02e606380b90c5e0f2a063c0b90c5e031c10f43df800a3f7c179c12105e5087e1b08ca3024200147ef40c78c5e18dc65880c703670f7c86d40c78c5e328c0d9829d018e00147ee40c785e218bc31b8cb10de202f426c875b09e21d9c3b5876d0fee251c133819b07ae031c90f821f056d02e631780b90d0222ac054c353079e02a4207c3391ec50d4e340859318c22c4c601848b0bde17fc95840a9870602a4883835322110e0e19c90f08153080c23280a907050d4e26c888e817318bc05c835308160ce4203cf632212440c015899286a70bb41e7916106a63d5a05cc6370172101c205ca911ea9101e31b862f080e441c2a68f60880f0d0c1788901080e2b4c7af8f5d09b2102c4c944078dba3d621fbc0bd0c5e0f5c0be43df86ce43aa05cd0cb0c5e3d5c05c90e0879f0ce486b43cb99462db21e0cf5721c229d486e42ef85de10341e042efa1ba0bbc7e943c19fb61adc7eb43ad83e20f5c0a1839782ae2f021bdc1870b4106860d090de845b3d5c7af8f1b0bb2116c116418da1ba0634777437587320a5407241a5834e069414e81fd07150cc686e90e51a063f4a195cca31fa10c4e016904a85fb292c29242ef83920fb459f42df8d861b2c255848485bb009438a42b9a3aa476215ac0051ead0aa60028fd485233bdc1018ed48503098468b826284f33f846e59110843f00140c3421d8cf6139480b41878da2061c7ab421b85120c9407241dd800a3d920ecca1104b906e60048042836b43ec09090be8353067413d842083434374865856521c1063e85d81db218505f6234819682e7009c0dc411d8496047209fc0010c9903d637481dc803b03d400e413d80021312072c0bd01c9006e0c0801a81eb00a407a4129805a0fda026c4ad009902f60ec80bc8077060401d40f9800e0062071c63508a501be17787748087010c79640498bfe0c4a021c0e300860124824806f0252414c032904b00ca03e422f82fd0c321134217853b10aa24042aa8291091a04ec949868680df01bc094813d027e412c823805f0fa504fe421829d1252414a09ec12920b2159c10d412983b604a208fc00d0256217417d921e80df047c032904b00de28743a8411f823e04a607c85a0823f4154024811f00de412426c82f1001a2e9c7dc852106f6415c3218106823f312c2d0410791da46f41e183c1097e10ac1f284f1124e0f8a024c06f209a006481e841102e60122076c6350dd61fd43bd81b50ec6114411e40498092412c033867f0f76415a024c04901da019c37f8d390cfe08cc513404980de00640838049003240f42088173020f01bc82680ed00de019c33f8a1d17b103e6015904a81db412c22e802b0efe4162071c06f209902ae1f689ba80df0004824801900de0f3c032903c80df0cd42828043208e416482b82ad00de18a43a9904b152e09a47fc406f80ce03e4825867f152e3fe411089390c55010e00c903c807f19fc28e401980763cb401f803b209a006401d871e803300ec15c803b00ce01bc00c80ed0df602ac071904b0cfe107c82b8ff9005219ac22688fb24a2010a071c0ab00ce1904202802b020e2da2055c6fb00ce038c82b8bcf2095010e32081a11636114414e82650156010c5128332820f11740c740ed807600fc826406f80763cb407680190076019c01f904d00de0f3a07cc1af20a100fe01d8f2d007e00ec07682b90946412a076c03b10e900fe01d82b901da00fc33f8641007600643578af1027e413a076c03b066200fe01d806710e900ee00c803f0076029e37d850300fb00047aa403f803200ec37d8503007d01be16883971392087c5d886fb01c6041c1998a37042232948a48665134101a600090ca807f2a4401f404180023f4201fc03b0e7600ec00090cb007e02ec034803b00020064037858f21ae010465d406f8002435c80a8bb1043e0b440148267072e0b7419981bd06f2268201fc0190076000486580010e7202ec01f858f19762764269865f084501a63a2803a80832ec446c80af139500fe000806a807701047ac803f008200ec00fc01f21b500fe01f804180d20104488406980de1034034406f80820aa2034c04100763d5a020c0690082128c00581af1fb1010601d800b1fa600ec020806900fa006416886f504ca0c34082826709f6029c03789dd0d6a18645618a61064a0a0487140a789f6281c870407d808200ec872407b801e432a037d0e713924392020c04109f2167c020803b023e1ce433a40418076010403784388083002c020800f1fa1010600c803b001e0104950832b053a432c0158436808300640058739001e0102037c0bb0e72003c10e406981f200ee01d8f59003200ec03485630cfe01bc87882d1020a099c1f5807d21d243ac530898f107a3bc44879019080e02ec03d407d8e9e))) (q (ReplayFast.packedGroup 6 0x42ec85f90b90d0200145788fce83af071400f90bb217200140eb8632838b007c10f86310c5e3d4c86090bf217205441f4856518ba430c27c90c70392071210fc01f043e3d4c85d90c1217e42e41f4856521860ecc86384f91afa1f2c8628eeb0dd60a643f5831c843f007c7a990bb21721a0445590c709f2281c86187e7071e43120ebc821038e0a640eb41a7a43e069c0de819303e226cc6804101851213b200fc01f043e04040048c990b41087e00f8101043e002486d800d05de3d6415085a0847b1a0429a421f803e002408085a10c263d6208ec43108663bd2080c01f023a087c0048405078a16842ec802b025600347ae890b009210c415589c7020215547ad8b7f017a3d8414c921e843f007c08e84050479047600f811d043e017c004827305de0ae42d042ef88c618042c989c685733c1c0148fb284e7017c00482730b4105b60e483f307dd047600f821f023a3f4c15590dd167605b43b842558012061a08ec62f04aa1a045aa853500be3f7c08e8fdc84ab095431c80bd00120ae44ef82ef0252405c095921f04ce0a648a388b9020e13647f586b9226d0bbe4ef80bd056e1b94450826724ee487c0de812b1bc6405c07e8fec8573002431c80bd0de21684094901702560fdc194811b022a487c3fb857f0b16308414c876b07c204fc1a242558c5e08f40048b5503b6017c12a82739a0e3c1a12ac2b71142040e0818f06847b00241bd421f801a007a0cbc3d7032d07f687d8f6314ea44220dac433036907163788136836b009c5158434834349f4054419f857226ba054c6f10c7a24d2025c4d90e2d007e054804b0c62007c1e781c7037a20840f382990dd6433c86882ed068624bc498819f0d9a237448b81fd1231067e34786570f7e1db458e40a98096007c054413787d218f43fa8137053a127c3b184f10eda25f463a4137834e228c44c84f112561d62054c1c7037a0a64318824b05da0d841788ca3026e174c05481b4826f246409b90f704062afc7ad413785e202a61f483ee8097007c02580a921ae02e686789cd21a902a600f804b015219f409b801f009602a434a82ed22c21e3c0b780b921e243a40e290ee817302e487d910d220643941f4819e826f0bb41c982ed22c2039405cc2ad01710396072910c817306ac34d90f88153007c02580a9043e188455481a08153007c0258343120204dc11680a8809702e4025823d000a433402f8fd0847b007c05c821586b645ac86890cb024710c433440b98096007c176836122a222ec10a85d30172048c002914b053a13dc3bc849f0e5202d4049827309dd02e605c82f2842b2c9c0d0c1a1000a0bba0d0d0ed21b61adc874404b8096007c125819d047a09543fa83b305ae068441485fb1532245c10a86e685af3bb486a90d10a8e433212ac04b003e0bb48a890cf21a629d47aa423d8096031a10ac86d13cd06864f18755115e0de409582e70be608520a5c7f50de2129436589f7090a179c3b0404b8296012c30f86f1003e092c176836122a222ec0d087f50ba606f4091914b053a13dc3bc8ae103260f241cd8be710ba16ba0d0c04b034208b63108aa88343007c1a18901026d067e26c83ba826f0c540d0845d026e200487a414b803e012c1bd82f102960d4c00e82b682971fd430f86f105da0d848a885d3117606f4091914b053a13dc570819307560e8c0fc4123837a07f40cf8917094a451c5ad8c2c80972c9c378801f06f6012c31e87f505e60c3409188b30ba606f40cc8197051e0f5c1bb8ae08247094c12a8267053a06641838ae081730bb41b085d3117606f453f819880970dec378801f06c222ec02581bd0332065c133828f07ae1fdc0918d650c4a2e44570404b803e012c1bd40a38b721ef2025c3d9053a0d8445d819d0366028c09580b9061a094c13381990096250405880e9243902e61af91af17822ab42aa85710986134c2788a5707921d043b240a385da454411691d907821cf480f401f8172007c0e38299104218bc05181d702960f3a0ebc6eb0d02338c32e87330e5e13ac23d842c8297071c0de823c8173007c0e382990dd618bc05180b90d021f9c671865d0e66134c1e7814b111e0e0a0a5d10907223d8a05cc01f014618bc05c83ce818f102c86540a3838e075c14c86eb017a18bc31b8a5f0ef6028c275849d0faa1fd4046876305ae0e9c614814a8173007c0e381bd0172031c11ec1b301db03b41f58adc81db440c1b390e4818f18d433e86eb033a1fd43bd80ed10be1d8c0fe8a4b047a129424240b9803e071c0eb81bd053202f431780a316c6101c87240a38dd618dc52f877b09d61f5404687f710be1d8c1a583f4803f02f431780b90cfa18d4063801f008e11f40a0862b0af61ea452c86cb0db61b64109844f011a0f5c61e401f8172007c051862f079d028e05e862f05e6028c48b86db0286097a063c01f219a02e431a862f018e32c400f867d0c5e435486b811d89b204845fa40c7803e02e4317824b079e18d433e80bd0c5e1fd417983750146245c25286cb0db612140a185e72446127a00fc0b90c6a19f405e862f033a031c00f81b3008e11f40a08cb10c5600142db8a590f52047436c86cb06fe113c10983d6803f02e40638f5907be43c400f82ad017a18bc1bf84110c260a841eb83290e31104633e8696803f02e4063801f1eb10f7e7ac86350c5e) (q (ReplayFast.packedGroup 6 0x5c00f8061221e4364081c4d902e101860ce8011002e0a2465c81030d2a018486a8f5509b21c5c2e390cf117a270410d81bd03b1040e0818f5521a624a4571829d11a5040e00b810307223d841c78f628207441c1c79108817302e485e80030206002405c81db21da3d642378174820702e485e80b9000643340818f59000a3f5426e8aa8820702e48668235000502e605c81c7037a0a643188003024205447e782f112322de48638d3904f63d4c0048103217105460e381bd053210140028f5305e22b8c1f7818f07d642e2090c00302a20d84178805f053218c400f816d02423f5c1178fde82a30bc400681c7037a0a64318801f07de05b41f590cf045e0f3a081c3eb07dd0406133816c817302e40a8801f21920d7c178871701e246bc85f83eb0ff642e480980090c723d4c083824e81db0e941d1829503e62c8a05cc0ed0006017c17888ed01723f746828fd6817303b417888ed0006007c002800d0202136405c837321f902e6001800501da003408087010aae1d6c38085cb06be24dc26c87c705e223b402f8a5b01e21f6c1e184970a5a02e442540ed81da000c52d862f03fe017c00f81031fc23f7438085550ad609ac7d941038c5e017c002800d06be0d841788937024223b408087010eb6172c26c87c7110a0f0c24b852d0b460fac425410185e2474c7b090d515522ddc33f910681db007c001805f05e2040407687010aae0d7c8d78b9b0b9624dc26c87c711da0d848ed84d90006017c52d88850786125c29687db05ae212c0ed80090e721684081800d03aa3d52080cefd1fc21eac0ee40ed9df23f743d580051ec1000e001801701da000c85e8631034d03b600f800310420404076835f235e071c11f8299033a057c0f1885d016a134c1a4864682bf0bc40b690dc81db007c0018299045e071c0de80ed2176432486390c102e60d9c2c340ed803e000c14c822f038e06f4318815f01da0f3c00485a10056103a0afc33921c904060af8101000620840f38299036a3bc20d9cca31db5057e00181010366159c0e28eeb004e057a0e2c1010006071c0de85a1004e09540c38eed07d62cfc51141b39042079c14c801f036a3bf2080ceef000618c407282f10f560ad2025c2890c460984095885d01a62a8c90f4003800618bc02590db21d62dec874404b8c5e012c00f818105e223b4080910f16fa30042b389a9040104063808567220a34ec87e404ba1c6012c86e400384de0a240808199033606f40f381b30006436c877861d21d5000e00185670e0244340b98a7b1fba003486a400380060a2487190e521be13645bc87c106b60bc47e9892d237a1c243fd876f202e437410d81c5072e0fda137c26f217a069e6518fd5001a069a137c1b304e609ba100c2012202435421880091ec200ac291420189b228b426090d1122a00241008f5c84e7159c52d827302a215c2139c2f1237a0d0c480835b22d60d842b3857119461c048d884d71ca6440421888cd077e04841e3426f8366000c0ff90e32176136400f90df16be15c480b855504d506ce00f90f30366439a135c12b0e4a2ab20ffc29503e6066a0e2c94110ba04ac05e83d702b6487c07584ef0b6a045a001c01f000618bc0e28ef121b629a487441c5838a04740598ef51df23bf42b38a2c8167009c461910f0a8e4412001c0030512066c0f380b31de206d486d40b380060a240cc81bd0202007c0e280b303fe3bf477d81731db507fe219802703fe159c5bf910d02e63f720ffd10f1fc22bac88840b3838a000c080801f01663bf477d8a7b001a3bb2059c2890336079c219802703fe159c059875e83ff007c0d9d10f0e4644120b9c7b5179905362b381728007000c862801f219242ec50090bc800706cc00f827314b6000c778822521b5000e00f8b5709b2439c7778e37219609543308003048e437448a88ef087610fc31c8b9b0982221427885cb07ca14b400680090bfa0f8c7e98f5708a21aec4f8814d04d609bc18b81ff155506ce00f81b304e7443c87790e31df210cc4e141b3835206cc65182a8836713640d48751000a2b0c7e941a9830e1c52063c9b3243d01a668c816d1141007e00f841f00d2007c1448c31053a0b4c31782ed22a206a468c81b280d3031c00f800103520bc4476862f00d2048e09190d083f3009c56841b38002433a051c7f9014506a61b6801e81cb42ec6518fd2818f007c000836d21720f2c063401f803e039437c828904c20a7450b862f21d235c4317816d21d1069e0d990cc803f039400f90bc81cb03940d380090351071686f90e30a8e3bba0d4c289142e18bc4c082f102da406c08482b6834f039400f80091ea60bb417881c522a2069c31781db035107161b082f1034e2d54863800d0e9a3f3a0d3cad3217503960e286f90512285c130829d01ca18bc00b90d5219e13643b840e5838a285c31782891302039439e8b9e81cb071450b862f0c423a14193828913021be41308a0f04e60a2414e83d9037a064c176915105e2005c00281a707ae0b14198878101c9069e14e853d034e07e2139c1c5142e18bc3108e85064e0a244c086f904c20a7414483d9037a064c2d0801d00620f5c13982c3025200a42ee8f0684e7406c76f8a5307ae0b0c7d9421f82b62f020e2c1c5003e42e400f81d786ce43020e2c01f038a075c317821e83af071400f81d7043f) (ReplayFast.packedGroup 6 0x69e1f58387000a3d0a0cec19d0de6140c841419da106421c1ea8fc881fb400c07e8fc8826313a431687a50261057e26c815e82fb200420486a0827317c40be413786b646240b94121976a1bd4001819d026e04840734137834e04dc0019049036618f437a81a90fea0fac5ab90550ef604e442f87631f7213c452482d90ca6134c52b8ff88353000c82c856707d6280456d81a88367000c1b285a0826f069c00186f5209e41240e481b3026e41620d9c00307da010c2b3823a835311fc7dc41218c96010c8258121041605020d3c003209a1bd40018503209104d623e820f0d8902de4a080b7026a0cca0d2c1c107d6335c44d889109a6458429c419f825612d42c7879e831f04ac00286bc831b04ac5628a63031a09fc9128260831b487c0468267148233f20bec8a1112a0704579417780ee026c51c811682eb07041f58acf14a105ce0e18af716e105460fb883d069e098a087c56702a103fe316812080ff0b14379858f01fe2b140958839155a236404681170a0e026403f80810832043a022c67f008904e63bd86370dd614343fa849d095e1d8c27881bd027105c6291849902f105b62b38790804b3bb4012901482d344c489788352259028e37c83270cfa028a0afc1790bae15c20a8c56b202d036e08b879701b61fba097d0e321ce048c86f4129804e2cac5c78794824b11c4080406180c22362091c7c102d20d6a090c67f1b7104061078249010d03fe37d82cd064a099207acb931df103c62d28fd281cb3e8c0028ff281bb146437680f509a101a60bb894e803f0fac19040038006007c16982890c5e30c414e8001172a01a486740978c62025a064c0012171025e07f8096817b2f0442e813b162d025e2748299038e1bb43f5844b0169011641481ea8043163c0a0401f8006000400f90b90246007c0eb90ba803f007c317800302020d848ed86230002140c8678b111fa1007e080812505e2007c09085f0803f000c01080450062040400f805d000203941b082ed05e2328c423892f11da3f5c7e88be507e6072435b8d3b012d01160808003003e00040d982f1194623b47eb8fd107e604845548b4f01c9007e001802101ba001411b833703fe007c0648085017a00040928129025e01141b082ed05e2140c1f591db22c223b431380f1182a0efc26984f108562dbc26586030c02178c2f2878907f619c433b89e7037a0694046412f82420492094c021000a048c09240dd81920404092812301b9049600180010655048e55481218142000a080c0050041037610e87148193007c0018125004203240ff826b017a0014095921f00ba328c48582f111da140c1f58627098e0efc52b842b0612484c4c48ae70ced03260018021000a04bc064804505da328c8b0810106c222ec8ed85a11aa60372080c0010b1e3074228846d09c6132c27883d116d9032601080030002328c0508b6c80430084001800101922e5485c40c9803e000c010862f019200041b082f1024222ec30682530202433a090c6230a06000a064c0210c5e000c49c8001172a0852010c021019217642d040c98042000c00080c9175e4052064c0030b42032406381288193405c063c0a115510116379838c804304840ce8003003e0114076826b0b1e031c85d85550002008485c40c782420114001801f033a03b4135858f018e155400082f1004223b409140c7833a000c064800121963d5c86e90e3014207244e6819f21ca2c148704045833a007c00180c7024203bc0a88187000201120a8c0030002432c0c68f568243000c000801f033a0494090817d07ee07fc13581e70aaa163c008815717820c3400f800300020544010834321b2435486889310dbd054600f90e321ce278486f402185960082090c003033a031c0d4404582420112092c0ff046d01160b78f551dda38bc86c84330116148c28b836105e215642b0845510a623b48c28045169e0d1c1f8812482430fac5ed82f108ba23b45a78ed481ff13a414c88f301aa02d2063c0010b1e00445c480c723f61cac2358a350b8a036c08b40c78b1e000427a862909a2133c06d80ff022d02e60638d0080c318042ef89968007000c05c815100120f140308289003e0674090815f037a27cc0cc81930c46098c1a7800d06ee17dc025833282bf3d64571859882430a24276926319720b140a48621243e044421483e10241054603080b902a2057a0a4c28924c6052416282cd0d19057e14490cd1faa057c8748d0300d243c414e814882bf270447a81bd137e43c20a8c061017232e400b8289219a43bc87883eb02a243a40e4816d0d9d05461f58289138206f404ac3ef05e1018600180b900c2054404a4121851205c204ac12105e246f4176915109b200240ed8289003e057c04a8df50e021d6c0fe855509e205c627682c50dea188490f864303b610a4601842708e62adc2e2844f0126106204acfdb1fae287c04a415f85e246f417691510512007c0ce89c111ea06f413c891907b21fec14e825d0436232c1018f1a82a3003403041218012076c0068017220e3d847ee82030242025487c4121803e005c88789c111ea06f40fa910c80c302e40018061000a04847e8801721aa136438b875b219e13f447a90d682430014090815105e246f4370838f1fbd054600b910d1fba26fc68181bd138243e2090c289045a13b2030c0b90006)))) (q (q (ReplayFast.packedGroup 6 0x802031d08d210e0004841834312620bc44818361112e03f480180bd1dce2ce40318b0113a211043489085037a422428586cd1272088473040bda10e000484180fd20060d8445d886b05e2092c07b9091056e042c7e48da5055e02f45ea410b800a12d40d0401ba1124234125820701ee0bc48e9855f12ee45fc848801b211e33647e48005001a3d0c19e908280370bc48e990910216420c00d9085047a424c006877d1f91042e27c833d021606747a14207a1163b9c08d820180d2420a0ffc20103fe4242100c505040a421a0ffc2010df207fc100873d210a1a0410385dd1f91081e0b5815f211d08068498207212208041788fc9237a05ac089908f19e2421a103d093159a141484342018dea0bc48de835703ff140c84340fd85e20d84077866b1e861cf484280fd0c5217c207ec503210e001407e411b8012046a09fc9c7025617fc3008473027e07ea0fed087211e05e626c817883eb2bbc3e0896d12621a4a0cdc12b102a0b6c17d82f710b9059e000908282371d247a1404b82560a24025819910ba066c18283d7064a205412e41158236059c08a41eb890e427a0eac1d5213a117c84f41d588ca117485241b580ce4102090c24b024106ce0078f5503aa06d411381b317463e720d9c00f1eaa0f540ea401585060a2c37a81b314ce005413241d98c221e2425941d583b20754005800f1eaa00647868f15051234dc0e983b683ab003c7aa82d1059e3c341028f14836b0a2400c41b380260b4437a8105157609920b4c12b128221742a584ef0bfe182c2be8133019a272a085c2af0f0a0ac41af41098c6e18b407d828d194e0cfa05ec267017901f603e80c706ce3d5a047c1b51eca07ac08481b3011e025c17691611ec20c6c4f0855510c647ea047c10900063d0c04781eb036a3e5404b8f6106be45fc3db8267001626b47858f8b02d2140c3798f928213023c7ab80191e86010c0f581b30cfe042c7b086ed01fe042438a410b836a07d2047c0a71ea607542b6831b011e025c4f08f60811f075418d856d005a06cc34a80191e860b748ce8343152e14ec42d887723de0a9c22c87f3011e042a0d9c1b5018e06cc01681fd13263eaa0fec0c7036607f404b8f6103fe15b418d89e083ff00b405381b51eee16ec7b841fd8086031c48381b283eb2b1c7b241eb814e3d4a0d9c0a7036a3da47ca8f8f063607ac7b0859d0f820d7c1ad804322fe253400187b71e86099c0d98193135a079c3548f8a83d7029c7b4809700323d0c8c9919d1e162e347c941e38df607860168ac080eb01d400c41dd802e0062084c233021107664b18018802b00541be8b0f134107560da8f648393231402141c583fe09aa0dac00106da3d520d9c01903a63e2c0de83ed0a6106ae0018035008506a60d49082834332d484241878df61aca00ec007003902e6587801313e60a2412280b88297060407c40a98c82006437889ed030e06ac0a5820d0342002c05441a1803207440d040a98de227b40c381ab0fea190405483a3058e1d5424f8763065a0ebc2a187df04b2164461440a98fea1bc405483d70326169c6b241ab8c62312414b8196830f1bc41ce8211092a10f425286e282d30fb410b40658006019202dc0350006019402d904a824f10ac1ed4119800e061a083c0f9207903961f588130a15016e07280350006041c82680671be20f140b78695008601743c782ed00b6415c2e9811905561d2a08cc2ed22a22e8409385aa80b70d7c8bf82ed22a20ab402d84f9233a378c6b4914b0aba04643634127840e452a083c6f70a060396001803500861e3c00481a8818b0c441368252815718d406290e901ca041c0e1863f018a02ac313861f15fa0fa486640e5820e000c82680c58366041c001863d20ae06d40d98107015618f431a86270c3e031487d83e902d2134c0728895129206aa072c62512f1031601a80c507d2049a062d13d226a031420680e4836b06cc31f863d21ad06ce083863f0c6a08140d990cf036a2dcc85c41b58c4e04dc86741b3800641220d5c9830386099c32d876d141506a60019049006a43620b4c6250835041e31f8641210605a408386410c7a18d43129091211213e40d588f7235e130c2aa91fb084e11442159162833b00147e441078c8242143208635211226a484540ab8156041c0b4c641210d041e05581070c82423c31a8641211218f432087a12121041e32080ab0c7e420a055c0ab21de02ac31f90d50c7a18d487c83e910fa4432055c63d0c4e041c05584d902d2070c0ce83e90da62a5438e826704e20a7413090c6833b18fc31e90d709b20ec20b4c4d9000618fc31e8169076241aa0b4c0030c7a0fa46c78d7c815718d400181070c7e18f4320819d035205a483a80ab01cd05a63138625038605a487883e91b0e25e44a4416983860fa48988169162a0a74156826704c244520d4c63f21990676001827720d244940e183f313ad041e083863521d1041e31a863d0c7e433c1c790fa81ef0674006819d0012422c8468f4301ee28fc84240f7a11a422c0ce85ed211206a40c0812b020e079c4c484df121e110c1ff8d2701ee12ea083d08d2116000484385ed211206a432181b3211e04ac321823d07a60d142698107112a06140de80f703c20ffc26f41b384e213640c48107112906a60009087001a03f205ec30d017906760ce9083211a) (q (ReplayFast.packedGroup 6 0x1244e580910aaa131c03f81f300e601c4031839b243e099c04e812f0a7600ac5ed8f54813b000438b823080ff137c256898880e70064320804b025607cc038839b102a08444b5921e80c71a0c4f6401f9282099c52b83011cd60004025812b00c6137c4c480d3095a2f0408b82ff101e0d342c28579099a23cc1ce80910de61e0c4c280eb0006001c84190811f92007c84840639282295c18084b7009604ac0398007017a00141848aed00060f5c0c88287242607ec0ad83850c4e18a433b861117822d6c1be86c32116018c84040739282295c180812b00e60064005818b07ae0a1c40a83850c4e06ea039ce6b009625041aa826b0aaa295c000801101aa23cc3c18003210a3d0c165908280e30cbc08a404b809606340388073000201fc842904b030e432a03fc0730b1e01fc65d407380e20634025812b00e642140998ac514c6412c86f90db006a0694873826704fe0a3404690e3038a2bbc26c812680e701cc377811280e701cc4a0885d0186152c2ff860b088a249c28d407381b2012c095826700e6042c03b805300aa079c215836105e2225c4768189143a0f0a039c26700e6012c04e8042815b033452b409d95660d82039c0d900e606340568bc112760c341928123013a044c0b4908f04ce09fc04681c5085604fc5bf90ae827f421c84989a316d62bba089c28d0225048e09581170afa0364002810b10ba487c06182fb1085042e5e083250256045c49d827f011a071467e809913d228f404340c39282303442e40ad825602b44a0885d0a96030c0b484ef00ee111402a40c38dde044a056c04b0216295c26980ad09be262403b842b07ba010a056c10b14ae134c0c6828d050a099c038804b0496079c0fb80ad038a08fc121857d0bca10ac27780c30a9219e40b281b901cd042e0c6804b050a09fc1338071049604ac066823901a6079c0fb80ad073a08fc1218861022a002418486790d92039a069c0cd0256137c03b898524220e745c24073831a04ac2aa8aad19d6045c06984df00e601dc04e811304ce09fc146810b0246295c066839f2421048e847811f89a6424c091908a8227250442e827504c1042e26f8077013a0722039c0d309be262425685550256111c30485bd00e6295a069c555155a0c7c095811719d601c402581e703ee071421580d30266067486f90e721b6099c14681f521c5034e2aa8aad063e012c0fb83ab0256045c069894110ba152c60940d38aaa012c0f3826701a6036e364804281af003409f40d380120504068c6c90c0d02b6556831f009607dc1d581e70256045c0c680ad001205540a0921f036a099c36440ad955a0c7c02581f7038a10ac1d581e7064a04ac08b8ceb031a02740568267051a033e8479087212607d484540ad8096010c0c6894110ba05a413084d3019a03443a0811f05c2217c844868521050276377825b02d101c620280ad026601c2044d0872126424484680d71f9101c6044807110ba04ac5628a63013a0982056c08900e2217409586fb18622b14531809d85f60232044c07110ba04ac1d5809d011230c204ec405026601c413083ab10ba04ac044c0d3243d01c6202812b04fe0a14085808914c6023403881c481131be412d818e80e310140388609040d01c604e80ad00e204ac039c1170256044a038c42b080a042c04e85550bc2033c2e485e50bc62f0412b840502160274056818d01b6099c025824b025603bc0fd80bb000a00340d08043082a23fc47e8855231201c4520805280e33d0c20281a1011209240ea807100e60dc40a781eb210e222c4468823119226ac56b82bf0fe63232067c5b70b2a033c950410b813a02b4085409d850a09fc09582170df6298c04681c50856295c27384d3031a036c13384050096111c04e805303ce059481e421794ae085c142804b0b7a082c4c4421794ae1014146828504fe04ac09984ef14c618440468215888e0712105c1c503ed0806843908b133a424a06dc4050256036c0998ac514c6069413f828d011a07141008a570b7a13bc103c611088d080606d8405040206920e4c04b039108060568133158a04ac531827f011a071406792a1040e18242db8200840f04ac22386030c221654100c113022d033e056812b04ae2ab45e085b7019e111c30881fa838b04ac0e241a5825604cc5318ac504c2217417d808d034a071602a8241131106960958133033a045c4c089410b6a16543018446833b098442e82fb1282152c0679210826704ac37c86ef031e096c192894110ba152c27785ff0c1616d42de8133197e01520c7c12b155a2f042f285950c1216d452b8113819a07ea06dc0db14ae042e4a0897f01aa25a206dc04b0256134c271810b031e044c41c80db1559044e053802b02561bec5318ac512be00cc000818d0aaa1614532809108560154008809d02260234181827f05860be4074830a831f138c37d895f0002012c095818f10721614048809b00a6079c82881a521a1063e269800109e21f24868418d809603e203fc4e3025600042c7819f096a20e403f83808217134c000810b06ce4122085c6fb1a6223bc44b810b175a029a085c005031902f64a08a570602063c3c192350339018e843908d017a3b9c0858062833b0d341b7410b84960004841810b06da03b60e2826b0c5e03b2085c5550b1e14fc842406380c640f205ed0870002) (ReplayFast.packedGroup 6 0x394825404f85e205f415b404b89f62b22024d0cf14d23bb200fcba50ce50046025804909be01fc0278011003e21740288bc112ce0294029839b2551014e00f804909be04ac028807f0096013c5e08967014a001430d401f80c6012403f8011131216dc0488589088d0046024801100961cc400f805314ae13ac02a405380e22f0402480530e6101c600f804f00921cc4025809d101d007e02780490e62018c008804b003e0dbc52b8a09069a13ac14d4063809e012c05e401f8aa21cc400f801101f2012c09585b3000a066c0248cfd0012099c027807f1312137c2aa89e90a1e10741b78079061a203c1be8c8b0eca0d8444b88bb00c6294412986a280c703e4044404f809201fc4c4804f0b6e049a02ac9b5121d013e0958117009e0146024807f1312137c4a0885d0e6216f4048815d02b202941d59210809f04ac08b8049009e014452b80538602034a028caad064604ac08b804900fe2624008804b0b7a014414d84eb0122111c2f78b1280a301241d5890e809f04ac08b804900ee137a024c0112462012c0958049009e04541a7832f0346013c09580490096007c00880f9022a0c341a7832f035601542159085034201442aa89cb0bfe014c223405580a6012409583a080a7012400f801101f2012c095804f022a0d3c19781ab061a180c4e585550b2642140d080510856082a028c4151202420445a9086809f012402780510b620152028c01100a2004407c806304ce013c02482e703ce012c095829b011a05ec0e2824302b21064006812b00a602444ff80ac80a710ac0088043003e03e430584a100a606ac03990851e8632d40ea82290825014e00f804b00a5018e0278055819a2172029c59504d501461d581f6809f012400880f900962f041a7832f03563d0c09581170b2642143c7800d211606bc0d44049800a04ac027811700962f0430d857f0b26007c02480710c22026c0fd805509de12841498051010d013e095804f00c60202027c15d003e004402482670012079c095804f00a607ec04884d3013613bc02a829308561284255805100e6059430340738cfa01ca029c04f00a601243088070810301dc02a407381561b12038c011042a20f2027c15d003e0044025804906aa099c00481e7025609ac2ca807700aa106420e80d5107a13ac1218a570aa20d6409a80d0809300440958005243e0eac1d181f68023007c025812b00220124556811702b6055430d804f03e20f5c0c1828f10ba1cc490e881d09de01dc2de8054809f0124556812b0022045c0ad804b02aa186c191801f131233f44108063011a0a3c0614049809e012403885ff00e6111c4c4407380e217945e0858b0c02013c0088003003e012c09581f3065e0e6c0038005210a07ec90f84d304ce0a64100908e80e3004409580710c1216d400281fa80e301c44c4801100e60264024804f003e16540488731051e050c10f83d680e30124027807080e70124027812b00aa01c62db84468093004400f812b0c16184404d8055000a12840fd804909de217490e81c6809f004409580710b12013c2218964809f013c038c011000e012c095811701da014e0408b12809f0044003804b000604ac2aa85930afa024439882670532423c029804f00a9014e008800700061cc414c908f0b26012c00f82670aaa27a4024804f80ee2f0418680da809304ac0298011051e0f5c0ad8385010d004600f804b02560124027805300aa07cc13580110b6e180c2218594802304ac02780550096012402981f304d616dc0f884470b1210642d9801101d6036442e8bc10b4e0382008c12b009e0154029804b009207cc13585b7088e033c20e801f0aaa0044038839b102a487c14c818b070a01cc0dd864501d21c0455490cc81d3431488790ef1fba441c333910c819f04ac02780550096012402981f3003e10ac0f38003001e0034038839b243e099c14c80ce809f012400f804b025603a4256804f1042047c07685b701860a54091810b001a044a091c0e90092012c08f80ed0b6e269a08fc0e9095a0124025812b014a0e741d2800b00e1042e074804f104212b4024801f009604ac0b482950216002c089c071073a0292085c0e9009601240278821003e05a414a826b0b1210641338003211e0044075811f14ad03a60248003003e012c4c481c503e609ac2aa80a507fe182c30186110962129c2ca810b001a002c41480e901b208641eb8bc1061a0df409182991282134c08985d107d6420a091c04b009207cc13585550006007c061908f04ce036e1a1836123de22ec12980da822715c485840498256012408986090c220e8409189cb024f164c22341238256044c30883a1085603ac2018a5682270124095810b01d20eb44c4807f012216f42db8a5701a6045a074c0e9051e2172085c01f025607ec4e585b509de0a640e3885d060a487a024c12b0b16045c2f78b130091036e84c89a32135018e30485bd03f5007e025812b003e107c2c784b506c5007e095801f09ce138c03181770912015206ac4bb0f3102f6556834d04d5018e0318001017a000c84280d51e8503660668157039a217206ad08b035e420a05ec01f09c6139c09580630092024403f81e7000200442b980bd10ba099c06d40bd809603345e0834f245e0cba04ec39d121d018e00580190ae6007c27484e309ce134c000804b0256))) (q (ReplayFast.packedGroup 6 0x1d7405782df112501be00c80250026002c024801f0de601bc0e981d1039e10f404681e50c0901be012800b003a004c02480150de600643208337008a0004049807500de06ec108820d06ba188431780a91036166c3d884ce80eb0044024c0490016007400a8066804b00540438015000e0094005801d00221684037c2e51ea5009600a83eb004a01bc77f83190016034a037c3eb00d2029481480a10a1609a43e64049810e005600986410df600540058049058201bc07c81b703ca004c000848305120b4c05880b50c42044427182fd107101be07c804905820b240058289072a0d4405c4049800e01d2009c06f0026012405f80c7217502fe009804921862e2c860406f8df601ba053d08b00d23b9a037c5030025019e86080691dd5004e0008067017e004c3b980f900cf000484180032092019c03e8af50191019e03380c90de6000484180030189019e0009083000641240d490d1003a1d5c033855f09a6435449b80a680cf0e2428c80130ed20372009c06f00ce000485c90cf0df6036c0099083000604dc021401381b6019c00090cf21a6434403790b90032004c776844101b2107c86c81dd0676435206dc067000201bc85c88dd01b6001c84140db8002433c1f980030cb20824824894b053a225c4718c3081b30004033806f2172434409490ca80df0074002806e80fb000c00090d716ca4122037c0670002434c033800106c2476c8678f55004a420c0018d6d23b1019e000807d21ee0364844800300ce01bc10c8f5b0406000c0e083eb07fa077c5cc406f80fa01bc87b80d92112000c0338b8b21ba010485f80a10271036603e90f7000e0e447ad401380260a2461882c90489034e00e8edc80fb01bc03e8067135203e406c80d3210903660e1899b06b500ee01d8f4280fb01bc06c83e901b6267c03e40db81b6002c00e80d30a0a42ea06dc0d900060fa47a18387211903660018007000a0074282908080df01bc87a86fb082d01be03780d9004a4302037c06701b603e487a908b00de430206dc0c70df643fc87a90df07d20bc48e988ed136e331a06cc003211503568608ac12175033e001815281970e6c1d1833317a103164629048802b0b445d8801501f103060019082817f009485c40bb81e61682037c06303862dc448c836106b60a9c44b892b07d21a143278983030a196c295822300dd02760008d5e810f009406440858c061fa202dcc6f2025013e00081ff2105012602080490006019c38a804f1ebe00ac06390e0809f2f7c031801d017612dc027820308ca0bc41b08343169624642f591d31176256415682a7053e06fc40882bb079a26c41f385d50a02248446a8aab13560314060404f818e3d5a024c025211a069c00e4041800a0072012c00b0039007e15e8048803b016c19a8041004a016c07c801d003e0abc27f808717aa099c2978199036206b41b086c7174221ac3f0830d019604ec1c5401f804a0074043804f000e0274376801f1ec600a4042819f2045007e07c81d30a4e007c0cc826703e21b9414e883b04220d72042c02b21c9013e012805b000e02fc7d18085009e0fa4178862912f23e4a05fc05b013a18a41f5875305e225e4872409d8a06016a043cb9500b5021620b8fa2803b168402d8001010a0cd400e84bd0c5209a200ec01d0049021608c802480b7000402d8eed019e02fc012804104960004003841f01aa004404b860d010a1f5c043800121a23d5486c901510fe4352043c09d02c225bc04340d58aea0ebc17a84ca819f00942d080012196001c39340bf81f2009202dc05b0b420004013857680b7016c0188001219635642d0405b8002009402d802304a1016e000803100b641240128041086a45ac05f80cf21ae12f415786290dca4acc133842b135a19a2067c58f0002317c86884d30882091a05fc001085e21dc15b88b90082092c80a860d032a369413390d70de6434438884d3099e15542cb405b82960096020805b017e0aac06a80d9004a000403280ce804b00040128b6721a900960008c630a6e009206cc0030e3d0356063805a81a708cc3148416817f016c0638166810f17bc2fa405b817e000484190cb0006412402d8d590ab6435c379808680b7000402d8041019f092c8c980110c19030e0088618817f010406780c30b4202fc01680d18022400a067c041210a030e1558b5900a101060618fd3018e0102061c04107d62f6c2d084090a1502f68f78342810f00040fc8eec8093025c06880bd018620cc2c288f3002213a40688097019e0da43768001089201243168635026214942a18087028e1cb2024c00103be0ff402480d303960fb408e8bbc81a701b42d040d1812e03e2067c6ed0002140c86540c3812e030a066d08503c2422a061c4b716ea1bb400083610a06195486540bd800240f40289048815b1c5484540ab8f2e058a053c2711685029639f82f081470d6c8c481ed08822cac0c487070bb501be156806e8127236428889b88123018404884e31a86141c0498552813b25844b784d0803f007c31781d30c7614a444481d91aad007e317801f174a22242594099993e0f42044c65508e9021e37684e10e66150c266401f83a218ec00f40819972052203fc399014501de001908480e7029c0d9407181f6210c1d380f880c705bc0008a5a80ab4394016902280a703e484140518006) (q (ReplayFast.packedGroup 6 0x2ca200ac0171dce034400080152126421c025800b03b642342f681092111005600090870d0200542ee800a802b060411e8014802f060404f8069001611041788851230a002401d401583b603e4032908b211a17b4844400b802a014c000800b003a097c0778016803b434400590cb0862000c84182f111da071c0e986688017000c841800b000e00742d0401780520082005c001219a005c060800b154e42e200bc0170002435486684d902f215c421585550ad6205c86c4015804e000c8248f55002a0094776402980224052013c00320922d6401390b905562db2013c0032092070446286f521ae2de45b64025949a4342010c00105ad00767aa8023202a004477640138042004c0088c05003a089477e401d80420074001801300221bbc00c8567004a0d0c1b08901112e1d7c77081731de5009600c8567004203ec18680bd0f3a1efc14686ef0c5a35e42d680188043007400c80130022000c5ab90551df200d421980b2803b00640098011003a03e47738433023600848418c05051a1a848499089029a29ec2698a5f212100760088289002e260400e89ad1dce10cc010401d823a005c01089630016007436a90fd1fae01b42004021800207f200ed1111df605b488640198002004c86d80111de210cc00c908701f20a244d686d521d1006600090db0026000c826803521e6000400c8003209a004477884331c7e018c41b8a1907ba142c2e68559092614cc46f8909003a0fac866401d8002000c82688370866142c2498a190b9a0d8444b88470686213c1ee8027078a119c528808b04ce0ee200cc00100223bc44bd827d0041004e0008013003a006400f90db210e43b4001904d068600d448090f30a2600f422f80218f66433200fc01d0032007c8428077209600d41a182f121ce21dc8de810f0986130438084d321c6210c14680fb06ee0c3405b821d0971007e00e873d00310076000801d003e1cf480c401f803a03e4038896300160a244d6801f00aa168200fc02109b2007a010d02101063f7200fc7030e2e3f5a00ec00101f2436c03889630016438c8728af91fa5006680180030c31004e0098019210a1cf48014019803a004c00c8107003e0bc48e98ba9000e01ca00fc00121b601c44b1800b21c60c3c3ad401d8026007403d9084803b004c00e80011332433200ec01d2106405403885690e02435200ec73d02fd00660c080f90c32241c8424013800618640098019003a002423b401d920e432a00ccbb30085004e1b08001078a000c30c812118120c4c0168055006a436c56690e68003007c0108013004a00840f68019000200840c0801d0022168401480c70c31007600c8001004a06bc0638eee803300040108025030200640478f1b003a0044506401d8042007c009c361112e335a000c01900023d54010800100260324012803321aa028c7768015802201aa009c01d00561d5c2698001004a1ac4776801d00561d5c2698519002a00040d480250042004c47990d504e20ed402290ca805701f400f40258002434400c8f5d004a043488040258026009486f802b218200fc30a901c8057004c33f8019003e06ac010824b04e216745c087210a9e440a012c021003e00ac11586fb0de643042ad9102804300640218003003f005400f801120060004841804f01fa420200cc00100320094001802100823b8403490488083011c02080490df6231401240498032019a023c00100323bb4010804701464352023c00100323bb40108441008e02740b890ca808f1bb400080191dda008400980ff0ca2433a010c0191dea0054052901d0042437c01380ac80430084009401f802a007a012c0150032007e0b38015014d006600c801f008242ec0eb80c880330014012801300661bec00c8015008e180c3cb8481009232ec41c85e9020201340a882e90f160b4a026c0110df6006400a801300b2015c05780790502322c33e80ca8093004c240879700221bec00c80150bbe178c2c1897f0202032c174828102a22302023c3370022009400f80130066092c00c8015000212dc09e85550b361e3c03f8a0f02c630e41de804716de13c429285411d260a8c05a808d0512083c08089e716ea11440718049006a033c0f180e6809300548428167005a0262023c019027a005400f801300660cdc008859b00fe30e41de8163004a1bec00084e3028a026c092805702a2000c84181ff2005009600f801300661bec00c8015000212dc1d484470c0618440428471013612ac254813d060600445b786a70aaa166c2698213041e19f45078c39011a0ef417c86c10cf2187c50b8b75009e1e3c1258015000200d406780e7062631e200fc019002a004c0a0804708fa20a42c0858f10b20014271801f0df60a8c1438281009a1a9c109820f118e30e200fc005003a031c0644019802601140128019002a01dc0098097000a000c31e86f30002004419b801f010232bc47a828901561fd462683fd0122049404640258032005403b8013012e001400186f30022007c03f8080803f007400a909900b60224802401980221bcc002801f096e00645ba401f803a016c00e80d480331bcc00a8013000204840664015800e00940248013008a002c00f86410de6006403789d30a4e018416382d500ea005400081e5066e18149118b0f011a1d540cb8193041a166c3108a2f099e) (ReplayFast.packedGroup 5 0x400281c7053206f404a800707d6002a000c00700160004081800700160fac0028003211e000417891d310de0932002c009000a010c08380070016000482387f100a10026003800b000a0fac000800910fa415a004c005000e181c0908106800f003c003800300123d0c05d80070006006a003c005037100060008005209a000c843836105e20adc0038f59025a00443094005801a006400b818101f20054009801d1dd63bbc63186d116b20aac00280f0803b060407c8015038200640068c6306c20d6c17880df112e476c8b5803704ce335c01c83c3044a00740bc84d31bc607a2006c00d0016060407c8a9d00290036004818101f200540068019002e2c644628c6301ea18a40af400d830203e400a81db002e003402e8c6306c2008c8ed829107f100360c080f9002a00640048f5300be003200ec019002e004c32440198002060407c8015002e3bc452690ea802f060400e80190e72004400b8619030203e400a8035003e1cf4873401f830203e400a835f235e0d8444b82f10ff6134c26c85a10f0e2944016826703d1007600c800106c2225c178818101f200545ac8a51053a099c08290bd05563f540ba801c80330004018818101f2005401a8063003e38fc87990f106c20d0c178889723b647bc00c81c116b2335c52883f91bc60a7415982a50682088c13390bd109227ec12e8261115243bc186862903de1f043cd85f10fc6166200cc001003e43c4000818101f200541b091db0382378c00c90bc803f060407c8015006a007c888801700262d94864401f803e005e0c080f9002a004400b401f830203e400a8013003e439485d919d0636030a00fc1810e7a030a009c18101f20054009801f09b22c64871401f8026060407c801505e2007c0088eef0f563d5c0108bb521c900863c28020801b076c0e089190b82003450f40218012002a00bc361112e0bc401a80210cde005c7b28b5914a20a7413380051fc2017c3a190c9020a4442010c03105da45841b091db112e211c03184051bb6335c5ac83f914a2088c1a0836b05c6235c010802f18c500860e087af23b222f200bc2f10cde15ac3808361112e0bc400b8f61163205d47a9800b00be00344854017801205d40054015a116005484280171dce1cf406840158002421c00a9091004208140054021802e3b9c00dc2f100123d0c33780d0802b00547e4801b003b0034005401b800200547e4908715520fac344867f24ba006c26c908102d6423a00ac001002e3b9c8438015210203dc0ed82eb001500560009087002a423c26c82d90016190c0009087211e136400b8ee718c615c42aa800901ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42071 : (runProg 6 (evenMask 217) (s42071,get4 s42071 0) p42071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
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
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h53 h57 h67 h74 h85 h98 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s42071 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3259,Z7410,(R u1 Z13 1)⟩,⟨Z1165,Z4421,Z1165,Z1165⟩,⟨(R Z1869 u68 68),Z5473,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2473 112),Z6396,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u67 Z344 67),Z3454,(R (R Z7567 u21 21) u85 85),(R u67 Z344 67)⟩,⟨Z1337,Z4846,Z1337,Z1337⟩,⟨Z2023,Z5669,Z2023,Z2023⟩,⟨(R u113 Z2724 113),Z6592,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z634,Z3665,(R (R (R Z7679 u21 21) u85 85) u118 118),Z634⟩,⟨(R u96 Z1451 96),Z5132,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,Z5805,Z2212,Z2212⟩,⟨Z2958,Z7053,Z2958,Z2958⟩⟩,⟨⟨Z883,Z3861,Z883,Z883⟩,⟨(R u96 Z1604 96),Z5291,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6134,Z2332,Z2332⟩,⟨Z3092,Z7141,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3320,(R (R Z7431 u21 21) u85 85),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1201,Z4605,Z1201,Z1201⟩,⟨(R Z1918 u97 97),Z5529,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2507 113),Z6448,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3505,Z7602,(R Z401 u68 68)⟩,⟨Z1363,Z4921,Z1363,Z1363⟩,⟨(R u112 Z2058 112),Z5708,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6644,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z680,Z3724,(R Z7723 u118 118),Z680⟩,⟨Z1499,Z5164,Z1499,Z1499⟩,⟨Z2238,Z5835,Z2238,Z2238⟩,⟨Z2987,Z7076,Z2987,Z2987⟩⟩,⟨⟨(R Z957 u3 3),Z3880,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u96 Z1647 96),Z5336,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),Z6166,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3133,Z7160,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z267,Z3352,Z7492,Z267⟩,⟨(R u96 Z1241 96),Z4721,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u34 Z1943 34),Z5562,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2614 113),(R (R Z6468 u21 21) u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z522,Z3566,(R (R (R Z7638 u21 21) u85 85) u118 118),Z522⟩,⟨Z1388,Z5056,Z1388,Z1388⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5743,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2834,Z6692,Z2834,Z2834⟩⟩,⟨⟨Z737,Z3773,Z7851,Z737⟩,⟨(R u32 Z1530 32),Z5213,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z5864,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3018,Z7094,Z3018,Z3018⟩⟩,⟨⟨(R u4 Z992 4),Z4033,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5375,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2387 112),(R Z6274 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3163,(R Z7315 u118 118),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z304,Z3397,(R Z7517 u118 118),Z304⟩,⟨(R (R Z1304 u73 73) u81 81),Z4775,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1994,Z5603,Z1994,Z1994⟩,⟨Z2666,Z6500,Z2666,Z2666⟩⟩,⟨⟨(R Z561 u73 73),Z3619,(R (R Z7663 u21 21) u85 85),(R Z561 u73 73)⟩,⟨Z1411,Z5072,Z1411,Z1411⟩,⟨Z2165,Z5772,Z2165,Z2165⟩,⟨(R Z2888 u118 118),(R (R Z6947 u21 21) u85 85),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z772,Z3828,Z772,Z772⟩,⟨Z1572,Z5260,Z1572,Z1572⟩,⟨Z2309,Z6066,Z2309,Z2309⟩,⟨Z3046,(R (R Z7115 u21 21) u85 85),Z3046,Z3046⟩⟩,⟨⟨(R Z1039 u68 68),Z4245,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u67 Z1809 67),Z5413,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2429 112),Z6307,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3211,(R (R Z7342 u21 21) u85 85),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3264,Z7415,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1173,Z4457,Z1173,Z1173⟩,⟨Z1875,Z5486,Z1875,Z1875⟩,⟨(R u112 Z2477 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z353,Z3462,(R (R Z7572 u21 21) u85 85),Z353⟩,⟨(R u74 Z1341 74),Z4865,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2027,Z5683,Z2027,Z2027⟩,⟨Z2750,Z6600,Z2750,Z2750⟩⟩,⟨⟨(R Z641 u9 9),Z3684,(R (R Z7683 u21 21) u85 85),(R Z641 u9 9)⟩,⟨(R u96 Z1458 96),Z5139,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2219,Z5813,Z2219,Z2219⟩,⟨(R (R Z2967 u50 50) u57 57),Z7059,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z3866,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1608 96),Z5302,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,Z6142,Z2336,Z2336⟩,⟨Z3101,Z7145,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3324,(R Z7439 u118 118),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),Z4641,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5540,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2515 113),(R (R Z6452 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3531,Z7610,(R u74 Z497 74)⟩,⟨Z1372,Z4946,Z1372,Z1372⟩,⟨(R u112 Z2067 112),Z5715,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2816,Z6660,Z2816,Z2816⟩⟩,⟨⟨(R Z697 u10 10),Z3756,(R Z7790 u118 118),(R Z697 u10 10)⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨Z2242,Z5848,Z2242,Z2242⟩,⟨Z2991,Z7080,Z2991,Z2991⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z3884,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1651 96),Z5353,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),Z6242,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3143,(R Z7166 u118 118),Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3361,(R (R Z7503 u21 21) u85 85),(R Z272 u2 2)⟩,⟨(R u96 Z1247 96),Z4750,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5573,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2626,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2626,Z2626⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3575,(R (R Z7642 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨Z1397,Z5060,Z1397,Z1397⟩,⟨(R Z2130 u97 97),Z5747,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2838,Z6704,Z2838,Z2838⟩⟩,⟨⟨Z741,Z3799,Z741,Z741⟩,⟨(R u32 Z1534 32),Z5225,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z5870,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7100,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u4 Z999 4),Z4081,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5381,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2401,Z6282,Z2401,Z2401⟩,⟨Z3175,(R (R Z7320 u21 21) u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z314,Z3428,Z7532,Z314⟩,⟨Z1309,Z4785,Z1309,Z1309⟩,⟨Z2004,Z5623,Z2004,Z2004⟩,⟨Z2671,Z6524,Z2671,Z2671⟩⟩,⟨⟨(R u74 Z594 74),Z3635,(R (R Z7667 u21 21) u85 85),(R u74 Z594 74)⟩,⟨(R u32 Z1420 32),Z5091,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),Z5779,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2921 113),Z6963,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z777,Z3832,Z777,Z777⟩,⟨(R u32 Z1576 32),Z5265,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2313,Z6092,Z2313,Z2313⟩,⟨Z3050,Z7120,Z3050,Z3050⟩⟩,⟨⟨Z1108,Z4289,Z1108,Z1108⟩,⟨(R u34 Z1821 34),Z5422,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2433 112),Z6340,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3228,Z7373,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),(R u48 (R u32 Z3284 32) 48),Z7422,(R (R u67 Z139 67) u68 68)⟩,⟨Z1192,Z4509,Z1192,Z1192⟩,⟨(R Z1893 u33 33),Z5505,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2481 112),Z6425,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u4 Z360 4),Z3489,(R (R Z7576 u21 21) u85 85),(R u4 Z360 4)⟩,⟨Z1348,Z4877,Z1348,Z1348⟩,⟨(R u48 Z2032 48),Z5694,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6612 u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z654,Z3703,(R (R Z7687 u21 21) u85 85),Z654⟩,⟨Z1473,Z5143,Z1473,Z1473⟩,⟨Z2227,Z5824,Z2227,Z2227⟩,⟨Z2976,(R Z7063 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z927,Z3870,Z927,Z927⟩,⟨(R u32 Z1629 32),Z5306,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2340,(R Z6150 u118 118),Z2340,Z2340⟩,⟨Z3108,Z7149,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z247,Z3328,Z7457,Z247⟩,⟨(R u32 Z1218 32),Z4677,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z1930 34),Z5548,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2557 113),(R (R Z6460 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3553,Z7614,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1377,Z5001,Z1377,Z1377⟩,⟨(R u112 Z2074 112),Z5727,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2822,Z6672,Z2822,Z2822⟩⟩,⟨⟨Z705,Z3761,Z7801,Z705⟩,⟨Z1515,Z5189,Z1515,Z1515⟩,⟨(R u48 Z2249 48),Z5855,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2995,Z7086,Z2995,Z2995⟩⟩,⟨⟨(R u67 Z970 67),Z3981,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1655 96),Z5360,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3151,Z7294,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z293,Z3378,(R (R (R Z7507 u21 21) u85 85) u118 118),Z293⟩,⟨(R (R Z1278 u9 9) u57 57),Z4757,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1977,Z5578,Z1977,Z1977⟩,⟨Z2647,(R (R Z6482 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z545,Z3591,(R (R (R Z7655 u21 21) u85 85) u118 118),Z545⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨(R (R Z2135 u73 73) u97 97),Z5757,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2844,Z6712,Z2844,Z2844⟩⟩,⟨⟨Z748,Z3813,Z748,Z748⟩,⟨(R u96 Z1548 96),Z5234,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z5951,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3032,Z7106,Z3032,Z3032⟩⟩,⟨⟨Z1017,Z4177,Z1017,Z1017⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5391,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z6290,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3182,(R (R Z7334 u21 21) u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3437,Z7542,(R Z322 u3 3)⟩,⟨Z1316,Z4799,Z1316,Z1316⟩,⟨Z2013,Z5648,Z2013,Z2013⟩,⟨Z2675,Z6574,Z2675,Z2675⟩⟩,⟨⟨Z620,Z3642,(R (R Z7671 u21 21) u85 85),Z620⟩,⟨(R u32 Z1430 32),Z5104,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z5786,Z2189,Z2189⟩,⟨(R u113 Z2930 113),(R (R Z6975 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3848,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),Z5272,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2317,Z6120,Z2317,Z2317⟩,⟨Z3055,Z7124,Z3055,Z3055⟩⟩,⟨⟨Z1133,Z4329,Z1133,Z1133⟩,⟨(R u34 (R u4 Z1833 4) 34),Z5429,(R u34 (R u4 Z1833 4) 34),(R u34 (R u4 Z1833 4) 34)⟩,⟨(R u112 Z2437 112),(R (R Z6355 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3235,Z7381,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),(R u112 (R u96 Z3310 96) 112),(R (R Z7427 u21 21) u85 85),(R u4 Z161 4)⟩,⟨(R Z1197 u85 85),Z4565,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1899,Z5521,Z1899,Z1899⟩,⟨(R u112 Z2485 112),Z6436,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z382,Z3498,(R Z7583 u118 118),Z382⟩,⟨(R u74 Z1353 74),Z4904,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2044 48),Z5704,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2796,Z6628,Z2796,Z2796⟩⟩,⟨⟨(R Z668 u69 69),Z3710,(R Z7707 u118 118),(R Z668 u69 69)⟩,⟨Z1482,Z5147,Z1482,Z1482⟩,⟨Z2231,Z5831,Z2231,Z2231⟩,⟨Z2983,Z7069,Z2983,Z2983⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z3875,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5330,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2344,Z6158,Z2344,Z2344⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7153 u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z257,Z3337,Z7476,Z257⟩,⟨(R u96 Z1232 96),Z4697,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u34 Z1936 34),Z5557,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2604 113),(R (R Z6464 u21 21) u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3560,(R (R Z7634 u21 21) u85 85),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1382,Z5043,Z1382,Z1382⟩,⟨Z2084,Z5733,Z2084,Z2084⟩,⟨Z2830,(R Z6682 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z721,Z3765,Z7816,Z721⟩,⟨(R u32 Z1520 32),Z5203,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z5859,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z2999,(R Z7090 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u67 Z982 67),Z4001,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨(R u34 Z1723 34),Z5369,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2377 112),Z6264,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3155,(R (R Z7308 u21 21) u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3392,(R (R Z7511 u21 21) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1284,Z4768,Z1284,Z1284⟩,⟨Z1988,Z5583,Z1988,Z1988⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6486 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z555 67),Z3615,(R (R Z7659 u21 21) u85 85),(R u67 Z555 67)⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨(R u34 Z2144 34),Z5765,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2872,Z6898,Z2872,Z2872⟩⟩,⟨⟨Z763,Z3821,Z763,Z763⟩,⟨(R u96 Z1558 96),Z5252,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2303,Z6050,Z2303,Z2303⟩,⟨Z3042,(R (R Z7111 u21 21) u85 85),Z3042,Z3042⟩⟩,⟨⟨Z1030,Z4221,Z1030,Z1030⟩,⟨Z1799,Z5404,Z1799,Z1799⟩,⟨(R u48 Z2409 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3206 u118 118),(R (R (R Z7338 u21 21) u85 85) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3446,(R Z7557 u118 118),(R u67 Z332 67)⟩,⟨(R Z1331 u10 10),Z4817,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2017,Z5659,Z2017,Z2017⟩,⟨Z2679,(R Z6582 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z627,Z3649,(R (R Z7675 u21 21) u85 85),Z627⟩,⟨(R u96 Z1444 96),Z5110,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,Z5794,Z2203,Z2203⟩,⟨(R u113 Z2937 113),(R (R Z6979 u21 21) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3856,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1600 96),Z5283,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,(R (R Z6124 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3078,Z7137,Z3078,Z3078⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4361,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1865 u98 98),Z5459,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u48 Z2466 48),Z6372,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3252,(R (R Z7399 u21 21) u85 85),Z3252,Z3252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3260,(R (R Z7411 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1167,Z4429,Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u98 98),Z5478,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u112 Z2474 112),Z6400,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u67 Z345 67),Z3455,(R (R Z7569 u21 21) u85 85),(R u67 Z345 67)⟩,⟨Z1338,Z4848,Z1338,Z1338⟩,⟨Z2024,Z5671,Z2024,Z2024⟩,⟨(R (R Z2731 u85 85) u118 118),Z6594,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z638,Z3668,(R (R (R Z7680 u21 21) u85 85) u118 118),Z638⟩,⟨(R u96 Z1452 96),Z5133,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,Z5807,Z2214,Z2214⟩,⟨Z2959,Z7054,Z2959,Z2959⟩⟩,⟨⟨(R Z905 u50 50),Z3862,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1605 96),Z5293,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,Z6137,Z2333,Z2333⟩,⟨Z3093,Z7142,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3321,(R (R Z7432 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u32 Z1203 32),Z4613,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5534,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z6449 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z403,Z3506,Z7605,Z403⟩,⟨Z1368,Z4926,Z1368,Z1368⟩,⟨(R u112 Z2061 112),Z5712,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6648,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z692 u10 10),Z3733,Z7770,(R Z692 u10 10)⟩,⟨Z1502,Z5167,Z1502,Z1502⟩,⟨Z2239,Z5836,Z2239,Z2239⟩,⟨Z2988,(R Z7077 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z958 u51 51),Z3881,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1648 96),Z5337,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z6168,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3138,Z7161,Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3355,Z7493,(R Z268 u2 2)⟩,⟨(R u96 Z1242 96),Z4725,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1954,Z5563,Z1954,Z1954⟩,⟨(R u113 Z2615 113),(R (R Z6470 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z531,Z3569,(R (R Z7639 u21 21) u85 85),Z531⟩,⟨Z1389,Z5057,Z1389,Z1389⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5744,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2835,Z6696,Z2835,Z2835⟩⟩,⟨⟨Z738,Z3774,Z738,Z738⟩,⟨(R u32 Z1531 32),Z5217,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z5865,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7095 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z993,Z4037,Z993,Z993⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5376,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2388 112),(R Z6276 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3165,Z7316,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z308,Z3422,Z7518,Z308⟩,⟨(R (R Z1305 u73 73) u81 81),Z4778,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1995,Z5604,Z1995,Z1995⟩,⟨Z2668,Z6508,Z2668,Z2668⟩⟩,⟨⟨Z565,Z3620,(R (R Z7664 u21 21) u85 85),Z565⟩,⟨(R u32 Z1414 32),Z5077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2166 74),Z5775,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2890 u118 118),Z6951,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z773,Z3829,Z773,Z773⟩,⟨(R u32 Z1573 32),Z5262,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2310,Z6074,Z2310,Z2310⟩,⟨Z3047,(R (R Z7116 u21 21) u85 85),Z3047,Z3047⟩⟩,⟨⟨(R Z1040 u68 68),Z4249,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1812 u97 97),Z5414,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2430 112),Z6308,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3222,Z7346,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u48 (R u32 Z3274 32) 48),Z7416,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1180,Z4489,Z1180,Z1180⟩,⟨Z1880,Z5487,Z1880,Z1880⟩,⟨(R u112 Z2478 112),Z6408,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u4 Z354 4),Z3463,(R (R (R Z7573 u21 21) u85 85) u118 118),(R u4 Z354 4)⟩,⟨Z1342,Z4868,Z1342,Z1342⟩,⟨Z2028,Z5684,Z2028,Z2028⟩,⟨Z2754,Z6602,Z2754,Z2754⟩⟩,⟨⟨(R Z643 u9 9),Z3697,(R (R Z7684 u21 21) u85 85),(R Z643 u9 9)⟩,⟨Z1463,Z5140,Z1463,Z1463⟩,⟨Z2223,Z5814,Z2223,Z2223⟩,⟨(R (R Z2968 u50 50) u57 57),Z7060,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z920,Z3867,Z920,Z920⟩,⟨Z1624,Z5303,Z1624,Z1624⟩,⟨Z2337,Z6144,Z2337,Z2337⟩,⟨Z3103,Z7146,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3325,Z7440,(R u1 Z207 1)⟩,⟨(R u32 Z1212 32),Z4649,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6457 u21 21) u85 85),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3536,Z7611,(R u74 Z498 74)⟩,⟨Z1374,Z4951,Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z5716,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2817,Z6664,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z702 74),Z3758,Z7795,(R u74 Z702 74)⟩,⟨Z1511,Z5184,Z1511,Z1511⟩,⟨(R u48 Z2243 48),Z5849,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2992,Z7082,Z2992,Z2992⟩⟩,⟨⟨Z967,Z3885,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5355,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),Z6244,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3144,Z7169,Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z287,Z3370,(R (R Z7504 u21 21) u85 85),Z287⟩,⟨Z1254,Z4751,Z1254,Z1254⟩,⟨(R Z1974 u118 118),Z5574,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2628,(R (R Z6478 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3577,(R (R Z7652 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨Z1398,Z5061,Z1398,Z1398⟩,⟨(R (R Z2131 u73 73) u97 97),Z5748,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2839,Z6706,Z2839,Z2839⟩⟩,⟨⟨Z743,Z3800,Z743,Z743⟩,⟨(R u32 Z1535 32),Z5227,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z5871,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3028,(R Z7102 u118 118),Z3028,Z3028⟩⟩,⟨⟨(R u4 Z1005 4),Z4097,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5386,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2402 48),Z6284,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3176,Z7324,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z315,Z3430,Z7537,Z315⟩,⟨Z1311,Z4793,Z1311,Z1311⟩,⟨Z2006,Z5624,Z2006,Z2006⟩,⟨Z2672,Z6528,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z595 74),Z3637,(R (R (R Z7668 u21 21) u85 85) u118 118),(R u74 Z595 74)⟩,⟨(R u32 Z1424 32),Z5097,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2178 74),Z5780,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2924 113),(R (R Z6971 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3842,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1577 32),Z5266,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2314,Z6108,Z2314,Z2314⟩,⟨Z3051,Z7121,Z3051,Z3051⟩⟩,⟨⟨Z1113,Z4301,Z1113,Z1113⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5423,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u112 Z2434 112),Z6348,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3229,Z7374,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),(R u112 (R u96 Z3300 96) 112),(R (R Z7423 u21 21) u85 85),(R u4 Z158 4)⟩,⟨Z1194,Z4529,Z1194,Z1194⟩,⟨(R (R Z1894 u33 33) u53 53),Z5508,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2482 112),Z6428,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u4 Z366 4),Z3493,(R (R Z7577 u21 21) u85 85),(R u4 Z366 4)⟩,⟨(R u74 Z1349 74),Z4900,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2035 48),Z5695,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6616,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z660,Z3704,Z7699,Z660⟩,⟨Z1476,Z5144,Z1476,Z1476⟩,⟨Z2228,Z5825,Z2228,Z2228⟩,⟨Z2978,Z7065,Z2978,Z2978⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z3871,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1631 32),Z5308,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2341,(R Z6152 u118 118),Z2341,Z2341⟩,⟨Z3109,Z7150,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z249,Z3331,Z7458,Z249⟩,⟨(R u32 Z1219 32),Z4681,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z1931 34),Z5550,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z6461 u21 21) u85 85),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3555,Z7616,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1378,Z5007,Z1378,Z1378⟩,⟨(R u112 Z2076 112),Z5728,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2823,(R Z6674 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z706,Z3762,Z7804,Z706⟩,⟨(R Z1516 u85 85),Z5196,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2253 48),Z5856,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2996,Z7087,Z2996,Z2996⟩⟩,⟨⟨Z971,Z3985,Z971,Z971⟩,⟨(R u96 Z1656 96),Z5362,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),Z6252,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3152,(R (R Z7295 u21 21) u85 85),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3380,(R (R Z7508 u21 21) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4760,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1980,Z5579,Z1980,Z1980⟩,⟨Z2648,(R (R Z6483 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨(R u67 Z546 67),Z3610,(R (R Z7656 u21 21) u85 85),(R u67 Z546 67)⟩,⟨Z1402,Z5065,Z1402,Z1402⟩,⟨Z2136,Z5758,Z2136,Z2136⟩,⟨Z2864,Z6887,Z2864,Z2864⟩⟩,⟨⟨Z749,Z3816,Z749,Z749⟩,⟨(R u96 Z1549 96),Z5242,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2292,Z6032,Z2292,Z2292⟩,⟨Z3035,(R (R Z7107 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z1019,Z4197,Z1019,Z1019⟩,⟨Z1796,Z5393,Z1796,Z1796⟩,⟨(R u48 Z2406 48),Z6292,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3184,(R (R Z7335 u21 21) u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3439,Z7545,(R Z323 u3 3)⟩,⟨Z1322,Z4805,Z1322,Z1322⟩,⟨Z2014,Z5649,Z2014,Z2014⟩,⟨Z2676,Z6576,Z2676,Z2676⟩⟩,⟨⟨Z621,Z3644,(R (R Z7672 u21 21) u85 85),Z621⟩,⟨(R u32 Z1431 32),Z5106,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2191,Z5787,Z2191,Z2191⟩,⟨(R u113 Z2933 113),(R (R Z6976 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3852,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5274,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,(R (R Z6121 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3056,Z7125,Z3056,Z3056⟩⟩,⟨⟨Z1138,Z4337,Z1138,Z1138⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5430,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u48 Z2457 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3236,Z7386,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3317,(R (R Z7428 u21 21) u85 85),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R Z1198 u85 85),Z4573,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1900,Z5522,Z1900,Z1900⟩,⟨(R u112 Z2487 112),Z6440,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z383,Z3500,Z7587,Z383⟩,⟨Z1355,Z4910,Z1355,Z1355⟩,⟨(R u48 Z2047 48),Z5705,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2797,Z6632,Z2797,Z2797⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3716,Z7708,(R (R Z669 u69 69) u73 73)⟩,⟨Z1485,Z5152,Z1485,Z1485⟩,⟨Z2235,Z5832,Z2235,Z2235⟩,⟨Z2984,(R (R Z7070 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z3877,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5332,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2345,Z6160,Z2345,Z2345⟩,⟨(R (R Z3127 u53 53) u57 57),Z7155,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z261,Z3339,Z7484,Z261⟩,⟨(R u96 Z1235 96),Z4709,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u34 Z1937 34),Z5558,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2605 113),(R (R Z6465 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,Z3561,(R (R Z7635 u21 21) u85 85),Z512⟩,⟨Z1383,Z5046,Z1383,Z1383⟩,⟨(R (R Z2104 u33 33) u57 57),Z5738,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2831,(R Z6684 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z724,Z3767,Z7822,Z724⟩,⟨(R u32 Z1521 32),Z5205,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z5860,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3005,Z7091,Z3005,Z3005⟩⟩,⟨⟨(R Z984 u81 81),Z4009,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5370,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2378 112),Z6268,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3156,Z7309,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3393,Z7513,(R Z299 u66 66)⟩,⟨Z1287,Z4769,Z1287,Z1287⟩,⟨Z1989,Z5585,Z1989,Z1989⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6488 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z556 67),Z3616,(R (R Z7660 u21 21) u85 85),(R u67 Z556 67)⟩,⟨Z1407,Z5069,Z1407,Z1407⟩,⟨(R u34 Z2150 34),Z5767,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2873,(R (R Z6920 u21 21) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z764,Z3823,Z764,Z764⟩,⟨(R u96 Z1559 96),Z5253,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,(R (R Z6053 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3043,(R (R Z7112 u21 21) u85 85),Z3043,Z3043⟩⟩,⟨⟨(R Z1036 u68 68),Z4229,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u67 Z1800 67),Z5405,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2410 48),(R (R Z6303 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3207,(R (R Z7339 u21 21) u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3447,(R Z7559 u118 118),(R u67 Z333 67)⟩,⟨(R Z1333 u10 10),Z4820,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2018,Z5660,Z2018,Z2018⟩,⟨Z2680,(R Z6584 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z628,Z3651,(R (R Z7676 u21 21) u85 85),Z628⟩,⟨(R u96 Z1445 96),Z5116,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,Z5798,Z2204,Z2204⟩,⟨(R u113 Z2939 113),(R (R Z6980 u21 21) u85 85),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3858,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1601 96),Z5284,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,Z6125,Z2329,Z2329⟩,⟨Z3080,Z7138,Z3080,Z3080⟩⟩,⟨⟨(R Z1147 u118 118),Z4373,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5460,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u48 Z2467 48),Z6376,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3254,Z7403,Z3254,Z3254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3261,Z7412,(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1169 u21 21),Z4441,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1871,Z5480,Z1871,Z1871⟩,⟨(R u112 Z2475 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z346,Z3456,(R (R Z7570 u21 21) u85 85),Z346⟩,⟨(R u74 Z1339 74),Z4854,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2025,Z5679,Z2025,Z2025⟩,⟨Z2748,Z6596,Z2748,Z2748⟩⟩,⟨⟨(R Z639 u9 9),Z3670,(R (R (R Z7681 u21 21) u85 85) u118 118),(R Z639 u9 9)⟩,⟨(R u96 Z1456 96),Z5137,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,Z5811,Z2217,Z2217⟩,⟨Z2962,Z7055,Z2962,Z2962⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z3863,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1606 96),Z5298,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,Z6139,Z2334,Z2334⟩,⟨Z3099,Z7143,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3322,(R (R Z7433 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R u32 Z1206 32),Z4625,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5537,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z6450 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z404 u68 68),Z3528,Z7608,(R Z404 u68 68)⟩,⟨Z1369,Z4932,Z1369,Z1369⟩,⟨(R u112 Z2064 112),Z5713,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6652,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z694 u10 10),Z3735,Z7780,(R Z694 u10 10)⟩,⟨Z1504,Z5173,Z1504,Z1504⟩,⟨Z2240,Z5837,Z2240,Z2240⟩,⟨Z2989,Z7078,Z2989,Z2989⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z3882,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),Z5338,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z6236,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3139,(R Z7164 u118 118),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3357,Z7494,(R Z269 u2 2)⟩,⟨(R u96 Z1244 96),Z4743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1959,Z5564,Z1959,Z1959⟩,⟨(R u113 Z2616 113),(R (R Z6472 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3570,(R (R Z7640 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨Z1390,Z5058,Z1390,Z1390⟩,⟨Z2110,Z5745,Z2110,Z2110⟩,⟨Z2836,Z6698,Z2836,Z2836⟩⟩,⟨⟨Z739,Z3793,Z739,Z739⟩,⟨(R u32 Z1532 32),Z5221,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z5866,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7098,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z996,Z4041,Z996,Z996⟩,⟨Z1765,Z5378,Z1765,Z1765⟩,⟨(R u112 Z2389 112),Z6278,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3166,Z7318,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z309,Z3424,Z7520,Z309⟩,⟨(R (R Z1306 u73 73) u81 81),Z4779,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1996,Z5608,Z1996,Z1996⟩,⟨Z2669,Z6512,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z573 4),Z3632,(R (R Z7665 u21 21) u85 85),(R u4 Z573 4)⟩,⟨(R u32 Z1418 32),Z5083,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2168,Z5776,Z2168,Z2168⟩,⟨Z2891,(R Z6954 u118 118),Z2891,Z2891⟩⟩,⟨⟨Z774,Z3830,Z774,Z774⟩,⟨(R u32 Z1574 32),Z5263,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2311,Z6076,Z2311,Z2311⟩,⟨Z3048,(R (R Z7117 u21 21) u85 85),Z3048,Z3048⟩⟩,⟨⟨(R Z1041 u68 68),Z4257,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6328,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3225,Z7371,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u48 (R u32 Z3280 32) 48),Z7419,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1181,Z4501,Z1181,Z1181⟩,⟨Z1886,Z5492,Z1886,Z1886⟩,⟨(R u112 Z2479 112),Z6414,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z356,Z3465,(R (R Z7574 u21 21) u85 85),Z356⟩,⟨(R u74 Z1343 74),Z4870,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2029,Z5686,Z2029,Z2029⟩,⟨(R (R Z2755 u50 50) u53 53),Z6604,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z644 u9 9),Z3699,(R (R Z7685 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1466,Z5141,Z1466,Z1466⟩,⟨Z2225,Z5815,Z2225,Z2225⟩,⟨(R (R Z2970 u50 50) u57 57),Z7061,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z922,Z3868,Z922,Z922⟩,⟨(R u32 Z1627 32),Z5304,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2338,Z6146,Z2338,Z2338⟩,⟨Z3104,(R Z7147 u118 118),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3326,Z7455,(R u1 Z212 1)⟩,⟨(R u32 Z1215 32),Z4661,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u34 Z1925 34),Z5543,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2550 113),(R (R Z6458 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3540,Z7612,(R u74 Z501 74)⟩,⟨Z1375,Z4971,Z1375,Z1375⟩,⟨(R u112 Z2071 112),Z5720,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2818,Z6668,Z2818,Z2818⟩⟩,⟨⟨(R u74 Z703 74),Z3759,Z7797,(R u74 Z703 74)⟩,⟨(R Z1513 u85 85),Z5185,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2247 48),Z5850,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2993,(R (R Z7083 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨(R u67 Z968 67),Z3886,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1653 96),Z5357,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3145,Z7170,Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z288,Z3372,(R (R Z7505 u21 21) u85 85),Z288⟩,⟨Z1255,Z4752,Z1255,Z1255⟩,⟨(R (R Z1975 u98 98) u118 118),Z5575,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2645,(R (R Z6480 u21 21) u85 85),Z2645,Z2645⟩⟩,⟨⟨(R u67 Z543 67),Z3578,(R (R Z7653 u21 21) u85 85),(R u67 Z543 67)⟩,⟨Z1399,Z5062,Z1399,Z1399⟩,⟨(R (R Z2133 u73 73) u97 97),Z5749,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2840,Z6708,Z2840,Z2840⟩⟩,⟨⟨Z746,Z3810,Z746,Z746⟩,⟨(R u96 Z1546 96),Z5230,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z5872,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3029,Z7104,Z3029,Z3029⟩⟩,⟨⟨(R u4 Z1009 4),Z4109,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5388,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z6286,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3180,Z7325,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z316,Z3433,Z7538,Z316⟩,⟨Z1312,Z4794,Z1312,Z1312⟩,⟨Z2007,Z5625,Z2007,Z2007⟩,⟨Z2673,Z6532,Z2673,Z2673⟩⟩,⟨⟨(R Z616 u68 68),Z3639,(R (R Z7669 u21 21) u85 85),(R Z616 u68 68)⟩,⟨(R u32 Z1425 32),Z5100,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2181 74),Z5784,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u113 Z2927 113),(R (R Z6973 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3845,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5267,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2315,Z6114,Z2315,Z2315⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩,⟨⟨Z1114,Z4305,Z1114,Z1114⟩,⟨(R u4 Z1828 4),Z5425,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2435 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3233,Z7375,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),(R u112 (R u96 Z3306 96) 112),(R (R Z7425 u21 21) u85 85),(R u4 Z159 4)⟩,⟨(R Z1195 u85 85),Z4553,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5513,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R Z6432 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u4 Z372 4),Z3495,Z7580,(R u4 Z372 4)⟩,⟨(R u74 Z1350 74),Z4902,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2039 48),Z5697,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2787,Z6620,Z2787,Z2787⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3706,Z7705,(R (R Z665 u69 69) u73 73)⟩,⟨Z1478,Z5145,Z1478,Z1478⟩,⟨Z2229,Z5827,Z2229,Z2229⟩,⟨Z2979,Z7066,Z2979,Z2979⟩⟩,⟨⟨(R Z931 u81 81),Z3872,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1636 32),Z5309,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,Z6154,Z2342,Z2342⟩,⟨Z3115,Z7151,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z250,Z3333,Z7459,Z250⟩,⟨(R u32 Z1221 32),Z4685,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1932,Z5551,Z1932,Z1932⟩,⟨(R u113 Z2602 113),(R (R Z6462 u21 21) u85 85),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3557,Z7617,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1380,Z5020,Z1380,Z1380⟩,⟨Z2079,Z5730,Z2079,Z2079⟩,⟨Z2827,(R Z6676 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z714 74),Z3763,Z7806,(R u74 Z714 74)⟩,⟨(R Z1517 u85 85),Z5198,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2254 48),Z5857,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z2997,Z7088,Z2997,Z2997⟩⟩,⟨⟨(R u67 Z972 67),Z3989,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u96 Z1657 96),Z5363,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z6258,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3153,Z7303,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3384,(R (R Z7509 u21 21) u85 85),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4762,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1981,Z5581,Z1981,Z1981⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6484 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z547 67),Z3613,(R (R Z7657 u21 21) u85 85),(R u67 Z547 67)⟩,⟨Z1404,Z5066,Z1404,Z1404⟩,⟨(R u34 Z2138 34),Z5759,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2865,(R (R Z6889 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z761,Z3817,Z761,Z761⟩,⟨(R u96 Z1556 96),Z5247,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3037,(R (R Z7109 u21 21) u85 85),Z3037,Z3037⟩⟩,⟨⟨Z1022,Z4205,Z1022,Z1022⟩,⟨Z1797,Z5394,Z1797,Z1797⟩,⟨(R u48 Z2407 48),Z6300,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3191,(R (R Z7336 u21 21) u85 85),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3443,Z7550,(R Z326 u3 3)⟩,⟨(R Z1328 u10 10),Z4807,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2015,Z5657,Z2015,Z2015⟩,⟨Z2677,Z6578,Z2677,Z2677⟩⟩,⟨⟨Z622,Z3645,(R (R (R Z7673 u21 21) u85 85) u118 118),Z622⟩,⟨(R u32 Z1432 32),Z5107,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z5788,Z2193,Z2193⟩,⟨(R u113 Z2934 113),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3854,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1598,Z5277,Z1598,Z1598⟩,⟨Z2326,(R (R Z6122 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3075,Z7126,Z3075,Z3075⟩⟩,⟨⟨(R Z1142 u85 85),Z4345,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1850,Z5441,Z1850,Z1850⟩,⟨(R u48 Z2461 48),Z6360,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3248,Z7397,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3318,(R (R (R Z7429 u21 21) u85 85) u118 118),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨Z1199,Z4577,Z1199,Z1199⟩,⟨Z1905,Z5524,Z1905,Z1905⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6444,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z395,Z3501,Z7597,Z395⟩,⟨Z1360,Z4915,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z5706,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2807,(R Z6636 u118 118),Z2807,Z2807⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3719,Z7710,(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1490 u21 21),Z5156,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2236,Z5833,Z2236,Z2236⟩,⟨Z2985,Z7073,Z2985,Z2985⟩⟩,⟨⟨Z936,Z3878,Z936,Z936⟩,⟨(R u96 Z1645 96),Z5334,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2346,Z6162,Z2346,Z2346⟩,⟨(R (R Z3130 u53 53) u57 57),Z7156,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z262,Z3341,(R (R Z7489 u21 21) u85 85),Z262⟩,⟨(R u96 Z1236 96),Z4713,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u34 Z1941 34),Z5560,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2612 113),(R (R Z6466 u21 21) u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z518,Z3563,(R (R Z7636 u21 21) u85 85),Z518⟩,⟨Z1385,Z5053,Z1385,Z1385⟩,⟨(R (R Z2105 u9 9) u33 33),Z5741,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2832,(R Z6686 u118 118),Z2832,Z2832⟩⟩,⟨⟨Z735,Z3769,Z7842,Z735⟩,⟨(R u32 Z1522 32),Z5208,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z5862,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3006,Z7092,Z3006,Z3006⟩⟩,⟨⟨Z989,Z4017,Z989,Z989⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5373,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2385 112),Z6270,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3157,Z7311,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z300,Z3394,Z7514,Z300⟩,⟨(R (R Z1301 u73 73) u81 81),Z4773,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨Z2663,(R (R Z6490 u21 21) u85 85),Z2663,Z2663⟩⟩,⟨⟨Z557,Z3617,(R (R Z7661 u21 21) u85 85),Z557⟩,⟨Z1408,Z5070,Z1408,Z1408⟩,⟨(R u34 Z2153 34),Z5770,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2876,Z6921,Z2876,Z2876⟩⟩,⟨⟨Z765,Z3825,Z765,Z765⟩,⟨(R u96 Z1560 96),Z5255,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2306,(R (R Z6054 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3044,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3044,Z3044⟩⟩,⟨⟨Z1037,Z4237,Z1037,Z1037⟩,⟨(R u67 Z1801 67),Z5408,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u48 Z2411 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R Z3208 u118 118),(R (R Z7340 u21 21) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z336,Z3451,Z7562,Z336⟩,⟨Z1335,Z4839,Z1335,Z1335⟩,⟨Z2019,Z5661,Z2019,Z2019⟩,⟨(R u113 Z2718 113),Z6586,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z632,Z3661,(R (R Z7677 u21 21) u85 85),Z632⟩,⟨(R u96 Z1446 96),Z5122,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,Z5801,Z2205,Z2205⟩,⟨Z2942,(R (R Z6981 u21 21) u85 85),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1602 96),Z5287,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨Z3086,Z7139,Z3086,Z3086⟩⟩,⟨⟨Z1148,Z4381,Z1148,Z1148⟩,⟨(R (R Z1867 u68 68) u98 98),Z5463,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u48 Z2471 48),Z6380,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3255,Z7404,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3262,Z7414,(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1172 u21 21),Z4445,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1873,Z5484,Z1873,Z1873⟩,⟨(R u112 Z2476 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3460,(R (R Z7571 u21 21) u85 85),(R Z350 u69 69)⟩,⟨Z1340,Z4860,Z1340,Z1340⟩,⟨Z2026,Z5681,Z2026,Z2026⟩,⟨Z2749,Z6598,Z2749,Z2749⟩⟩,⟨⟨(R Z640 u9 9),Z3680,(R (R Z7682 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R u96 Z1457 96),Z5138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,Z5812,Z2218,Z2218⟩,⟨Z2965,(R (R Z7056 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z3864,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1607 96),Z5299,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,Z6140,Z2335,Z2335⟩,⟨Z3100,Z7144,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3323,Z7435,(R u1 Z201 1)⟩,⟨(R u32 Z1209 32),Z4633,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5538,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2512 113),(R (R Z6451 u21 21) u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z405 u68 68),Z3530,Z7609,(R Z405 u68 68)⟩,⟨Z1371,Z4940,Z1371,Z1371⟩,⟨(R u112 Z2065 112),Z5714,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2815,(R Z6656 u118 118),Z2815,Z2815⟩⟩,⟨⟨Z695,Z3739,Z7783,Z695⟩,⟨Z1505,Z5178,Z1505,Z1505⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨Z2990,Z7079,Z2990,Z2990⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z3883,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),Z5339,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z6238,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3141,(R Z7165 u118 118),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3359,(R (R Z7501 u21 21) u85 85),(R Z270 u2 2)⟩,⟨(R u96 Z1245 96),Z4745,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5565,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2617 113),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3572,(R (R Z7641 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨Z1395,Z5059,Z1395,Z1395⟩,⟨Z2115,Z5746,Z2115,Z2115⟩,⟨Z2837,Z6700,Z2837,Z2837⟩⟩,⟨⟨Z740,Z3794,Z740,Z740⟩,⟨(R u32 Z1533 32),Z5224,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z5869,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7099,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z998,Z4053,Z998,Z998⟩,⟨Z1770,Z5380,Z1770,Z1770⟩,⟨(R u112 Z2390 112),Z6280,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3167,Z7319,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z310,Z3427,Z7531,Z310⟩,⟨Z1307,Z4784,Z1307,Z1307⟩,⟨Z2002,Z5621,Z2002,Z2002⟩,⟨Z2670,(R Z6516 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R Z588 u10 10),Z3633,(R (R Z7666 u21 21) u85 85),(R Z588 u10 10)⟩,⟨(R u32 Z1419 32),Z5087,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2169 74),Z5778,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2892 u118 118),(R (R Z6959 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z775,Z3831,Z775,Z775⟩,⟨(R u32 Z1575 32),Z5264,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2312,(R Z6084 u118 118),Z2312,Z2312⟩,⟨Z3049,Z7119,Z3049,Z3049⟩⟩,⟨⟨Z1095,Z4273,Z1095,Z1095⟩,⟨(R u34 Z1820 34),Z5417,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2432 112),Z6336,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3226,(R Z7372 u118 118),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u48 (R u32 Z3283 32) 48),Z7421,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1184,Z4505,Z1184,Z1184⟩,⟨(R (R Z1892 u33 33) u53 53),Z5502,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6424,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u4 Z359 4),Z3488,(R (R Z7575 u21 21) u85 85),(R u4 Z359 4)⟩,⟨(R u74 Z1347 74),Z4875,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨(R (R Z2756 u50 50) u53 53),Z6608,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z647,Z3701,(R (R Z7686 u21 21) u85 85),Z647⟩,⟨Z1472,Z5142,Z1472,Z1472⟩,⟨Z2226,Z5816,Z2226,Z2226⟩,⟨(R (R Z2971 u50 50) u57 57),Z7062,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z924,Z3869,Z924,Z924⟩,⟨(R u32 Z1628 32),Z5305,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2339,Z6148,Z2339,Z2339⟩,⟨Z3105,Z7148,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3327,(R Z7456 u118 118),(R Z218 u21 21)⟩,⟨(R u32 Z1216 32),Z4665,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1927,Z5547,Z1927,Z1927⟩,⟨(R u113 Z2552 113),(R (R Z6459 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3542,(R Z7613 u118 118),(R u74 Z504 74)⟩,⟨Z1376,Z4978,Z1376,Z1376⟩,⟨(R u112 Z2073 112),Z5721,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2821,Z6670,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z704 74),Z3760,Z7800,(R u74 Z704 74)⟩,⟨(R Z1514 u85 85),Z5186,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2248 48),Z5851,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2994,Z7084,Z2994,Z2994⟩⟩,⟨⟨Z969,Z3973,Z969,Z969⟩,⟨(R u96 Z1654 96),Z5359,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3147,Z7172,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z289,Z3375,(R (R Z7506 u21 21) u85 85),Z289⟩,⟨(R Z1275 u9 9),Z4754,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5576,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2646,(R (R Z6481 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z544,Z3579,(R (R Z7654 u21 21) u85 85),Z544⟩,⟨Z1400,Z5063,Z1400,Z1400⟩,⟨(R (R Z2134 u73 73) u97 97),Z5750,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2841,Z6710,Z2841,Z2841⟩⟩,⟨⟨Z747,Z3811,Z747,Z747⟩,⟨(R u96 Z1547 96),Z5233,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z5942,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3031,Z7105,Z3031,Z3031⟩⟩,⟨⟨Z1016,Z4113,Z1016,Z1016⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5389,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2404 48),Z6288,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3181,(R (R Z7332 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z320,Z3434,Z7539,Z320⟩,⟨Z1314,Z4796,Z1314,Z1314⟩,⟨Z2009,Z5647,Z2009,Z2009⟩,⟨Z2674,Z6572,Z2674,Z2674⟩⟩,⟨⟨Z618,Z3641,(R (R Z7670 u21 21) u85 85),Z618⟩,⟨(R u32 Z1426 32),Z5103,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2183 u98 98),Z5785,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2928 113),(R (R Z6974 u21 21) u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3847,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z5269,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2316,Z6118,Z2316,Z2316⟩,⟨Z3054,(R Z7123 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R Z1119 u21 21),Z4309,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u34 Z1830 34),Z5427,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2436 112),(R (R Z6354 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3234,Z7377,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),(R u112 (R u96 Z3309 96) 112),(R (R Z7426 u21 21) u85 85),(R u4 Z160 4)⟩,⟨(R Z1196 u85 85),Z4557,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5516,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2484 112),Z6434,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z377,Z3496,Z7582,Z377⟩,⟨Z1351,Z4903,Z1351,Z1351⟩,⟨(R u48 Z2041 48),Z5702,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2795,Z6624,Z2795,Z2795⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3708,Z7706,(R (R Z666 u69 69) u73 73)⟩,⟨Z1479,Z5146,Z1479,Z1479⟩,⟨Z2230,Z5828,Z2230,Z2230⟩,⟨Z2982,Z7068,Z2982,Z2982⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z3874,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),Z5312,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,Z6156,Z2343,Z2343⟩,⟨Z3121,Z7152,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z251,Z3335,Z7468,Z251⟩,⟨(R u96 Z1229 96),Z4689,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1934,Z5555,Z1934,Z1934⟩,⟨(R u113 Z2603 113),(R (R Z6463 u21 21) u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3559,(R Z7625 u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1381,Z5028,Z1381,Z1381⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨Z2828,(R Z6680 u118 118),Z2828,Z2828⟩⟩,⟨⟨(R u74 Z715 74),Z3764,Z7815,(R u74 Z715 74)⟩,⟨(R Z1518 u85 85),Z5202,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2255 48),Z5858,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z2998,Z7089,Z2998,Z2998⟩⟩,⟨⟨(R u67 Z979 67),Z3993,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1658 96),Z5368,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z6260,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3154,Z7305,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3385,(R (R Z7510 u21 21) u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1281,Z4763,Z1281,Z1281⟩,⟨Z1984,Z5582,Z1984,Z1984⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6485 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z548,Z3614,(R (R Z7658 u21 21) u85 85),Z548⟩,⟨Z1405,Z5067,Z1405,Z1405⟩,⟨(R u34 Z2141 34),Z5764,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2866,(R Z6896 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z762,Z3820,Z762,Z762⟩,⟨(R u96 Z1557 96),Z5248,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2301,Z6044,Z2301,Z2301⟩,⟨Z3041,(R (R Z7110 u21 21) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z1028,Z4213,Z1028,Z1028⟩,⟨(R u67 Z1798 67),Z5401,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2408 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3205 u118 118),(R (R Z7337 u21 21) u85 85),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3445,Z7551,(R u67 Z331 67)⟩,⟨(R Z1330 u10 10),Z4816,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2016,Z5658,Z2016,Z2016⟩,⟨Z2678,Z6580,Z2678,Z2678⟩⟩,⟨⟨Z626,Z3647,(R (R Z7674 u21 21) u85 85),Z626⟩,⟨(R u96 Z1440 96),Z5109,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2202,Z5792,Z2202,Z2202⟩,⟨(R u113 Z2936 113),(R (R Z6978 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3855,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1599 96),Z5280,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,(R (R Z6123 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3077,Z7127,Z3077,Z3077⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4353,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1852,Z5453,Z1852,Z1852⟩,⟨(R u48 Z2462 48),Z6366,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3250,Z7398,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3319,(R (R Z7430 u21 21) u85 85),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R Z1200 u85 85),Z4581,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1911,Z5526,Z1911,Z1911⟩,⟨(R u113 Z2506 113),Z6446,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z400 u68 68),Z3503,Z7601,(R Z400 u68 68)⟩,⟨Z1362,Z4916,Z1362,Z1362⟩,⟨(R u48 Z2050 48),Z5707,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6640,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z671,Z3722,Z7717,Z671⟩,⟨Z1498,Z5160,Z1498,Z1498⟩,⟨Z2237,Z5834,Z2237,Z2237⟩,⟨Z2986,Z7075,Z2986,Z2986⟩⟩,⟨⟨Z941,Z3879,Z941,Z941⟩,⟨(R u96 Z1646 96),Z5335,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2347,Z6164,Z2347,Z2347⟩,⟨(R (R Z3131 u53 53) u57 57),Z7159,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z263,Z3351,Z7490,Z263⟩,⟨(R u96 Z1238 96),Z4717,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u34 Z1942 34),Z5561,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2613 113),(R (R Z6467 u21 21) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z3564,(R (R Z7637 u21 21) u85 85),Z519⟩,⟨Z1386,Z5055,Z1386,Z1386⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5742,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2833,(R Z6688 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z736,Z3771,(R Z7843 u118 118),Z736⟩,⟨(R u32 Z1523 32),Z5211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z5863,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3009,Z7093,Z3009,Z3009⟩⟩,⟨⟨Z990,Z4025,Z990,Z990⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5374,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2386 112),Z6272,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3158,Z7312,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z302,Z3395,Z7516,Z302⟩,⟨(R Z1302 u81 81),Z4774,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1993,Z5597,Z1993,Z1993⟩,⟨Z2664,(R (R Z6492 u21 21) u85 85),Z2664,Z2664⟩⟩,⟨⟨(R u67 Z558 67),Z3618,(R (R (R Z7662 u21 21) u85 85) u118 118),(R u67 Z558 67)⟩,⟨Z1409,Z5071,Z1409,Z1409⟩,⟨(R Z2159 u10 10),Z5771,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2887 u118 118),(R (R Z6934 u21 21) u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z771,Z3827,Z771,Z771⟩,⟨(R u96 Z1561 96),Z5257,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2308,(R (R Z6056 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3045,(R (R Z7114 u21 21) u85 85),Z3045,Z3045⟩⟩,⟨⟨(R Z1038 u68 68),Z4241,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1808,Z5412,Z1808,Z1808⟩,⟨(R u112 Z2428 112),Z6305,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3210 u118 118),(R (R Z7341 u21 21) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3452,Z7566,(R u67 Z343 67)⟩,⟨(R u74 Z1336 74),Z4843,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2020,Z5668,Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z633,Z3663,(R (R (R Z7678 u21 21) u85 85) u118 118),Z633⟩,⟨(R u96 Z1450 96),Z5127,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨Z2946,Z6990,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3860,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1603 96),Z5288,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2331,Z6128,Z2331,Z2331⟩,⟨Z3087,(R Z7140 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z1154,Z4389,Z1154,Z1154⟩,⟨(R (R Z1868 u68 68) u98 98),Z5464,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u112 Z2472 112),Z6392,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3258,Z7408,Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42071 ok42071)
