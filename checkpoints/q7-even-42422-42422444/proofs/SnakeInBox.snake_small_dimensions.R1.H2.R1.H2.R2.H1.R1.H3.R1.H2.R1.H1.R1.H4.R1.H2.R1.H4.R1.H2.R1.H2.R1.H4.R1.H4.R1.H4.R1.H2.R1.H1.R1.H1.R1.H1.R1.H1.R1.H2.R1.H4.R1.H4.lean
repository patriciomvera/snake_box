import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34338 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3342667) (lf 8781713126461723738162) (lf 286731)) (node (lf 1450033) (lf 7896134288639582126104) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 9298122883533751631926) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538449985582) (lf 9076545759876487626766) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5436219409) (lf 3244411) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 9150422815860589019164) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854716114) (lf 725162012774154252) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8121147449) (lf 16778215444) (lf 8121147449) (lf 8121147449))) (node (node (lf 981886983952629915) (lf 139651399532579) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107741) (lf 1080973872335814686) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 1107974029354909722) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824415) (lf 129752707727386) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 30239724216359) (lf 7600977371862391160848) (lf 30239724216359) (lf 30239724216359)) (node (lf 21878194254) (lf 900818893063749676) (lf 21878194254) (lf 21878194254)) (node (lf 1827033) (lf 78074720927756) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 135251071254566) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033385995) (lf 3424599) (lf 9224480033421971603530) (lf 5033385995)) (node (lf 16174686381) (lf 6862900449926877265948) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9372080998813587701818) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 9076680867865308987406) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243039680132481045) (lf 684626310546522128) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825655849) (lf 8043735265026314502172) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 725162012908371982) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243630683) (lf 84672461881366) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 990895282853224602) (lf 5829855753602429288464) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341883) (lf 8855419026968287068190) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 11945787425) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 9076870025646728658970) (lf 3195139) (lf 3195139))) (node (node (lf 3825541157) (lf 7600761203478323494936) (lf 3825541157) (lf 3825541157)) (node (lf 58829174300683) (lf 7600878309163263246382) (lf 58829174300683) (lf 58829174300683)) (node (lf 2023663) (lf 6125057699778824273932) (lf 2023663) (lf 2023663)) (node (lf 3309863) (lf 9224480013630762303526) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11611119757) (lf 3342691) (lf 11611119757) (lf 11611119757)) (node (lf 31339638579237) (lf 6641602571436743295004) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1135043458961997944) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 738675003700232212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959230615) (lf 1080947480969109528) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622825) (lf 9297915704756752678942) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 91270269943828) (lf 16711885015) (lf 16711885015)) (node (lf 139654822838458) (lf 130851950936086) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 105014032031887) (lf 7822122127965194256400) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 6863008542915004121128) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 15839010924) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 129753378816036) (lf 3260681) (lf 3260681))) (node (node (lf 130304007577765) (lf 900812294651707416) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 8855364992568851546158) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930667) (lf 130851279847436) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 115462277578826) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9961593105863934074890) (lf 3539313) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1098981675520925874) (lf 6862999529118679597084) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158293) (lf 9372026969911710318676) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684412239320891446) (lf 801731996492808212) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437539397643) (lf 963865983540641827) (lf 32437539397643) (lf 32437539397643)) (node (lf 138001260109979) (lf 7822239229252087496734) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 882794047717539862) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527037) (lf 6125057707475405668378) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319065) (lf 7895981161854204739600) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 7896134297435675148328) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1157560356110778418) (lf 14967070879) (lf 14967070879)) (node (lf 3326229) (lf 9076743930354720194596) (lf 3326229) (lf 3326229))) (node (node (lf 61026049777679) (lf 900819991233216536) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 8043618185729653817398) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554573168844) (lf 8781325797102559870990) (lf 138554573168844) (lf 138554573168844)) (node (lf 3195205) (lf 135255903092846) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1613989) (lf 3162451) (lf 9224443991430813040690) (lf 1613989)) (node (lf 7583703087) (lf 7896161310237346398232) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 1117002671233892410) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 115458251046926) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114910844559503) (lf 3391869) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841239) (lf 954873082634993692) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 747686058225090572) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 945863679390810132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 15944730714125) (lf 1117005965339246627) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 7822347315643144585246) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 11006910500) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099197104318) (lf 137449289236506) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100617059377319) (lf 9150512881256066826256) (lf 100617059377319) (lf 100617059377319)) (node (lf 14497161412) (lf 7896017206044386557996) (lf 14497161412) (lf 14497161412)) (node (lf 1810649) (lf 9395404812) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 8707664934791293583398) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217674763) (lf 3375457) (lf 9224444023316650246252) (lf 42334217674763)) (node (lf 8855234388183685070992) (lf 7822131141761518780444) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 1117005970708299854) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837104) (lf 8781713106670514438158) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 47830836387863) (lf 109960826740752) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 9529729038) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13946306041455445885018) (lf 90170020102166) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 17044242358287) (lf 6715299469142098378768) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 9298239963929923944478) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 13153894433) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 9224480007033692536858) (lf 3260675) (lf 3260675))) (node (node (lf 828759099802173604) (lf 6198817661073102192664) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328513094859710474) (lf 8855274920576303972398) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8121098281) (lf 91268860657676) (lf 8121098281) (lf 8121098281)) (node (lf 3506477) (lf 129754318340146) (lf 3506477) (lf 3506477)))) (node (node (node (lf 918828892453732493) (lf 3309929) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987412501) (lf 7822194192156302082076) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505596499) (lf 8855401038958056620110) (lf 185823505596499) (lf 185823505596499)) (node (lf 138555110105300) (lf 882790193923571732) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 31337759301653) (lf 1134992876326117404) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232283) (lf 8043555122140730982430) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 2105364) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 9224173760060007530518) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7010483411371519295630) (lf 6346391609265000529936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 9297978760649094119464) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 17248927854) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 137449960325156) (lf 3178765) (lf 3178765))) (node (node (lf 130303739076749) (lf 9371702677753190219800) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 7896161322331974303790) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 8707809035685718540300) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391803) (lf 135253487173706) (lf 3391803) (lf 3391803)))) (node (node (node (lf 113811198828687) (lf 3342709) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 900819991501651996) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 9372081014206750490710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204444672183) (lf 1062940778772611092) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029859659787) (lf 109963242799139) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126003273486450842) (lf 7600896314765679738910) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357961290) (lf 1071945232067444758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513899808129212) (lf 9076536759274302636058) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 417827) (lf 7822203192758487072784) (lf 417827) (lf 417827)) (node (lf 9445588753034933305504) (lf 9298113868637915480104) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 1062960573539254346) (lf 17114587343) (lf 17114587343)) (node (lf 3293463) (lf 9076870031144286797860) (lf 3293463) (lf 3293463))) (node (node (lf 91277957943850287122137102) (lf 9297978751853001097240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 1080973873946427446) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 7453178238191565750286) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342661) (lf 137455463252086) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 17716936720) (lf 3293523) (lf 9002956971651933814852) (lf 17716936720)) (node (lf 3288670225) (lf 9371909843336049639448) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 9298086856935755857978) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 135249460641806) (lf 16040714415) (lf 16040714415))) (node (node (lf 936845490254913678) (lf 3506557) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 135801968418967) (lf 1135017067730141212) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667603) (lf 17248124940) (lf 7986667603) (lf 7986667603)) (node (lf 1153058410180837560) (lf 1098989367538040852) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85837127663781805736280084) (lf 1117009263874179107) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 9150512888952648220702) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 11140382753) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 9224173762259030786074) (lf 1056889) (lf 1056889))) (node (node (lf 100067236446375) (lf 9372080975723843518480) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081294923) (lf 9371756731943835041836) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 6051207673089068548108) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 9076680881059448520742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378133375302656034) (lf 9150296715071022415900) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448521) (lf 1135023667752697940) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 738672804676943892) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033067543) (lf 1134986279256350736) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639157) (lf 9371927859933582409756) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 801729253887852558) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140443) (lf 9224110709665224228886) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882915343) (lf 7822104113566684741648) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 900815594260381736) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 13556596769) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 7453232293481722200100) (lf 3326211) (lf 3326211))) (node (node (lf 101166882300070) (lf 7600770210677578252312) (lf 101166882300070) (lf 101166882300070)) (node (lf 119860593524939) (lf 927851486078681134) (lf 119860593524939) (lf 119860593524939)) (node (lf 24160174120) (lf 8707610877302113878028) (lf 24160174120) (lf 24160174120)) (node (lf 3457327) (lf 137450899849266) (lf 3457327) (lf 3457327)))) (node (node (node (lf 43431850270731) (lf 3211631) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702591025331) (lf 9297933718055750565916) (lf 134702591025331) (lf 134702591025331)) (node (lf 14631469267) (lf 9298140911126400680014) (lf 14631469267) (lf 14631469267)) (node (lf 1135043461982617780) (lf 11006148628) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118757994471574) (lf 109962437394467) (lf 118757994471574) (lf 118757994471574)) (node (lf 94905178124558541550665754) (lf 7822203200455068467230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150562459341049888920) (lf 135250735710228) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658288700) (lf 8781559988681230073878) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 7822131135164449013776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 927851485676027944) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 16509747233) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 9076680879959936892964) (lf 3440913) (lf 3440913))) (node (node (lf 1062946280693858444) (lf 7822194189957278826520) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082885) (lf 9150548926545760272430) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 9529622542) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375425) (lf 134154512400466) (lf 3375425) (lf 3375425)))) (node (node (node (lf 927837191354318991) (lf 3309943) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 30239992635415) (lf 9371765730346996776988) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 9372081028500401651824) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114783959) (lf 11945787412) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368998033204142090) (lf 1080963973643681827) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124077) (lf 8855274911780210950174) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 747686059164614682) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227999) (lf 8707610884998695272474) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1315079681179164706) (lf 8043618164838932889616) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 178126521466949) (lf 9371909852132142661672) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 1107996569813041226) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 9224480012531250675748) (lf 3522841) (lf 3522841))) (node (node (lf 131403384938639) (lf 918844285347528728) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 7896134305132256542774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 90169483231246) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260743) (lf 9076680887656518287410) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1812045835) (lf 3424597) (lf 8781713139655863271498) (lf 1812045835)) (node (lf 11879702673) (lf 6346391615862070296604) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416656526) (lf 8855419042361449857082) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211053) (lf 8781451897892126474254) (lf 7584211053) (lf 7584211053))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 7896134290838605381660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1157555955514064908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 1126015363751493652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121506572230797) (lf 1135039055815114787) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 8043735266125826129950) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 882796797234806822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105593) (lf 9224281848650087874586) (lf 2105593) (lf 2105593))) (node (node (lf 2751782949) (lf 6715317487938654404632) (lf 2751782949) (lf 2751782949)) (node (lf 50032947060747) (lf 7896161321232462676012) (lf 50032947060747) (lf 50032947060747)) (node (lf 1712289) (lf 6051225687487578062860) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 8781596026274342125606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9887797121271134789642) (lf 3195235) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12215287987) (lf 900812294920142876) (lf 12215287987) (lf 12215287987)) (node (lf 16174948557) (lf 1144031966519083094) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 1071939182068416532) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118209782210711) (lf 109961363611672) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 900812295054360606) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 945844441963970574) (lf 5973385241) (lf 5973385241)) (node (lf 139654890217690) (lf 107762206408726) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 86441664369572614550765582) (lf 6420169578360718196752) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 8043564134837543878696) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 14093533217) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 97867541135396) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723149) (lf 8855148807692109463576) (lf 59927477723149) (lf 59927477723149)) (node (lf 14631420107) (lf 1144024268192858158) (lf 14631420107) (lf 14631420107)) (node (lf 8255299691) (lf 107761535320076) (lf 8255299691) (lf 8255299691)) (node (lf 3277107) (lf 130855037943876) (lf 3277107) (lf 3277107)))) (node (node (node (lf 25840603750411) (lf 3408241) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 7822203199355556839452) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 9372081009808703979598) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440148023) (lf 1071946878649925652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 1080958476085461027) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 900818892124225566) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195859) (lf 10066599958) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067245757) (lf 9002956946363166375958) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 7822176171160722800656) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 1117002670025932840) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 16778535034) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 9076707901557701165092) (lf 3178773) (lf 3178773))) (node (node (lf 26941189316623) (lf 7822203197156533583896) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871749) (lf 9372080992216517935150) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 6051207674188580175886) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506497) (lf 134156257230956) (lf 3506497) (lf 3506497)))) (node (node (node (lf 26939175854093) (lf 3506553) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 7822257242551085383708) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 111061479989322) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371592886) (lf 15838576660) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120409073885339) (lf 116561655005219) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 927851485004939294) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139035) (lf 801729254693158938) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711701987074490430) (lf 97866870046746) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12148088997) (lf 981894679593959440) (lf 12148088997) (lf 12148088997)) (node (lf 116561924391109) (lf 9372080988917983051816) (lf 116561924391109) (lf 116561924391109)) (node (lf 761937) (lf 1157560360137310318) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 115459861659686) (lf 3375389) (lf 3375389))) (node (node (lf 1071953480082833550) (lf 981894680130830360) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695823) (lf 7896161326730020814902) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 91268994875406) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195211) (lf 9002920932959310135346) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 17314365450) (lf 3457357) (lf 9076861031641613434930) (lf 17314365450)) (node (lf 3288719405) (lf 8855364980474223640600) (lf 3288719405) (lf 3288719405)) (node (lf 7449731087) (lf 9372026953419035902006) (lf 7449731087) (lf 7449731087)) (node (lf 17114734831) (lf 97866064740366) (lf 17114734831) (lf 17114734831))) (node (node (lf 82209907429036952849072140) (lf 3277179) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 9297996768450533867548) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098997070630109380) (lf 725164211797442572) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950812216) (lf 945853783786012692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119859250954395) (lf 1080976068271767587) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107381) (lf 1117002669354844190) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 747687708901818404) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578824383) (lf 130852219371546) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1324083581899038754) (lf 7896125277042280857616) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 118761216090308) (lf 7527082324569524437036) (lf 118761216090308) (lf 118761216090308)) (node (lf 1827025) (lf 9076437672385918910476) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 137450094542886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9814001127880497659915) (lf 3359067) (lf 9076870056433054236754) (lf 9814001127880497659915)) (node (lf 11879653521) (lf 900806797361922076) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 927853686846767180) (lf 5436465229) (lf 5436465229)) (node (lf 132507191877809) (lf 9224254820455253835790) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243039680132513813) (lf 711647908310794256) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825655833) (lf 9371900838335818137628) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 725164211931660302) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243630651) (lf 7231817313704694988822) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8117414157133615939724) (lf 6198790635077291409424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 9150566932148176764958) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 11946696754) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 9224443978236673507354) (lf 3219847) (lf 3219847))) (node (node (lf 335909) (lf 7895909108658213191704) (lf 335909) (lf 335909)) (node (lf 58829979607051) (lf 7822239238048180518958) (lf 58829979607051) (lf 58829979607051)) (node (lf 1958055) (lf 90169349013516) (lf 1958055) (lf 1958055)) (node (lf 3326247) (lf 107764085456946) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13758603405) (lf 3178857) (lf 13758603405) (lf 13758603405)) (node (lf 33538661834789) (lf 6862963500321660567580) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 1144050658216755320) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 747682203089190932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279767) (lf 1116976278524944408) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622809) (lf 6641602572536254922782) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 270356) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 134150485868566) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 7895909104260166680592) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 900819992306958376) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 17248911468) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 130852890460196) (lf 3293449) (lf 3293449))) (node (node (lf 130304007577741) (lf 7895963151853741735960) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 9150512897748741242926) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722712141) (lf 134149814779916) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424567) (lf 129755928952906) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9961593105864873598986) (lf 3178869) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098979476296319140) (lf 900818891990007836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972254741) (lf 9372081013107238862932) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684415537855774774) (lf 882796790993436692) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029725442059) (lf 1080959575597105187) (lf 50029725442059) (lf 50029725442059)) (node (lf 855787295844221082) (lf 7896026205547059920926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 909815645481811990) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131228) (lf 90170288537626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319057) (lf 900815592649768976) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 9298086847040151207976) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 909834887673495620) (lf 14967038159) (lf 14967038159)) (node (lf 3162391) (lf 9224317882944665042980) (lf 3162391) (lf 3162391))) (node (node (lf 11142112670088899641358) (lf 7600878297068635340824) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306155323589) (lf 8855274924974350483510) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554573168812) (lf 6051225688587089690638) (lf 138554573168812) (lf 138554573168812)) (node (lf 3227973) (lf 137454926381166) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13154680972) (lf 3195219) (lf 9076897060438632464434) (lf 13154680972)) (node (lf 3288703017) (lf 8043735262827291246616) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 8043699252721969889338) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191861423) (lf 129751902421006) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 792721505079378060) (lf 3416479) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135802505322675) (lf 963880281889751068) (lf 135802505322675) (lf 135802505322675)) (node (lf 65426915254355) (lf 9395511308) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315284664) (lf 1107993268392067092) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069845) (lf 1144027563506122787) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058221) (lf 7896134291938117009438) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 17248321572) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881518900173848766) (lf 7231925402294775332890) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745435815) (lf 9298086833846011674640) (lf 11745435815) (lf 11745435815)) (node (lf 14497218761) (lf 8043591158634331406380) (lf 14497218761) (lf 14497218761)) (node (lf 1810641) (lf 909804095509004300) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 7748515307749944885286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 9224480052113669275756) (lf 24740957921293)) (node (lf 1466419) (lf 7895918118056491204636) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1144027568472571982) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107209818288) (lf 9224434964440348983310) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447000599) (lf 927820693310300176) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 8855419025868775440412) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101206) (lf 10805690382) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13946306041455445884986) (lf 7231862349700968775702) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 34636696870935) (lf 900803498021683216) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 9372026940224896368670) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 13154656324) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 91270471270436) (lf 3285391) (lf 3285391))) (node (node (lf 828759099802173604) (lf 6420178589958019465240) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519691929477130) (lf 9150422825756193669166) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 24160174192) (lf 7231871351402665394188) (lf 24160174192) (lf 24160174192)) (node (lf 3522861) (lf 130853829984306) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 7895981168451274506268) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 9150548944137946316878) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110105268) (lf 1107970178647539732) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 84628054252200188107210772) (lf 783713199668355102) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450035) (lf 9297933719155262193694) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885001) (lf 107762944606228) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019261) (lf 7748515298953851863062) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191075032088930599054) (lf 6862900443329807499280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564861) (lf 900822191330246696) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 16375513121) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 7748515306650433257508) (lf 3244301) (lf 3244301))) (node (node (lf 130304812884109) (lf 6641602569237720039448) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 9298113871936450363438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 9224443970540092112908) (lf 59930564993069) (lf 59930564993069)) (node (lf 3473723) (lf 137452510462026) (lf 3473723) (lf 3473723)))) (node (node (node (lf 95668115996815) (lf 3211639) (lf 95668115996815) (lf 95668115996815)) (node (lf 31339772796967) (lf 7896026204447548293148) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 9150666044325327929434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 1071947978161569812) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738740763) (lf 109963377033251) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 7822257243650597011486) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357961242) (lf 1157560354231730198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 91269800181786) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1351717) (lf 7822239221555506102288) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1071967772794011722) (lf 14966972575) (lf 14966972575)) (node (lf 3326231) (lf 9224443983734231646244) (lf 3326231) (lf 3326231))) (node (node (lf 97318524477583) (lf 9371765728147973521432) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 1117002670965456950) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8781343811501069385742) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 7453367409167124955186) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 17717067792) (lf 3342675) (lf 9076743947946906239044) (lf 17717067792)) (node (lf 7583703057) (lf 9372026936926361485336) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 9371873833230728282170) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 137448483930126) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 936845490254913676) (lf 3539325) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015642742935) (lf 1144024266984898588) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151127) (lf 882794047046451212) (lf 5839151127) (lf 5839151127)) (node (lf 2056315) (lf 1071972167417741332) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 1117010363385823267) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 9298086841542593069086) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 11141390374) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 8781532969282489057306) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 5829873772398985314328) (lf 1384489) (lf 1384489)) (node (lf 58829174317131) (lf 9297978762848117375020) (lf 58829174317131) (lf 58829174317131)) (node (lf 2105561) (lf 82472767504396) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 9002920926362240368678) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9887652997286160605194) (lf 3514795) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1378133375436873762) (lf 9297870667660967264284) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948559) (lf 1080981571735781462) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 10066509844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033116695) (lf 702645107102547992) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639145) (lf 9372080982320913285148) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 882794047180668942) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140411) (lf 91269531746326) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52231030431771) (lf 7895891089861657165840) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 7600842277067709333544) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 13557309514) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7748380198661611896868) (lf 3350935) (lf 3350935))) (node (node (lf 101166882300068) (lf 7822131139562495524888) (lf 101166882300068) (lf 101166882300068)) (node (lf 119860593524939) (lf 954873083842953262) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449976939) (lf 9002758782482003574796) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 111063828348996) (lf 3506479) (lf 3506479)))) (node (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996995749) (lf 6862972507520915324956) (lf 103915996995749) (lf 103915996995749)) (node (lf 14631485651) (lf 9371927887421373104206) (lf 14631485651) (lf 14631485651)) (node (lf 2023543) (lf 882795691481792532) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454294) (lf 954855485616750627) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11585104751533025091610) (lf 7895990176750040891422) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 137449758998548) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 9076707893861119770646) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 7895918111459421437968) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 954873083440300072) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 16510099574) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 7748542328248197529636) (lf 3457297) (lf 3457297))) (node (node (lf 1062952877965025420) (lf 7895981166252251250712) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323595) (lf 9298122879135705120814) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 801718802353127438) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408193) (lf 135254024044626) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113261375897743) (lf 3375481) (lf 113261375897743) (lf 113261375897743)) (node (lf 65424633258023) (lf 900822190524940316) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785989) (lf 88520082333708) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114783927) (lf 13153894420) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404369013426501156891) (lf 1116992771199516707) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094124061) (lf 9150422816960100646942) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 10335035418) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634747966) (lf 8781397861293667696666) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1315079681447600162) (lf 927851484065415184) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 117111747322053) (lf 8855419032465845207080) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 1108000967859552338) (lf 778321) (lf 778321)) (node (lf 3244315) (lf 97867675353126) (lf 3244315) (lf 3244315))) (node (node (lf 131404458745999) (lf 927851484602286104) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 8855364996966898057270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 8781388847497343172622) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293511) (lf 9224254840246463135794) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 5033271307) (lf 3490133) (lf 9224434997425697816650) (lf 5033271307)) (node (lf 16174686383) (lf 6420178592157042720796) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 9150566947541339553850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210993) (lf 9002812826777043746830) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 8043708243428550230044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1098966829160628236) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002907) (lf 1071986461069115412) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 121508719730843) (lf 1144046255204073507) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341815) (lf 8043744273325080887326) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 909818394999078950) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 8781596019677272358938) (lf 2105585) (lf 2105585))) (node (node (lf 2751782949) (lf 6862891440528599253016) (lf 2751782949) (lf 2751782949)) (node (lf 58829040082955) (lf 9298122878036193493036) (lf 58829040082955) (lf 58829040082955)) (node (lf 9445732885817342951584) (lf 6125012663782550487052) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 9002956955159259398182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10537279629) (lf 3228003) (lf 10537279629) (lf 10537279629)) (node (lf 12483723443) (lf 7895963154052764991516) (lf 12483723443) (lf 12483723443)) (node (lf 14027432081) (lf 1117012567778066522) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 1098960780235292692) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100066162573463) (lf 918817891967852568) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416622745) (lf 7822176178857304195102) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 1107974028549603342) (lf 8120901657) (lf 8120901657)) (node (lf 139654890217658) (lf 111060741341206) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 87421577519247) (lf 6862891436130552741904) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 9297942731852075089960) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 14094180434) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 107763145932836) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865974057410572) (lf 9297870665461944008728) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 7600977388355065577518) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 111060070252556) (lf 7449960523) (lf 7449960523)) (node (lf 3309875) (lf 134153572876356) (lf 3309875) (lf 3309875)))) (node (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 7895990175650529263644) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995624981) (lf 9150548947436481200212) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826975031351) (lf 1098968476816801812) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044376608779) (lf 1135001672419213347) (lf 17044376608779) (lf 17044376608779)) (node (lf 105015911276699) (lf 8043591150937750011934) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 10805755926) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067180253) (lf 9076743922658138800150) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270353) (lf 9297915697060171284496) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 1135017068535447592) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 16778272890) (lf 14967070935) (lf 14967070935)) (node (lf 3195157) (lf 9224281854147646013476) (lf 3195157) (lf 3195157))) (node (node (lf 61026184060967) (lf 7895990173451506008088) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 8043618184630142189620) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 82472901722126) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 135255768875116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5435957263) (lf 3539321) (lf 5435957263) (lf 5435957263)) (node (lf 93694038668630720082395158) (lf 7896044218846057807900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 725157614727577612) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 15972810772) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 117661166649379) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 954873082769211422) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 882794047985975322) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889967) (lf 107762474844186) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12148121765) (lf 1080973871396290576) (lf 12148121765) (lf 12148121765)) (node (lf 21878194254) (lf 6641611587432091074604) (lf 21878194254) (lf 21878194254)) (node (lf 1056857) (lf 1126030759531855982) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 129753513033766) (lf 3391773) (lf 3391773))) (node (node (lf 1071961176731410574) (lf 1080973871933161496) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465167) (lf 9371900852629469298742) (lf 5436465167) (lf 5436465167)) (node (lf 13503584177088541573198) (lf 7453232281387094294542) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3244363) (lf 9224281861844227407922) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1351821) (lf 3490125) (lf 9003083062545895768114) (lf 1351821)) (node (lf 3288719401) (lf 9298086838244058185752) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330831) (lf 981894682412531770) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175194319) (lf 107761669537806) (lf 16175194319) (lf 16175194319))) (node (node (lf 97316511015053) (lf 3342715) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107859607) (lf 9371783744745506291740) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 738678858970333196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554777) (lf 1107983372787269652) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119859250970779) (lf 1135019264605519907) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107373) (lf 7600977379558972555294) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356763) (lf 11006148641) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099734106334) (lf 134150754304026) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1324087979945549858) (lf 7822347307946563190800) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118761216090308) (lf 7600869300864496861228) (lf 118761216090308) (lf 118761216090308)) (node (lf 2105567) (lf 693631310173995020) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 7231925408891845099558) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155085) (lf 3391835) (lf 9076897078030818508882) (lf 1155085)) (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 954876384122667086) (lf 7583965263) (lf 7583965263)) (node (lf 132507057660081) (lf 9224281842053018107918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 774698303698001936) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101266) (lf 738678859104550926) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827243499579) (lf 7748326147769501958166) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224588) (lf 6346364587667236257808) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309023) (lf 9298140884738121613342) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 11946434610) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 9076897047244492931098) (lf 3227907) (lf 3227907))) (node (node (lf 97318121824421) (lf 8043483061248158040088) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063703115) (lf 7600896323561772761134) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2023591) (lf 7231862344203410636812) (lf 2023591) (lf 2023591)) (node (lf 3391789) (lf 111062620389426) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13758734477) (lf 3211625) (lf 13758734477) (lf 13758734477)) (node (lf 29140480991253) (lf 7527046286976412385308) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 9150566957436944203852) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 10334978068) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 109961632047132) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 6862963501421172195358) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1318932) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 135249997512726) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 105014031999119) (lf 8043483056850111528976) (lf 105014031999119) (lf 105014031999119)) (node (lf 1056831) (lf 7822239234749645635624) (lf 1056831) (lf 1056831)) (node (lf 1826911) (lf 15972810785) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 134151425392676) (lf 3326217) (lf 3326217))) (node (node (lf 103915460010125) (lf 8855193843688383250456) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 9298086850338686091310) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712109) (lf 135249326424076) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522871) (lf 130855440597066) (lf 3522871) (lf 3522871)))) (node (node (node (lf 96217938927759) (lf 3277173) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675319574692) (lf 8043591149838238384156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 51132995510293) (lf 9150666042126304673878) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114800375) (lf 909818389160312852) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738724379) (lf 1116988373152940067) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 8043600158137004769310) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694811) (lf 1157540563022135318) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131196) (lf 7231862351899992031258) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 303139) (lf 7527055287578597376016) (lf 303139) (lf 303139)) (node (lf 2105521) (lf 9371873823335123632168) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 1126007669787672644) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 9076861023945032040484) (lf 3211543) (lf 3211543))) (node (node (lf 11142328850567662002214) (lf 7822239225953552613400) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130306155323533) (lf 9150422830154240180278) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957301805228) (lf 6125012664882062114830) (lf 131957301805228) (lf 131957301805228)) (node (lf 3260741) (lf 135256305746036) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 2751668241) (lf 3227987) (lf 9224471013028577312818) (lf 2751668241)) (node (lf 3288702993) (lf 9371900836136794882072) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491851) (lf 8043708259921224646714) (lf 131406606491851) (lf 131406606491851)) (node (lf 17114718415) (lf 130851414065166) (lf 17114718415) (lf 17114718415))) (node (node (lf 936836693155233932) (lf 3441021) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 100617327796375) (lf 981894680399265820) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 10805673996) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 945866977925742612) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069837) (lf 963886874261880867) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 8043708244528061857822) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 882795697723179044) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 9002812833374113513498) (lf 1056895) (lf 1056895))) (node (node (lf 12282306727) (lf 9371900831738748370960) (lf 12282306727) (lf 12282306727)) (node (lf 118761216090308) (lf 8855247897879028072492) (lf 118761216090308) (lf 118761216090308)) (node (lf 2105565) (lf 945832893064839180) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 8707745999584586399782) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 8043492070646436053020) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 963886881912307796) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731607728) (lf 9003083042754686468110) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447049751) (lf 1080943082922598416) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825541145) (lf 9150566931048665137180) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951382) (lf 9530515470) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13946297033705294348346) (lf 8781388851895389683734) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52228882915351) (lf 7526956208386795044880) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 13154394180) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 6567788577942053109796) (lf 3293443) (lf 3293443))) (node (node (lf 96768366002340) (lf 6862900447727854010392) (lf 96768366002340) (lf 96768366002340)) (node (lf 12175328519692063694858) (lf 9297996778346138517550) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 197920146980904) (lf 7453232280287582666764) (lf 197920146980904) (lf 197920146980904)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023)))) (node (node (node (lf 17043571204107) (lf 3178861) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593222676) (lf 8043555121041219354652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 9298122896727891165262) (lf 119861130461395) (lf 119861130461395)) (node (lf 136355885252788) (lf 1125984577425457172) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 119309428007063) (lf 109961766264862) (lf 119309428007063) (lf 119309428007063)) (node (lf 67624193450011) (lf 6862972508620426952734) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564270233) (lf 111061479538708) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419804) (lf 9002893895968383074326) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627843104918) (lf 900806796556615696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564857) (lf 7822257249148155150376) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 16375881844) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 8781532974780047196196) (lf 3211535) (lf 3211535))) (node (node (lf 846773498580074636) (lf 900814493674995736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939107644646129676) (lf 9371900848231422787630) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 9224479999337111142412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506491) (lf 129756465823826) (lf 3506491) (lf 3506491)))) (node (node (node (lf 113260302041231) (lf 3252619) (lf 113260302041231) (lf 113260302041231)) (node (lf 31339772698647) (lf 8043600157037493141532) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 9298276025712291807322) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 1098969576328445972) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738707979) (lf 954863182198259747) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 7896044219945569435678) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1125988427595989014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 7231871359099246788634) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 7896026197850478526480) (lf 29140078370853) (lf 29140078370853)) (node (lf 21743894597) (lf 8855401018067335692328) (lf 21743894597) (lf 21743894597)) (node (lf 17114587295) (lf 1157555959674814538) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 9076897052742051069988) (lf 3424537) (lf 3424537))) (node (node (lf 131403519221903) (lf 900822190256504856) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 1144024268729729078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574827) (lf 9076491716680959082510) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211591) (lf 7748515314347014651954) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 17717067800) (lf 3375445) (lf 9224444001326417690692) (lf 17717067800)) (node (lf 11879702701) (lf 9372080980121890029592) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065200842) (lf 8043735281518988918842) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1144046262788145326) (lf 7231925395697705566222) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 7600977378459460927516) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 1157532865769537548) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979499) (lf 1098993765584617492) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 85837127663781805736230924) (lf 1144031961552699427) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 9371873817837565493278) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 17248337958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 9076680874462378754074) (lf 2105599) (lf 2105599))) (node (node (lf 26940786663461) (lf 6346382606463792283672) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435877294091) (lf 8043618180232095678508) (lf 43435877294091) (lf 43435877294091)) (node (lf 1777825) (lf 7231799293808627335180) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 9076707902657212792870) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9887797112474236461066) (lf 3539297) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 9371657643955939688476) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 1117010368754810966) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 882787994900283412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985504407) (lf 810731499300347928) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 6715371534432717832222) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 1157532865903755278) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 7748380190965030502422) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798358) (lf 5829873768000938803216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 7822203205952626606120) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 13557047370) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 8781397866791225835556) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 13826097355) (lf 1080973873409556526) (lf 13826097355) (lf 13826097355)) (node (lf 8255283307) (lf 9076545758776975998988) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 115461874925636) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460787) (lf 900815593455075356) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 9298239990318203011150) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 909817289648668692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 972878685320454294) (lf 1116985074618007587) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 103916399648923) (lf 8043564129339985739806) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278171) (lf 738678859641421846) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792886373586534460) (lf 9224281846451064619030) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270367) (lf 8043492064049366286352) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 963880282695057448) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 17248993398) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 8781559996377811468324) (lf 3490065) (lf 3490065))) (node (node (lf 1062952877763625100) (lf 900815593186639896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 9371909855430677545006) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148749316948012) (lf 882783596853755918) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3440961) (lf 137453047332946) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 7527109337371195686940) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206611) (lf 10805583892) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310192311) (lf 13556596756) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404369013426366930954) (lf 1144014369366392867) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 9297996769550045495326) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 10805788698) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 9076545766473557393434) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413531813) (lf 954873081829687312) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963909) (lf 9298239969427482083368) (lf 13758963909) (lf 13758963909)) (node (lf 1056863) (lf 1157555961956515948) (lf 1056863) (lf 1056863)) (node (lf 3277083) (lf 107763280150566) (lf 3277083) (lf 3277083))) (node (node (lf 855780697969049742) (lf 954873082366558232) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854107422429315212) (lf 9298086854736732602422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 9076536752677232869390) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342663) (lf 7748542335944778924082) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1812062219) (lf 3539285) (lf 9224444004624952574026) (lf 1812062219)) (node (lf 11879686313) (lf 6641539521041959993372) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200782) (lf 9298140900131284402234) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 111225898279995991998988336) (lf 9076599803072016171022) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1243022086335823893) (lf 3506559) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 9076653869361651826838) (lf 9298086840443081441308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1107974028415385612) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732002875) (lf 1108019656671526932) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 846764701413228684) (lf 1144050653250650147) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341807) (lf 9298122870339612098590) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1157540564095877158) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 9076743924857162055706) (lf 3162371) (lf 3162371))) (node (node (lf 335911) (lf 900805697581842456) (lf 335911) (lf 335911)) (node (lf 58829979639883) (lf 900818893197967406) (lf 58829979639883) (lf 58829979639883)) (node (lf 876579) (lf 84671790792716) (lf 876579) (lf 876579)) (node (lf 3227943) (lf 9076743931454231822374) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13758505101) (lf 3260771) (lf 13758505101) (lf 13758505101)) (node (lf 12483739827) (lf 8043537106642709839900) (lf 12483739827) (lf 12483739827)) (node (lf 16174948553) (lf 1135039060915486832) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 1107967979624251412) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 117658348617879) (lf 954846689523687448) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622837) (lf 7895963155152276619294) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 1107963582316724238) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 115458787917846) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 105014032031895) (lf 900805697044971536) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325167) (lf 9371729708147047514152) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 17248698450) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 111061680865316) (lf 3178761) (lf 3178761))) (node (node (lf 90673421238059478307602444) (lf 9371657641756916432920) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 7822347324439237607470) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255266891) (lf 115458116829196) (lf 8255266891) (lf 8255266891)) (node (lf 3326259) (lf 135253084520516) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9961448981879765196810) (lf 3482023) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 846777897163571364) (lf 8043564128240474112028) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 64327135158341) (lf 9298122900026426048596) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923154006) (lf 1107975676205760532) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437673631771) (lf 109962840096803) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610995) (lf 6863008537417445982238) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626341195851) (lf 17248206870) (lf 67626341195851) (lf 67626341195851)) (node (lf 139105067180221) (lf 8781713111068560949270) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319071) (lf 6641602564839673528336) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 1144024267790204968) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 17249026170) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 8781596025174830497828) (lf 3277077) (lf 3277077))) (node (node (lf 34637770711055) (lf 8855220865286147522584) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629963) (lf 7822338320538517733428) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 7231799294908138962958) (lf 132507057627309) (lf 132507057627309)) (node (lf 3547567) (lf 137454792163436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 8043618171436002656284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 88520081440780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147509) (lf 16375513108) (lf 8121147509) (lf 8121147509))) (node (node (lf 102265185861787) (lf 131954818023459) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094009373) (lf 963880282023968798) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 909815645750247450) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889951) (lf 111061009776666) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 98967590600869) (lf 1117002668415320080) (lf 98967590600869) (lf 98967590600869)) (node (lf 2670670) (lf 6715425585324827770924) (lf 2670670) (lf 2670670)) (node (lf 106390194915959185433296928) (lf 6051171644292049518604) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 130853024677926) (lf 3440925) (lf 3440925))) (node (node (lf 8781505959783715618958) (lf 1135017067461705752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731147) (lf 8855401025763917086774) (lf 7449731147) (lf 7449731147)) (node (lf 13503584177088541573166) (lf 8781397854696597929998) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3260747) (lf 8781596032871411892274) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 1613965) (lf 3539277) (lf 9076870038840868192306) (lf 1613965)) (node (lf 3288719377) (lf 9371873814539030609944) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 1080973874214862906) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 111060204470286) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059469) (lf 3375485) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 927851484870721564) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269854716100) (lf 1157515273583230988) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641107641) (lf 1125997771565187092) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 1080977167783411747) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 8043699237328807100446) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 11007172644) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 135250265948186) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324087980348203042) (lf 7896134284241535614992) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 13960290500) (lf 7822230229749414133804) (lf 13960290500) (lf 13960290500)) (node (lf 1826977) (lf 747674506507747340) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 7748434242956652068902) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42332338626571) (lf 3318163) (lf 9224471030620763357266) (lf 42332338626571)) (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1080977173689270350) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731837136) (lf 9076743918260092289038) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 30238650343447) (lf 783705503086960656) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176150) (lf 747686058359308302) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 67627146502203) (lf 9224065673668950442006) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1302559) (lf 6420151563962208682000) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9371927861033094037534) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 17248436274) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 9224470999834437779482) (lf 3252619) (lf 3252619))) (node (node (lf 101716168335525) (lf 9371648634557661675544) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175256455500821782538) (lf 8043618181331607306286) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16510730406) (lf 9076536751577721241612) (lf 16510730406) (lf 16510730406)) (node (lf 3457325) (lf 115460666966066) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552966797) (lf 3260777) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 7600833263271384809500) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505580115) (lf 7896161339924160348238) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 801725399422943252) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677910037) (lf 1116978477548199964) (lf 1677910037) (lf 1677910037)) (node (lf 67624059232307) (lf 7527046288075924013086) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885013) (lf 1056788) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084829) (lf 137449020801046) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 122606218043535) (lf 9371648630159615164432) (lf 122606218043535) (lf 122606218043535)) (node (lf 1056825) (lf 7896026211044618059816) (lf 1056825) (lf 1056825)) (node (lf 6376087639) (lf 15973228654) (lf 6376087639) (lf 6376087639)) (node (lf 3457291) (lf 135250937036836) (lf 3457291) (lf 3457291))) (node (node (lf 130304812884133) (lf 9297915701458217795608) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 9371873826633658515502) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 137448349712396) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359035) (lf 134153975529546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 113810124972175) (lf 3309941) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675520925860) (lf 6863008536317934354460) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 9372062999808240975958) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672215) (lf 945847186716147732) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 32437673615371) (lf 1144009971319816227) (lf 32437673615371) (lf 32437673615371)) (node (lf 1126004373065261210) (lf 900822190659158046) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 1062938032812687382) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 8781388854094412939290) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 319523) (lf 7600842263873569800208) (lf 319523) (lf 319523)) (node (lf 2105505) (lf 7896161319033439420456) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 945866983227408458) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 9224434976534976888868) (lf 3277079) (lf 3277079))) (node (node (lf 11142328850567662002190) (lf 7896026202248525037592) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130306960629957) (lf 963880283634581558) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554371571884) (lf 84671925010446) (lf 138554371571884) (lf 138554371571884)) (node (lf 3293509) (lf 137455329034356) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 145138219417616) (lf 3277139) (lf 8781560013969997512772) (lf 145138219417616)) (node (lf 7583703085) (lf 9298122867041077215256) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 8855364999165921312826) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 134149948997646) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135801968418983) (lf 1080973872201596956) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054867) (lf 9396297740) (lf 6376054867) (lf 6376054867)) (node (lf 1153058410315055288) (lf 1062960569982205972) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85835946946058649289785356) (lf 1080980466318344227) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 8855364983772758523934) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 1107975679092113444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 9076599809669085937690) (lf 1056893) (lf 1056893))) (node (node (lf 12282355879) (lf 9298122862643030704144) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 9150395803058917769260) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 1125976880844013580) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 9002893904764476096550) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378131176279400482) (lf 8855148809891132719132) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448525) (lf 1080980472224153684) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597390000) (lf 9224443971639603740686) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1252047977422454807) (lf 1116971880478433296) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639513) (lf 9298140883638609985564) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 17248141326) (lf 1777753) (lf 1777753)) (node (lf 13946306040904549089338) (lf 9076536757075279380502) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 34636696870927) (lf 7600743184681767469072) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 6641602578033813061672) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 17248583748) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 7231871364596804927524) (lf 3318163) (lf 3318163))) (node (node (lf 101166412513444) (lf 900806797093486616) (lf 101166412513444) (lf 101166412513444)) (node (lf 120410416455883) (lf 9371783754641110941742) (lf 120410416455883) (lf 120410416455883)) (node (lf 24160108584) (lf 7748380185467472363532) (lf 24160108584) (lf 24160108584)) (node (lf 3440943) (lf 135251876560946) (lf 3440943) (lf 3440943)))) (node (node (node (lf 25839664226315) (lf 3244397) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716973740197) (lf 8855211860285916020764) (lf 101716973740197) (lf 101716973740197)) (node (lf 14363033811) (lf 9371909873022863589454) (lf 14363033811) (lf 14363033811)) (node (lf 138554908508340) (lf 747687700647411732) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 101165808427158) (lf 927828389891694622) (lf 101165808427158) (lf 101165808427158)) (node (lf 67623924949019) (lf 900815593589293086) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 129753177489428) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419772) (lf 9076680872263355498518) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104910) (lf 7526983229984559317008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 8043618178033072422952) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 17248977012) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 9002893903664964468772) (lf 3244303) (lf 3244303))) (node (node (lf 1062952877965025444) (lf 7527046284777389129752) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114897932) (lf 8855401021365870575662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 738668406630416398) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 130855977467986) (lf 3350935) (lf 3350935)))) (node (node (node (lf 113261375783055) (lf 3277175) (lf 113261375783055) (lf 113261375783055)) (node (lf 34638307680295) (lf 9297978754052024352796) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 9372081016405773746266) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 1107976775717404692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404224882845128286218) (lf 963870381587218467) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124085) (lf 8043618172535514284062) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 738678859909857306) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243729007) (lf 7748380193164053757978) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1315075283132653602) (lf 9297978747454954586128) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 21743960133) (lf 9298122875837170237480) (lf 21743960133) (lf 21743960133)) (node (lf 778333) (lf 1098989370558283850) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 9224471005331995918372) (lf 3490073) (lf 3490073))) (node (node (lf 105015105872015) (lf 8043618169236979400728) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 7822347328837284118582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929839) (lf 6125057700878335901710) (lf 62129856929839) (lf 62129856929839)) (node (lf 3227975) (lf 8781532982476628590642) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1006739467) (lf 3391829) (lf 9224480030123436720196) (lf 1006739467)) (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728590) (lf 8043744288718243676218) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974385) (lf 8707664921597154050062) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 8043699236229295472668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667543) (lf 1062938032141598732) (lf 7986667543) (lf 7986667543)) (node (lf 69827377979483) (lf 1108000964973576212) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103914386186381) (lf 1117024657037197347) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 7896161313535881281566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224362949183415074970) (lf 1157522971909570598) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105597) (lf 9224254827052323602458) (lf 2105597) (lf 2105597))) (node (node (lf 31338833174565) (lf 6420169582758764707864) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 7600977387255553949740) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105553) (lf 7748308127873434304524) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 8707809049979369701414) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9887797121270329483274) (lf 3162467) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 102266796671155) (lf 6862945485923151052828) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 1135024767264325718) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 945838390622994452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 837753097467224088) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622839) (lf 6862945487022662680606) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 909815644944941070) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 97866601611286) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798350) (lf 6198808649475800924176) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 7895990182247599030312) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 17248632906) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 9002758795676143108132) (lf 3482023) (lf 3482023))) (node (node (lf 59926403915789) (lf 8043492068447412797464) (lf 59926403915789) (lf 59926403915789)) (node (lf 14631403723) (lf 1117002670428586030) (lf 14631403723) (lf 14631403723)) (node (lf 7315742795) (lf 97865930522636) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 129755526299716) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43433863553039) (lf 3375473) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573477) (lf 7600842270470639566876) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 9372062995410194464846) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511223) (lf 945846087204503572) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118759605141657) (lf 918828887084204067) (lf 118759605141657) (lf 118759605141657)) (node (lf 138001394393267) (lf 6862999530218191224862) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978075) (lf 1157516373765963798) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245805) (lf 8781596017478249103382) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270365) (lf 900812294114836496) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 1080973873006903336) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 16778215457) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 9002920925262728740900) (lf 3522833) (lf 3522833))) (node (node (lf 1433647) (lf 7600842268271616311320) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 8855419035764380090414) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788191944845393964) (lf 1098956382188765198) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3473729) (lf 130857722298476) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 7600896313666168111132) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470319301) (lf 1319041) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 14093533204) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404369013426501148682) (lf 113263120072739) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074925) (lf 9371783745845017919518) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 17248239642) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186097745982) (lf 9224119719063502241818) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11611218085) (lf 963880281084444688) (lf 11611218085) (lf 11611218085)) (node (lf 14295867589) (lf 9372026945722454507560) (lf 14295867589) (lf 14295867589)) (node (lf 761945) (lf 1126029660020228204) (lf 761945) (lf 761945)) (node (lf 3293467) (lf 111061815083046) (lf 3293467) (lf 3293467))) (node (node (lf 1071961176731410598) (lf 963880281621315608) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8707854109071898083468) (lf 9371873831031705026614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324303) (lf 9224110705267177717774) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162443) (lf 8781560004074392862770) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 5033287691) (lf 3359063) (lf 9076897073632771997770) (lf 5033287691)) (node (lf 11879686289) (lf 6715326497336932417564) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770998050958) (lf 9371927876426256826426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107217) (lf 8781532962685419290638) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243039678521868309) (lf 3539327) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825655861) (lf 7896161312436369653788) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1125988426924900364) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727731871803) (lf 6051225692985136201750) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990879889489084556) (lf 5756068777307456864272) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 9371909846634584522782) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 1157560355305472038) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 9224434971037418749978) (lf 3187075) (lf 3187075))) (node (node (lf 3288670245) (lf 7526974227183351070744) (lf 3288670245) (lf 3288670245)) (node (lf 50033081278475) (lf 6863008546213539004462) (lf 50033081278475) (lf 50033081278475)) (node (lf 23757406242) (lf 8781343810401557757964) (lf 23757406242) (lf 23757406242)) (node (lf 3260711) (lf 9076897053841562697766) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 9371702679952213475356) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 1144046260170244208) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 1125982378402168852) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 963870386419859607) (lf 963853888912646168) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416524441) (lf 8043537107742221467678) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 88521021014036) (lf 14564384969) (lf 14564384969)) (node (lf 138555311210682) (lf 129752439291926) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 122606218076311) (lf 7600761199080276983824) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 900818892795314216) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 15838576673) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 115459727441956) (lf 3211529) (lf 3211529))) (node (node (lf 97318390243469) (lf 6715371531134182948888) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 7896134300734210031662) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 137452107808836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9961593097067841052682) (lf 3506545) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9002857885867424759972) (lf 9297942725255005323292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 9371909876321398472788) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684415537923153974) (lf 11140382740) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50029859676187) (lf 927837185984806947) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 900819991635869726) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195803) (lf 1157522970835828758) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067049149) (lf 9224443976037650251798) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319069) (lf 7600833256674315042832) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 7822347321140702724136) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 882803394304573490) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 9002956954059747770404) (lf 3293461) (lf 3293461))) (node (node (lf 61027123585063) (lf 900818891721572376) (lf 61027123585063) (lf 61027123585063)) (node (lf 121509793849485) (lf 7896044233139708969014) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 7748308128972945932302) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 134156391448686) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 8855274910680699322396) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573217476) (lf 76974471151628) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147481) (lf 16509747220) (lf 8121147481) (lf 8121147481))) (node (node (lf 119857371906203) (lf 136352864600099) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107757) (lf 981894680533483550) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 945844442769276954) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889919) (lf 115459056353306) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1368103) (lf 1135017066924834832) (lf 1368103) (lf 1368103)) (node (lf 2670678) (lf 6862999537914772619308) (lf 2670678) (lf 2670678)) (node (lf 1827037) (lf 6124958620587021942796) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 134151559610406) (lf 3473693) (lf 3473693))) (node (node (lf 1071961176664227982) (lf 1144024266716463128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302214671) (lf 9150548930943806783542) (lf 5302214671) (lf 5302214671)) (node (lf 13503521126143666798638) (lf 9002758783581515202574) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3293515) (lf 9224317890641246437426) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p34338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac436a4c1f8a5e0c0436a8111156322443c0c8330f012a1660f8ab1150a03ac51a4c1fa2322bdc06f8c1e8f1733dc6ae82cf1a4d1cee39d878aa233039406e8b26852f0d841a982970b4a0a6a88bc44b08fd44561b28361036543660ac852f012a443a3b6c8770ed91f563ea83489a3f43641a4481b8b2e164c1c58d1e8e731ce440d47c58e761f123e0c8970f81444e2c9836706c2035a888c8790edf20cc3b7510f8602045287ec63521f9358638d87151ac230fa886c78510511d4e3b6887710591cde39b87528f0b225c3c250f5a1ea2062885c7b710d721fc435503f80ea004a6b0c5a916b9347e38d8715187d33ae6b08ceb1a3d1d5e39d8756a06340fc2cf47a5a0621e9241bc8370b3d216e39b885aa2130d94883c36103612fb638a910517d9073e0ba81cea20b165c2c9838aa2070dfc880c36f21ff413c3f550fd85f61b52444c88b111143ee3ca87e7904e1f9a87cc4d30912114a87bc5e1217a192287ac877111943ce0ba82668ee31cec3b850f182ea06aa877c36d0fbf167c3ef90ed90fa20da875c2e1047931ae00f83a8988b1c6c38c8c450b9a31aa874c4490e53000c40788550e51439e17080fca1cb04ec07f50e38f321cf643e873ca1c342040c350df80760492850c7a321420dfa86ec24b02e5436e38a85690b35294686d82f505e2294286dca4305fe2a0a86cc7350fa91dee3bd8114a1af0d4c2c2814e8243057c09050d38afa434c37a50d58afa4294869c895105143462278510a19f015c02a89aa992b08540e9462f8e3610f43174c93992632541b450cd8e3618ba865c9b100a6275a3e9c7d30691432605689e295f30ebc1f94acf95f2015c02a8ace95f32be40298bb0a18f431c1a450bb82ea06ca43ac4b30ef520c639d88348e6b1cd443a477b8afa1dec445882a821f42ec087481791161e92091c15f0a82011c09148059116205a3d4c739106215f2295c2ff0a56174c0de83cf0f5220cc40250c78fa2225644b8894a18b0ebc288476590fe1d92861c4cb0d1d1dce4368772990f0b74143823c990b321c6428368a1830874185817503991efe43b87be84bf05d4185825ea17f0c2c10e8368819f058406750bd86e60e3285dc78106921ce43ec50b99a4e348c1b450b79a2634541b450b58b6e39e2664ccc519920da206ac16101a942ce19882e6829305741998148901b424c406508986024222856c86d0e9d1f1e44b87c68df31c342aa86f8a14b1c3437c50898e1e14bc1a481150fa641f6445877aa0c30d2442d885d0fad40c6445885898df203462ac86d1101207e44b881e909b21f44264c21a102060a3cfc8390b3d1d9e3cf86a390aa1d9a350c71b0e2e1c5462c85f318a91a5638b87150d2a1a7435186a718dd1a5638b87150d2a307c34d8c208d2b1a8434a8c1c8f731ee41be4c91904e1fca393ccf70e4e16846488d549a1719641bf4c91a0fa1c9c38b87150d761c6c856861503ae059c35c84d3058a429438c8c91211219f46a790610c96342c818823f030605c4858d0670f3142260bf87190b2e164c1b28361000e0e0c002903103562d62648cd37004232446649089000642be3928772a15b1c5c38a86b909a642941fc8d3700420e9c3fcc7f90e471c8c3f6837c874f1c6c38b83ad074e16dc1dd85e11a85429639385a10e2e1c5435c84d3214a3554855c491089242a640590a78e461fb41bf50a58e2e1c5435c85071a791cce39987a2a1471e8c1c090a18e661fd284fc7230fda0e023a6c87f0e991ee63f988270f411cae3dc872b213b1ca4001509b892242661c09097889242563f6887f1015424e43687fa8e4f1c5c38a87270d7141b600c902f86e21c7e3ef871f0e3b1c740014d2f82ce41b23cbc7330f2d1c9e3938d3d0e2e41f42c685850e4e1444269871b0e32164c1b2835b1a5e1924325906108aa08fc23f8007039a178c0b38d0b088e32446a18809036e1c7c3c681729a5f35246a784d302ce34bc817859f107a1cac407844708c23322697c71b0e2e17841dd83d91a5e1174848c447211f0dc4846d04f10114126001904902e51d6643e8758a1170064844c10901e92fce2fc85f317e541e60b39078a10f41ec2234811904e2042842c59f088e20f4841c855101d42062cf879b10fe20e283fc3d90bc141f638b871506b60d4c17186baa0f7204441387baa0f307840c347278a0e1c9a83bc19b030941d60b38273208f167c8238232a0e717841dd9058a0e30424051506fa06a1eda675c27119d541b61398232a0d720f42cf50698f6a419e43e878ca0cb418c823859ea0c7091c118474990fa1d2282ec2490b3e08c4823c83d107721543dc472590da1c92393cd4909a61c6c38b905d0bc21c9c2dd8d368e4f0eec26990630e4e20ec82350638ff633dc69b80210755418638c871704ae192a82fd05507594176817816719ee34dc010859f07fa20fc1d6905b904e1ffa82cc3ab0ff61c9c82bc7250005415681d87faa0a740f43fc50518fee413e43e87dea08341043cd472f8b3e20fc396c72f0e5a000a826c59f107e1cbc39681670005412e00190498f1a21f438e4039821200e2823c1670b3d41161c090438fda410639187218e42000a81fc839207b21fc3f6503b8e4e40e641d859ea06f21b441d503590fe1e6a819c1671a2940c60cd8d0aa05f16cc6a1502d82ce061a117c169045d) (ReplayFast.packedGroup 6 0x134c65782970b4a355439382e3074e34f42488449101e215441e85a51aaa34f424885930b0a12942d18d490e3244143508bab031e062c4208b430bda195c489859e874f1c9c67b835306b61c5438b86bb05c60a5c2d28d550b46352435c84d30e32141c8a38d37220a206c2dd83fd0042063c0c58c11074e2d0c3fd865710da242481c4727852e16946aa85a31a921c5438b86b90d76164c2c2850d01f6142c8a38d3d094a01cc248818f166d0a5e38a87170d720d941a9836106b642dc393850d1a6e1aec17085970b0a0a5c2d081f71a9210541fe87ff17410a5e38a87170d760d941a9836106b642dc39382e1052d2eae38a8c38966f1c64039818b166e21042f88bf10cae312a420c71b0e32319432b8bfc8d431a84146818d17562f3c42085f3173d2eae248849719c92e7e38d8c328d430d941b086a096730a34061481b86ce16141b2836106a601cc0a6828d0d4308e40c8869582f206ca14bc7150e2e1ae435d85930b0a0d841ad835305320b8c07d850b220a44242528b4301862ec466b8ceb04ea345a0c3c6950d4232bc6ae8d490e321c541b2836106b60d4c40d85a5206607dc85b8297167219e4134829119ba061c69e84930e3644148848bab179e17cc6194187a0660d6c1a98ba5220a44241738bcf16e617c42f9818696e72f3c38d8b730d32301a5b9c71b0e2e30f259cc5a50b721c642c9858506b60d4c2448677047a0b9c5cf84a7220a44242848bcf16860ee41fc83810fde21b44298b7316722cf42ff4b738e361c5c0c085f316ea1a5c5b9429786ca0d4c1b0835b103616940fb90331aba35242dc87190e2a0b9485c8bdf0cf209a414b8c010f16411a5efc67706ca0d6c1b0835321720b942d290b7220a44245e78b4304e233742518c011a7a0d6c1a982e51aba1c6c2c6858519ee144c3c584e5183217cc5d3481b9a92357438d87190e2e1c542cb859306ca0d6c6aa86ef103618646a185e10bc60f641f08383039a2f3c0ba8c430c9644e25e8cc9107012f3e38c87151ac2310a5dcc6af18de11225d5c8410e361c545d58187177217c45da4bab99ae124c68e41878f72061a3f9c8270fe60df2420c71b0e32210259ec5a9176d2ce638b8715167a2cec34b8b389753031c4e04ba58a12114a5cfc13b18892d0609d80c2966f1c6438a881b18ce16a45b8484197a22cdc2d48bce9073451438d8715181e17cc60947a38e361c6438a8ba5175e2eac5d48b9f0cae17c46bc46a18d2a164c2c285a30b4232bc20883b90f46142441c84a50d42442407d8bdf17fd1e8e38d8715082218540eb83b506ca0d4c1b085a306b642dc6ae90330e2e0b9c5a0823b047a09a40c387a30f9e21042cf85b51a86178c1f08be382f607325a0c35b06a60b9c2d08d5506ca0d842d190b721720a643c5827316812f7e88980bc96871c6c38c8b4317d216a45f54b418b461c6c38c8be317ca16a48848b40976333ac139827919bd1c8e84081848d2b1c6c38c87170e2a165c2c98695195e357469b85bd0e4635245d885a5228e35541fe86ef1036315c30c867d1a8630ac87b8d4e9763352469b871b0b2e16141b2835303ee10541fe9109220a314c5d84ba199ba1c6c1b2836106b60d4c85c829704e22fb45f98ba08e470d941b0835b06a6168c2d090b720661c8c0eb910917fe04ec622826921c120e66aa836506a60d841ad90b71aba0b9485c829904e631445ef47238b4640cc38d87150c2a0fe42cf8723107131161b3859306c2035c05d4bff9aaa0d941a9836106b642dc38d87190b26161466e84ab053a09e424b8bfd168e16a45ff4c01827631140354bdf97da355438b85930b0a3374255849717be1a646004c53a27a3042300c6ef0c01314609d806d188b16341ad80fd007644aa608c7190e2a358462b4851989e17cc62447ff827601ca3f6c87f10a11a861b3858d06c20d6c1a9823d053a04ec350806c8f3721042cf46a1a1be03f234ac58d0b0a0d6c1a982e70a2a1a846ae8d3719ee1a5427380210f36352469b87170e2a165c2c2841507fa3044629869918a11e6e38d871706ca0d841ad83530b46168485b90331aaa1e6c8398d428f371c6438b859f107220fc43f88270fda1e6c3ff81870756342c1dd8c4518d91a862c685850a2a0d6c1a982e703ae357469b8cf70d2a139c82a8d49228a45243508c0ca293165c2c284148d43451438a86a10d32314a82ac0210e361c542d1861520660fe482a83a698231c5c38a8c0d18261a5c60851478b2e16142d184149aeb165c2c291410835326664c83c11ae945162fc85f5103525964b2898100b6253a610c1671841450e02a805715a945062cb8585082e44da89fcbb1185644f62f98c26a277100c6a451398cfa353a3a7cacf12e51c96094806300061c943a751378e361c541b283530c2a168c0fa5135862244aa092c5950b120c3409251338abe1c2a1c4c289047a0ccc05d4387870e16441c45131886e14cc2cd512f82c202dc0a8512d8c8e14ec373512b82be0492894c21f03a5449e1b4824f0399449618086d2a24712fc2b184310b3544362be910d027144860ab82f301ca044288fc4b50152032a88ec15b005a14b408a511b82ae0bf40158114a15f000c85780ee8ea70abc25d857d0ea6032a069c4c301a5446685081848eab20cc3aa510f842610b40414d278b4a12aa558c52f221e)) (q (ReplayFast.packedGroup 6 0x414c1d64989931221c23e6c7890f99310e818837e9883134c22447c98f921f4a61dc247045d30e633e863c986b26242cf4c2b87fe0ea4829838098530dfc611d0950889307e06380b10d464272609c72d18231eec1174c0f827601aa604c2d704752ffe16c8bfe980f08bc04c8444980309241174bff85be0da25fec543062a44aa5f9c63d17e320b43da4bed87fe41125f5c23f0c992fa622e84611ca52f967a7845f1cb52f7e1de845f06e12f3e0d1816e978709a48754bb784121f525d5c8110f292e9623082491743111483d822e806f01dc82b874b006d2e7e834817296e70a3411e4b43851a43aa59ec79f10d6198259bc7a911392cc612b8ab095c71ec43984ab185c208ea4c4c811088925f68538720912f423c222488b87820ea243fc3bd06d921f6271844890ef0ffc1c0486d8c3a216c41448658cc6112437684d30d81218e18591268ef7055c3bd410f82ae043a42ec16920b91d4e0ac875290ab055c558484f82ae307a422d0cf2195210e0ab90889067056488f48278e1e44923eec71121f91f3e15c90be8227055c089411182ae044208ac15702291bd638686f48def1c3437b46f38e1a1bca341c7110d051b3e38786ce82df05940b7417182ca05c2041c15b0105032e0ac80ca8da31c3c36846d58e1e1b52366c70f0d991b4e38786d28c3b1c4c30e47ab8fba1eaa3c1c7dd0f051e26419878880071f3c00147bd8f9e1ef23b5c7cf0ed51d863e787608e8b1f3c3a24777904e1dda3b4c8270ed11d7e413875e8e87209c3a1402390ba008a401c85d10051ec642e87b08f4f21743d3482190ee208240cc87710311f0e43b87c2904b222c41247c991161f22411c897104520fe42a88648eeb21543ba475d90aa1d7241ac86d109d1d2e436874a905f21fc422473f90fe1cfa416c87d10c520ae43e88428b3f20fc2cf457d906a15f2414c82f0af91f66416857c8faf20ac2be4747905215f21a4c7d906911cc63eb834880471d1c01140038e62000a09ac155026904de0aa813692db05a4831423182d208c20c2c1670309060e0b381828273055409c45858b721612429c567225d010602091348e2b1c5489947178e2e44b238cc7192185034e0b080d2907b0c1464a483982b6443a418c52322411c6e0b290dc84bf0ae412f409382c6024a046c1630119022e0b1808a8123058c048408f82c6023a08fc15f023d04760af811c82a305740a8414d82ba0532316c71b0c5918ae38d862a8c531c6c31446278e36189a06bc16101ad03460b080d08dd71c5c37546918e321a42385c7150e151a3e38c868e8d1b1c64346468b8e321a2a344c7190d11052e0ae814a829f05740a747098e2a1c22383c7150e0d1c1638a87048dd31c5c37446e78e2e1b9a372c7170dc91b8e38b86e282470c4409147db8d861afa3e8c3490afa20c43ed47ad8fa20d223d1c3490fba1f6a3c6c13b00d91e2e09d81048e4b059c83b46af8b7a16d47e145858b663f7220fc4910b0910662cf903710a507fe20f8583083107e60fc834f03fd1a560f084030e4918062dc86008b2f225c3d64593a07a1e3a2c6c167223116162709098874f100c84d43678b721bbc3574361a07a1eda1add04306f90d4e0b2878c852f125c1c0418786ce0a5c0c3804b0e361c5c2cb858d0b0a20e42d1818b083a0d4c5b0910516620d6c0bb8009000a178c1f7883d184632646b6435ba22a0d9a1a9c35b06a60d841d382e50b0a165c0c3804b1072168c20e8367031a062c2d2878b0b261e8a1b2cae300aa25b21b0c36706ca0d8441c818d0d2a08e241cc365220e0d9a393cb1100a62622392c01d0e49164e41c8d4886cf0d9c88285850b2e061c02585a3083a44ec5d543a7852e1c5c38a835b06a61aec35c850b05c50d9e14b836506a6061c02581f50b2e16141b383a7083a2e845cf8b3c874f0e9c2d08d5486cf0d941a98187009607d41b38ba10e4d0d9e0c3804b22822cdc1b343a78ca6061c02583a7226e169a1d3c187009635d459b82970ca6164c2c6858506b60d9c5d2850909560edc6ae83a7017203fc021912a874f0a5c8828bcf0a122d0c32b87190e2e310434b8c3a86cf0d941a98187009607d41b3835b21ae0b9c8828d5d176e2dcc5e787190e2e0e9c4be4bb786ce165c1b28090874f0e9c2d4869916b52ec633e866097571c6c5a88bab0b52309a5d5c71918511c9e8828726973f2cc45b0c50907712cde14b87170e2a141c35c4b03870219843f8886f90aa21ba0b9c16502e5220e42a8882852f2c0c2d28b3706ca2c0c2d18353030e012c0fd85930b0a16942528597083a44ec2d285a30e361c6438a8c49189e312c14b8d790cae16a45f8818d16c1254e02b805b12a52c0e0c38b030b422e84025835306ca07f488291090e4f1c643934b37966e35521d3c719074e2d2a59ec71b0e322f045e185a916652cc62018b9e96072c0c6aa47278e4e2cf45984ba19a2a07846a44b038b261614252910522122c0c59bc4911a792c0e38c8b3692fb2c0c5db805312f92e7e1ff8d6c846705a41194b37973e30d42d48b548f1b05cc2cf90ed0f1922062d9906a90a30e042ff884190361fba41ec71b0e2a44fa40dc86d10a5203e81a87e08d5f1abc81d88808ff705a482347278e362ed2350c16721c10e9e2d48c08852f1c6c38a8851177d061e38b871506b60d4c0c386bb0d72) (ReplayFast.packedGroup 6 0x59c7b983f50b4647dc7d4807523f547f61da85e307a618b20c5c43d0c5901d60c991f3038e0d5c0c591c300ea232448c51fb838e0d5c0be830f238547de8f9800923ed062e0b481671ee60fe40c5806ea3f30ff47d251f782d216fc0b38f730b463eac1ab91f691b70f1c03b836d119347b400948b191b6232401588b087eb05a41fa8fa902ce3dcc1ab91f30b4600247d591f78c520e1c30c88fca3eb1fac4158c94920b168c7d543f587ea47cc0e3890502fa0c3c2f14905920a05a40b3818b1ee547668f981c70fd6413c2f18919a3e605a43708fad00124764738490587ea05a48f981671ee6071c1be87eb105606440c985a50b62178c7d786e10cfa3eb21fac16902ce3dcc30b83f506fa1fac41585af1207064c0c843f582d2059c7b9835707e923660048fa287eb168c8e4862d087a23da1f8c3f50b160fc246bc8d91206235c2e7890491b323642e885cd11b5236646c85d3123147ce0b281691e7147c62608690a3df15a438451ed8e8a1fa2309c5690c2523ce47989130cb624728f5c65711d523c6478891b0cae245a8f4c67d018e230a8f3c0c70029479633e91c50b61478e2838452a3c346e405843ad88020eb28efc53307dd477618380f90241476e19b80b90ace05428eccfa323af119c1b751d5888e33c63b08812914305a469181651a0e22840028c8c9143057c0ae8cf101fe00941b1816706a20d7c1ac90b702ca341c66481630b32163c0b0916b19b6031c45088b300ee00b465588bb001201b41d783ee99e30d641af835106c633240b390b702be058467a810922d622cc0638cda998333c40848cc0a2d705740b0916aa3a7124c84c51d185ca03f28e7c78f18ad47362f185e5061e14fc37351cba39210cc316841503fe089c2b5806aa39310cc305821b0c59471e2d7837d238b324442451c38bce178c8e0c4390c5946fe21e8626a37b159c0a551bb81660e048dcc76b0fe946de25e856305d546d614886790d6e08f28d9d03d0e7e40d41bf91b1802a061424480c504d203028d7c3330ac203ec0a651ad8b7a139c1d651aba06a40f41bf8659030946a60b38271224134763368d1ca34f19bc68e51a589821a3a8d1c4a3089d0b061608690a343205c0dd519f855618d4341519d8aca0ce433a8706a3370f641da5199844e024a8a7c19d0b62453c0c25197897e13340605131899e0352891c507076d414e299853908a1061e0c390528233061c08c4cf7830e33da5ffc18717fd218e0c391308f9f061c891459b830e218a1b4c1870f9d0bae0c3859a85d3061c1b4426585d20d2c175426384ca0d54131471f8e3e0dba8cac3bb23270fe41da5191a2da2c928c7c0df15052ebe00b872c975b2eb45d78697174d46363f38866a31718fc22391899022219a8c3cbab088d46161b79183a1f605c2869c559065a434a8c0c32d0ded45d68ba8370a2ff1e7c4178c94a2fb28ac05389a29333287c0548998a2f7225437b4a97952e2c1c06e8c0a9593142c07f4ac594322b240728ac4a2f3044c41c91778e6e1dfa064c0c90fa145d60b287de8e47059c3915173833a060a8b8c2f50fa144660b3849704f244628b7c271045d45b660e80dd155d01863a68060a2d70a3405d5169a0ce05c28b3c4e3088d459601083ac88331064300515788ba0dba89ad13522ad458e8359161907608ba8afc12703ae01ca5dcc6ef1771457628483b6a2b72bb456e80ab13592bde34b8af68ff30ffc3fc8c6aa2b311541b74b3d84ea2cf28abc6ef0cb9213642685d6a2ab066c0c15153849605c2843d087046142c60cd816f2162060a8a8c183229f1ccc425514d84d208fc11c514582ca45128a5cc23070145260f08182a28f007439651458fbe0dba8a0c17b047544f644487d6a27703f401d806aa27305a42cf513789c2112289ac86f20d544ce13887fa806f005c01b45ed8bda167a897c16f225b1e3c893d0350309449641785b0a24341040c2511f86fa44563a287f4a2270f841da510fa1fe0df2884c37d19bf337c3f546138c261c2a883c2b70d1d44162988514a1fb0cec0a74cb58c3221342ea4cb3996632d42cd50f78a161142876c07321c301b410c8092a1bf12441c050dd86c208ba86bc2b10535433e26180d6a19722243e94d15877a3452863c4552187134c22850bf84e60612844c27903094206244907788aa113a839c50b08a541a61fc8380a0c70b8c360505d86ae0d74130505584ea08ca829c30b042a0da269bc6c10d7614d469b504b8cfa16c2823c6470d7d40ee22e863ea06f09cc11750338cfa18ea818c43921993d3e22e8e6c9cb70f041de8daa9ca7094c6044d798176130c2524d7584d20612633c49518cd35b6248837e9ac3431c37b4d5da1260eaa6aac25704712f7e38f8bde9a9f12241c04d49a09605ba6a1c6bf0d760ce438a4d3d8d821ae418486ea9a6f0c3c3754d1d856e1a3268bc1d7205934561d584d308a211541b84d0b833a061267bc4f109fa166a675c08500dd2136426883699cb11dc2274cdfa09e0db266ec71f06d9335e1ff8bd0822f045c07e4caf875a20364068446993332441bf46ed8dda198a64ac6190b5d046607f815f0232166a637c461088931b613a8c3a98cf09e40594c65855e1f4262bc19902dd31468188c5098a71154841844498a30ff41c04c4b84f240b2624c789069121964378864988b))) (q (q (ReplayFast.packedGroup 6 0x27e41b787e113ff1cfc53149f982c605740b081a9135e057c4ce8c85191a1c7c06d804d194601ac036800506be0d641a884550a52026c22f89df19fe0974228823513c20c944fc8113060227f435a82e693f305840ae89af06a21de43bf87850e6e04dc41c855913f627fc30586b723dd1d460b0815d135e057c4ce8c8d000a0d7c1ac89ed063e0bcc3a884550a52026c22f811313be33fc3bc825d089e1e143e3822b047a04dc16885590d2646744ff475186de1fa43b080a1047e091411d8cf88e3f05840ae89af02be26740028ab90ea203f44f680dd0e3d1d460028ab902c205744d7815f133a1d4407f89f901be1c7e67788a10e3e32023a8cab902c2057c4ce88a10ea22b6438fc09b0e3d2b661af835902c2277c12e823519b605844f0815d135e228405689f70e3a1cf400a8c8115b206746814c8191421c74833816302be33740b983bb036a012256cc5950b0e349a55cc8a11a1a1c7439e8a63834600523a8c16102be26741af815d06b202f405d8c8913ea026c66589de835332340028c8502ba058455c81a9018e003467080bd017609a43a88ad922d6298c1228d5e95b312242c68d1894c705840ae80bb04d222848b58c131abd1d460b0815d0352321464680c719c202ec0068005157216542c3835f02c60d642cc858f190245ac6af825d048a2b6459f804d031201ac65941a9991a001400681a88e6b1cd43a841a995720d7c0ae815f06c605846498a23147206a45318189017629a45cec0a719b5298e0af815d14462ae41af816306b201ac52a8053018e32848b58cb104ba09145314ab986be058c0ae815f06c60584063800d19aa02ec55c8a23147206a40c4806b194a295255cc16102ba031c66a80bb001a0d7c0b18363012a2ae459f8ad9035206240358b9d194b014c6524ab982c2057405d835f02be0d641b1825d22d608d40d480fd16962ae406e8cee9a370c741a4472b8e5608ca671d04f20ce0dbc04c81709927025c04a9184991316542c79116990b001c6464c8186be05740af835906c60d440b08c930012001c64281a918fa32240cc8a391572270406d80c7012a320c6408b3f01fa02ec665c23504b9324e2ca835f02ba057c1ac858f06c60d440b08c931a32001468681a91996066451c8ab91382036c063809719f633845a980ff222e02f247ec2d70d7523de33e836f011a16c2475c4e50891239e0f782e291bb04ec3c588d181fa233629b912a9153373c0948e4083ab346c13c8ce283a307441ab81d4895b100c1be44a9895a160425448a780a60ca409c47af8566085c0c481b08e2f0abc34141498f5e08f40a48333029e128438b47af866e476c0a787178ac2114a378c4e5088d07160e381c105d106fe0df81c505d119fe222861ba11a0dba2fdc3390aca19d438541e3861e1c5a046c7e7109101d60b481e323ee3eac04685fb00ea186c47b83fd1f4a444c1da83d30c5a466410d806e8c3722948f9407582d2078c8fb8fab11ce023430d85fb02d2078c8fb8fab011a239c8f988a103de07ac03a867f05d2071c004817d070e0c3c47b91fd23f119fe473808d03de01d40f585fb02d2078c8fb8fab23e619fc7d283fd114a23da33fd11323360ed41c383d311fa234404985a9115223fc00682c3117117ee8f988a50bf501d647390b9031201d230dc8e300e60cfc2b6920a8bf705a48fb8fab1f5218640f1808d11fa18a410d822700dd078e0b481e31f520fe48f98169000a00246db88a71f45078e1fc816923ee3eac473808d0096349469091f302ce167430d861708660df43f587ef1056206c2ff85fb065618b42d5820103c61ecc2d2920d000a3ebc7d18db70cfe1bc488483c507861ea230dd1f307f202340b488a106fa1fac8ec873d209e48347d1910906de0eec22a861b000a36dc73883bf08be3e947d383b7081e1024277844f09820baa30dc16923ee3eac046804b11ce059c1c388fd11fe186c2d488d1002a42e4157831903de23742f981e312021ebc19c833f0f8623ac46680a704f5483600491f2a173239c8f98169034a069c85c520b8b4a1c2a904c4110769023647385a30119481e39e8012a40b124c222520388ce0dbc05088ab8ec21fa2046c1691c063eac20188ab2406023421f843511ed480e00291f2a403157420e48aba3e6001445551ff8866189a455c1691c063eac2018db7119601dc4558431083a16041c551fb88060ffc7fb5189867e15b40a748df8a6a1ba2467c4350125232e03b88a8914f0f1c88448a3914e233c46588a2914f237c453805b1155237e02988cb11bd246e374864e91cf05a40b38f7291c7239c48d88e30bf2241a48dc5f30be2237a485c55f0d6e1c1a473c90b123617d44734caf867a184a48cc3bf06d923a62b390fc9197015c02a88ca91b71384657480d8b3a138c4069164919344f436848c589c2111a458c541225522b647488b9012a2312317c53d2255022e8c48c3880eb0d5c8f9816900ea380c31781c51b6e022c03b88a9114b00241c3462f82d247cc03a8e0311923ea446d830d061e0d5c00281691f52380c6db808b00ee22c445288a90b9e18bc45648dba3e605a40be80050012064c6db88db1f4523260b480751c0647cc0e391fb061e05f400281931b6e246403b88c8a3f747cc0e383570bc6179c21c862d23ef05a40b383f58b463dca03ac16923e6) (ReplayFast.packedGroup 6 0x186410985a90b9a173c3d18a8d147a2a5c526889f10f61bcc3419101233e2a143188aa114ca097c1b9847d047a19d422942c985ea1c3c361815d02be28b418f8163128a26dc040859506be054c2cc836305921af45428d77219a1a3c3488aab0ca618c430c82130de6226444f88890f461b44154852714ca191455042c98d86161c1a882c90d7e1c1a164c15d02be28b44db81610cd2199c53680bf173902062c3815d02be0d440b08693166e1c1c16486690cce02fc0408345136e126406e8aa514da02b466d449982ba058405f8ae5163602ac66d434582ba05842c783590d261ba40b1815302be16641b18aef12e2307453e89ef182e2f84387852f060212d42a982a3064a433460c8213085a1f42040c6930b0e0d4438386530e12163c1ac86e902ba054c0b084d709ca137c1a2877105ae1c3c04080df10be456c57684b50fb2208424c40818e1e05740b080bf02c6054c0af8a211276299c53d80a705460c9425a849919ce207c36587ad01021d1a1a2c15d02be1b22164cb370b1e0d6434986e902ba057c16483450d9303ac072869f14650d16349858706a21c1c329870902c6057c4cd83450d92217c06f893b085a109c53f860714ed1b263b884bb055e163c1ac86930dd20b5c38784df09ae058c0a9815f0b320d8c3d48879219a1a0c36487d110c2037c49d821314fd21860b1815d1296084c57843458b1e0d6434986e905ae1dc42c383510e1217ac383865310c20d124cdc15d02be2bcc06f8a8085af05740af82d690c3058c0af885f01be0ca449d8a53085a182453f485f82c605744a5842d084e2bc43038ae88ee305740af81611336037c4d6434586860d041a284df09ae05740a9815f0b320d8c25d87a910f2217c86686830d8a187457880df14fd0b26349858706a22cdc38485eb0e0e194c2c783590dd2058c0ae81530b320d8c0b090cd134a0b245778971183a27bc60d8c190e1e0c0415784bb042610b443087570ee21e8c097812b059b20e408480ca8593058c0ae815305920b344db80dd16462c944aa91f7164126960b1815302be058453e8aaf155a25144d28aab05920b348fbc70f055e12ec109842d0f46218643d88610d061b1430e51ef955a03745914bad81ba14bc59249b782ba057c0b089b701ba269259bc58f06b21a4c374816302ba057c2cc8363150a2bd447e8971175a2cdc10991f2966f057c53e858f06b21a4c3748c1d0a5e0c040ae8aef0ab20cb438681530b320d8c59b87a3113e429432991ef23e7433460c51ef82a605844f7816312e216541af842d0fa212ec3478c1a966f05745778559065a05844f7816312e21c342ca835f02a60a8c15782a917c2306c5ed8c49183210b4347909f0ca619bc60a90a5182e12c459b4c498b320d8c8664bad8b1e0d6434986e902ba057c5428af511fa29f460e830115de1564196816312e21c342cc83630bd618ac60c85f304262eb40b089ef02c625c40ae8aef02a60d8c1a881f703f6012c6248be10312476e0068b4ea31f1cdc3984c49814e0a8c624813895eb05740af86a50d32464247ec15d02be1a5c16bd18f15e908de16b88fd061e08da8ecc2b1053946de2488c6e97d334943fa837c83fb0cf4307920b03f922a64548e3097cb2fa45f247298e52111a16ac2d5047545de3b980f0a22f0aec26480d6a20312dc3198682a17302e42b3814c808f011c458509f857a1914348508d843e024a6e7c01d0005357e23c847b05d5349e1ec83b69a4b059c0014cd58b76007c66a4d1982ca1c6c125859f0b93172431f4d0d862608540e6437ba2020dea681c3b7085e0ee267fc6d70d7d214e42984c3016e0d3406a4cfb905e1e3a67cc60519c310cc3164cd58802417a665c45f06de1f948418ca4996b08ec158823c996710bc8298453236e1142658c36d07260df2652c45f088d32862d9883699130b74145823c98f71d743c94ab9a33615741db47cd863e0b4c3e68136939b134c2c78587139a110c55c85110a1e15cc0038c7a9907124c2244c7b82ba057c00280fd058a0b846958d071a4631ec6624c81a13e202a55ccab907f227342698c8302ba058464080bc990b06dc0b74c83a132124c66d4c818912426263dc24508be421a5dccbb9002e00746414bb998f600646514ab993fe0ed41dd80011572001c8898d2b1956007467a8d410a1a35642da90ee974b16cc65a4ad98b722ee255ccc8d002e32aa531c49304e22e924ffc16302ba01b24fcc6c508ce092c31f49cd939a16542cc8d3b0a1233d400c8979191927c6699801f1955277e012884d8b2a166442649cd8b2a16642b9802512f3001c426c38500991d4612282308e3f34cc0108cf48ae732340d4c01b1a6505b612b864e81b71b14426404d82c605740af8161190a3234002804d127a24ac4a68cc5012e25d40b68c8901fe25e406f8cfb01b633ba0b6c16302ba25340b0892b02be24f405e89770152335467080db8346324a026ccc5190a34ac64680051a0e05840ae81a9135e057c4ce8c85191a1c7c06d804d000a0d7c1ac875101fa05b4294809b13be097411a89e1064a273417e820d02261de43bf87850e6e04dc2b98082939b06a40b989ff0f1d05b61b787e10fd21cfc3b080150142084417c816d139a01144f8852d0856044c8bb80828ea305840ae81a9135e057c4ce8c85191a1c7c06d804d0ea2)) (q (ReplayFast.packedGroup 6 0x16541af85a30b42183c306868f143601c45138a3100ae32ec65385a923561c82126c15d02be03840e780eb01ca312451781611326161c1a8824d0e1619c433980bf1456287c055868c849b057c07081cf01d605740728c49145e0204360824c89ab1afc38441fd81c2073c075815f02ba03942c383510a8e152c5158a8503fa057c07081cf01ca03ac0ae8549144e152c3068a84839f05740e782c98b2a16641c58ae684bf18342c3835103fb19c438541cf86b2163c0e782c903fa057c07080df189229fc0e780810d7a09366bb86191af507f60b1815f01c2037c49d8c4914fe10b40ae81cf150a1c34126854d0ee202042ca835f02a60d642c785eb0dee227436086e905ae14843d484bb13361a443188899111222740a9815f0a421b443d482fb097229843228a78839f057c07080df0b320d8c0e7825f14fd073e126815f01c2037c3b880810b2a0d7c0ae816103fa073c26a899b0b9a19a453380bf014e33b437d868e89ab17ac0b1815f01be24ec5298053085a084c38980e90a9a1dc44508153097613543d487470f661e140f488a70b52029c89044d582be16540b1815d06b216642c785210a3a13545418a790dd618340388cb908ee1b261c18a72839f038406f815f03fa294c0b1893b0a9a1dc42c383590b1e0d4438586c90ca6266c25d81cf0a422a0c37586310e2e19c4339887314f6299c3c280ad114d07f612680e10a9a037c3b8858702be0d642c7836306a2183c38586530d92266c25d81cf0a422a0c37586310e2e19c40fe867310e629ec0258a670f0a02b409c41cf81c21dc425d82af02c6057c06f893b085a084c389824d0a9a054c1ac858f06c61f443d485a910f228dc34186310dd60b5c52882fb039e2982364c15f01be1dc40ae81610b9a19a453380bf014e1a36673861919d109360af80e101be05741968329064a2a1452984df14cd0386070859906c609348f9447d8ab24602126c16101c227bc1268c1b09760abc346815f14fa058c4b8815d15de054c1ac836308fa04c417c82fd17b62e5400681cf169d11f60b089ef02c625c40ae8aef06520c945d38be1059b00343d78b4e826304c421682130fa20d24085810d0eaa1dbc41c8129019504c61098130825f084c25d82af060204bc098c133026204b41a487550ede0b32097c3010a5e10b410984bb055e1f442be812f02561d5c41c81090ea5093634680e102c227bc0af816312e2057457780810b2a11f412682ad05460aa45a78be117b631242e68c19150a10b42ac82c102c227bc0af8a7d02ba2bbc0a986310c8a190c60a916d0a5212e4464468d81c205740af859906c61c4c3868c19150a097e301862a849b03840b089ef02c625c48ed80e10c2611f4126816312e20204624825f085a3062309c15d15de057c1968325150a17345f0447d82be038453e815d15de0d642c782f906022f6c309916c84bf05844f7815f14fa0574577859502a60d243e9876f11120b0412f8c150a5212e404b87d1025a032a12fc6310c8245b429786d0849b058c4b8821318923062070c08102c605740a9815f136e093406e82f312aa03842b8857b0aee12e425a84bb16322c6c591847d0cd22a1424c867504be1e8a33ac59502ba0ab41548abf15b6191416044998b2a0d7c0ae889f11261bd4329868d0c62190424c46698b2a0d7c333868e88fb05740af831b06422b942e68a8481c3057412680dd02c625544db80e1001a2afa070c15d049a03740b18955136e02040a9815f06b2163c23e80e106820a8c15782a915ca2c8c56d8c49164210b42e68a850b9e194c3378b1b0aa21bd444e87a9175a184e32186ea8b9f16541af868e8b9b16541af86690d1d038612680dd02ba057c070831d06360c8456a8ae5150a137e2c383510c1e11a6339870a81c3093406e816302ba2554070825f842611a2070c24d01ba11f40ae82f3010216540a987a31126097c56d80e116460b043188643175a12663688b2481c3093406e815d04be2b6c4db816312aa054c23e82f30692312459087810f46207444980e111420d642c784990dd618c43238b190a52025c88e8cdd08d9126612682f301ba02040ae815f06b20d8c5d68b25104e1b4431a85cf15b6073c562447d82ba1c4c234cc491641097e0ae824d01ba16641b1825f0e264334590425f849a057406e88a1136e058c4aa80e10006204c57f809505e616540a9815f0b321e8c3ea8349103a1db43c080cb223a2a5c12f8345a17a2c6212fc5990b1e14a408a802507ee0dac6418468849b26dc1af816302ba054c0af83590b1e0d8c5168945063e097c55786eb0c620d14321864114ca2a8417782a9013231d40068a3d18922aac10987d50f7e09340b581b2868b163c1ac815f04be2abc375815d145a0c7c4db859906c62ab48668aab068a11f417882ef149a299424c85a9147912661ac8363039d11f60af8163128a084c25d82af0e2218c40ae8a2d0b0e054c1a887a30f5a21ec2cb87170ca61c2c23e805300aa29743098a9a88fb17ac0af81e70c1e29721a2c15f04be2abc2c7835905931b04374425f82ba057c516831f136e0bd41648aad055e12ec3ed870f02be058c4a2815d145a02042c381530b320d8c1a88d7704be1c1c5428559219a2aac10986191ac1097e32980811aee1c3c0af8163128a16540ae81530b32163c1b190cd1556) (q (ReplayFast.packedGroup 6 0x20e0b1815d01c2042c06e895505e626dc2ca815302be166439887a30fa61e9c401885b112641f457f812f001a020c08687d10a5a14a41a28a96821b038408580dd02ba058c4aa82f3010216fc2cc83630ade043430e88a70c5a04c441086d3039e181c3049143161904c60b1815d01c2042c06e895505e626dc04085bf02be176c2ec8ac5160e00ac0de911b19260f3a086c04b02ba038408580dd0b0e16642f58405083a2c32041c15302160bcc3e9812f0f46224c398885b0e6e058c0ae80e101ba255404085bf0b0e057c1a8810d010615bc015802d158a2a5c2ef85dd1042229c36986f30d26073c2f58708825f058c0ae80e1021603744aa82f3010216fc0af842b085a2a5c45385dd158a00ac8d0410b81c202040b1815d02a6057c1b1816115de27bc4b882f9026608443ea8711097604bc67f886d150a0cb40988c19021633e4606410b82a603840ae8aef02c625c40b089ef04221f5438884bb02660be40af8081025e33fc4368a85065a04c460c8559021616fc2138055021a08345ca85db104214bc3d488910da9043639887d10e6e0434041412f82c227bc10887d509761c4409982f902c625c40ae8aef01c2054c0978c1902620ca41928ba7059a1efa097c15d15de03840af859906c604bc1968329150a2e9c304862c825f08443ea87110266042c17c816312e202042df815302be16641b1862d04c21e8c0978893172a00ac64d80490bb22084160c52f0da909860b089ef04221f5425d871102160be40b1897102ba2bbc07080810b7e054c0af820d040e2e545d382fd0bba18244108c0b150a14bc36a842b0ab244f2108c59506be1a4407086130266042c17c816312e205844f7815d15de02042df815302be33fc4368a850e1a21ec60c821302621e8c2bb84b91126305436a8641183904ce08582f902c625c40b089ef02ba2bbc07080810b7e054c0af834705460abc15487bf0faa2f6c2e68a850ab204cc32186451042305429784b9012e1b5442a8891005600b43d48b95152e10b42ee8c18826705844f782af0faa0a8c3df85951a39042e0b089ef0b2a18c408582a3055e1efc68e87d4821702041ac858f0c62106c60e86e702c625c41088b950056083417c816113de057457780e10b7e16542c3835f02a60d44160810b012e025460a8bdb0902099c130885f02d608f43ea84530d8206f438884bb0cee205c38587d30bd6183c301813306521b445eb42c182c625c41088b95041a0be40b089ef01c2054c160857b0aee12ec88d87d50f02184c1a442c181c216540ae815f0b323014160852d0a522a5c85e8c148583058c4b8816113de08445ca820d0c620be40ae8aef01c216540a9911b0efa1e04006876d169e032c160812b0faa1c441a4441b8c161f543198c15083618c42ca858f090e0dcc602460b8c6214ae2ca835f0d21106e318859506be302c464816312e210ac1088b9500560834318859506be0d642c786350c662f6c60a8267090e05ac1b5852a842318c40b189710b2a0d7c1ac82fd104204bc1088b4f0d221f5431a90f317b504be17e88210a5e058c4b8815d15de02042df85870b3204bc60c85dd181610ac0168a2d0e6e200c04183cb0096014c02a838f174e3034305841a945b058c4b8808105fa20840978c190bba302c016816113de0d7c1ac877f21b22f6c13381c9191904be387816312e205844f7815d15de03842ca835f02a604bc464c6910fa90bf617c816312e205844f780810bb6177c60c8c0b005a14b417e877f022a232404a8bda9193058c4b8816113de0d7c1ac826702ea476a17ec16312e210b410980810b7e161c2cc87371006216c41c83cb0c3a012c200838f0bd6106c60642f985fa0be45ca8bdb02c625c40b089ef06be0d8c00690bb169d21b62c383510d9f1c242d0870689cf05740af80e1010233fc367880501be21b4542854b0e1a058c4a585230ee218c40a9864115d612e404b84e6900b03843678771010233fc31885bf02c605740a9815f12762884436854d150a1c3446486410c8629e4530851d09720264273ccd309ce1394666846b0bfa201463e807f0fad23260ae815f14420cb42a6859506be0b5c47e8521145a1b32367c08119fe18c407085bf0b2a0d7c0ae815f01ca03ac4368a850d4a152c19088c914660bd43678a2d910e22544d2c6f5128b194c34748c982ba05840af89930c82190c5148a1d0132334a453c15d02be2aac06e8b2090f7173c43cc59906c621ce2d0862c90db161c1a886650e0d1f5607087d51835217e1af859506b2098422991a704792086070815d02be464240fd06f03091fb683887590e391f6606e8a648fab05740af91ee8f7f03840ae815f17c22b7406f8a668f6720b431f476f82ba058405e475788220ee23aac36306a207d42d181fa8de7084c30e46d1842610b4436469f89763192346c6ef0cc517f61f083b6849b1fb42fe41fd8922452a06dc5b501b5073e0e7869f0d322c9a0e7caf715dd03860ae815f020233d2040c15d02be040467a859506be058c0ae815302be0d642c78161010203840e780eb01ca264c49a8c49145e1c4c21681fd049a17ac3468a850d820c8437486f71466226444a852105ea22243a386d1097618c43488a308d1b09340af80e1039e03ac0ae80e5189228bc076868c8d972224369468d82be058c0ae89351142) (ReplayFast.packedGroup 6 0x97e19a890a808314f4020425ba35616c2108c45d039f35b42488c22837b11fc2c883f6835714ec374418984b605f20bac5190afe145a099c461210904c624b837e825f0a4411c40ed8a6a1b9a071c21503e903861128cf881071adc2af8708810305740af80e101da2a1404180e301d6039409780810a92289c2a3825f145504be349886c8103038404180e301ca03ac0ae815f010203b4542831b143e0c7426f8a1a821700bc0dd408182ba057c070812f0106038c072816101d6264c25d8711010216542cc813302ea2b141788131112616fc0ae815302be15f4369810b146505d60af816302ba24d40a981750afa10ac2168a250bba28ba0bac15d02be05d2099c12f01c2020c07180e502ba05840af80eb13260abc0b189350e2202040a98189158a04cc0bac5210a3e28cc2ef8a24826703840af815d0106038c0758153025e1c440728163126a05844c982af03122b140768a85097602042df858706be0d8c1a881331466042c2ed8a2f04261b442d487d10bd6285c177870b143a05d42d281aa83130bc410687a2826704bc070808301c603940ae816102be03ac4c982af0976058c49a8711010216fc0a982f50da61e8c4488213041a1ea45178ac50856177451240ed825e038404180e301ca05740b0815f01d6264c15784bb02c624d438880810b7e054c352854b064203b4519852105ea1b4c44888930f521e8c215842d041a289451785dd158903b6071808301c203940ae815f01d616542cc80ed0263147c28e8a25145242f451140ed8102038404180e301ca03ac08583210a961a94097815d02c2057c4c984bb01da1c4445081530e8e225441186f70dea194c32a8a2b0262110c27485bb0e5d04c62ca85870949042e0af816302ba24d4215842d144a176451740e38106038408580df02ba057c040813119fe21b4542854b01c6148c09787710b7e05740b1894b114200343968132821702040988cff01c2020c450815d02be28840748a730312147c28e84d714ea33740858a788313020c070815d02be2884450816312761dc4074872d001a02040988cff10da2a142a6812f0b7e04ce42484bb0e2222840a985af0bda1b42098c15f0106038409980df037a290c0b1893b026229fc216854d01d204bc3b884bb0e2202042df88a10b2a054c2cc8a7303120b5c2ef8a750a3e20a4401838d06d60f241cb872e8313020c070813301be057c3b881631276003451b81bd148604c453f842d0426153409782af09761c441af815306c614842be81890f4606cc17d817514c106f60708083037a04cc06f815f0a3e29d428e8a7902be16542c7848706e629ca0dec16302be020c070813301be24ec0988a7f085a084c2a680e9025e1dc415784bb0e2202042df88a102a6003436887470f5228dc3e0818906920bdc0de8a530bde1cba0dec08301c203a40978771055e22841af836303621ebc396817f0f7e1eec053823104f5062607080830ee2058c0af813301be24ec0068a3706520c9452987af0f7d04c60b1815f0106038409980df127615340978771055e12ec38880810b7e161c0ae815306a2073c1088a37026220a43d4880311220984521820d037a29d42ec818905ae294434986970fa22a1419487090c12294a130c1cf02be16fc1af83590bb60b5c3ee90f314c106f60b1815f127616542cc802f079e0dac3644189839e16fc0af85dd0bb2294436982d68263020c070813301be057c0b1893b025e1dc4157871101020574215842714ea29dc2ee8a4302620834542832d031206f2108c0e10106037c0af8163127600343b841cf82be148428f82d70bb229d20dec16302be24ec2df81530af210ac53a85dd0bb2294416b87a311261b4a0c4c3590b1e1a4c37388fc8267057416441318b320d8c303862c825f020c070859506be057409780df01ca2bcc348808301c204bc06f815d01ca2bcc29180810b7e057c2cc83630c6233fc43684e7150a0b5c2a588fd06021b54443889502620d0c43086f70bd618b2098c631025e038404180e501be057457984e705ae0c0429180810b7e1b54443889502be33fc4368a8511fa152c2ca835f02620d044d241318c6204bc070808301ca037c0ae8af309ce0b5c1808523010216fc36a889302be33fc4368a850e1a04c40a987a302660c9c3df41338e1a05742ca835f02a60d8c1a887a306562b3434781890b4207da098c08301c204bc06f815d01ca05844d681631296003455b412f8106038409788050a5504be0ae815f133603ac518410d90f21a3a041c15f01062a342ca85990715042e1b98d648107038408589b701ba0434097808302ba0c7456a831b15ca058c4aa800d0f5e2afa097c16302ba038408580dd12aa02040af87130e1e229c59285d90bb62c1c024802d18e504360b1815d01c2042c06e89550102161c0af8351041a081c1098ac515aa229c2ed810d0c121352086c16302ba038408580dd12aa084c453808102be083456285db10421af40e78d5881070574070810b01ba0bcc4db815302be0d642c780830ae215dc25a84b909762c6c58c87d50cd219d454287a309321a4c57a86410dcd020e0ae80e1021603744db80810b7e057c04182a3055e0aa457287d515b61734542810d10422eb457a8827110e22540978551163619bc2e7412f8dea194c2e7410d86b2163c32186c10dcd))))) (q (q (q (ReplayFast.packedGroup 6 0x17540b746839a3e1a0a541ca8302e140762d9901c9043208457b50f3803a04a4879909c99a700740948cd321392fae33d8beaa1e71a8c05950e98036366a86cc01f1bf1434e2da8fe28e77429409c873b113d433635c90bd866a1c2a85dc53f07ed42e63278649213f0af48d24add82ce2b7284bc5b71f9541be361906ea0f70b3c7a4506f847e193a836c6c302d941963da9043905a30e264ac08d1929374e0b2819b1ba538ae1e390ee9c370b141194c1384e2304a395c2710e550fae12484e887cb0f941f54de98b761e6a050c0c70141378e0108fc69baf35947e14c518b6e31426e9d041229135ee28685fc9aef454c7384a2d945a0dc26b2c5bb1fad35760b2872e9a9316ec2cf4d1d8a1a0eda20cc5b9083133b63d0818499d316dc73a4ce782ca3942669c77501ed26264c48bb0994f16cc73d4c9b892a30d2649c3710a42111a641c2750d1932060db803698fb031c0ce801498f711842234c7583363522622c3ff188a21da1cfc4930b3e32444088a4d08920e7c39745ad8e261c442d64c73873a1122632c3f900e531462d98fc48c771c3c388863a8fab1f543da4c4982ae056404e4c41815a03da615d0431441308e3c78af6983b11742338e769837091473a4b2382522c8a60cc4670fa9305e2b5814c982b006477d4c0d87f2353a605c6fb0d81301600b8de28fdb00640b2824b0fd92fc61e3906c97db00640014be1836e1c6a5edca21212a48125ebc7590f692eb61e3836c974f091c1228e7c973b00643964b959ef606dc6d44485890a41bc566405f8e9a017a5a7c7bb04612cf624b827523752cde0cc8b27a25a2bda592c4550c1d2c8e24b80b2964318640ce91510b5d2c6e2d9872e9633059456e457988ce092c2bc4b0d8a1a0ee2583ce7b15ff068c57bc24502e12bd6122827115e70664578d12d02e12bbe78485b51e012a361dd8a8c95db0eec8c9837c95d71fd43f48ae986fa46541b64ae78a0e2a5e1dd8a9695cb19ec2d847db89a61f6c31f4add9b9e1e6a56dc19b02e12b5e24882730c86061256ac5b30b6a405254dca9b1f6d190e32187a08c8b0fe43224acd833609c40c24ac5847e05c255fc7f5102618d255cc2730b192ade249909714412abe06280a0955b3ea42d98faa8af71174123857a955746bc0394aa58336454a550c0c724052a6e2d98fb88f2347d41be45d58f221752073c0e701652a5e1dc8a8d87f24422542c24509d12a0e63d80a0950309240504a7d859e16d420d4a7b83461c261a2870894f32eac8a94a778f2e454a53ac45f06dd1b5624986d48b8b17142d74a6d88ba186a533d11f14a129962bf858b082922ae1258467014222ac1b84a61834629444b8915294bb16cc7e64a53818e0dbc8f6801494a3068c8f34a4d89260e02322c4930c89290e2498c81240928f622e845f1cf928de8898a3187f2183a517c33b029928b66ae87e29453117c30d4a23a0ce413c415816f06da17442d74a2189260dfa50fc45f1ba1287625e847e87d70fac1754a178042379a4f7c3bb22e91f7e2db87de936f463431e49ad8b7631424d2c5cf1c0d266e0d1918492fb12f424349718e861e524aac3b50aba144a4a5c19302e1186e30d9204906b0b9c11e45d782e6175c3c8c8350f21174e2c9837c8b8f0a44875457b8ba615ec2e3493ba0f61112485d10b176123f63fa837e8fb31c5435d43df865e0ba21eac3d507bd03ae436811881bf037c0758a1d01ca2b6a075c0eb0fb1037e5308bdb01be2b5a464c6b506121b9a414c8291c19229e703887b8b76383243cc57f0b02121a436c58b0b22121a430c6fb0d71217e3f4836e90ab15840a5484f9bd20ff46f548298b6616e47154827856a03523eec7dd1bae091470d4821a2c21e4a40bc5350dc5072e0e581c305d1201641f863c8fbb091c1258dd28fab413c1b747d397e218fa3e8c28f04711efe14682388ee3008439747538ad21072394c2c504751c5e2488c348733167c3cd87e7210a0dc41cc80028e131e540b846f38a6214e41db46d58d92204c43e46d1898e1a22364c02100051af613482388d3f134c1db4697880e0f541da46778e7a1fac1bf4675893a113a334d1130bfa0fe4322c4d32131190e64888110c6b0e04319c3f918820ee2309c36f21fe35b2307d10f06dd182e28391230c1332cc1dc45efa0ce1ed44b64485848e45ba241c4850b12120a2f6cc910fce32c22e5c02112f91726407836e8af3174c2bc85c786e21fa43f28797107e17240b945798b96171c0b985790c7d174e0b2906b0f3645d441f87970c7e174c0b945cf8b7a384a2e6c39707361ca22bdc5cb0b8e05cc81d8579907e1e4a2bbc4e10b7a42122a6c19b23090f7e1ef82ea8a97384c2da8e0a8a8f141c89185fd07be34f2295c3b507720eec26990908a43134c28ec3bb076d146622e84451016202481e904f06e246541c0451782b21a7a274c16922c5139e0b48b3c89bf16e489a44d782b61b4226ac16921d1126600f8bec88370594832440582aa434a1e7c5b322fd06f629c81bc8217083408543c982d2373a1a3c16511010d160b2872c8687007c61543418e221d4a17ec30110a90bee1ec8ab885f31c3c42741af885a1bca0d6c1af06ba06b217ac4bb0e2d0b5e01091ac859b14bc4134083866a020a164c3372171011e18880468553131c84f427b88824662130c2c32261) (ReplayFast.packedGroup 6 0x644134882511c2241c7a4868d19333264438490782ca3d0c6a186c109fa1b5c28384ab1e823cf42c8861907fa189c20a890691c30594227891511c2339422a85f9250b183c79d51e78e161c542b28452922f05944788ea90b4a3d1c0c9849706fe1fac39e91e719cd23c611f81650b463d0c2d28f471212499403a88a1051a0e2405d80c1047a159c8a88489093a0c0c17487ef24a60da411288f111c618647a085e520a610bc17547ef82ca168c7a185a51e8e075c10a821b03d61fbc2018df09213499403a88a102ca0d341ae835504fe08e411e824f057a094415c8f45122e23d492980c10946168c7a38f4303f619f409d806905ce242430583fd1e79245e03a824f02ca09447a282bd06ba4a142d2885102ca16942d184ab1e8e3d0c2c185630aca19f43168909123a17c448b528582ca01d412782511e8a0af42d288511e8e12fc941c67d11fd49fe2d28f46a4cb01d4932827f057608e2932c0d71177130c264844e90a305947a38ea91e8a125c33e89128fdf05942ce8851070218643f587ef1e8220b440d85e30c021b0c7a490330dae3d12452c23d066249920dec07502ca3cfc0de82571fa2093c0b38f790b4a3f4c345867d114a23fa0dec1671ef201d40de88b584fe08e20dec1671ef201d43df8ebd1cee06f406780c7116922ce3df8074837b22cc11f81651e7e059c7bc807511421efc75e8e77018e0014004823b047236f47da832f04fe033c45e927f02fa07147e681bd078e22ea93fc19314a549f693388be916739dc93f8e7724fa026404d8455047e059479f81671ef201d47e8816d0f7e0c24459854325030014895527d847e49f293fc1651e7e119c463c0091f6922ce22a823f1166098446386370c9a3f4293ec23b00e949ee25f8382a4f3088c0494dfd9bf60ff46fe527788620e2a93ac4bd0a760baa0a5c3370182052a939c0090905435e060814c904b08d486b451f8d661c1a1f8c42f07de0fc429f85e287230e4428f88078fae209427647ab84321852292c43b07dd11d610f81cc8853138c07843cb861a18ba107c47508a100a60cd81652212471c939837d0c1e1fac81e852520ce05c417b8be90052083c1cd879e841f10a410783cb100e1eac0dd5273a21217448e35271833a44621efc2b107bd475623091d520e149be36b8cff0d76157c2988510a4db40f46b650e39a16067487191e69573124455c526b838a20f2934c287051a0532933c5a5095149961438190a4c714cc1d78514a4c3093c1418238a4bf14cc28a525d84ae05f292dc4a30522030a47ac27f24b608e2479c8f30caa196447a51d9847a476411d4f4f9e9e3e2c7c784611cc53d3e92e8f4f1ccd4976233845f1f35496e1409259857602ea92bc0fd066e08f260bc06b182e01ba92ac2ef24a9227e220862c8f8b1f1444f5255854e1eb2929c28d0321338e39e819919c60052928c22f0f6e493e81e8130a49b193c32484cb057a1a3a925c5e50bc20c4c29d86e68c1318241db52498a6212f42ad82eaa48f006c1df83aaa48b10f42f052438d0e133c06080bd066e0a62920c2451cbd48fe91f8f7e8fbf1f7c43f523f88ce397a8c1d18306d948f67dc81e11ee948ee0db8172a083059c00b9040a47307847d55237802e380a91ac19302f948ce208852aa463005c6d1522f808622c2640c1651901311600f8c448d2b059c34a44d78e26135a202c70d08093c661c78f1885fb1c3c17e4d658b6e359250bc01f142d34562db8d149a33219c68c522d89a60412915c51d14522adc2718e748a3b288455b87eb09a6413c28e836ca4530c14171522795ea39d2912c6d70d71488e2e48d0aa44304243ae809ea43f066c897521d8b66382a90dc01d1bf1304e22f8e6482d305a46094c9390261fa464952198dae179a576cc9115d9485e3098f9ea42b423c1fc845f03f9484e2d28fc8a42339ec2d98e789207419c134890302dd4836361920ca41f0d3c171520d836a179a905c493240a0e841d191d2a40b05a4822839d09a9252e11f894aa40708fc83851fda2260f8436b85e10bce088467c51f98f8e0b4a8fbc15702b2027a49dc491127634ba8fad08f07f2117c30751f38b6a39e28f7c5a31cbd47b624884449c5f134c2fe4e259c5e16ec7124dcb8b66372a073c6a301cd476e2d18e7aa35b169473f51a78f0a04e28d0c5a11cfd41be41d8883046241bc356519f9a4a217a8ccc49309c20ff484c519387fa107a8c8c6d70bc13d6e7ad85b91ea91aa637786a89e333c642de8f22a01316ec2de9008a2cb138c8b2518d803636728c0c5650e0945fe36b8cff0d76470c1a78714a2eb059c759516f8b763b028b6c5bb1f55458e2de8ec69a3f1b5c68f516188aa41c28adc5bb1f9d454619f870a9a3f193c32586f31a3d433636b90cd19fd423e22f83b507720eec269908ea2871b5c327513584e641e2820d04120f144c62728ad8a25b117c73a508fa11e3292890c0c7016136c61df8db0a21f3e0c2dc8f7c969f443c5a74cf199e211127b1cfd50b723f3a7a9cf530b7a3d8a88fcfc10b7a3f52887c1690e59442e7e585b91f89406e3578fdca03340642de85bb2051406680d85b920311cae0b4872aa2030b3c7ee4f198b7616e478c50ff89ee0eda572c23f15ca193276fc5b91d8d3b563f3836e9da33b542de85b91da13b5676a85bb1dbd347e263847e8bab)) (q (ReplayFast.packedGroup 6 0x16a47a28461043222bc0608489088a202441688b3047e1f8c31e48af80ea22bc15d87be915f01d42d482190f7e01d41338303047916a610c81bf037a01d445788b7116a22fc2d4845f08c200247dd45a9922201d41298219116e228445e88c105d206944698191043616a448748ed80ea086459c88d5a19e02ea460c075043208f41c4833301ae130c59c48bd80ea086445b80cf117a244447681bd08861694460865909522432460c1bf018e3b1245fc075043208e245bc24f047122d62d2868a915f06f422192728ec7162c1c54219837a01d4134828d051e22bc76282191d86124445a421980ea0a3c14688af1d8a1d8c10c81bd0886095c48b864b0a76002423f8a1d098a124447d48af837a124c03a828d04fe06fc0de8443019e22ba3b2c0c7117d1d8e03a816504d20a3c7a381bd051a3aa424a88b51e8a086413f81bf11821154326823f046a033c06388b701621d8c3b2875910160274224810701ca134c461c1031dc523060df81bd088a22e64058765224122d60df81bd08c22622457c0c724f9086603a828f051a09a40df81bd02ca19ec10c8f471d521254330889790e21da4890421980ea0a3c143827f1142086412b8897034a1a3c17484c70c9e228e184823a912f228403a82870432095c002828f04fe002492e9141038a49ac182912905d21a3c2d182210b1216442c084c70e160fdc32786e905c21ad493483b700d6105c451421980ea0a3c13f868a837f059c72f85a5043201d467381bf04ae093c345421982ce397c0de8075112e0b1410c8c8705b63a0472285a509ca39fc2488ad923b5086603a81bf19ce095c73e81671cbe169473f867d02ce397c03a81bf112e08d467388a104a6093c17481a5032207ac10c8dd1115e001403b8d88912f01d411e807519ce06fc12b8e7d02ce397c0de8443051a0a3c7198e7f092a19f49338912837f01d411d81bf11aa39f20dfc1bf00ea230473f81bd02ce397c1468e33092a0a1c4618e73117222d467388a1122e192c00284550612362444b82e9078e069473c81c502f923564608e7f037a059c72f8075037e0a347198495118639cc221863108ba120c933890c9187002467348c182ce169472f48b99cfe19ec0b38e5f037a01d411c87bf04d238cc24a8c990cc122d60b38e5f116a01d23f7c8f311dd1f8e0b285a50cfa3d1a2edc16502ce3cac03a87ef24a6064c11bc5b1238a0dfa0dfc23900e906f60de807502ce05940df8f2b049e08e415b82b524c23e042ed8f7f0cfa230c140823722e9176e0b381bf02ca3cac03a81bd049e08e415980091eea0a048ba82b5056e0d541ae89170c96497472f800508aa074c2ed80c714a6230446141bd82ce06fc0b28f2b00ea06f445c891d08aa23547bf825708ee11c411d8239025e3dd4883864b06de1f843f1903d18aa24542298aa189120dfa48ac6c3058a059c2ce84d30d6a1ab47c148d582ce06fc0b28f2b11aa23fe0048f7491ab23fc11f8167037e247422a88b911aa3e0461c8ed510cd23560de80750522128c46a823c91ff18c448e88b902ce06fc03a81bd047204bc48a82691f02238433e8aa108a614c424384c511fd2a862448c991761247645c8167037e05947958075037a113c8d18009091223847ba837f0fd6413c1b7923f122f095c32648b982ce06fc0b28f2b001222e2460c5a9118124560b38165037e238e0048f2a9173059c0df88e31cbe45d406383871171238e47181bc921334dc11d48e585b6495a471c8bb01a9235e8dc837e91ab01d40de844f08a608d4061856101f60ccc88b90d6846f031c72f41bf837a06fc11b48cb8abe114a0dfc8e5034a01d446a821524a6088410f834f114224240df81c506ae1f442d185a50322479c0bd823b00120e1c465864b114a2ac435a8453120e0b2403788a391c6228c70648cb91ae241c8d7806b122a232a46bc8e300de24547f048d591ca06941ab834f00ea24243e8926524ba05f411f80090b4616948f388d50432089c929891711c6241c21a88d6920f114c22884bd0ac612aa46bc8a10aba105430583af01da473446b8906922f3ee47608fdf154239ea46ac8e5034a168c004800500ea497448487d1114223540f5806b00de0644114856b239649a4284860891ab169446a838711952456941891691df244c477865712292356932838711aa245a465ce111196371248bcdc31196383a46ac67d118622bc00688d48dcb1b9437584f10a761142483cfdb1d7e3f648f48e7891cb239403a823904762284484832f05d20c140be88e500ea06360c6823891cb2284484807504a60ba4143823d06622392478c5a3083923960bc81908fa323843e882a904ae47c42274237837a242411b85a511c31a3c8d284c7089d08de11b81bc908f20fc42348a58dca237c10786e8846f059403a85a50b463d1c7a18237047608e43df8269031e3aa424b88a51be223841fc83fd1e7a2aac1dc48e180ea08e41348165160619f47a2864d08aa11dc94248a5892e01d40b28403070246ec3f8812910de3b8c3468ab11e9108de48b8075046e0a1c452423782ca245c2d28f4711e23aa424b823f0b463d0c48480751142479c4708f450cfa24743778f4911ca063c3f7823705d123960c888e504d217e458148e180ea16942d191e702ca245c7a388f11d52125c11f8f431212228412a82e90fde) (q (ReplayFast.packedGroup 6 0xd8c0b080bd0da6129422884870362497260fd0a303092cee59d8b6300b62b02026c76f0102307c0ae8161017608d405e86d306a216542c3815f06b203fc17383b7094a11441bb859506be16642c784870d1e49ec026802507ee1b5c3254cd381fe0b8a65fd0710eb21c724c1c59d0f4125862698c989287250c4b080311305328684187e2993740f43a74c1f983e348a64ccb13089131d646d88129887422c3b9880c986b063c0354c1f983e1dbe3b78489139a1c9a608c59d182130ae0718048983f08ac1ac835101020b8c5f8c15d02be03fa5f6d0a70f6d2086122882097cf122424c4bdf86ee11425e0c1990e112efe22e918497772c3c4b644d589aa167426987bb1c3602025ced1270e412c4e0018812961f16743dd46d382ba058436949659ade33345298d6292bf058c0af895f006224fa071c0e30b4a259257ecafd17ce02a456f4afd8156029c57e496592ca059c0714b058926125c6b949f1892e354a4c3c5870b32105c0b1815d06c60d440fd86111616261c0298bbe92cb27c40ae816112ca02f44c5c4890e4d25964b28cda92cf125c396496593e2354c42cc4970e4f429c39046d3852202ea365c67d229d1a0643787e28c230ffc2018d6a8bbb02a439640e381c62f7c0b1815d00d6184403641dd80061fd20ecd0931019038e2c38599082e0d440718bdf173a0d7c1ac83631a6642dc65588590d9600141ff816302ba07640ee835906c6074c64685dd12ca0efc0048d2a8bbb16fc0af8163127e31dc2ca858706be05740a983510bbe17744c58615060214bc2d087070d1e354c34987270da61a0486546cb90b20ffc2f5858702ba057c1ac836306a2014c513800503a632342df802d160a177c2ee8b130c2a1b2c587485987fe00140b1896702be295c2f5858706b20d8c1a881d3191a16fc0168bbb0bbe17745e2861517821b2e180852f0b4206bc38388590d261b2a5efcb9d0b0e0d7c0b183590b320d8c1a8841503ee27fc5ef81c91a66351c85b8cab191a0ff40f0807712cd2f7e1b18b9d06b200140e94ba58b0e0d642c7835117492ebe0ae815f06b20d4456491d0974b0b9c28a8080973b0d641b181cd000e0d8c1ac89df03992c6e1ff837c95b3161c2c78515037d0a5614a84a4959f16743ca4aab999a008465f4a5388ce0862000c001175d0d6e000835a8fbf00043ef471780021c5a4d6c00113590e660008398943b00045f6498980022e7248ec001209915de00085768ee300043b849158002326a489c0011bd1244600090f2921f000458d490d80022fc2480c0011a9123ee0008c7491f30004715439f80020e7a479c00121dd23be000904891db00048a348db8002373a469c00118551b2600086c88dab000436a45cb8002172a460c001188504ce000813281b7000406d45cd80021732397c0010e5d12660008498917f000466a48bd8002421245ac001194122ce000905e9103000444043cf80020f3a457c00118691066000841889bf000426f48ad80024162450c00117490d9e000836690a3000460f483780022f7a390c0010e411c76000871c901b000482b47ef800242723cdc0010f351f8e000906a8f3f000441b4765800240e22cfc0010b3d1d3e000879e80070004001472d8002411238cc001215d1a76201838088d300046694037800200da0dec36b0b0e05740af83590b32163c1b18351008a074c0e683ef0bbe06f41d7808101fe0b9c171817b04721ae43068468871b115410c41bd82c60574036859906d616543aa838d1956058c0ae81bc8c7b0eec2d4c00119b906fe04085950b0e05741ac859906a206fa2cec0010e590866000902e83e30d7c1ac836306a2336c5148cc8837f046417341bd959e06f44b1805b129906f60b1815d0e9d059e2c3816302ba1664035806d03e210520b2c4d3058a020203ac0010fd21f943f387bd107e167c118869d0c7d00060b3816500ea08647958001037a0a0c0048764837b059c0b282191e5600240de816704323dd40df845f0b3a00042d4863d220e1c6426388f88c7b059c0b282191e5601d412b81bd047600140df84430c96245c29d830908fe44ac26484c5115916a60b382191f021a2c3f1459d8432059c03a8001052245d42d48f75037e28a40de4001843206f40df816710a23dfc23087ef0b423df403a80010b3a22bc4508f77101a236c31e48a18432059c0b28f2b037e22840de48af82ce059410c8f2b037e06f41fe8f77114347d447f485180ea059c0b282191aaa3caa3f7c5a90ec91f8e0df81bd02ce08647ba845f08863dfc241867d12211d960df81bd02ce08647ba845f0c263e0231eceeb21d63e0a2edcc3910ce20448db45a982ce0594471821980ea08642d48d55037a110c31e85db014a499a2edc16500ea16a475487bf04a209542d28f47043208f4162863d091206f445085a31e86176c1748c8705b63d248988ee28bb705942d180750b523aa43df82510b4a3d1c11f863d091208640de84430bb623b42b384a522a2465c8f589008c7b01d42d48219037a22840b2863d1d521efc59c823d047e095412883330b4a0ba47a385a30922176c33d87ef0ada1c2a31ec0750b52086431e86d184a208e231ec1bd092602940df80cf0ec916a63f181650b5218f475481bd037e3d1423085a509262144368890c8fc718f40de844324cd18f60de81bf02ca) (ReplayFast.packedGroup 6 0xd4666d808113fe0fe46a48351092634ea1a8c0ef0e5904365f8808081df02040ae815f139a03fa040c0ef01022e92074d17d14d502060748d5319b633d401a800701de0d641a88497021a167439683f905ce0204269919b06be0fb40778d5887db03bc2c783590dd216741f681bf199d0fb62c3835101d203bc3838595009a12ac0af810918862aa434c8aa686bf327c0df8c96821b00d4003810c81df03bc67a41d580062afa077c0e90b2a01342c384ab03aa03bc8f18cdb006a058c00383ed02ba2c141af872c81df00d400383ed01d203bc0748595009a161c2558cdb08c604a401a8163000e0fb40ae84970e5a254c3aa8ad288c7336c01a81d5000e0fb40748595009a161c2558cbb092e000c8f18abf1971075601a800703a90d962db872e83ab03a41f681d51a020d9439040ef993a32ec668810901dd0d969278cda83ab00d40ea836508ee32346a680e907da336c390903d06ca1154098803519a21fb40048d0e83ab07541f6c10d19e90d960748595009a161c25583ed089a1c7c0eac0e90e4240f40ea8d5319b6058c0ae829706bf0fe403641d581d2336c58281d5194632e436a8cb683ab1c7c390903d01d21654026858709560d7c0b1815d06a2261c2d1872d10ee0a741b281d51ae10fb60748595009a161c255858f21a10f0e6288dd683e3002413341198d6a08f2078cc9b149903a62d083510b4a0d8c07481f7158d03a601a8007177232ac6468cf501e203ba01ac035139a046201ac0e91a562a5c01a41bd8912113a08cc0350c7a34aa086c019191903a60de89cd02322aac0de89cd023234ac2c78599006a0fbc0028595021a18c424383bb19b605740b08467018e22ac50589b301d233ba0decd2b021a00d41dd81f0821b05740af81bd0786439c0868d4c878734cc0de8119139a134c01a83bb07860f161d585bd1ab10f0e0de8119139a0762086c58f037a05740af80fd0b2a0d641a88baf05ca11fc08641bd8b1e166401a83ef15b20f0c22a8d4d021b16642c7803507da34ac0de859506be1b5c324810d0bc50f0e695871f006a0eec10c4119806a16542c3815d0b32163c08c83ee875316cc2cf438d89121cb20dfc5b50b3d06e609681a9005a00c601889248353058c0af8161025a2654017891e81df336c3f7877501dd00d601a8d2a81e30424662403581e200d468e8cf5109a006401a83b502cb0fe41ad415389261cb201ac38d006a06a4078869319b616540a9858f02ca0efc1e383c3078a31e467e8ccd1ad2038c06492190006121c6b7881321ee119c6b38445194a154c246880682cb00d40788cdb01c604b406480a9014e33d40ae815f1592439c69d84d51a4503260648948825b057c0b0899f02c605844e7802b125903be09480ef02ca351a095c1b5243103260b1815d02be0324512802b129d03260b1815d02be00c40178934806b0e3407880e3037e48640718cdb00321c743a48a1d100205740a9815f02c231dc6998cc51a820efc084890d0b6e29145128035133e118c23283a9041a06e4096812b084e03220dfc0e3071a00640df83bf1a9a07c65298cc4837f16542c784870032058c0af8ccd1ade2594084846714922502078cc4101e207c406c816302be0d641a88c8d05ce01240df8005047606d44e68d07047e23ba0f8cd2b009a15cc67a8d4903e234ea2b9c0f1071b058c0af8c2b191903d627088ac81e3009407880f51a6634ac1df8573071a134c0788d331a560efc6ac85bd004a15cc456438d871a114207acd330ae6356469d84e10da503c666d815d02be03c46a48d3b01fe134c4e68e1a81e3310454a89ff07f2277c4e680f119b60d641a882e7047a1cb414789f081e303c467a8019101a1dcc4ef84d301ea33044c487a1152a20d468b8ac782c60574035483598820d641a8826910692a5667a80f119b60d641a882e71956020426984689433125464c494982c605740af8ac7143200b44a4498182c6057c4c08b9700562a52664c15f02c2265401689ce93bf0d641a8808117e20b9a369cd2b1ab237a464640f193be0b14620815d02be03f40788d1319ea0b14715823d051e020411d823f139a0d7c1ac836306a233243698c8c9a8f04a48bb880c8da701342ca85870956113c22a8cbe81e31b4c162808102ba057c07e85870b1e145411e8269058a02044e6880d0ee605fc0b1815d06c60d4407881f700d6323465590411a8d03c61628081139a134c66d835f06b20d8c1a883b5082233d46648c8d1956042409480f09c5702042c3815d02be163c07e85129c37124c64c4c4186b20d44172815d02be03f46204de99a660efc2de88ac98830d641a882e51a4602044e684d319b6058c0ae8d5919ea0b3c2348cab00da16741fc880d0f761dcc1198c410e5900ce3a580329b9f064c92e4d738336096a6b5c4552295358e3cb879a949300bc5244d498a122fc266dc04d19b534de00d859c9117006c2db888a99cf16dc80c4cdda0ce454a66ac73d0e391b4e01286d28cff117c33f4cd3a14240b24bcc98303051dbe2dd9164809b013464686d38b2a16644bc404d8ede02041ac835117e20b8c8b5815d02c2013405d8269004a15cc369835f06b20d8c1a890b71a0e06645ce46d38ede02040ae815f06b20d44369916b19a51b4e004859502ba057c026876f01fe0d64040835105c6038c2c3835f0b1e)))) (q (q (ReplayFast.packedGroup 6 0x1df43b680cb106602940a88ac280ff03640a7407d861e0c4c26689cb09962e3c1578711097e2e2418a8a4109da12bc2c0815706122dfc1aa82ed06ae0d2c0258091005a01f403f8b83022a044441880d901ba2e2c561814d014a0d042a78551170a2e443589262822b1df43c0907d0eda0d243eb8833063a153c5618b7b00d22e12048c4cd1396003459784cb171e0abc25f8b8909da12bc08a87790efa1dfc2cb876d0e6e032c41c80ab171a2df43d781b103162dec0bf85eb063a081c0f44065862a0c4c1878a4102ae0c245bf82ed06ae13744e58385095e132c25f84ed171e2e2438882af0126024401281150efa1e043c1876d10662b0c032806716f62e142ee854f171a15f4211892c870b0d5c1c2453f81ba039456185611715037e2a28b7f0ace156c56180df026f0c7c09b44dd86aa136626680d688570c54189830f14820c245bf835505da0d5c2c4853f0dbe14ec29a8b8b01ca176483e842b070b024c0038384885729045c1851716fe2e2c0728b8702ae01244ae802d0856035c4e58d851b1e31fc25c87d709b213746c6915d1b151766088851781ae0252276c4c5099a025204dc313061e01e404d8b85062a290428d85290a462e1c5c5855d019f257c0d4407986260c3c18a8a410b06164403c852d0a462e0c5c58351170101e6210831306120c3c5bf831514820374388815706aa01e43c28747096612ec5c08b89139610dc0698787170501e6210858b16fe0c7c06e871102ae04dc03c907d0fae12cc5c08b8905d610fc5c2805512b901e65bf831f01ba04dc210871105da044c06789cb0a2e01e44a7409b86260c241878b7f063e0c5452080dd06ae1be404d87790f0a209a1c8c6a50dee1004276409b861e0c4c4a18b8906122dfc18f831514820374388835505da044404d8b87012a12dc06980cf014a249448f895c81370c3c189894317120c245bf831f062a290406e871106aa14ec1f684bd005e2e2c2b28b91013612ec4e580d3014a12844a9409b86260c241878b7f0d4a0c7c18a8a4101ba055c176835701360e4437b8b830bd617c45c685d90c55250e1898309061e2dfc18f831514820374388815706ae12cc41387850df21d1c2128423128524b64968b828df30c3c1898315148214a45c386f912bf13145c046f986260c3c18a8a410a462e2c28d86f90351209e09b804b00aa02444ae409b82ae226444e907d0f121ea40898137084e0094025809a8df30c4c184830f16fe0c7c18a8a4101ba156c2af8b89172219544af86f9113a1e2409a80a5015a02a45be88271395257e189830f06ae17ac2f8862d1719254e09a87850e22055c23f89530e8e12ec06b89ca92a7108c5c0837317051e1e052831306120c3c5bf831f026a1e1c83e831514820bb42968113005a253e4ae8949887e2e020a7c0dd01ca2b0c5c58561029d2496176878720fa044c0128313061e115404a835506ae249406b494397062e34496c5d9206124962c88092819f2dfc18f80dd06aa04d405280ce8137023c4ae4095812a272c04b8b86812b026c04a89d0923f05542138055121b155c886427b8b22162401e803f07ee09ec2f148f78ada0532455c43b007d218e43188ab138602b44df48ab814e02a45a34863957a26a40558ab4909b1c4c5db46678cce469228fc3350a3d20d619386f4900f10bc57c480386060cc40b347cf993635b221ac43524f11dce00c8c048ecf132c21881a88eab326c1be47498e9e40f448e839506f9052e0a5814e8e3f2f947a58f5f08ce395a376c45d1ffd13d627a83b68da73e8c7df82cf1df51abe60e8fb508c239ca31eca3d1f75184674882451ff118263048ee28c17200c39846099b3a06dc78043918a92108c1c846078c0e1ae22eec2091a35166e15d80ce806b02f406184c90069166609d80bc8b2b496c251812d01f6114a2c7c5610ace114a2c3c271205a1d9c05945738f6e202c603424d8c3209343a7455389c222ca26ac6af212e406a246d0a3030511960ce88f688c7353c227402f805e49d220bc02f0c110fb6017924887bf00bc1ef43e5805e0f921eac02f0c150f1601783d4839700bc0e54369805e357a0e2c02f03890d8e0178cb2830f00bc0c3435f805e33da1acc02f17fd0d46017886285d700bc3e742e9805e166a15ac02f21b506e60178368835300bc1754167805e0ba20b1c01f000505862f085e70442062a0afcc6722be312a0aed0eb05c209a437686c0825b0a4411e403f807e4232086c14321d903be1b880e3a09e1e7a064c4e31159020609d8b41009b02f401ac2b501ad00c62dd88b2805f00d400380ef0b3a1eec040815d02be00c4162802f21ce03bc66d8d2320aa1cac6a985a51a2500c6040815d02be03f2017c02f006203bc00188010776043426983c51a6500c60408d491a76336c24980ef12c20432017c167195632340b38081009a16542c3835906c6038c6a484a7005e07340048034805f03bc66d80c9006201542ee802e81c701342ca85870b32038c20b80c906be184402a80310b4212aa018ccdb019200c4054816302be250a018c16302c204b401881a882cf0d440b1815d07da0fe403881d7191a038c0b18161019206e466d80ef0b3a1e840b380a7205a344a1f6c0e302c6058464680c907da06e2017c12d005e33221f6ccdb01de17721afc15f1302257c017802d148d) (ReplayFast.packedGroup 6 0x129a411c24b1872066c53b88688ec341c431f876110d11eae00d872e8f0f0f440d44679898e0aa48838238810708f433c85a101051e0637086488eff11dc228477d85f60da4204919a8ef7355488389168ef311cc0d4475b88c2092c8c54747851e43aa3a0c3bb24311cee87b851b1a391cde218843f00d91be61d4840317a11bde1b9837e8cef10241da434988ee2f7c1bc409d801e34e433b815902b6027469480110e7e1f841a44677891219da1cbc50908a10d1e25f844e837b43943c58307225502760078d3902b2055c04e84551986027c3ae87ef000e322c00b8019003632a46798d310a121d5c6938d45110234fa04ec00f1a7206f433b400f82b2003c66c873702aa02bc35187f11441003e1cb8d29068e344437c8d2102b2055c0ad8009198634140cc8245001e1bdc04e442982ae055421446f9868e34441cb8d2902b2056c0048cc31a0a066400787410e861d743d08c490dbf45340c245538b7a154a1a3ccc3068e1be468243478e6e169436f845508c2352c2d18d45068e312411f82450f7e34821a3c3971a521d743af8347120215f469f8d311aae1b5c1ec924d06f11cde2488d510b4a330c0ac8d110df234140cc815b001e1d043ae84911aa2124c66c8c49047e09140978d208df30e5c0048d288def1cfc3ad46df82b2055c678809e8db316f41ff85528cef05640ad867700210e5e661845f0db21d743f2837107761b643ac88090ec2117c3cd8447072e134c1db8d308db3117c8fb46cf84d2342a31bc49116060e048a5863721b91ac62698c448d4b156c28a469184ea4942333c43b0bc919563ff8c0d1681190614e81a502cd18ae1a78287036117c642083808bbb09fc45b45d9803e16720bac5610bb2144c0ba80690a660ed21d6c01f0b760eb22ecc56121f9017e00b807700be1c822e9c0191885170e09384890185045e09d85c302ce0d6408b45c383da0214035457d8b72167a151c2a30156032a1efc30307bd15d62ae842f035115c658984448adf138c22380211625155e00c8cbe8aab092483290368a932bdc73c40a1845e2f5c050453f83d60642296c461088e202440890671a310d8614b836120a9148e228844f09de126c0d4451b8a120f6c1e883d708de06a428b856b16c1145e08280ff060e22c2276c509082d13ae33e91250e9d137620085bb077e31aa25bc2351a850a961528182896709cc685448b8cfa40cc42385b08903174c5e7443d92e2004a21ac3d9241110ae88a8014884701ac21a80728843337c1bf439199f616c21c2c2730d950dce2448349a0ee0dba1a0c5bd1fcd0c961fe87f312010c7e0d19182862b2c345468d1c85db0eec68e42c199221f9c57442b58776170c1da83f9238d0a9602b801284fb141c228425980321fba109c5950292496a103c3c101b507a611d8cb5030d053e19f88f6829b089443941378542060413e4135897e49da08ac55900b617e439d411385ba1b0419c823c82230c942ab8138821f11cc22840e58bc234342f240df804200646dd40d38332033e1398b26816f1684327864904b21a3a04dc38b06f1025625f81a88123006c10c407f866a1b3a03ec301058101e60ab852f227a0b32032c2270f5500b6189830f00ca253c03c8065061e0c4c18a8a4106122dfc1aa82ed0696025403e8575170210dc218843d17062e145c6802d223a15542a7854904261dfc5c88b8917161cdc3588667107246745c7804b16fa0a9403f831b021d01f65208091170e14a404d871300f9026e210877b005a033c5c1409586aa29042c8851681232e1c29485910ae212dc25c84b117022e3c4e58b89086210f43338b85171a2e4419085f1012a176406e8091158502563bc8895128a429203cc06506260c3c03c807d971a10f45c0407980ca0c4c18780cf06260c3c04d8b8b00ca01e42a4809480f30c4c1878b8306122dfc18a8a4101362e2c07285230e260194210815705da01f45c780791586034c4ae802d016e044c43a8b8881a70c3c189894900c902de3898157005a044c8bc907d00961f5c42984bb1395026e03285910b160c54189830f148201f45c780b70db21ac45c880cf170614b404d8b890896120205bc313061e019405b80cf886e2e0205bc313061e01f403285830b160c545208b830a5a02dc225850f06260c3c0328591076a49dc5c040b786260c3c5c780650b060d2c5c4809b0d9e2e4204dc4b30e260194210831506260c3c520815706122dfc19086550aa243542f88095970210c45c2407d80ca16441aa807c80cb0c3c189831514820d540328529170e02545c784c700f90256189830f062a29040328523171614a45c3856f0a36026c5618561019d0196189830f00ca2e02048c0b701a501f6320869080cb0c54189830f14820c245bf835505da10ac032895d00fa06a429f80910222044c012802d1706035c04a837310f21b841fb409196fe29040d4853f0a8a1de444a87851046024406f8ac3063e015409a8b8505d60ad42ae8b8917222e2c35286f5092a13aa06fc5450ac215b42b58b8b17222e14190839081231de44118785112a1e0c5bf8a410a7e15140ab80df171204dc56185610ada15ac5c58b91170a1c3419086a50dea109c275848b0af901f6187831300ca257418a8a4106122dfc176834b0b0212bc26584bf099a13b45c78b8913960abc03e807f0222)) (q (ReplayFast.packedGroup 6 0x1c406381a3033a0cac6f7445b9c6617c443142fd8dae192417e86650d751166258825e85fb00ac0e086d70c9217848a1830b057a19ac17e82e104b910de29386cc84bf1c3c293825e85fb00ac0e186d70c92113c17e866524490e0e2c4859107dd0cf635f86bb0abe14442c4858b0a661a3c2f086fb065b0884316407b80f610dc92242fd8a6614442c183ee85470c2c0e481cb05ba097212fc7d711121b320c3c4b10545053619e818681ab1aec38186ff0c5a164434740b78a66156c0d4407b89960e0a015d21904be489429991430dae1aec06a85e30872192415e85bf0c621a4c23e868f0aea06a43298873029a19b433585450a0a158428082010436089c03880b702da477423480c300560bf46ed832b08da056422c845b012e045438786cd110e224444a87a900f624d4196894688db109c2368b0900a62ef2236c05500ae2b42213c985108225a2195c845125e248402d892685fb11b422c845b01d2025c1958a11141e2804499870d05f90cae4a0870d065602b42028929084e278a195c921137626c417ec42700f103a60748999015a02ac4c9402b80e21a4c719846d0056124c074402b857a1a3c32984390d260cac25884b9131a274c499802b05f90cae0d4854506560dac267446d922e24b44d980ad13c90cae431838307de0cac01282fd034622a458e40b784be489423e86d70c92450c15e86bb060602dc12e43278a4e11b487a86cc822b2a745598a3314be29bc1938114899f133c4c385290a4e28cc0568a6e899f11b440a881d0e7222543c188910d9a133c46f896f22362acc41a8a6e92df264441a896e91bf2e4c0568aca899f2e6c4c7911b154d11f636b86490982133c2c0921904be489429984d30d760b1406a84430776450c11f847d046a05b417082dd21ae1e8c28880bf07c20f6455b831f211e3a8c2e98d94863f38c418f8e3491273a2c18f8e5c8be3068c728447d8dae192412f922509a6450c35d830301aa0af411f85f10d6e2adc23e46b78012097223ec6850982486429982c50dae178c21c83ef0a1a26042d192431d6e08c441d8ea10fde09ee00c8d9284bf486436b85e3087219248a1827b0a66157c0d4868504bd0bfe757831f1d9d09ee90c86d70bc610e415e8cff06060cd40b3862104f61994866427b8b02237a06ac6d70c92035435f86bb0cca097a06ad14306061b5c32485e301aa122490c8439057a265429986b723ba09ec227823505c20b740b382250436089c2348965017e1e8c17f8ebd0912218c40c80ad01561a3c4d585a508f90bfe2448965089e1b5c32485bf0d260bfc4cc88190352151473b888d1282279449489e313d21c3421384b100f1223604b892c9033132c19547a38a6615748624469899e0984061856103510bfe2278965017e3af213dd21922861b5c32485e3132a134c18182c501aa122415e825d016e133c342800905fe1884302816707be0d6419980bf04f50cae19580ad015626ba195cadf0152278213dc5810912001413d8943089e0cac24b8e371b2e174c752432b9c4e3b6c2348f1c85ff14cc21c800507de14344c040b7a43214cc8a183030dae178c21c81a9016e14144c040d5a4321b5c2f184390c92450c15e85bf132a14cc17f857506be06a42af85610ab61aec8ee868f0ca61694439814d0cda080410d82270d26030c06a89171cee1e8c04b8aa914b62a645358a2b065645f408a47a393b6279c4e1847d83023de217fd2190dae178c21c914305fe0d5c181862d0c061aea17fd1430dae19242f189950dae192434284c10996133c25792190a66178c21c9143057a16fc318869304be1aec8ee82ff02ce18b419985eb185a261c23e846b933e2a2a17fc201044a086c1138917130e30dc38786cd111a224c40c846b133e268c5258a3b14b6056417f82ad0f460cac554499f812e27da48bcc5d122e317c5cc8b671792282454f870f05fe0ab419590cb0599265615e922519fe0cd418181670c4219943478581219926361c58c3690d30a8443449878a52149c553447d88d6205439c889511221b3458e847d18d12606907862c84bf1b5c2f1825f0c0645fa065d111019525c620185b90703326c1c042a9848e06dc5cf896c81070a44251823908a6113c154808284a3094412a816692d7142c87b8ab105c2411a4b2c56121ad258628383b08fa7091c3e9896c8eb71d6c906895fa30e1c6a4aec8f315da167a064c0210191254e1fe835a92a31fa43cb87e1206a253e0c2881ba29a05c23cec27121c518068eb90fb22a517fe24b80c723c204c22f8c00504b909de2f8860084db100c8a481e10f3a206c2ff420d833a124c510858d0fd609dc136873d20ce20ac0098bcf02e216bc106883905ee463a4a4c6d70bc525165739122928701b4517806e928327ac05689bc926324c471d8ecd08be3b62498c9311c6e119c765493188c2117471a492d815202ac5704925941a282432d89e4922f056c0ab894091ef0b6435d48df8dfa1c04347835d0c5922de194811490eb326c09848698e1a35822a8c54f0aa22d92161c4cf05861a3a429cb4121ad211e4ba800d13e921064c68951126225ac19580a702291abe82e817c880316ec20088b28c7b1abc31e8fd08547025c15148339cae3a541238e8286431c34190917b24a920c635a88de865b0cb437a4827861a48ba253c5830b22) (q (ReplayFast.packedGroup 6 0x5642a780a9221901e649e8a8f150e2a2c54880971511011e02a91430dae192415e802b00a600fc34784af0b02493484f82c30bc20c2c2df86310d2605b40238079066a0a8c0dc870b08ea17ac03d85f100fa267449e8a8f150e2a2c5488a8902b2025e216854f08b101e636b85e10056450c023816d0c9200fc84f8055057a014c0a6868f095e16042c88589249a0b0c18585bf0c621afc03c83e1039a430423a834f04021c542f5807b0be201f44ce893d151e2a1c5458a91151229545398159055a1c4c216854f0a4e0c748b8407d812e01f405680a71255025e4fe8097186102b6447885b035e00344fd407b9472255c5ad8b5516ae2d44297807a80f3011c227822b029a0c2c2df86930a2203648758339096e06e40e581670bd60fbc23a820106d601e40568a39016e0be4180807d110e223c3e3885b01d206bc04b89c481d32d3459a831d05a102de5b48b6f16c62dd4294807a815b24dc491895912b6025c19340798be201e4006893d014f025c4ba407980f224aa03dc54f09ad01e64fd842d0c3a215c3e389ed13aa267418e82f305a1015602986d7007e450c324909f057a1a3c2f0802b00aa1afc1d78057089e0cf43068d4321d5015e8a1802b06161b5c32482bd0d6e0e0c0e4825c80ab014c36b864922860af401f868f0b020cd4306870a80a71b5c3249143057a00fc34785910b12427c2f0802b0d76489403c82a300a60ebc3d18ce507dd014e8a186d70c920af401585e1007e427c34785890b021aec912924d00f2015c26982c3077608fc2df869300a601541a781c1042a087410f9229089e08d44b28511017e01c483f80a7063e02b405b807b108e025c1958ddf211e377203dc07b168a196c5b5407b8aa2025c03d865b137d02de534865b152502b62358c2c814f20640748863014e267c05640a7814e2492056cab70346395a029d1430dae192415e802b0bc200fc84f868f0b12160435d922500f2015c16183bb0616014c056816707be0ccc05f8ec4815b08fc1a781c12452113c11a89650a2202fc83f82fe80f3489436b86bb228600ac1858649057a143417083590d6e070c1c1405781f2048a029c6d70d76489405291af0c92450c15e803f0d1e16042c88589213e0b0c2f083bb00560c2c02a834f0386070410a821f104a03a4029850d05c21adc1f7405380e208fc227851120fe014c44940558dae1aec8a1802b0616192415e82a317c5014e2678d83021237b201fc6d70bc2450c015830b0c920af4329868500ae01540b386ff0d76489416f83df10060ccc29985750246168401f851106a20f940d491a3087619ac1308053016e38cc57e832a807f450c36b8649057a00ac2d285e10d0a015c02a90f10616059c37f86bb05be048c91285330aea0ccc40183df0632194c2df86310d2615142ad803f02220b3417e8079030e12c408a81570a5202b409b8b2d17b231c402d8713084a243209bc70d0dea22743c487a907f6109409c8b28815b2fd462c8bc50dea1f1409b4079896210dc44388950f0a1f0437a840500f20554056813904be04dc1fd8bc680f31c3c51a8b2b00f22c52202c70f17ee29c403c8c0285fb0c2c15e8167063218c413080a505fa10dc44388950f0a1bd46278b1f17aa016c09c42fd97a62c7463488b718990b3618582bd02ce0c640c382fd05420b3437a8aa3179a318c6308301026e1f0c0ab884c859b226444d88890f8604dc52c82cd17950bf65fd8ae1174622dc5f74187814a0982088c11116ce2d1455d80ad0809044603d86f5113222744448789086e2dbc5a48ac116762d8c056811080f72dc45bc8b6516ee28fc258870f00f3109403c403fa2861b5c324802b06160af42f0868500ae01540b386ff244a1aec16f855b0a8a160c2d290f1024614cc2ba833310060f7c18c86530b7e18c4349803f00f610140c386f516e227245bc8b6516ee12d40ac82fc830f226444d88890eda10dc5b78115138e061c5a4440596d62aec59a88b716bd01ee329869300f60564006838b115625dc4b9897f12f6116c213407b80f6264c4cb89a1116e269a03dc46d00f6276450688b7136501ee0ab852900f611a420284b1142222dc4ed446d82ae281450389d713c6280c18085f3040a21a2234c425142622dc4ee440584be101450a407b88d226d201fd1430dae1924015830b057a1784342805700aa059c37f92250ab6160c2d08653007e01ea234c9bb137226c422dc42508b10bf6212825e814f2c5c0538bf880f700ac8a1830b0dae192415e81670d760ccc1ef92250a6615d440182fd065605ec0e683e900f62bf217ed1430dae192415e86bb100600ac185816706660b7c09183df016f01c405f82a300a6374202bc3d307ba06a428086fd2449015601582150b42087c10e81c103860d3c36b86490d0a169432985e1036a450c17e83e707c606a437e86bb244a14142ba80b70ac2048c9148235018611a422d405380e211f46ed832b08da014c04b805700a911f603880e90972133c42781091b01116e038845b08fa014c6ed80e9097312e450090c9136112e64468097188d014e195846d012e289c49f805314ad11f6038847d0972376c195846d012e015650d8055127112e603880e90972133e195809708d912e64278dfd021242c46be447d80e2015c6ed847d10c5015e195846d00b6015c04b893488fb) (ReplayFast.packedGroup 6 0x156c92f4899833a1c8a44bc49119311a9623b8ce50efe1b943524895901631ca449c5bd01f122468418491226d223e22f85cc81f3124407c47498e9223ca446c5bd0b6e3c7a444cf11019e3932443c82f1ae521ce32882e7069a099a394c23f0e5121ae1df801b0b5117361cc85cd04320e8c84848698b6e3c02156c443001a0ab422a82c51275218e78083bd033625441b6485b877e086242bc2730e45214e0cc8722909f08fc579484d817623a40604847a10647b2422c5dd038a4972420c8970d19149e6438526906b1e6c3cf91450f2e20ac22a8ae502e11aae11d823905f20b1436186aa9063094411d4815892609c45d048058926205232cc49123ca0dfa19fc4610496454c19f8af10f2619644024827958a08e2412cd63024502368ab808d209520860cc8550903f095c6aa823b05f20cbc0ad86b50dc20b9a071c0e323ad20760cc8334903308dc5f5852e902f412c67d8170854742e4228800d05452056063814c8b270dfc2c98ada901f260c83c42a38a6a145210ac2571aaa0be410a828d11460a8a403c4890fe7115488144f189e2083a3ebc48919c91f461db8d03217517262e481848f8b091454141378ab604da04ac55b01291f0e18182e48f8323440824711a0f63b8a341c711048e090c34147b9848a39123d9c4971fa5052e0a580bc8f531ee48b947a39f5244047804569a44a15a48664789866207da068c8bb01a1043e3718817021d148e29184fb08a10f0620383c083570c240d547878866466a3c2c47719ca0bac1bc4629859e08c2076d07f1a4e03b42f2440588121012076c31301d91316670919b0c51051e250814700690d1e26283468f0713bc08747798f2e0aba3b6c3b5076e101c180404d809a030a39cc35723851c56386868f06aa0af448d470d8c9a1c343244713847a1944859470f88de0c02386c30f0dd11c2e25e87788dff032c1da46fda0ce321237ac2750d991b9685c85350efd175e0db824b0bad15962b28d3c805b00b437540cb87ae1e1a020c041019510c61bc843107691b364858c00892b43843ff408b892a092c230808b18dd1ade23b800c8d6311cc27884508d531ecc3cf435f83520d7c250845288b7200422d46818752199e20187f28ccb13dc1dc465f9172112232dc53908fd194611e83030471193e0db8dbc8c833f34316c5b51fa918ae407836c860313ec180461d87ba0f4c0d4460d88be08622f9c46701dd17c60ce85ae81d336040748df08bdf06940d381668993132406045d1a4121d5c20885330ffe01cc0a385128aeb124443b416d82da40642da901c8adb00746bf455f803a1cba126c6ef049915463cf879b20ce153e399894e885f10bc1f745458b7a1e6a29bc5d90f4114be157859306fd08de0d182368a53007c235452784a210aa288c5bd1b75135e372830f1811133e1708ab11a3a14344138102897312245a044b58922167c40888ea895f114411d83cb0205129e5fe810288fb12442308570883f0ffc20f447589222afa236cce50efe1224358446b87fe0d6a234c44f0472194415b866f11c1116e3f48d1488b306dc6e042bb8576035a111c34f044511361f09208888317bc17e443f8cfa1a0432f44378dba178a216c403052d10ae604823904fe059a214c3fd052d109e14082388827340c1db83dd0351101620781a887f711c424d844c86c30b141b043f3990621c4435876907cb15cc05843df87b648221e0c40d03510d4666a80148447088c60b433fa2a62eac637424d8b6609320b1c16312250cf600c831e864f09cc193432983360ca457b43359ac62bda199ca7918f503262db83c101910cae23088ae86530d143ca4327903e30ea18fc1b711dd03e627080f8863348f4702430189de06a217fc455001a18f217ec247055d0be6325864f098e441a179c19d04b720bc12d42d19b3a36dc1678dc6859b14dc8ee410b8ba2042a161c1a908fe0f8c30f85e0855f068c0b842ada4de0032151c2b30c810a662308554821b160c08642618b721aa212fc46112bd08760108428842b0d3431542018bba1f420c3c533100d05b61c78ce682b70c2441841598a6615d20abc535119105562b69150829f003c69c414d833a10ac1bf4139894e0fb209bc4c10351048e0db8c56822b16d41e080f5803603d2088c43b007a0fca07ccca1089103a60db8e0a81ab06dc7eb40cb97fa179a05bc4410ccd02b625f843f035100ae0368413005502a6830861c814f12ec15780cb05e9025e113889e811f1044586407d84e2208203dc59302dd01e62488efe80b747e43d640578b3a44e202ac35f08a500ae20581a8801b450c015800d04421b5c32482bd0616059c02a82dd02f6097202ac6d701a9014e2b290bc808f48942b290cc807f12dc6a1832f0531003636b85e1228600ac1858649057a16fc3188693007e1a3c161909f249a16442c084af00a6053402a804700ae0f84586812300b600348608a3900f617ac8a8870b067202fc4318e331b260424750400d801a24ac4fa89fd13ee27ec4f9815b012d016e10f808f02ce0cfc039400d82b2048c02d8079001a168c8a8405b82b2048c03c800d067e053c8c4829910a500360068c2f12ea30b46128c3117662bec389852f00b50036294800d12f630cc61e8c27176a2c04387805b865202a448f400d8e2600344b18973129a1094194805b12ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264622f8a290336253c75b836f131f46cc3f04601833218024abce73129e39c2095d19b07f20df205fc127017d00e601c812b12ae14e46de495792ae00e409589911b6e066c56b8dc51b12263c19a8dbf0b42264e2d98dc0932304ac6c4812b12ae00e40cd898f1b7e153c6e285a11b82012c4a38dc50336323c04e8171047e04bc1068d928a9f066c23a87970a9d263e69384d3066624fc6e149839a4e466c26983f9213504ae4ab80390256260a4c6c6b71f59261e122898584e630424c1c3d50032066c73b89890e121e541258c851f9a24fc7e8412b8072258c00c87210e7e349423a859d10921e843ca819b12f206141049153065226040b78fad07b204aa104c323013a39c4135820892ef25dc4c0c19b065232147d44977824639e201cc0391b7200e44bb89451b7925de01c897712ff36e46db8d8908be25ee122854c92ef00e46dc8d8912e7117c4acc19b0a9a45342e4403992c625cc00c89770032256401c497392c600644b989779f4625d61948e7292e7006469287e90e3a29d4221819b1446324c4b7c2ff1cf1253e0cc82c10e971e543d0894e807300643f7875d101a1d2c73b80391f9a0bfc4b787ed1fa100e600c83c70c9e00e24b7cd1f05fe480a4b1c0191279190e2498643159914e628391230a7211424abc95712c6254470183291ba125a61948e7a92c7255c4a889631b6e0ca46c449659b8216846e2496392a21c8439f819b00ee004a4afc47512b716847de470b8246385a2b2cc811f5114e61e8853907b2141c3bf91e30aca1c2a152c199054a0df24acc50708a2115422984890e5a08641fc83bb12c1255e4a8893c8bab066c2ea4951803200746c0492f9cf624bc6e8494b88be000c6494947a0ce22d24a0c247178124fe3be800c888f2c4c223493d83361b7e2ce87090f421b7a49bc19b1fa6033c73b45d5836e18642d985d4925f00746e9458d833614bc8a6858c92270c9477e489d847e0aba444c89d1e42168c77a42ad91120ab444648959dde168c78d4857892249b41398895183d0ab61518efd0ae222247718ef903363bfc42b88b910d216847838327055a3c1242bc74f24da215c78342f58f3e419c0cd82fd05e9222677e88891146248c77588d18b4a3c1a451c2a31dfd22267718efd0ae2244c3cb819b1df22bdc72245718ae22224446489d8b4a1684779488d9dd6168c78148898ae222242d28eea91133bf41518eff12463c1a432c4911ad600323e2c5bb11d115c61518efd1dc61f142b888578b423c0a2b8c19b10423c1c77f85710cb23c122b8cf07092221a40068455114615c23e2cee31dfa16ec4104419a1062192151c2a30b4a3bac20c84631dfa0a8c2d08f191dc61d2446844198546118c77e85a11e321694771859f104224f4776892f0b390a8e77e84631dc60a8c20c888910ae1f147858e490fc620ec12286d30461222642b893c88333bf423182a310ae106478348578b7a3c642d18ef688330a8c77184631dfa1e7c3a79067207a24f420c87c58d4a251a20ccf171dda168c78983fd0852106475181d70aa31efc4a5925285473c1c77e84631dc60a8c0cd85510b7a22222a8cefd08c63b8c15185510d4a22722a8c5511e523c542de87488aa3066c2a88f1710ae3c2a2a8c19b0f8a033c139893710a50a8e77184631dfa0a8c352819b0aa23ca47258f250b7a21ce6b191528aa315442a2873310e61c922a8ce4d12823c9a151cee30336118c77e88210b7a22347948f170aa244648d5867d1d4e1f84793915905450e4617e81a3072124e6178805a921724941cdc3a107364422443c5bb12711f160cd8f0f110e1e3c3f0874f06da05bc1c980288d9b03143e245ed8d9a42042aa44639dfa3b8c2f6846311a23bec77585a50b4622e42cf890b0d6e251a468c19b1df63be47228245125e1c22231c4631df223442d0893f1e0d253613a8a84927f066c0678e448bdb3b8c77e85ed0b42020c7818ea107fa299c72245ed9dc63bf42f6893f128f3c1c7828e450496250477585a311721e7c83382ae9283092c0cd8816927f3bec431c47719ca122440c45ed9dc63bf443185ec927b167c8a28c9111571154550844e91530bcc39045ed9e0e3c1433e855108c73bac2d188b91e06167c8a283fd192211542314551833615442d885ed1091218e7718efd10c63bac2d18f0307fa22a449e83bd1e01218e0cd88ab10c524f6592800c92770df467187ea92730ff449049378b7a393249ac491093124ce66b859e925f001c8c6492d8346454a495c1a3066924a633e81a30b61249e12384e89217416c485492580061fd438e904f19621cba491c49113592486396891fa1f222ca48dc3930b510a8e22784a1054520e600f8d5c8e6b17642cf44bb849623ba17ac74f0b3e1cbc39f882f0bb2006c00a80130b5e16c417a8735107108260cd82af002a17c42d884bb04121a0a48bcd6305f90fee2c485810a2a0fea427c269109d1e461fe8790921b162c28a490b9e023c0c1fe800711163672474c3fd01e1237e562812e8db3007c36c445b8006116a464c19b119123460cd8f0311930ff41be802900f522e62dd8f02916f115422e800d1e0922ae006895122b122a61fe910890af16f442b48a38742452a44ec74f0f3640d43cb889d113f09cc392489d9e1a2a94723487384d208e4439823c913711dc1a48ce506f2) (ReplayFast.packedGroup 6 0x26f470189bd137e000403182ad03fa14dc2d08fa71f5e43dc22a807b1f5a208c738407b8d6e01ea0fec9bf137a07f42d0853680f701ec7d141fd937e26f40cd8faf03fa3eb419f8e7083fb003422a83ff03f914de91c853722a9271625b89c38dae1b7413349bf80023e944dec00100c626ee42782ac9373007c1b28fa8936b41441b849b3a2da1cba4d8c4911c21264664d857490c7142c4b58ab121d60b8435f82b104ce1b7426b47dd87861e6a3b7c4e3004200c61fe8030891f16b43d6414f87fa1dba031c001029e018c703802112fe123c3ee42378cfa08da3eec59d0f2a264443187dd178126466ea8aff1c2922ae3a58c91115525fe010837380061c9c3f4837292f7000470348ab91562562497ce031ba2034c70849218cfa2d623f7c035089d1d367d790891d6d037649e8fa480c725fc4bd801d029e1c8481a83ff0932248424485bb089e11544c889b1125e018c56685a11c71018e00e859d0f2a1c843a687ef10761d741228af70146304411880dd0302018a4d8c01d135924be00e87ef0eba03644c889ad0946468c2d0845308aa24bc27e8245155e052a4d6c3291cfd264600e8721206a227a4bfc97b000200746e98fc50b4225fa4c3c8bb029525fe00e8e75130e3f224bdc00112f625fa03dc19b07fe00a403d8b1a92ff00747d283ff17d1215e45388570b423842375c6fb18161aec29a86ea829f053c7048001029e14a47e0474b83361d2a10ec28902cd053e000814f1c0e008410e897f132224742dd85b70b4238a24c8c0210ade247422a85bb001a168470c89411c5925fe0a78001091f381c190c0211279087601087ef0eea08742ce87a10f2a349440984e3112e32f40cd893d0e4a4554384816f1c3a09ac1378203048608b436a887d0f5a03dc24791a6829f25ec2948001029e00746e985a11f89053e349814f1f920c847d244db8b423ee2190c8ed10e21eec3d0801d0922225c26d832092f7007449e497792b63ee24b9c19b1ae90c861399135217e34bc81b8663032a0c8229cc24b23a900e60068fcc8003000401c8539128a3cea000c03900023cfa47dc077033a1a16903871c80731a142868b0d1a3a0d8c1dd83f9000200e41ed8643a2123ed201cc0390d0a2c342868d1d06c6000447d8dbd0c863ed469383d71f9a06f40db8ebd04e2487a47dc0010d0a2c3468e850d099e0d8c7d3403987aa000401c88fb1dfe34741ed8fb5000200e44b0c3151dfd23ee00086430d0a14345868d1d06c638246de8fb5002e0f647e681b711f51a1601c800107aa3bfa321c315007200044a28efe89eb114c4038450809f478c4b0849d09421872000c04f000213d468e83db1e760c5427a404f800213d468e83db161a0fe42868d7b009e023c2ea83151d723edc3218fb8809f34741ed8b0d07f20c547028199009e2fa22eac04321c915960ce83ce89eb26447718001000e1592000c685000213d45868d1d011e14341fc8f430baa0f641eb8f41037a16cc0788ea8916f12242cc46858002368c00084f51be2005c0b2c1651619175600084f51a3a0eec58683f922123cea27ac9911dc6000600088b709ea143468e83d7037a0f6458683f9011e17546df8dc11b26190e2d980f08bab22dc27a8d1d07b20f5c1dd8001099e143404781bd0d0a06dc2ea864311423b022eac5d51f551a167d486431d7d13d64c884f51c8a3be41228199164e09c47508685055d13d600088b71322367472284f51d42124c2c644f5833213d41ec8f0102461a168d9878e89eb0edc1da84f509a60fe4202909b06663c1c782849f0d0a46d231bc2730c6d22de0008565099e2c341fc850d1a3a22dc7d18517024e04ec75c8271092646ea45bc3150ac9213e558884f21d51c2e3cb8aea8acb15944c88efb1c8a117c4bd8ef88acb264477d89731c89000600085650e162c341fc8d81116e066c027c7a906fa013c4b2d2070fd522de68e83d91b7e2c341fc872d121e12444b2470b8aca133c000897e8acb26446ce80018aca00045868d1d07f21c2c1ec88b7002e03a424048b7845616743ca8d1d07b225da385c0011a3a0eec58683f90e16005c8848e048e170fe45f44565800222dc26792370b3a1e5468e83d90776133c2b2870a916f00044c888b7002e133c70148b780062bac4d64001916e26446f3801700021e544d781231e0126be00187f5025522de4c88efb1bce005c00187e9116e2eb478048b7916e0dba4d6cefb099e3e8a4c8c9ad000e26424d6c0391e7647d472849a9a12a32924c8c9910072368c00c8d250b3a237c3fa8f4702563d041d489a8932300e44c849ab946214aa4c8c44313223cea4d4c5a11e85269e1248e5c934746541ad49a1803200746be499f8b3e18d64088c91092218d24c8cda3003226424cec4911852266622f8e50932f16847a34995880607843d4499186d6368c50e85a90fd20f1c1b78f4108aa003438f48df9a4a11d2104c2510c42252201cc3d511be00e410480071f6a0664160879512af2bdc73b48df87aa00e410488df129e3e9a46fc0071f6912361fc81d70919082601c80070072237c115817f035a0e1c0cd8957041239cc7de82450b422cfc19a8a9b23fa098a104c19b04560b043ca87a110922bdc0c1818504121d14575495783322b5a46fc039000e255c4c888051d723e8c0cd858d092246cc7de878f11bd)) (q (ReplayFast.packedGroup 6 0x6c6dc49ff83ae319208dc11b020514462888dc68c5718ac685496992d23d6a4fec6c5049240ca273c27509d22fac273498d8f5636a23a6c74d1f49215642a8245131927ee49e8f3c86830d047e349f79d86245c75449f5a0e6142c87b897d0db6014a4f9c771054509367628ec7049a3afa4f8c0190e5d27b600b8d9c93d7005c6d449e9a0e6142c02349df859e277a4f3cce91d1d27962d28e1093c73aa41098f4693c300047a448cba302232c38249df961e34ba4eec5b91c25276e00e82cf0e552766122862893af16e46ae49d1848a00741678b4e937716e42af49b9803a381a4c6c2491e6d215672782471cd90c768de885508a50a9e167885c840b081418e82ef054e27424c0c5bd1f7d25fe2de885292f716ec2de8fe292ef16f47f4493b871e24ea4b4c5bb0b7a3daa4b1ced50b3d24f62de8f48927716f4712430f84fe0a1c2158167061e12da480c01b003e36022fdc50b20e60b8487585fb0d8123ee1f1837891934364397484f899a052a3adc5b70b7638a23a6c72f0e9716f47d846e58b7a3e0a366c01711f5135e23b86e481db0f640764223842e088a087c4d7021d10c61e884308857321c21545df804246322cbc3d90bcd04e62258138801f05ac007448f88c21d6a01fc2b1007d02461df8090840f06dc103420f89e6083a246c3bf11e50f9630c8a4e8653177c35d42f580023cf20fec5bb1e85079e3f8903d0d460f920cac00f1e7d037638e873d18f9018e25191a301821154557400f801e06544dc400f83360374031804b0002003c04e81fd03ce12320fec19503fa38ca007c195001e39da0f3c02103cd065606e82f5065206540cd8245164e09a41a2844f01821154366419581ba00040ca43298002003c7e082f585ea03741228001065200841569073068b122429742f58002018c00780dd03fa0bd4156819b15ee3af43c79035207a2c9c8aa826903ae195217ac021065100e601c8fd083fb037400080a5032a037456687a11922066c8d48af5001e000401082ad1cee2a8483940dd81ba07f424782f483fb03740fe848f0002066c7d28fa300360d143ca81231f521adc6bb8fac81bb123c06e800103363e9488c88c912f507f60fe848f8002123c43182ad0b2e24f44dd801903f1165e455848f801e00044dd8fc083fb003c7d340dd83fa3adc06e81fd0336018c000848f091b0ab4285907321ee1224246448f891e0bd4000897f1f49123e0318001004a123c2cb8019033639c44c487951302454c4c68fa28b2f00644eb83bf0b51123e15682418a1614f487b41fd81ba22ac0008863055a07f419081f883fb00044318963055903760078fa7001e3af406e81fd00c6003c0008fcf048236f408b832105590906031800f0e961f9c48c8fb5135a1d2c0008989055907f64648063001e00047da89ad000e0ab44b18dbc81bb003c0008fc0819f00347e3400f81ba213c4df80cf00c6012c00781e70036001c0cd8d930e9a36220f3c19b0e12167412082430f2a1e84424890102de45540c2820304de079c2cb848e819f07f40cd884f01ba39cc19a80cf0b7625da0fec84f08861f7c44781fc909f0374000922701ba000475d819b1cea1d368d98c22841b091422f899a83c3033c73a40dd9276078400080dd06d63e940cd820d00360bd2106c493014a167439687a107fa25a43a640dd9376003c0f080630096000469a80dd109e0ab400c820c83c3066c49d81e113763adc0038db7003625668d9872083c324ec0008fa500c6000475d81e112c626b4156493b92b23e8c4ec8959127527664ac89d780023e924acc9591377000419089ba92b300047d98001225a25624eacbc30559274e2e68fa493a32b8c0f349cf8b763ee24e6c3fd1397138c01088b293932e9c27449c7800e14f2246c13b21ca14f401d806b091a01b242bc01b10ad14f6872853d037926fe905839e937b006c6c949ad800e227a24ac13b092924ee738845f1276073c1fe897b9f5e25a62d08faa925f14140a180fe913f0b84558813b11ba0c348734117a1d62ac41588289022d014e35c80530d7d215e0018801077e491c8638218900f00347eb44858922124c76742f59f46001c6db41f99f6607860038dba832f3ef40038dc4832b39d457a8eba80f7005c6dd406380f6000403182ad032e07840ca822b1c12201c83984851bb6128c49741959c0e065417a8e070336215a0cac69303f20e8c0ca48079c122504707419584e61a4c83a879b0e4613a43998195048640b418e82d3013a32b44bd43a387460e8484d41f984e616744c287a10f76090c85f902d1a5e0654397831d05a616ec0f387b10f95078603d8001100e07e400f85d90f4226b42d0915503c225a20fcc00100f6201c7e485a103fe05fc7e281f90336078420181ad1665201e40385d90f42227a4bdc7c724a9250623b90f6927325047f2480784e6066c5938e74832f065c49c8e050002018c156897b1c1241cc40390f692f7173422a845d1c1e25d63ef800d1c1524e64bd8197800201ec0cb8fb3003e25d22c9cbe720e5065e294800100c60ab403d89b9048a1a4c6988d35032e3f0483984890b25065e122845f1daa1e543dd8af702e6065c0ca89389373000473a4939845e08c413789388a6f34d43e4433f824e48b20fece731cf239dc17f85cc80f726f4701807b137a00044dc8fa480f7) (q (ReplayFast.packedGroup 6 0x27d64f489f480e701cc52283d5064a3cf2524c3fd0ea9291e24b8970948b01cc055821314833cec3c5c74f207a0dfc84089628ceb11c433a45d58a121754198404788a6114402380530a7625f229ec307001509de24b8276866314f4228430782761e2c872830700760b94198806a947f0a34276814914772ce447a80bb093a035a2eac5090baa457251ccb0d00d2266251ac251047126a6201872c93333474286851680e73d0c79f80731d5202ac79d89990c3501ce19280ab1e7e3cf40398ee3146a26a46d14a35803228d4795819d12b126a679d8e5108be28e42fe911309a60fe44d44a399e763d042d98962946b1c9c248927e80e73cf451a8f2b0002084c3aa80ab07f2100c6f88073001528d679e80ab1e7628d41be87eb207a413c3a7821305db0bb41b64a359e7a0fe42018df10ffe1e340f58a35012610ec33b4789827635e45a04073827601cc3c6803b010a1e2407e49a993520df251ac78d007a0ed2515c43b02b21e32510c4e3112d02ae0558f4293fb128c2294139827212ac2b380fe91ab0a3409d8b4111ea23524ceca17110d232e1fe801b06b5170e13485c280c301dc0308720815702ac79e85bb1187001c3d58da29103006c6d142a7837a162c532849481573d0c05582a70e761e961ec91228e77148c1ec919b1a4e03b43c3870f06f204d422742a781560a9c79f898324fd02ae00380aa8d1b0b3c3d2434984ea210214ac13b01ae013414a840f09490a5609d8081021a0a5405d40ab854e1a347a08e510e763d142d9861901563cfc2d2811f933e3d1a055cda31ca202ac16687831dc6047c08488cb08ee1a4c16782650fc641bc53f84d3237e0d2239dcda30b6621741248881058a1d7441f88c30e763cfa461c4610266028c83884d3020e230a39dc2491b4626747a4873b0a0e3b8c8b08450933b092436282cf0c7e3b8c1cbc455072d1a360558f38899b124434643699a4e03b427b8787098a0cb41ab86e70b2d0a9e0558f391e563d0c0008213054d079e1388a210926079a166c5090efd0a9e0008f491ca20a9c79f899d000e368c4fe8f45059a3b8c83d87a4859b0f648cd8d2705f60b341fc840909a613dc1b491d3213206a41bc8ea9091213342cc49fd8266134c693499d8aca3d02153ce5100023d244ce83d90a4645747a282a71dc5267672880011e923d043f1883f133a3d1423b8451000e142451a499d93fa1b1412483eb1e8e18fc138845523463aa2055ca390b4a28ac7a38f3f092202ac003899c815728e42678213015528e61158a37871e012251aca3b1dc528ce7a48ee3131206fa515c22b071e012405583d50425278620190de815702ac93f499d9dc6368c00c8726815702ac4cf8f3e815713b405548cb87aa3d22291c3d90f06148a055c0ab1dc501260248f3c812b067432c405588de0152024cf2b00922784465809514562672517c45f039d267679f8f3b0b4226747a34a2b8b6a168479f8f4113063d1a4cac6131cb9025600089951e9216d404a8f4109da3b8c79d8373146600742268df0812b11dc672877f1e821e0c04a499580023d244cb89951e8a39442768ee31e76119c51b8a32932f16d47a0499580023d242da8f4107b2001c9048df10d9a368a465cf2b0002084a368c3d91a4e0bec28985890b161bcc04d42139e9216e47a1404980923cf436882128f4b13942e946338b3e2044249863301e11b462cf8635132d0a0e14186d08427084c79545238f0a466a109c52304261e946f88f3b24120eec47947a595ba28fa04ac3d9086202541bc452384263cfc3d28df10eae48241e8870f0a46289c7a347a5833a3b8c00e85f11e8a13ac4cb45f193163392024c0491e790e0600e835a80933d0c7958381009217c4771819d079e3d04003919b1b460fe434ac01906b50e0679580491e723d0c1c085f19e7639441c4c45f12c50e06166819d079e3d048cd8d271ca20fe42698805213642647548f47061b12241488b40859b26546f840499e7a0124109c4ed1e7d07761fc838080933cf40248f3e8243007405ec1dd095901267958f3900923d0a055c0071475012602480070156048474f819d01790486090808313e2289c6d341219b2200642f840ab947639043a7873f18f901260248a2b035a0e1c00082cd042602ac09042cd91961e92090c9951bb102ae9388694809301240d68387033a02ac75680bda3661d3a055c0a51cb203445d44049800202ac5178eb10106232c0d68387009228d47b340ab9472012605580490015019e202861d0769012620b84ef22260f84202849d11760e2406080bd0502019c0e5804902420b34186823a947f25747724a3b93e2368a51cc001035a0e1c0558083119628d47b2819d0dde2d7251ac619033a2c845ae85f9238d28ce79d8da3146300641b94a2f814a02aa515cf4d1be63b9c4f1c01d06e51a564f18ee30d2a37c23d2c19d16ba1e947b48a2785e61d3a3d2c9951bee1bbc6fa45f1833a34945f48979109617c2055c19d0e9e167c391903d0e7e0b041bf801501563aaa2f8c5f50be106be00d8d888217068c5e7836d002616bc08587a5035d28964898f02944713849234a1b97e608c250ac19b1069284e2dd85b7200128462db8fcc941f16dc7bd4a0d8b7a16ec80a4a0b8b763df2504ce5b1b61281e2ce8795179d28167e4801b1b89280e00d8da89403) (ReplayFast.packedGroup 6 0x168c4ae820d242111664c98dbe84bb1694055825d001617f488984d307f20a6e84d8fbc84bb168c54d859f0c6a3ef2065c9a30b5102ae2d280cb0b4602ac003809304ba0a6c49f83f39f5e143c7d6429b9f5636dc14d8fa884bb168c12e893f1a4e134c1ec89831fca123c73f425d84ba11647ed83f31cf111662d98ca71fc20fce12284910a5d09763cd87970b3e18d457f8e7e819716942d180ab019609744c18f0684bb19643cd859f0f2e18d412e40cb8b4602ac00380930a1a2c344cc8a391a4e0fe409d81550d820b140658fab07e618cc75b40cb961a0fe42868d2701960fcc22c8245194e3a6a22cc2310f6e1ed481e9067149a05cc22c8edc87e716cc75f8a671cf1032e3cd83f30f7a1d4406546599e0616cc780464f94e63d722fcca731ed517d62d18fb88a9316947de45418b4a371229ec9131e45143e0d1865889971d2c7d244b58b723ec2207c97b22150fce3cf89030ff506ce2ae810c812716940d9809302fe0fcc88f84090ee23f02204c91311290fce0d9809302fe0f3c2d183f31f923f2c88584b487e725ec1f989cd1fc10fce2718021112d0f3e489888c869312447de41b38b4616941b48093036623541a48fc11f9e39dc75e83fd14cd0d262048349079e13848cc8e1b1cf6006c6e0888f000e3ee21e7cfe31d020ff444781531f7e006c0038dc6869310242498fc51f923f2c73a884104d208e419fc23f0a5d06ce04983cf03663f4c7e78e771faa3e9c1a48ebc8367102424983f3067e13848cc8e7b1fc23eac13a81b2867f3f8c7f48fb107fa0cfa1f9cfc51f923f2c73a83f31f49102675d8ec51d8e464c76043cf8276024c026850f037a001c29e43698b4601ca0d9c4930cbd024e2d285a303663f3c0d980931f6a297c7ea430783460f3a049c5a303663d8c04980071dfe27c46de41b38b4606cc1838fe109223ee4188c67f1cf50c1e0d985a300e60c4418385b91fd10c4624884090922024c18884b506d10c462488e450cfe3bea183ce7f06223ef212ecf0f15fe392a0d9c0930da2168c12e8fe10b4606cc12ec25d0126001c7ed8f071b8a0a6e4c483a884bb024c003858509221d3c81e90690bf1024e04988d50b46097414d83071ec6103c2d288751fa5103e4ae8eca860f024c46a85a304ba0a6c1838ec11f7228a473d4307812623542d1807304ba0a6c18384930c6610262dc83699d0219fc7df43079dbe16941838ecf1c7a0c4622f9144860f124475c867f1c650a6e2d285a323360fe414d82b99ec61d5214dd19b07f219147608ec51dbe326c86f425d8b46024c12e8f6300e6235475e8e770b3e1d0c528425d8b46024c46a825d024a18cc760425d812623542d285850b3e32443198d6d1d89093646b9120824b434c7eb40cb9cf206dc6c440938b46169412e80730126032c7d5824d024a134c14d8e931ec6408c4a68ed6824b17f409283b885372adc760424d84ba04ec126911307c2013420784050f121f0c1498310849b002c065c00707b2466c1b480cb0efa0dd4265824c84bb16940498fcf1fc206ce7eb90d3133d024e2d28093000e09740d984d314e60ae42cf82c114fd06ce1dc83b70086040c07f814100d20b941ab8355053606cc0c8425d812629cc2f5813b060e140c3c48285052609741f083118396063c2f2809700d50ae62f58f630b723ec4740820d1f7d097618385030f120a4c09d800704d2134c0c7913b058a056c172830305f2161412e8a83150a0d9c74b80e3204909763f19083089212444e490031d0a14b4805424d8c9a1e0412e834d05620ae41268a74824b102453b83b702820c4408182e506120c1439c40f18cca0fdc1da4093812617ac00580cb0b12160407883d923360da43be83790ece19343c0825d069a0ac415c8125049b01a40c840f181e209341da83f90b0a1d521bac47906f109361dd8a731f9a193c45040f18b0a002c065858914e609341fc85a50a821e6c07884d30f2e364c53b83b71d6e0504034837706ea06440c98c850a910dd6134829b13920adc386424d8bd6164431385850b02002c1dc83b509a60dd42d287050bea093214acedf0b3d032e14a840f080a032c87f4295821a1bfa126c59f10221124249824c812704ec53b85030b4a1e241428293052a29d42048357012630d214ac5a5092a164414a4a878b723c222fcc3b9076a14cc28985610afd17d60eb913f0bf217d461f4a859ffe3a641f5902695073a247f683eb202115068e9909b1d890c464588bfd0a820c441ab91c307ed29fe53f9013156e3b3a53fd0ab1f6929e60e285e494ef145c1db4a7585ca1f02522c57f0a251f0e14280cd017515fe2c1840f21d9143e522850f0b020202092c1250f8603f2026c57f0b12129402641b9857206cc0dc8267044a2522539c5eb00e5245622f891494e343ac1708ab104fe270c6a14a6f80023caa535c6c304c126861a689a08f2306743c84a6980361c9a532c021110d297e160857c94b7125c37c4a598946468c09d8034923f007c48f849894af148c527436189821c321a4c49706910cfe1b0833e93430d741408a348ee726843b98d988ad716042b1856b0099295600184748c8b349c322919a837f16740df43f384ea0fca529c1951e65293e8cd82fb01da1e1c20e4061802e018219fd1d3067e2cf2525c01d135129162ad850f0b121292039c0731e85)))) (q (q (ReplayFast.packedGroup 6 0x2ac0a7c075064a3eaa055c5a300ea0da44bd879b0f2e29245834075815601d47d28041015601d40a7816d1f9209fc7e3867d072109fe35b800d1cea3ecc22a86fe83f341cc87b850b13d2014c25e80eb0db604e4243800717f905b605580751e79053e05580751f4a168c0a780ab00ea103c0b6879f1f66306473a416d815601d4207814f008201cc7e38fcb1f923f147d9876518aa451422a8451089e134c53590b8829f02ac03a8073029e103c48b414f808202ac03a80731f8e1dfc23b8ce50912156c0a784ab09820cfc326414f8efe33942ad8477093a1a9426b813b03521cdc47d407580820f5403a411b9dbe3b0203ac04100ea168c1b0873b0b3e0b047d140758082046c1b4807509da168c0a78fe903f2091c3cd87bd0c523c1a0a7c247029e09fc41d816d0fc509fe1238c6d0c523a820a7c247029d01d61b4811b048e010439d85a3082e13bc27d806711761274060844f04d2115413f89270b723ee473d807523ad09fe7df8e810faa300208dc04102363eb42d1841709de13ec0338471089e12741b0827f1f5d0d8625a8faa84ff21d475b411b86d2010408d8fe50b46105c27784fb00ce11c42278489118208d67f481f98b723f8208dc4ed0b46046c0fc82239fce16e47ef41f98f361ef47f38f0513b239f208dc5a3082e134c27784fb00ce1644238844f091242e409b849d0d86193411f811b029e05b62dc86911d81053e3488ec682371d942738c551d8e098476040ab8b4602ac08d80730fba1e5c7e18e7517c215e40fc40eba0e643dc285813b0482128424e89c701d5046e02083d502363ea402085a3023604943b28c551f623ebc7d586c5029e098208dc5a3008201cc2d181250236168c09284ed0f46106a08dc2470f361e5c3de8173036e13b408d8e810c52391208dc85d0af20b4400386d2815702ac7e385a300e63eb42d1804107aa049402083d51cfa1e6c3de8245046213b47f382cf1e0902ae0b682230156046c7d242238b4602ac08d83c30156046c111878b0081088e2d183c30f361e5c7d98fc31cea001c122923b1b7505b60558f3d02370f5402040ab8b460104039811b044605b40558455228902ae228844f015614d485c42238082049420b84ef01561154238840513de0ed2092c5850249046e020811b1f6611dc227847709ae0d8438a411b808213b408d86d31f7e3ee47de8367029f134c20b411b88ee1e0c055c70d0e2a1a1c470409389f20d6408d408b94e63d52020c5a301163f3c055808b012601040a7853f1fa216947e9807304463ed416081a31092412a111c093127e0f6469386770da21b7435a823d047609fc133414f8b46053a0cbc10907c9053e0458fcd00e60c1c7e7408b8b4601042d283690126022c29f814f1fc23f940cb8ec509261f147e486450a323ef20cbc5a516861efc783823f03461c245df8019032d053e0498041011614fc2d28369029e12a41118234857b273c7d94235892214fc0bf8679079e1f3c11a8fc51d763f1c33e8a6d1f66001c06f872d0b3a17dc438865c846b1b548b742238c6a1694248879510e2088c11f8173036a08d40f5830f047a1e0440191c3057a1acc31e848318be316c32b8bf8846b08fc0b8819309220644134823508321fc41bf42238922133c643823b047210ac13481eb182e087c04b87810bca0eec5d884211f75053e248804106d20cfc3df408b80821694049808b0786088c7f08fc90b3e23a482d8ec5029e2d0c2b8422381160f0c3e7408b808216941b4809301163f847ed85b30c32088c7f283a9116a18cc3f390671d8a455c3df8197047e48ea111c5a5099e3c1c643852703d6143c2548ec50446305c249809703462db2287c5a50aa21e541608989032d022e3e787890f6e143c2d98ec11fbe022c73d450f8a1e3f623dbc4cf0f9e19642488b730f7e1c9c00c86350f2a15440f5880311ea4844034908f1536001c22c4789899e1f3c32c8491190e149c0f58789182e021439380190c6a37041d48dbe8f131e242a846798b4a29c229fc5a5190e149c00686d706ae19e432584b7037214fa3c4c6350f291e0669386b50b2d1ce6269848e8cbf0be41ccc6b50fa106be0d78e748083168c02040ab864a3f02020c04101560d2e7e083251f9d0a9e1fe888a8083168c02082a722da197c1a587391f463eb422e83988e730104153800713661c1600d8db6869745b4049800d08aa1c5c2d28fae854f01040558fa4808302ac39c80410b4a168c04982ad0042138c01888971fc101062d285a30e72197c1b480ab0126010417f82a7139e16ec3098fe0854f1c5c8a28fbc8083024c0038041174e26fc15385bb1fc23f7c73d83a308f90a9e27489f704d21c1415340418dae00340038377008248648c8892f04420734866834b05b21f623bec6dd11ed1ce62d287388ecf115422e80ce8e730da405587391f911d4624887268e73124473a870b848a14ba382c5050f11197e2d185a501560f0c32f859f19220c9434acd6d1fc1197e1e187cf1f9102ae0558fa70b4602ac03986950cbe024c73b8fb505fe1bfe122899a8d2b02ac2d180730cbe024c0038d27233614341fc8dbd0d2a3bfa368c597065a41fa332c70b179d197e2d18fcf060e3f3212eca5d1f9d02ae05585a504ba3e8c7d78a2f1ce109761b480ab0126097432f800b22260fe417f860e8cbf) (ReplayFast.packedGroup 6 0x29c12fc5a31ec5029e31880a680c300b403c806103771cbc2cf8c910e8606ea105c6670b3d06ee0d18051802601441be406180c206ec00b8dbb0b463f141e18403001a001c22a860f1f6507962408bcf0346014421e41bb80c218c40538fc082cb16847e440a78e4240f42ce88490f2a029a030c165002e34741dd8b0d07f214342d285a30ad201842d98fe11b823f3c248842107b63ee2030c3bb1b7e44241ed8a9a805b00b40dd405b995a1f22016c02d00f201840f28247003e036439a85d911de1c2460885bd0f76027410582a1093225b424482f1063641cc02d41e5805a018400f8887083500b6016850f00f200b40f285eb095a40f4648874f0552442a0f2c02d1f8d018603081bb805a381c192838080c3097c016807901b205fc165801f07fe17643dd831f048e1cd44b68c3b11de1c244a985bd0b6e0c6c10582f105a61f2c3d387b103760794030431f803e11aa165cfc71f820d447d942a98d26091c06c87950f7605cc0b8896d1876082c18d82f105420b4c04e853684bf001c12f802d00f20aa412380d90596007c2ec88ef0e1230443dd820b054225b418d82f1013a1cd42de805b9ab6016a165c3cf1b750aa6349824701b20aa42d28dbb1f823f2400b87508553007c2ec88ef0e1230443dd886704160a844b682f10636027416987c70c761eb212fc02d0b4a3f447e389351fc900b603c84ed005903a65b08a8d22b900b601680e91c12383c1a88e0481d30cf401680e9048e18f44cd40e9805a3ed401680e9067a0c7c0128247071e02747df8d2d05523edc1f085fd09a6098c31e84831ce6421c8c58bdd04be0ccc17882cb0d8e0f340d0819f0c150aa601682a90be90c7e18f8351079e36f21a8c24703462efa19ecfd1005a03a419e83b91fb2444c2fe83f909a6426c1a843b99fce16d44cf83518b4a3f9219ecfbb1b860abe00b80ca81d300b403c80e9055e0cf46bd8fcd1f6e16941088fda867b34741dd831f0b52005c6de82110a810c7e1e78db8855f34741dd8b0d07f21694321857b1f7a124431e914a81d301e40168d1d07762c341fc91091f7500b603c84ed00f200b417e80e91c1e152c48b40e980f200b417e80e91f9a01e401680e91fa218b448b40e980f200b417e80e9055e3f7473c81a30882245c3538332855f03a403c802d055e0f6c18f85b5122d0c7e740869f0a590abe123820d0552168c6e042a9848e0aba074c079005a0bf47ec802d1fce39f42da892a805b143468e8d2707ae0f6c18f8e0f1c1636040748247055200b416286be863f14346938d1d07b60c7c1e78dbe863f14346938d1d07760f6c18f8247055e168c1a8431f9b8632047ec42fd8b46293a106c017063d03567fe8d6d200d02f67fc8ff522ae3faa03cc0791df201e47018079003a02f4482407980f2379c03c80d51c0e285c1068e090b46221c706420d9c0e1dbc1c040d580f2035410682fd1c260cf42dc83818b46383219ec79b0f7a27646e842fd8a0e1dfc4a28e04841b01e470482fd1c0a08346e842fd8b460bf40038e0d1c16254448740d580f20cf4707824701aa38141c08e130c521eec3f391d71ba10e061c0895114f50e0628385471a060ee42d1875281ab091c06a8e13059e2eec003895081ab1e9406a433d9c12383c19e8e050422279219ec24705fa035606a8e0a85fb260c4f240d5867a001c6c0407980f2102417e83810792035426e82d78fd21fd428c84ad06de168c43f8455100d03561e4880101aa12d416b8fbf097a13e206ac01d0a7e158c2d18fb90d6e001c06a4563803a221a29fcfb3097a143a1c0c0790702102228cc4ad0a1f168c7e244f98b463f8a25acfcb13a239d21c0c4b507fe0e0225ac5a3096a3f1217ec079081213e447682fc89f30074235c46b1f8d12d600e872f0b763f042d287511f9101e625a80790b463c0c20184ad0d020d6c81e8f0113da1d3c2fe8507150d0bf63ca82fc896b007403c84b50b520eec89184dd8b460f243fa84ad1fc6274473d44b5896a23b43ca84dd09cf2bfc73944dd803a001c29184bd0b46035673d8dc1048a035447744bd803a1f5c4d444b591da1e5417e81210837168c7ef4079896a3bfc25a841b00f1029e57f81a31ada029a03ccefb11a201e433f8e44896b12f44768795096912f61e487f50b4a12b42d1869486a33f5c6408dc0814f16c41a888d3014d106e20d8eff1c8a091425e8f030b423c1c4c180070c1227b447744bd897a001c4f644bd935201e4468441b8242106a25acaff1ced106e20d824523b5106e00e8a7a883316847f4440982fe0ab477e82a31226168c44484091bd6107c79142d787fe0b5a07bc775107603da202c5bd0f550abe4a382ae87cb0f6c8ae40f7a10603da013c7430fce004c013836c81ef0b3c27288eb01ee08ca1e7c1a303f103de2e180f6872315f47df41f9802e07e21c6c017036e281a19fc5b51b9509fe2d289e883f301dc34241dd87b234720b6c0171b79053e1df89b509b904362d2803a81570e34672403b8b4600ec0a740758036221a01dc5a300e601040558075071e00ec1518021021a05b46b281a306e61c244e782470d6e3f7a0b6c38f008200ec4f9410d80ea0e3c02080ab00762994151403b871e010483990f70a1607e424483c3021a0904872803b03ba1e32086c4bd095604e42b3856300da00ec08640ab8b46)) (q (ReplayFast.packedGroup 6 0x292c80a40e5892e295c07289711fad039681480e511b63c7a0ddc1bb14b63f120ddc497014a016c1ea820d0376007400b81bf000e1be46cf420d8a12114448383b30a361be47dc41bb892e00b40dd800715aa2c640dfc6f91e2506ee24b81bb037e1be479141bb892e06ec19f855e837708348a6891080a71144029853b0f7e191c4be4163947e00b203cc28d1475016e03c8e090b46016c03c8fc122b620e203cc163037601e44f288931c2501e603c81bb02c6016c4f285a3005a229c3b884091686248c6f04153873e0e8c50c839d02a501e62d281631c220e040dd816300f216ec48a8dd08377058c02d8e0682c716940dd805b0b46058a105cfcb12e23f120ddc4910932168c248865300b601e47e281bb0806103c1e187672295016e2d1805a82431de4575405b80b6382402d802d0572133c77f81211f9d03963fa842c80b7168c02d807901ca16941768e11143e1c5a072c5a500f203947f084910621039602d80e5002e0d242488fe90b72082a1a4c4030df225c484c8fdd1c5e371a072c05b13521244072405b8b4a01e402d8e11092219fc6e8405b805a133c02d8fe11e06124400e872680b7133c02d82a982423c1a02dc491074e26a437c84d3003a016c2fe8f0081cb275c7f4407980f23ed403c8e050b4a039403c85a305520d2424c89a9201d039603c8fb500f238142d285a301c90f6e1a5872e81cb01e4072834b1f7a3ee464d89e086973ee42dc8fbe853718cc75c40e5805a133c03c834907b6039402d872681cb2a6c88985fd07f2134c14d40798b4601e41a580791c1201e407282b98572100c7e740e5805a133c2d2847507ae03947048ebd033e1ecc39344759c12097401684cf033e1cba235cd630aa110f65438f0280f3168c03c441ba2c63aea20cc9771f910c7e73c85b51d0101e62d28079063e38440b1cfe102c63f2218fc31f114e1f3a1f9c49913523f1218fc49103761244016840f0e4e14bc00e823f156210220ddc9330b3e324418f407980f206ec708420b84163f820ddc1bb000e26bc0f1c0171b8906ee0dd8fdb0b663f8203cc419005a01e41ec83d70c8a376c14681e301cb00b4146800707b22dcc11c80e50d6a0fcc929407980f21f3a20cc4190835078e3df81e306f210c48cb838a88371f3c4c18124883300b4267800700b629521f9c3b101c243042f241518ac20542072c00707b203948e483b487b7157c77d43d7a0fe1e1c36843cf892e2fb482a43cd87f214aa1e4c7e90fea1bda1dcc6131eb10dee6b68f3e86d30cf479e4351932e3d2219ec5b71e8100b60168368863f3f147e489e11f810c6e6dd85bb1b810a6e14d8fb485fb3edc2da8fbe85e336fc2da8dc685db277470642d38926124476942a9803e3eca0eaca111f81067e00e8efe81ab45b47d24079a43a3832030c9511bcd016e4a889ec805b00b4701852900b600b403c80611f4603a47d240618b46018205ec49303a90186030805b005a01e405e85a50b3e324406a40bd9f4602f40cf82d30b4a0aa41dd836d0fc240f406ac4ad01a90aa61da83b70a06107421985e5036a19920cfc00d05522c9205ec0bd05da16940cf42ed880616e430786ed2019067e7fe90050422401a05ec2a906fa1fac82782ed0179016e016805b05e20bf42d1819f07fe45b424081b50e821fe217ec5a305e200b4509873485e300b403085a31f4a0f6417d919b07f210743c385e5036a1202169cff70b723fea165cfb10b6a3ea2030c02d00c10aa61fc8b0d23f501862d18aad0375016e02d8061005a1d2c39a41a18c3e06a20cfd0090e69016e030805b0b2601e2030c07900b600b403081a105fa067c3a641a1805a01e402d80611f623eb47d28fa90d8a14241f285b5076e39c46db83bb0bad067e00b8fa507ca36da030c3d51f49016e0168fa70b4a0fcc016c2a900c200b403c82cb033e016c0d0878b0b4624ea0d0ce230b7a068213fc5a304fd016e87b845520e612247028dd106f6016c1d0891a833f067c2e781a18b3e1f9c648872f1c0a0df41ca836c833f382470285cd08aa25d202dc79b0f2e1f8c41d875d0d2603641228c4915ee13a40b982310342067c18d82f100b60b4a165c06105520b2c2d1887a85971cbc003890085530aa403c806109da381a154c0611ba2018412285a51c1226c42974061805a018416582a885af0ffc48f42cb81560b2c2d1801f0e4240f438e904f07fe1264244845309a622cc6588a0c8597007c2ec8795000602ac1c782d709cd02ae1ff801f01550aa6016806100f20aa4165840309da143a165c5a3059613b47e242cb8b721d52154c2cb0552100c27c42a985520b2c7e5850908a22c947df42cb87aa41cc73a84890e150aa61668ce5000e12246dd80170e4d042e2868b0d0b4616942b440618a520182053c38f0b7a1064207406180c2029c2d18fc52216082a053c02d0b46029c085820b1f9d042e05385a50b3e324408584ad1fc1042e4f08694814f029c12f801702160aa20f2cfe90b6a3f6a085c5eb0b42005c08582cb1fd216d40d181e51fb606d488983e10bca0fe430b91c6859718d42488795109219a416585b515fe39e2165cfdd034617140f2410b9b8e37142da863508ea12446df8d6d0f2a21243a2852f13061fac1218db9209e042a154c1250b4a0a8488985fd07f2134c84d82348543371c2dc8dc0814f) (q (ReplayFast.packedGroup 6 0x115423383c7007108361b588f9041a3f320f3c0f503ce39c422f91f513a5079e119821908be47d40f38c290b9a183c8cf84891d760fe403d840901bd08666c483e51c8a0abc6748218855f14741578e3287cb0dac00c8a1d0b521fa41e3896f06dd0abe4cc813b055d08ce11983891b1108ce47c823284330dac73a8e7900360efc17f821884670e241b58e79041b0bfc4b1416d87ca0ed207bc49508761e3207ac0f51b7a39dc7ea8fa701ee3bfc084801913120b3c38c87270f761cac119812709123af413480c281ef3e9c73b80f7223e3d8c320816d241210441e984950f3a3af207bcdbd12ba21ac7e040f581ea39c422f896323ea132a07ac0f507e603dc06f80030b522fa44098393041a39d207bc51d23ea36247228e811c66096400c80f687e70e246c482951c8903d607a845f07e626ac30d860f1852467c20d83f9091201ec204c0810b2212521f9c38901eb362474080f50b6a16f42dc8e791cea39ec28e816d1c66104490483e587a6125207ac95d01ea39d2106c45f194a083477e84e11e1105b615791f51c1205b406542af9b120abc6e843b39b2634dc75d43b19cee038c7e843a787f22d821cec5090ead0e466db89191f490e064c08fb286f701ec39740f5877e03d21a4cfc710ae370a072c0e51a150cfe7d983fd1f7103266dc8fb701923bea195cdb9002e381218ec45d13550c4609d80ba85eb3ef49368fb4857338143668db88557125c75d42a980423cf214ac019123909de03b89651635062e1eb818b06ae1b9a106d1670de23f2a06fc0df0bbe3bf203dc90100f6381a049c3550125047e1b58a0880c3047c030420ba16a279a0ffc2ad0a7906fe2c88a2a8303280c7bb41298002118a08fc01d13d9043601089b8817f01047994079821a00b201dc03b00590106020802c80bb0aac341405984560122009c0131be1015e1708908803f34944098c7a8027016479f802d1e56004c00f812900a60ffc39a838f06d221947a3401f85ea01640298f3d003e015c2fe911309a60fe484d8f4680af48c47a380030fea0dea00fc351023d004e009801f00b200b4529401f805a3cac01680130002007c02480531e8a3ce47a384910aea1fc433e908310de198443e89d4803f004c17a83ff00a63d1431b8f468027016479f80790026007c4fd80568027004c02c8f3b0e3e26aa009c0591e7e004c0df401f803e3cf2009c00700f248c44d7835100ad004624482690e3a1cf440690ad00ee004c0088181018a02fc02e407980e6168403c41bf9e7a04a61ff801f0aa63d2203cc02d146e016409489fb00f23cfc248899106563952094cf611eb21b647b840799eae3d7c20f8f6e80b7148c0df4059805a04a453780730252016402d81bf0b4201e20dfc4770efe10c43c1870d026e339203cc02d1e563d1c02c812900f2016c0ff83e5246206fa0ffc3510e2241d202dc07900e604a402c802d000e148c1ec85a122ba1dcc2ce87bb00b606fc795405b80b63ba20ddc2730bd9016e7b8805b1ed9058e124862882530164016807900a604a41b481631e5504a67958f3d03761adc09441bf9e8a39441248984837727ec0b1cf3d08da04a67a38f451ca209cc60085d90f7501e6016852900910166016805914de3cec79e801f06e5016602980591e8d016e4d3862880b3290402d807900b1039639983c880f33ce44fd80791e9200744ef407989da3b8a02dc02d0456016c49e804880b708ac01682d7009101660168f2a80a71684039402d8b4601cc2d2802d00b6016403c805310c613b44d2812880a7168c016805900a603946ed828d047a194417690b308d5014e2d1802d00b6016407280790292058c28380531bb5039602d80e500b2168c0b1ce07133a3832072c5a300b201e4072805b05da04a63c58e0481cb01e402c80a500b6141c8f18907076212241dd84211c0901e62d1805900f206ec1928e0c80f301e402c805b02c6376a03cc05900b601e42d18129037e229c07241bf80b601e42d1812903770164703412987aa295a03cc5a300b201e43ad80e58b3e324470884291c1901e602c8e0700b6016400384ed00c2016402d83d510521cba02cc5a3005a016c03c886309da016420780af091224cc10540af851a08f422980fb1671016602c8ec100b2016c016807910c613b476880e50912114c26988bf1d75014e0298b3880f300b402d8059029202bc03c840881cb326c34e407981ca01e476040e5803a039459c848907e503964438eba815f00b402d814900b202bc2448b391d820164016805b029202bc2448b3907aa3a844dd8ec6815f00b402d805907aa02bc07283d50d3a1fac6489067052a0a343898550815f016402d80af02c63b02057c69d19220e4402d8a57024a167a02cc5a5005a016c02c8129015e218c7e4840f05ad04a602d84ed015f01641548fe080b3016c24b8059071e0ffc43b87f10d4602bc24b897b126502be0ff8497014a00b44318c87063a10248f3812916462c5458582690cae08e484f8b1080b3125c02d8059015e082c24b802d10c6102400e83f2815f016c1ea84ed092e02bc4b880e593c63c0a057c4971e12292c7f14059837e06ec07284971f8a3f2c73a8403085a09dc3f889670d46016406380ae837f06ec072802d00b6218c204801d092e0fca072c05b07aa13b424b80e5037e291c7dc41bf9e2e) (ReplayFast.packedGroup 6 0xd2a008c0ef0536004438b872f115e3ef418680a0802336e47dc8e050656004214dc0ef05350046407801113510cbe03882171ec6002431e89631f690c161958fbb08fa3ef210bc217060a0cbc73e821123410cbe10b830523ea01fa182c009042e3eec2d082db812a3ef210bc0711fa2002431e8fb50b4211947e940ef81de148445e41d9825e169a0bac32b11bd03d61ed87572412174429981751489024609e87c080ff01c403f80911f8239d422f8963039e0592048c07f05b600140488d89035e08cc0ec80f48123085c03f82db000a117c18280911b8d0c1622f8d5504d2231440590351a150b6e0028071042e01fc6de83bf1aaa09a4315421780fe085c03880090c7a173210bc07100fe447c1d8407f80123efc1c08005042e3ecc0af825700e23ed4270823b058a3494409888500fe231210bc0711f6a18f42bb8fb280ff115483686ac80e30014038807f01cb0b8428584ae80ff002403884ed02fe0cbc2d3807105b60014182832f042e083c89588e504ae08ec6aa826905f2229403f89a101ca0cfe7de92711d710cbe002830500e20b6c9308169042e355412b82690b420cbc0e2925d0326061439983c9067e057c1ad421786820d247dd407f82ce0714310925d14f2085c1f783f10b0601fc30a432f914a19b4325406588160192182c07109da0014197840f0f160c12197c5a1065e1e2c119841908ce1192197c381144e3ef2182cfb91f66057c44342db84a60b52038c00900e10a2e36285b50d5101c60028071051636747228efb05b63c146aa83d504d23bf4172c3bf0c550b6e8eb87e1207a0dfc24491e301be0dca0c4c01903110a2e0388005051613d41b9850701bd0a2e6dc80a11ce6062612c87270eba1224051c109089e114c22a84d301461ca42e9407180e2391477d81891e0a475c3f0878b087a16841798f06831305fc0c44071800a05fc038828b0032370c0c4cd5504ae08ec19782e706ae0d5418281b1031101c600282db0bd601c405080c50f1501c61b980051b7201c44c4823f0f4208ec11c832f05ce09a4182923503090b6e002828b014200646c48dc10b42119c2328dc4851700141b98db900e2262411f87a10d9e08e2038cdb9014239cc12c81090eba028c22a898b089d01960f6806500e105a614582db0479031621e80190541028660a8db880d73f242dd8fe08073086490c4015801201ac00a80a10072002406240d79fb215947ef40c581ae0ae47398fbb1b7209240628efb0032042412c8169130a1d7475c8fbd01460b9431e40c59ce63eec12483d50c7a3ed440a80c51d71035e06b832b0b3a1eec7d98e731f7636e47028249180212640b480111d71035e7d98e731f7636e40af8d3704921c743dd8169182226143ac8eb904d23ef4031863d1f6a15bc06b8efa872f0674275411589461fba050c03911b2005401c811501420ea2117cdc700323c22050c0091f7636e4739832b0032092477d80c51d7209c453180a1072e3ed2062cfbb1ce609242ea863d1f6a035c3dd875f10222a0422280c5116d035e09d822f046240dc13482c51f7a2d0405d88dd093e0d5406b43db882248243ab81bf09290ea608a8039073700240af42f5937a3aea0afca011f65045608a800900720f6a08ac015007200247dd8e73049226144ad401580120052080c59d0f421c7439e8ebf033a46c439340f18d820554080401581e2005401c8fb702be04541ea8fb282bf3edc6dc839305ea0cac00c8efb011e057a17acfb70b3a1c8417a83a909b50e4e7db8fb3022b28041b240f180723e8c01c801501e236e408a8a010725045601c839a81e300e400a8db91f6a3efc7db81151f6639cc3468efb07360cac078815f8aca3ee2078c5a112be1d5c90484111f7a1dac39980f102be06fc75c439b85fa1cba00ac00900290e4638082c2802b0054035c0391f45005601c806b001236e40068455002a006c00c832b1f663bec1c886f31a3e14347da823f037a205475c40159ce61c742ce873d0f4206743938d0b18fa122400a826907363ae20bdc6d7001a086490c919102f6192c263847f0b1614c41968603244901ae01c806b07cb00246dc439b818a0302035c039001201aa0b6c5a1083105960b2840e80d739cc7df82b900d63ed40b6801b072700641c8416d833a46a44ac8eb880d70674402868d1d723bec09d839300363ecc0b683f906fa1ea43f581d70e7a40fc0354393833a0d6c4ff897887233ecc2768efa85cb141c4fe42198706196a0f3c27110a103d67408a231ce9033e73b851d1c6500e60f38039019e0f546dd878b073616a41c98be8819f079c01c80cf1ce203d41ea80d5072216843f082f31f5d03d647c80e31f523eb4006845512c5033e10c83d501ea000c5f485a90fd20e4c1e3836f1cea3f0c22a8467019d08664ae872f01eb006c03d80df1cea090483980f51d75079e10c81e7007214443c542af85ca237210cc1e7007208647d284cb0919086610c878a84673a042de8e748433103c2d0841904e60392106c0df0e5d079e01c81e71b6e083407482a105a216846e28d2f05821eea106c78b0071079e01c81e7041a03a41b08ef90b4200644548fae841b13b414a8ef883cf25741b980e900320b0421e87a10b4212cc78340f584e21224126403981ea079c6de8e77041a00e41cd801912c23f0201cd19f0b52))))) (q (q (q (ReplayFast.packedGroup 6 0x2b92080c0bf00223cea05fc0bf0b4604047ba85a30b423e0490a8e5e839f16842d18f80820302fc2d085a3032a040405f85a10b4606540468f810c26224c22a8f83001a1f7c7bd41958b463dd2080cf951826184a05fc5a31ef102362d085a3032a02fc08081cf06b600441a4801108ba26540cd845d0119073e0e7846700221684300820d08ca3d82106c011041904067da85a10b46065408080bf9e9e02fc7c78f911cc63e2c14c91b71e5e20241259042817f08747ce8e671f36475c3f2883f1872092c00280be843b0cbc90b91d70fca420c8f685cd0c1e0f347ca41958b42168c0ca80111e9e0a6410e8e6d1cce39bc8ab88470fc908762d185a1032a0a640088f4f043a3e7c3098f9a843b168c2d08195053200447a783331f3a19f48eb89630fc21f9481e882f107e04c42d585b1187218e475a85c1032608fc1248f9702fa3e1c0e381c1025e087411c43338b4616840ca829900223d3c00885a10b46455c3f2908323da3e0214cc0111f1e3e447318f8b236e084624890a8832b0a641088333039e0654300820d8026083423385a10b9a0ee20cac1cf08ce16842d186011ec215540248963071e06547a941cf9fa2168422f85cd23ea073c80f43338b420ccc1adce9d1d2a124451e91028667168419983499cae3a5c0cd867d0b62205c425823f10661ccc4b982388667168422e899508ba16840cd808d811a15342e4823f048e09a411c8e84811b066c04642999ce63eec10885a105323d2c809863d10450a662d085a3066636947a8829908fa006c02443338b42092c00784610336208c8a98333202e1e4c833883f0f3e1a6c31f42118b42168c7a782111e5e3e3c7c88e631f160cde12585da8423168c2d083370b4616847a782111f3e28bc7cd42118b42168c1088f9d017e19f412589b723ad08462d085a304223e0219bce6d1cce084473743319f1e3e44731867d0492286a197c6131cdd0c765398f34861b3bac759922b1ee90c161db920107690b764aa83b685b71d541ca88f2857300347c9429d853a379400b8d9a853b00642b6429b833621ca129c79702f1093e0f68cea842f13642cc420d88ba48ca0eac199236506fe08b889e82f3066c40d8852826f194411e80c3168205141734113992204aa084c7572412113434b84fb09de0f14238844f026e1c3204fc06709de104a043c20f02761fbc250849d0352021c0154091871e00440bf804880e30cc409d81b309e61fbc225849d035206fc39b837880a7003c008805280af00440054035a346128c4fe8147006a04ec88240338066203200ac455002901461ac8090803f32443a18050802b0ffc3074011800a0054038801100ae007c04ac257012a002468f4095800a00240bd401f800a025404f800900e218f44d5801e813f007c0088095099e01c46de8eff1cee3f4400c8d250fd2475a00fc00900ae004404a84cf00e205e431e8fbb1df639cc0508db9003e0964084855709a61d7404f823f018e3ae40898239025e09a40e29235173905e600480711f69035e0b3862114f102560028009012a01c431e80d701be05e206bc0d700120254038863d002243ac55882e104d2075425b8bfd01e2134c45e92230579075600880d7012a0024038863d0b8e07540af861b05e9075631e81798e5e03d6001885f0579035e03880d7012b001400885a1001201c431e817f01ea0ae404a81790192037c10b885b03a905e603d821710b60c12097c24f084d03261708e5311ba032206bcfc11f9e232c6de405782fe004402b80d7025e00240bc85a684173c1c00c8dc483b33f6c5d68dc483a73ef40508a5482f3095c0028d55047619b41cc864a825f035c00880570b42002412b8d550476001432f40d783a6015c0ec800900e218f41058483070e035c0978179033a2d4a06bc29b15360c7406b420b9f9a3ed47e7819d192a0dba0ecc5a103a7002402b80710c7a03d415c91f502030b6c7dd40f59fa63f442328fb4812b370c04a8dc48193394c8758ab105c21f0412783370539015e06483c30022015c598820c8193004402b85a1166203247e488a9000a037a064c01100ae168459880f504ae00240028d550476394c06f80c904d20be416e86b30202373c5ce410182fe20f40e9835d04420a7430a80a507f2040410589cb1c89040641b810081eb015c0388fc104ae03d20eac56f1df5015e129801100ae2ac403881d5057207647e480951f8d07660ec820d800a0832129c01100ae2ac42d0800504a503d60388009000a08e413480f485cb0b74144823c84a70f0c10642179cea3f1c23e8fc883b321a42db856f08c23f6202bc00503b2015c06f8721041a0f0c2d0821705e63f2210bc0df10d21b5410b405783b20044875826900ae39d47e38461244600241c94057802243ac13480570786226202bc01105c243ac127825302fe1bac02b8703053a029444f807b042d0ae673e80951cfd085e1b2810081eb3ed417280f483b301c40ea82171f8107560ea81d8842f01c42d08fcd0f223f3a0eccfd1072e3f4a077c257047603bc6aa40f59b920ef431540ef85f206ac37485890ef501fe86780c2802303bc008807f033a355413482c119d903be038807f002200247398257000a3ed40bf82b9100a3ae407a81d880230014197807f00e2085c004863d00223a047398e7b0b7203ba008c01123ea) (ReplayFast.packedGroup 6 0x40c16282e1169e3dca019c0110066064c0d382b3057e0014188805f1bf201dc13b8da880ef001400881f91b59017e0048033000a069c008805e80670d541ae834d00220014019800900be0a142ee81910b4607ec51c82ae80bf0d741a68e5f1b523dd403b910f03ee2c344cc81d907f2049c02f8df880ef0f6c6fc80e913d6252c7bc40338022067401980378dca3dda019c011000a06741ae81b303b200cc0938df91eee36a41ff805e80670d740908005033a06cc0ec801103020d543e082c505c200dc08388cd2256150c458862f0bce003487b8009036a3d3c01988610006217c17b40338302229c18d8077006500de090800506ba06740d981d90022060456480ff09a6002400b88a706360af40f2817d036a3de42238037077e08da0f2c2b124b107663ff88cf181d06ce002835d069a07d40fb8241002d0676002835d069a0a142d281910b46103c0fd824102762d043e1804d094a06cc0de412580023dca090c33103b2049414c825d00220d44090831f033a0ae457782b503ca034c16584ed0422190215ac5a10249067614c825d024a168445481e48243076414c825d00220d440d6819d06620bf41c38333115603a4165826516961e8c0ce82b5024208b43154333802e049212ecf830b6a3dea0ecc33506620cdc020834906660c5412e800503b2168c32c801908b10766393800309221fa42d281d886930cdc19a833d8012010212ec5a304b90cde19a833100023dec2d980171ef90cd61ea83308667168c54d43318786168c1988a0f1eee0cc626a8011001e0da2197c2a3002d0c8e1ec846f06f10c0e69383d90e7100060088000853f0a7c436845085ef0cc47c2429f88a2114c43c802e829b003c0088001029a3cf2054c0110426066c455836105821e5457b82c6805316fc2f5819b15d60b043cb873310922b6c0b79155030a16b42d7829f00520bdc1018323084a02a2178c0171ec50b1e73d85b91d010b0e00b840e8573007400c854b07be0bc214cc5a30249096e0d281c50bde1b748e1425385ca2dcc3df83030bdd090e14981c4846f115422e82b880ab0154227423187aa3e0a10ec1e30b9908161ea8f7883c7115422e800d1efd073e0208f2a83770574053838f000e1cbc40e81ae82bb029c0ae80110e923cea0aec0a70022230a0a6c00f0022029c684809d00e617ac009804b00a63d1c139907509d21c8c3a79035040a40b2053c011014e003c1c78369029a029c00780111e7e05744858f3a82bb003c00886b700a639447a281bb1e8d0536053800f002201cc089c443002d03e61d184912409029e1c78011014e27ec0698232817f00447a4408d858e090c11840178b42005c07c8091017e003c069808d0336106419a408d8b42023400b80f9012202fc0698245001e066c19a81710f2a044c0f240bf802e02fc04880f90b4200447a3849104e649b42b9814c8123005c00880bf011a16842d181cf012201247a3801102ba224c7a4415d8922004479c80132156134c2718ee302ba26b49388007076621c20e7c1cf002e02fc2d0800f03c6132c3f18fa51f6222447d741e383c60846248858c83c7003c20c8820839f005c00780bf011a1684003819b039e153c36f800f03c63844904882107b207920e7cfaf133e260c16540f98b4239fc00b80f9011a02fc00880011d02260c8f9899e81f3005c05f85a10202003c7408e7f046603e473a41018022394200bc08d041a02fc00b8101039e168c00384910eae134c4cf84490b6a420c6d48f8304b2023c7754101802e023410680070202168c05f85a1042229544f58df8842338041c68db4802f168c00b8f7a841b168c11b8f76820304042d18f2a802f168c0808f2b0b46168411b8211011a083400b8f95000e0f64904821c841b168c732800703ba361c7218019135d005e2d180bf041a08dc046825305320f64904801704b637fa14ccf9304b7118419b4253841a08dc10880bf011a168c12984d3000e36b46d981dd0eae46dc6cd8c751afd094e0038dad1b660f64247420d846e084405f808d0b42168c006847b0dae11e41618391244a14041068f94846f073c04680070b46263405f83a30ea1084605f808d0b42168c10883d92412260c003821d9b6a380400bc017135d084608080bf011a16842d1800704223e547d084051b69084624882111e6229a46d04211841a12443e783a30e4d0836248823706fe3e4c3f88c53103105d62d18f768203002404640bf8b463de4080819b02ea168404680bf000e3f4c7d38dbd0dbe005c00c8e091dfe0f6c9388ebc82eb168449b40bf8b423f4c05f8101001e09cc0698e8d12fe3a62080c0111e7d02fe0088f3f1f4e003c88f8fd51f82094c2a2408d817e02347da40bf811a02fc0ba8101001e3efa0bac6930b4202fc0468fbd11263ecc3e782fd0422124422484d30eae17f40ba41018202023610e80bf0336003c106808d04b6447c41a425b8b4202fc106821d03363f4c14c8adb04b61e3a14cc19b047e0b043d08725217e09a411c8fa6843b02fc0088f3f041b087405f80110b423d1c10e80bf011a168414c89ab08aa0b043ca884904190a6600784191429087605f8011011a168c24887cf1ada30a43f587f108aa419c415883b10de083410e823f206e012449e800d06790876008864d0cf61984134827304723ce2106cadb0336)) (q (ReplayFast.packedGroup 6 0x466c18284330b1610c4076847705b90146017804f002a0b043d08051076a0edc18283f90aba162c1be860f0a261fd422a91a300d200b4109910f0332253c0c2836104e608d2034c00500d10146017801500fe0482027c02f002a0484027834b00a201fe1dd83e106da1fa4034c43d143a0a82028c02f00a2013c1a583b5076e19dc1fc83010c1e127483b4051805e013c1a58051077601a48878011042606644c7836c80d3013c0178f6301ea0d2a028c02f002a04841db867705ba14d42f3832d0bc1013e017801502420f6469380090cee084c01982dd008214d48878597033206d48d991ce8067048469383d900b61e0c38780ed03160de2017c121005e00cc02787a5067900ce0178033002a04842d292191292168c8bf91c1069e0d5c112821b24a60b8a027c02f0b460144017804f0886169400a80690c7a14aa034c443008200140508fbd1ce611f47dd405180a204841e983af005e013c22180410b4a0014019848300d215ac30e856b083a02ec0a2838700fe0a1405c80b50d16134203fc12100fe069c12d40bb82421f0c06184c301aa02ea061c7c30242030c06ac29301aa1abc670843702cd03563d7842280ff048400a86af0322470c03f8caf0dba07bc8314069802a0a345b985dd04a61efc929880303d6107442685810575013e00a812100d2035477f850706c6013a06ac12100d20f841ea8dbd0032024e0658fb480d30ed4028c02f006604841ea80410bca472467080e124a61aba017c3d5005e00cc00a812100a2165c06a40518242014469380d480a3000409086d71efe3de477584d301aa001c0048da9063a14e472f402f8066005c0908507009e114c2288363081a101c01786070bd100ce000801502420f5401981c1038608840208f2b1b523de4775801900a2019e0658f7480a3000409083d92322397c1818f7e80670f54019800107aa04840028041000e024a019c121006602440e38009002a03542d280510b4605dc0c8807f11ce07bc0e2806700d2055419483b480cf04843e1857f009a019a03fc1fb109a0d3419d807e81ab000409080939ef23dd40f189aa81230b9409781c480a30a141214033839a0c4c1ea801702420f5c005401580a2005468e812107ba14346818d7b161a0f540de8517027e005c20e40158122068c00a81b5012205bc3ca805101f2024c019805f024203546fc921f058209a408b8e0481ab00540da809102de1e54028803300be03541608f75000e27ac2ce40d5802a06d404880d502dd045e8cd83d91a4e101c27b83c1232e0de41f684c881f3024c048803300be00540da82ed221e315c06ac78f207a1cfc81a82a481270144019805f027a443c06a809180a200cc02f8013027a01dc109405180660244009801513f601cc04980e900a1024e17082e5022e07a404940918122003c00a81b518ae1e3c81a873f207a03e415289a481f3024406ac199002a06d462b878f206a060c0eb903d225e09a432a409383b2087c60740918066017c795803300be3ddc00a81b509022f3c1d08ace80bf024c03c40158066017c1158079012203540748015006e103c1c080170332029c07c84552346078420c40f98332029c60d9184802b00cc02f809101aa08ac03c814d1eea3ddc07f81651bf203e47bc801521ed059602f814d012203542d18f751eee03e47bc8241010e03aa07cc14d043a0482074c9fb1e7a05342dd8f2b0b463d0a06ac09100be00cc06a801313f6001c0a68241039d0356048805f045600cc06a814d01d201e407f40e980be03540a680910b4616847bb8f8101f23de4839894109122e9c29740d58122017c20785a3006e029c11980d302c9024602f80330242024403980d503ba466c1ec8d2705f645742f282c709ee01047b18433048a0c0c88781a915e6088c134919706e90356019805f013a0244115807900ee443c1a5819901d20b047b187950f42212455c89ab18ae2b6c0c2818308ae080c137805d0b610246276801680ef048400081dd00ed017e048803300be03541b084ed1ec6084c090817d0696466c1ec8d2705f60b1c2f284f7060610cc11181a913420dd425f8217060905f6019805f01aa02440b8c4ed1ec647d4163409180be13b4048413d824211341ed40d580020f5426780411ee5017e019812100be103c06a8ab121d6171c14089c481ff282c7bb405f8066014402f8013037e27ea02fc03300a203fc007805e81ff00cc02880910066024c01b81990b2a1064455858d05e60e04244878f19ca05c41a0823f0d7a1b2a049c8d50059017e0198863041901462658f39001e0fd2019c0330242064c028817d00be2d0c07f80330242024c09e81a5000a169400486af13ea05ea09ec167052604f403f80ba812703fc090835701261b742f185e70872002400283ee832703fc207817d8b46017a07fc0ff00be00142868b0d1332340c09d813f11e103fe02f800901fe041e2d1834a81ff017c074825f01eb26ac22f85a3058d017e008805f000a002407a83db1eea37e44f580ca81eb017c0088009221e01de18a8f7480bf004401b8033024200240028e5f0302017c028817d036208944a485e30bca1b6c1dd8383090e43dc7bc80170c1a0af2028c0050382071c02881c480bf00440028181001200dc090805f002e05ec7a780f480bf08fc0088005030200dc28590f70796) (q (ReplayFast.packedGroup 6 0x110c04a80b517b6234c2308de280af012c02785a3002a43ac2fd8747016a09a47e082d30499012e053804b0152001406f80b300ae00542d1806b05561c9a059c5a500ad029e025805700f2169400a80a71df23a8478382750bfe3912053c0090b4a001400a80a70416006413d84971b6e0dfc1e7827501ce1fc2053c01501963ae442c8fbc81170024065834a80cf168c062404b80ae012c03380790012168c0b8834a80cf04840ee83d5161a0fe418a801502423ae47da82ff1485012e05a80572426022c349806701b204c43f8886f0d46125c0548fa50d2209d41e780b30cc60bbc002855900f6012c3e6406780ce029c20780b50e4e125c0b640b5802a3aea054c07900ad029e03380a7002a3f044698eba814f029c033805720e6168c87b84890fe60af2053c05701231694004803a8117016402b406780ae048403383d900124574020406780ae019c065810680cf00541ea8b0d07f2169406580671d96259c8094067802a1214396405780ae019c027407f80523baa033c121135e00a4033407782560482034c0291ee9015e0148f7700520054090805500a235ec1f09123000e0c347bc405180aa00a402840558052443c00a8eb300ae3bac03489eb1bf210443ab8b6109a601547bc40698052048488983e10bfa0fe48ae84d323a63de202bc0290242006490d844d1b5101560148015156e3aca028cda9003201dc775404f9eee00a60288055001e08cc0278055001e01440908dd1058e1044014919b1ce500a602a809d00520482027c051002a38cc02a800f00a23a0402b804f1ce2276c2768e44809f01540cc805109da013c7224057802e01540078051058d0156080805180220144539805503fa084c0008f5480ab014402a801100ae27ec0a68f39002e218c15182a901b9015e0098121089a1d5c20892091b46466c1dd8f3b0b5228a400c8f3f0a123b8a02ac011002a3aa2028c051002a0154007801702350156028800f100a0bc2028c00f00aa014402b840f115616342d08381091210642278ce508aa208c1a0405780aa014402b800f0066253c03440338242466c02d80ed0f0e18140194069802a0cfa02bc05500a20664007801102fe06b402b86df082e13ec276801501a204847638069018e027c1a389c080af015402884ed0332003c2dc86df0b423c0c054801901863ee202ac199001e00545938af704e21e4c41d8ec7083627642768ea080a3003c1b085a10332014488c8fae80a3005475b404f803a1b7a017c455001a3d3a00ac05100aa00bc0ba8015005e015477e8e75009e3ecc0088f3d001e3f2c0cc8ce30fd61e643da871d06fe06144ec810d091209a409b8fa480ab242c0278051005e0e042d080b50329014600a802f00ae3bf403f805501fe013c15e800501be0c6c0288a311f8101fe017805501fe015c020808b0b4a00ec05c87bf089e08fc1a24057809e00bc00a82bd117200844924055805e05fc00880d500aa00bc00a80110b7a07fc05385f90642402202ac011005e022c007840e80a300bc39384910b4a01aa027c009009e048402883e707c6015c02a802f002a0ab4020809102ea01fa048c04101fe008402085a11f0228847bc405586be127402a407f809e00bc07f404f80ae00bc00a817f0022003c156807f009208ac027407f8022003c03985a100fd015e017823300ae0044090805107d200bc00a80df13f606645e082450dbe132a02bc057012101662d1840e80af168c017840e80a3048402b80e10b42014400680090b4600bc00a800701be03a4795804f016a0162074c00f1cbe068c384824b1efd038600480570b4600bc00a8007006e037c4fd819912b1015e004802f00ae103c01780d581fe003c0394057824201441bc8009005e01042d2803b051a1144207811902c101460178057081e015c028802f0b4600da048c02f006d015e02b801700ae01440178091001201047bb409180ae11540178015000e22e48ad80df09c6111a02bc0910b76015c09086b708aa00bc00a8009055a01cc7ef8e7b0fda030e0038dc08123015c04885a5017202ee0048072817305ac01d828d0f7e08fc88b83450181024601780511eed015e23781210d620d7c35b805108aa00bc2d185a10c3e17842f286c3036a015c0488f931f2a39940d1824b09150246017801502d60ab409085a30d6e008472f84bb1efd015e2d180151dd61b0c2d18f2b02421adc0e480911b52397c7bf8f7304921d82028c455005e0054090817f00220144156800f00ae014c35b80b51eae3d641c28048816b00440178015055a01fe010800f002222a47a3405794e6005c327856f1ea9014601782c3002205fc090802f08e611dc237924b00a20664090840f0682168430f81ad0d120e2c490841880a300bc090801312d2051c0d0404f802200bc0748f38805f0484017804f00a248242d1844d07b2015c7ba4051809e00bc00a812100a201fc05a83e1001600440ca40b5802a00bc028876d093a0ed4206814b00a200bc45d876c80ff0f6417d876d093a213c1914051802e00ba027c02f009e01441db801509a64824065807f003a067c6658e4480ff38246658dd080d33c2400e8e1280a300bc02792090eda12741da840d002a261a027c36b005e005409083bb07c2168c1b687e9001600447758a1d1b5100be027802f002a0484028834b07b2) (ReplayFast.packedGroup 6 0x26a02dc477089e122402d823f00e2168c004852f00e501c602d823f08ee113c2448009045601c4297804880e3044403880ab00b2016c23b8451000e09544668523017e2394128820f089e156c2d3849b03520f8c044878501f501c6055805900b611dc228800704aa233429180bf11ca094410784d3089e156c00e86930c4216840f690b90e0e01c430a86c323b20fe43c282c5077604343fe8883020d03ee228844f091204a4037806d03ae03ec11e826919a6050e0c087268253113c244807b0e4d044623b805b04aa113c00e8693114a192433590b8817f11dc228844f0ab6007434986a5113614541fd876280b711dc227864d0472130415b866f0d1d00de00e869300b5007623b801d006e02fc3bf844f0012156c2d281b1095502fe01b801d08ee468c004805f00b61a9201bc0bf1f06007605f801d022214a401b401d822200dc094847721ee3bf400e8014825311dc13e4111800e0f5423b90f700121dfc22784f109fa044417580ad128601bc8d181291eee050c4c5411180120f5423b837909e21adc088877f030e01bc87b84fd1286468c09483bb09a63ddc06f8120825300ec0f58526817f11dc00880bf21ee00040078129089e0aa44c540bf88ee113c0038489017e23f2091c27302c102fe00881ad017e3d243998797033242fc6e681231a4a40ac00d8523204102fe05f87330f2e06640c28269104e3ec20d8c477089e1224260864d047e14bc7a441ad835a11dc8d18745036606c474341b38e661e5c0088d0b04e238fc57f8eb0836311dc8d181ad18fa3b220d6c01108ee113c244858d1e9106867ba8eb30c363de202bc1b500ad067e5ca80a9248205ca0cec0f50d920f547bb40af8f4a02ba0cac3d5000e00240578e5f1b523cac7bd809301ea26243cb8eeb17c20b347bf417981261f9c7ba91d71cbd050e01090e8820b13fc0a181048007000c0bc419380061eaa0c5c00305b5062600187488307000c2f9417d80060b5a0bbc0030c6505c6001896282db000c3554165800620720b0c00310a50556001882482a7000c4104151800610fa0a5c00304d9052600187ce828f000c8a24145800644ca09fc00307d504f60018a2c8267000c1cf4131800604ca097c00309d1048600188ac8237000c1a1411980061f8a08bc0030ec9044e00183aa821b000c1d2410780061ab2080c00320e903fe0018754815f1e0c1ec8523015e0f5c3738357062613142f240af80060f648ae8007241202ba076ca570a460f643c1867705f603b40d4818b064503f6001838881f3000c49340f580061e6a071c00301c5022e233808a81d3006400a40e78006060439740e18206054407e40dd8006247206cc00313910356001872281a3000c61040cb80061a82063c0031ab9031600188748187169405ecd55042a0a1c42240b98656005205ac00311e502ce001874e815f0a7439740a9a0ce029e001879e812b000c46440938006167a045c249051501fe001837a80ef000c4ae406980060a5202cc00300b237e4008801300d2374414d8e0e80b300b4004803300ee37e42d2805880d3000c01b80691bf20044410801280d300b40348d5504ae0804143823b0c96193417386e1035501de008801311563812035c49704ea0932034cd5504ae0b54147828701de08544224067851a355202cce210006230443a84891bba02bc0a48b3880af000c1a9405580060b1411d823d047e09a48198699087d014600184672289013e0018770806f00dc0168009009e01540018a4900a101560198e1e80a30f54703404f8b4600da025c003118100de001872f00520f5486c8dfa8067000c3c540298022003c00940158e5e000e001890b0052168c0198029000616ec00a812122de273c2d28fe1092e054c8ad86b71fbe39ec37a872722da172c00d80070bf63672019c00312f6168c014c003071e00a400a81210dca03fc7ba8eb30b423e0424b80331ef21adc7bf8e5f0dea17fc7b982690b9643ac77540338052000c00a8eb3071e03fc2d081531f01000e00181130006168c0148f79006e00cc13e91e308aa12248818037006604843d280030b4601a2019c0370006168c014805500963de41b980331ee9012e02580370006168c02a80bc8097000c2d1807e8007012c01b8029002a0484001910f0426046c020844300660d2c065804f22260b1c1fc8a668007012c01b800307aa0102001c03700ae001c02880030fea01da02bc029006e08140148f7500fe00a409081e30c35012e02b804b005247bc1634057806e0f54090804b0012015c73982ff0c3639da02bc0151c65012e090804b002a015c02c809500ce0024035893100fe169476286131d7101fe01480151d6501ae033804b006e015c26780590242001403585a505fe26ac0e9406b818e00a4090802f1dd636a4910825880cf012c01b8057099e01640028dbd1dfe0064004809280b3015c1ea803680af00a400a80570236168c759405780ae01640048a29069501662d18057088600a400b910e80af015c025803700523de4276807f221e1684002804f00061fd40148131031236d202bc037000a013c2d1808a809f00dc02a806709da097a01bc04f0052016401b404f802a013c02b85a51cea3aec79e8fc914a21cf43f5813080af39d4025804f0b46015c77e806b1f820624002831a80d7015c77e804b0242)))) (q (q (ReplayFast.packedGroup 6 0x36405b407d803a0004138801100fa3f9c07c8f4880fb0004138807d020900e605f80490002014c115810b00721b4c0a2403984e2004428480b7007239ca085c0770091041600881051e9101f603e809a820b004403e8ee2817f012405f8da901ea28742768eea813f13ec04f40bf809201dc0038f74811301dc7ba404980a6012405f8089003a0414138815d03322c9c0c287a119221f9c1bf8489089e456473941059efa254c1fe8a031cbe00145338072817f014c05f80d7802200cc47f40bf845603c405f8f7f14c2397a05fc27101ad012602980bf1eee09c402481051eae04fc72a4105845603e43088af281af08ac0b0804c8093014c138801d009201cc0cc81850e660f247d9405380a63aec11580d700f2002403b8eb881af3acc00880d71d5103961188f7680a7014c07280091d71039611580791d660e3c07880d782ca38ca033c0df00290196044801d01062684082801100ce355400282571eee0a2411d80e50216043417c877b0a760c2428f81a902ce188c032807b0356071406b925d085e1ebc30a406584ae08ec6aa82f90612004400282e7103e1b5c229811f09120b24032811b00b104362c784a10fdd042e008801d00ce3dd2082c01d0b4600cc7ba801d020700cc0a98f3a810f0074043800a8113168c081804900a6007479d8f751d7216840448fbc8207004400e80fb8b4603de0198f74809303dc00e80fb1f4a168c02440fb9e7a3aec1158079244e3dda07bc01102e903c60268f2a81d703747bd404984563ddc02488ab1f650176139805c81cf013c489832f1de5022e7bf8119107620fc0458e691de2058c7c4408b8116390c7308a7d1c9d022e073808b13f23cb2073ceed02c63e12072c4710c9a130422740e1803a043a064c01d002d02fe0088f7681633f240108f068133026405840b780261d5c039409b8f7204ba04ac01d1cf900fe01f8f7480ff05ac03c407d859e0512038ccdd014d01b68b480a6809b004479e815d1e7100fe00e8f7e80730914097402b865e2892014ca73002e3d0a006c00d005200ac7ba802b001a0c5401f402f9bf227ac00a402b801e00bc0a680111e710036017800d07aa0104085806d0b4a35ec286802b009a129c35f402b87aa34741dd8b0d07f200a405a8119210600ac765893123da3b3a015c0b3207a05dc14b9012801b00a40178079000a00ac13f8039001900ae015802f00f20014014801502be18f40b8404d800a0d6416f82d9050a069c2d1802b032207ec5a083110276033402684a5225624ba036c1c1034a1aba01fcf77007e014e0c58014807f00a47ba4039805e01e413f81c9005205ea015c0290b4616944fa400d80720032014c02f001201e401580ad005e002403c803f005237e40ee85291eed00fe00485a1005e01e401f800d06ee48648c8822119f2025c036806f028207da01fc02f001201e40ee85a100e6003c7bb802b00e6003c7bf80a720ce00fc029885508820b1472f80a7105a04c423087da80a724b404d402b805e002403c81dd003a43dc285907308aa1224038802b0b4219c402980730d821ae47bf82c50d861f4c04d824b0a5d01c6014805b812a3dda015c01d21ee11bc358907301d600ac09c82d9000e44aa01fc3251f3100be01780710b4617ec19e402f80fa2ac487582b1099e0b8402d807f13861aec19c802f007e0c2c174822104ce464410c800c807f179c2f1843923bd00be87582e115620ac402d89c30d760ce403e8041005e005c01f402f956243ac15881cb00b600bc37d82090efa099a017c2e1025a01f402d804100e6003c01781a080b700147298b31002201f455890eb056208fc26782e100b605a4096874702ce3ddc03f8f7f005e06042698505119a02dc31080be816f07140088a790bc60eec36180b6817f086c1138625082a01bc07040b7822604f407b8f8a80b701f459884831ca62ac487582b105c2039402d85a3190e0c3c6a1868b038a17bc25486db17fa166c1c380f109a214140d4818f0c4a02dc114405b9662004403e8ab1047e133c17090eb00fe3ddc7bf802f0192134c00b8df900b61b0c07380f7075a02fa07bc7f70ffa20b48418c7b2076398a073cf8b1b5e053c7cc40e580fa2cc400884cf1686227c03f8f771efe06046fc84d3002e100405fce6b02623e62056c0170b4d01fe55890eb05620b8467f86bf0db61b74133928105c2040a03ec2e112d6142c14f86be80e301c403dc863000a0392038cab121d60b8400b805b21d61b5c36e8ab1056207c202dc03f0ce61aea01bc00501cd00ae87b9073020a11bc255401d803a00dc02d8fa5003a00ac1dd803700b6001c3bf80ab09a6048200ec009000e00ac1dd803719ca122423b8071003a01ec0c081af05ea09c403e8b371e7901f657a888080f7430c0908f771d76079c73a401d805600dc672801d0d26128424e877f20a6056428a80f700fd01c602d80788057016c004807919ca1dfc2ad847706f212fc01584ab006e007434984d7026a1a94056878d000e00dc03d85f08057339423b8379097e1dfc2ad8007001200dc244805b234601c41078785015a00ac05587268057050c03e8073002600ac037812703ae161c754407d8e4e06bc0cd807d05e902ae3828fa480e3339423b8379097e1dfc2ad803700e1026e03c8e60811309e40b04071803a1a4c23b877f121a) (ReplayFast.packedGroup 6 0x2cc01c804b03aa03c2022c0031f4a3ea43ef8fa28087001400381030006001c01e80050096010c02280331f1901160258f2b005a01940258f7f0af23dd2021c04b0066398a01ec02d0eae1a5c18083d52412142427d83df082200f4037894303ae1274021813704d2032c0258088808700b43ab8697060213ec2088509241200f44a1849d00de07cc0eb804300060014127804507aa042427786e304ca098c18b8167019a030413480cb005a1d5c28483d50212001400183df071e012c04580e48097168c016404980163672023c0a90e36397a018c0031ef63dd40058da8805f000c7d48fa3001636da016c02f005a02ea017c02d00e600cc7dc8093000a36e40018fb71922416c1538fb313120df41d38efa805b00cc001802f006600b400380470006029c83380311fae37045f08e7a8063029c415906702d601e400180e1000e169402483d5190e01ec8f380df0096013401884d30d7101361ea8dbb17c239d2025c00312523f6a024c0a7105a000c1838fdb1fba19f402a84df21f20d9a023c04700063f7c1838fd8808f000c00e802f9f6e0c1c7dc402d805a00fc017804d0077054c7d1402f8336000c00e8fdf1fb218640a58e0f00a6054c7d6402d805a3df40cd80711cf500b6001802d060e3eda016c003000e00b401783071ef500be0cd800300e2029c37e8e78805b36a40cd80711b11002e1e380b4800700bc00180fb0066011c2d2803b005e3ee47de802f005a3efc377800b018a054407f804b1d7209a42018489026e016201dc03b008f000c01780f68077011c039803b00161694017802d022e029c0198c5520ce3efc7dc8fbd0dde22740b6403b805e00ea023c00b0b4a00bc05e803b80663eea017c03b005e168c05d403b805e000c471402f803a00b401785a301da001c01d8fdf1b8601d47e3403b812600b401785a301da16942ce800702d6037c50281af00be092c1d984970a5d00be00e80031efe397c0d180708007002c053906700060044059817f00e6168401d400b8066002c03c8047005e001405c402f808e002c0198079000a00bc01bc15f002900be01980510072002c03c80050baa01f2005c051009200dc005801300220014017800b8072018c3ab809f0cea002a024c04900a3011c0198fa280930124023802d00720144019805b0da604044ad405b8126324407a873309da3ecc0b0915502fa09a40eb86551c090146024816b00f2011c026c053013a066c0b080d101ea029c13783190f2e20ac0a3804b15b605bc2d884b104060172024c16b00f203dc023c06700a20134023801d06d6016c0248ba70a5201ac00383d922ba018453d406b82ca39d202dc0af00b5019e0268047003a019a028c04d008e007402880679ee6015e7388fad033201c2028c0470072015c01a804d008e00740284057803a002c693404d80fe011e0488037015e0f640088013241201ca01bc04d006e03c201dcf2b05e63d1a016c02d07aa00340038066805b00b400683d5000a019a016c02d088600341ea806b114500b6016800f001a067422183d5114500b62d2803b190e00b42d1804706ae01b402b81b9031901b61ea8097043e02142f290530a49015e006803b190e00b402381eb24a6305a023c5a30076149c215830f047e08f4039804702ae015c8e1406b85520052028cf7f1ee6091c0d1806c80170204005808109a6027c035849d07aa17540288083026e09a4146807302c23dfc1ea80ed02f1020e1ea8fb107aa3ebc7d58367022e315413086c300ee0f5c36940518102027c035849d07aa020c2d280ed117601cc060826902c23dfc7c280511cc1020603580110012020404185a50135020626984fb013e01ac24e808081373dfc7c280e31cc102062ea8011000a002404083d50b4e026c59c9269026d026e03b8fef0da63fc41b38ff281030e3c2d185a11efe0394049811900ee1ddc41f8f851dda3e446d58e6300aa422a035c06b0b4610d400580110111002e21a844d001501ae2ea806b00e6001403b807d80fa0052031c0630b4d01ae115816b00f2014c0408f77045605ac03c80531efa01ac0ca8f74810308ac0b5807900a63df403589531eea01a60038a0280a7018c01c801100e6014c2ea81231f9206ec0c48fbc80a70374031801100e6048c058801100e6014c07a8797033601dc57b8e7280a70044029807280c7026c050801100e6020401c91a308aa128c031806913fa134c04a8025022a066c093800f0126045c06880d500da1ddc62a81df03b609ac122822d01e6210c0838e80812b003c04a822f0029020652c803880d3051c77d406380720074003846f010202dc034806301b902de007822b05a211046e140a18b4a02dc05080071b5200e425180b70142468c23780810b4a024c4c48eea816f00e48d1845502e102862d28f748137026c2d28f7c81370044039819b01ea1e5c57b8e7a812b03d43de806913b23622031c0930ebe00e4722809b048a034c1348063041501ae03b83251eed014e00e8ba7033201b201ac039000e003c01a801d00a6281449c40538332034c1938094809338140cc801d1c1e01c46e84039845600e403c8005002a028403b8049003600e42d28e7500a601ac50240a1845600e403c807d09da0e6a03ec00901410126115803900f200cc1f24039817e01240298271002200e400e807d0a12)) (q (ReplayFast.packedGroup 5 0x29400180cf1ce900d6099802e806739cc018c031001b000c0b58041001a0002018ca29005f000c07a879702d60104000819902c22b6c134823f0472255c7d3400b86d6002c22f8146805b000c0b58041000236240aa8e78803f000c0b58041000236dc0aa8fa88033000c08c908309ca329405981d5019d005e0008e73001b059401d400182d6007c7bb80e7005a007c7bb801700023dec7ba800d0032397a016c01f1eee01a400a401f811200047bd801d816640f4095401988be15dc7c1401780063de2000c0131eea00047bb80171efa024c82d82a7000e36a2000c0131eea001c00180171efa004c7ba8f790b7e05ac5ca819f1ee600640008f831cbe02a4049811902e61da4437823f047209a42668f8105223acc5ed8493013100662df8b950089005e00180168027000c7bc80fd1cbd0006064801d0026007c00040138006007402080c900e602b400c8125050632241288c0902cd0006064807300060074020801900060104000801d000e2e541ab81d101920494267811d00263dec7be8da9032e397a009c003008200040098eee8033000400c401fa3fe189c1e883b4803b032436b83d68027004c00e8f7b001a3baa009c0730026023c770401d8b7e3bac2678f7300323dd48fa8e5e8033001c0cf400b801600440a98e50801739cc00580191cbe007451e8170803b000c0208d5504ae030c598828f05aa03ba00cce75009e3912005ce770007000c00c800b0332005400f80928007002c00c800300b2380c0b28dd0803300b42d0804b0066002c7c0803f014e20ac494400b8006004c02580d6800700f40188011008e000c6d1800b07aa010c519400b8062004401e80031b46064c79e40038062037400580030062011c007803d005a08bc06f92090776007407a87bd005e06dc00c80db1e0900be6db82d112da370a00ec1530061002e018800b0006010c01a815300ad002e02180030062003c023803d003a002c6dc8fbb1f7e081c7d9400b808e00f4005845b1b7500760218003008e00f40af800b1b76370c1de81831b11000e00e8003005e00e40238031002200f40168087009a012477d404d80620044016801d000600bc01c8087007a0252017c03d005d000e00e8031007a00b400180650eae482420884ed09de0eec1fb843b00de075c0f981ed04a220c451a815b04d211a4816845508961e843af87e706e236e473980a31df5011e01e80031b7e012c0748f0100863f0c00d80ea80870e740164031807a012c00180431e562e54018801d008b011c7bf4043801200c601e804b006100f6002803d0096010c7bb8003000e3dec3ef8f748087001c01e8043008a) (q (ReplayFast.packedGroup 3 0x371c6dd80c71202177c08c8161210609a4138913709720bd200cc00302d601040008199018e009c0494017800605ac020800d00ee005a006c015000605ac020800700660034055800102ca06ba006c01d000605ac0208001006600340038165003d00360168007800e0064006802f01fa00667398003006200bc012816b00820004007809d006603d405987450f2e1ccc3de903d1d02331c7198e71011a00841c780c70032058462b915504d609bc1018731054a008a010c00302d60104000800f1d02046484180931cea176489b8dd1091200540b0802104d22d040154033800605ac0208153000100c60198031006a) (ReplayFast.packedGroup 2 0x70022000c00481710002002422f81492359000e00980088003005400180011e7e002c7e0801b000a36f2005c0770013000c0048001118e3cfa004c00900023cec0088f7502921522004c009000f000c0148001801a00040038017006d00060018017005e001c0b580410002003c00580191b6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34338 : (runProg 6 (evenMask 217) (s34338,get4 s34338 0) p34338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h35 h50 h51 h52 h57 h66 h74 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u36 := (R u52 (R u35 (R u4 Z1828 4) 35) 52)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u116 := (R u52 Z2628 52)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s34338 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z7723,(R u1 Z13 1)⟩,⟨Z1201,Z5030,Z1201,Z1201⟩,⟨Z1993,Z5696,Z1993,Z1993⟩,⟨(R Z2813 u51 51),Z7105,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u4 Z372 4),Z3869,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1389,Z5145,Z1389,Z1389⟩,⟨(R Z2185 u74 74),Z6038,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u52 Z3061 52),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4585 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1535 32),(R Z5273 u36 36),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z6342,Z2335,Z2335⟩,⟨Z3251,(R (R Z7429 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z941,Z4868,Z941,Z941⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R Z5433 u36 36),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,(R (R Z7576 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3719,Z7817,(R u1 Z212 1)⟩,⟨(R u96 Z1242 96),Z5062,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨Z2870,Z7135,Z2870,Z2870⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3973,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5173,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,Z6106,Z2228,Z2228⟩,⟨Z3119,(R (R Z7295 u21 21) u85 85),Z3119,Z3119⟩⟩,⟨⟨(R Z720 u74 74),Z4734,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1576 32),Z5303,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,Z7484,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z1003 4),Z4913,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1887,Z5524,Z1887,Z1887⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6946,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3505,Z7632,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3774,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1309,Z5089,Z1309,Z1309⟩,⟨(R u112 Z2076 112),(R Z5786 u36 36),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,(R Z7188 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4105,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z5206,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z6182 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7339 u21 21) u85 85),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z764,Z4761,Z764,Z764⟩,⟨(R u32 Z1628 32),Z5352,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3355,(R (R Z7507 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z1134,(R Z4942 u36 36),Z1134,Z1134⟩,⟨Z1934,Z5562,Z1934,Z1934⟩,⟨Z2736,(R (R Z6978 u21 21) u85 85),Z2736,Z2736⟩,⟨Z3572,(R (R Z7660 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3832,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1356 u74 74),Z5116,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2146,Z5849,Z2146,Z2146⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7216 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z626,Z4397,Z626,Z626⟩,⟨Z1511,Z5251,Z1511,Z1511⟩,⟨Z2312,Z6254,Z2312,Z2312⟩,⟨Z3202,Z7398,Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4807,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5391,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6528,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3420,Z7550,Z3420,Z3420⟩⟩,⟨⟨Z1167,(R Z4992 u36 36),Z1167,Z1167⟩,⟨Z1960,Z5658,Z1960,Z1960⟩,⟨(R (R Z2781 u114 114) u117 117),Z7064,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3633,(R (R Z7683 u21 21) u85 85),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3697,Z7729,(R u66 (R u65 Z71 65) 66)⟩,⟨(R u32 Z1210 32),Z5036,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,(R Z5714 u36 36),Z2007,Z2007⟩,⟨Z2822,(R (R Z7111 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z389,Z3874,Z389,Z389⟩,⟨Z1398,(R Z5150 u36 36),Z1398,Z1398⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R Z3099 u116 116),(R Z7250 u74 74),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z676,Z4637,Z676,Z676⟩,⟨(R u96 Z1549 96),Z5285,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,(R (R Z6355 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3261,(R (R Z7433 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z967,Z4880,Z967,Z967⟩,⟨(R (R (R Z1868 u68 68) u99 99) u116 116),Z5437,(R (R (R Z1868 u68 68) u99 99) u116 116),(R (R (R Z1868 u68 68) u99 99) u116 116)⟩,⟨(R u112 Z2477 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z7583,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z257,Z3758,Z7845,Z257⟩,⟨Z1250,Z5066,Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R Z5765 u36 36),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2888 u116 116),Z7163,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z519,(R Z4009 u36 36),Z519,Z519⟩,⟨(R u32 Z1425 32),Z5182,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2239 u99 99),(R (R Z6121 u21 21) u85 85),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3126 u57 57),(R (R Z7308 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z735,Z4739,Z735,Z735⟩,⟨(R u32 Z1580 32),Z5308,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,Z7488,Z3323,Z3323⟩⟩,⟨⟨(R Z1036 u68 68),Z4921,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1894 u33 33),Z5538,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u52 Z2646 52),(R (R Z6959 u21 21) u85 85),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3533,(R (R Z7638 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3799,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1317,Z5095,Z1317,Z1317⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5824,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7192 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z568,Z4181,Z568,Z568⟩,⟨Z1476,Z5217,Z1476,Z1476⟩,⟨(R u112 Z2281 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,Z7352,Z3165,Z3165⟩⟩,⟨⟨Z771,Z4769,Z771,Z771⟩,⟨(R u32 Z1642 32),Z5361,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R (R Z7511 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z1140,Z4951,Z1140,Z1140⟩,⟨Z1945,Z5566,Z1945,Z1945⟩,⟨Z2743,Z7017,Z2743,Z2743⟩,⟨Z3591,(R (R Z7665 u21 21) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z346,Z3849,Z346,Z346⟩,⟨Z1360,(R Z5128 u36 36),Z1360,Z1360⟩,⟨Z2158,Z5862,Z2158,Z2158⟩,⟨Z3032,(R Z7222 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z633,(R Z4429 u36 36),Z633,Z633⟩,⟨(R Z1517 u85 85),Z5260,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2316,Z6278,Z2316,Z2316⟩,⟨Z3208,Z7409,Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4819,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1658 96),Z5401,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6610,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3428,Z7562,Z3428,Z3428⟩⟩,⟨⟨Z1173,Z5000,Z1173,Z1173⟩,⟨Z1969,(R Z5668 u36 36),Z1969,Z1969⟩,⟨(R Z2786 u114 114),Z7074,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3641,(R (R Z7687 u21 21) u85 85),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R (R Z163 u2 2) u3 3) 4) u36 36),Z3704,Z7751,(R (R u4 (R (R Z163 u2 2) u3 3) 4) u36 36)⟩,⟨(R u32 Z1218 32),Z5046,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z5730,Z2019,Z2019⟩,⟨(R u115 Z2832 115),(R (R Z7116 u21 21) u85 85),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R Z404 u68 68),Z3878,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1402,(R Z5155 u36 36),Z1402,Z1402⟩,⟨(R u35 Z2203 35),(R (R Z6056 u21 21) u85 85),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z3104 u116 116),(R Z7269 u74 74),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z694,Z4661,Z694,Z694⟩,⟨(R u96 Z1559 96),Z5289,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,(R (R Z6401 u21 21) u85 85),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7443,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4903,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1873,Z5442,Z1873,Z1873⟩,⟨(R u112 Z2481 112),Z6918,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,Z7595,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z267,Z3762,Z267,Z267⟩,⟨(R (R Z1279 u9 9) u57 57),Z5070,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),(R Z5772 u36 36),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7174 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4041,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5186,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z6126,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3134,Z7319,Z3134,Z3134⟩⟩,⟨⟨Z739,Z4744,Z739,Z739⟩,⟨(R u96 Z1600 96),(R Z5330 u36 36),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3327,Z7493,Z3327,Z3327⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z4929,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z5543 u36 36),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u52 (R (R (R Z2652 u36 36) u50 50) u51 51) 52),Z6966,(R u52 (R (R (R Z2652 u36 36) u50 50) u51 51) 52),(R u52 (R (R (R Z2652 u36 36) u50 50) u51 51) 52)⟩,⟨Z3540,(R (R Z7642 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z304,Z3820,Z304,Z304⟩,⟨Z1337,Z5100,Z1337,Z1337⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5830,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2998 u114 114),(R (R (R Z7203 u21 21) u74 74) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R Z4273 u36 36),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1489,Z5228,Z1489,Z1489⟩,⟨Z2292,(R Z6226 u74 74),Z2292,Z2292⟩,⟨Z3181,Z7373,Z3181,Z3181⟩⟩,⟨⟨Z775,Z4777,Z775,Z775⟩,⟨(R u96 Z1646 96),(R Z5374 u36 36),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,Z7529,Z3394,Z3394⟩⟩,⟨⟨(R Z1144 u85 85),Z4959,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1951,Z5574,Z1951,Z1951⟩,⟨Z2750,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2750,Z2750⟩,⟨Z3614,(R (R Z7670 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3856,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1374,Z5137,Z1374,Z1374⟩,⟨Z2165,Z5871,Z2165,Z2165⟩,⟨(R u115 Z3042 115),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z640 u9 9),Z4497,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1521 32),Z5264,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,Z6298,Z2327,Z2327⟩,⟨Z3228,Z7418,Z3228,Z3228⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4854,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5407,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6622,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,Z7566,Z3439,Z3439⟩⟩,⟨⟨Z1193,(R Z5012 u36 36),Z1193,Z1193⟩,⟨Z1973,Z5681,Z1973,Z1973⟩,⟨Z2795,(R (R Z7083 u21 21) u85 85),Z2795,Z2795⟩,⟨Z3647,Z7695,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3710,Z7808,(R u1 Z199 1)⟩,⟨(R u96 Z1235 96),Z5058,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u99 99),Z5743,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u52 Z2841 52),Z7124,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1408,Z5166,Z1408,Z1408⟩,⟨Z2212,Z6088,Z2212,Z2212⟩,⟨Z3109,(R Z7277 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z706,Z4713,Z706,Z706⟩,⟨Z1572,Z5293,Z1572,Z1572⟩,⟨Z2347,Z6410,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7467,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u4 Z992 4),Z4909,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1880,Z5488,Z1880,Z1880⟩,⟨(R u112 Z2485 112),Z6932,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z7614,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3767,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z5078 u36 36),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2070 112),(R Z5778 u36 36),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7184 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z557,(R Z4081 u36 36),Z557,Z557⟩,⟨(R u96 Z1450 96),(R Z5198 u36 36),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z6142,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7333 u21 21) u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z749,Z4754,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5335,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,(R (R Z7501 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z1115,Z4933,Z1115,Z1115⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5550 u36 36),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2692 49),(R (R Z6972 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3559,(R (R Z7648 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z314,Z3827,Z314,Z314⟩,⟨Z1348,Z5108,Z1348,Z1348⟩,⟨Z2140,Z5837,Z2140,Z2140⟩,⟨Z3009,(R Z7211 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z618,Z4353,Z618,Z618⟩,⟨Z1502,(R Z5237 u36 36),Z1502,Z1502⟩,⟨Z2307,(R (R Z6245 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3191,Z7380,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4792,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),(R Z5379 u36 36),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,Z7544,Z3412,Z3412⟩⟩,⟨⟨Z1154,Z4972,Z1154,Z1154⟩,⟨Z1956,Z5586,Z1956,Z1956⟩,⟨Z2774,Z7054,Z2774,Z2774⟩,⟨Z3618,(R (R Z7679 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z356,Z3863,Z356,Z356⟩,⟨Z1380,Z5141,Z1380,Z1380⟩,⟨Z2176,Z5923,Z2176,Z2176⟩,⟨(R Z3048 u121 121),(R (R (R Z7233 u21 21) u74 74) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z654,(R Z4561 u36 36),Z654,Z654⟩,⟨(R u32 Z1531 32),(R Z5269 u36 36),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2331,Z6306,Z2331,Z2331⟩,⟨Z3236,(R (R Z7423 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u66 Z923 66),(R Z4863 u36 36),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5417,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2462 48),Z6696,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,(R (R Z7571 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R Z1197 u85 85),(R Z5016 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨Z2807,(R (R Z7095 u21 21) u85 85),Z2807,Z2807⟩,⟨Z3663,Z7709,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3675,Z7725,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1203 32),Z5032,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u35 Z1996 35),Z5704,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u115 Z2818 115),(R (R Z7107 u21 21) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z377,Z3870,Z377,Z377⟩,⟨Z1390,Z5146,Z1390,Z1390⟩,⟨(R Z2186 u74 74),Z6042,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3075,(R Z7241 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4605,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),(R Z5274 u36 36),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3252,(R (R Z7430 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4870,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5434,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u112 Z2474 112),Z6899,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3458,(R (R Z7577 u21 21) u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3733,Z7828,(R Z218 u21 21)⟩,⟨(R u96 Z1244 96),(R Z5063 u36 36),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),(R Z5753 u36 36),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2876,Z7136,Z2876,Z2876⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3981,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5177,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z6110,Z2231,Z2231⟩,⟨Z3120,Z7297,Z3120,Z3120⟩⟩,⟨⟨Z721,Z4735,Z721,Z721⟩,⟨(R u32 Z1577 32),Z5304,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,Z7485,Z3320,Z3320⟩⟩,⟨⟨(R u52 (R u4 Z1005 4) 52),Z4915,(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,⟨Z1891,Z5525,Z1891,Z1891⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z6947 u21 21) u85 85),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3506,(R (R Z7633 u21 21) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3793,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1312,Z5091,Z1312,Z1312⟩,⟨Z2083,(R Z5787 u36 36),Z2083,Z2083⟩,⟨Z2985,(R Z7189 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4109,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5209,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R Z7340 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z765,Z4762,Z765,Z765⟩,⟨(R u32 Z1629 32),(R Z5353 u36 36),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3357,(R (R Z7508 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z1137,Z4946,Z1137,Z1137⟩,⟨Z1937,Z5563,Z1937,Z1937⟩,⟨Z2737,(R (R Z6979 u21 21) u85 85),Z2737,Z2737⟩,⟨Z3575,(R (R Z7662 u21 21) u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3842,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1357 u74 74),(R Z5117 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2151,Z5852,Z2151,Z2151⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7217 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z627,Z4405,Z627,Z627⟩,⟨(R Z1513 u85 85),Z5252,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2313,Z6262,Z2313,Z2313⟩,⟨Z3205,(R (R Z7399 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4816 u36 36),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5395,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z6538,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3422,Z7551,Z3422,Z3422⟩⟩,⟨⟨(R Z1169 u21 21),Z4994,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1962,Z5659,Z1962,Z1962⟩,⟨(R (R Z2782 u114 114) u117 117),Z7068,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3635,(R (R Z7684 u21 21) u85 85),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u66 Z87 66) u68 68) u74 74),Z3699,Z7730,(R (R (R u66 Z87 66) u68 68) u74 74)⟩,⟨(R u32 Z1212 32),Z5037,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,Z5720,Z2013,Z2013⟩,⟨Z2823,(R (R Z7113 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R Z400 u68 68),Z3875,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1399,(R Z5151 u36 36),Z1399,Z1399⟩,⟨Z2192,(R (R Z6053 u21 21) u85 85),Z2192,Z2192⟩,⟨(R Z3100 u116 116),(R Z7255 u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z678,Z4645,Z678,Z678⟩,⟨(R u96 Z1556 96),Z5286,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,(R (R Z6356 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3262,Z7434,Z3262,Z3262⟩⟩,⟨⟨(R u115 Z969 115),Z4881,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u116 116),Z5438,(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R (R Z1869 u68 68) u99 99) u116 116)⟩,⟨(R u112 Z2478 112),(R Z6909 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,Z7590,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z261,Z3759,Z7848,Z261⟩,⟨Z1254,Z5067,Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R Z5767 u36 36),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2890,Z7166,Z2890,Z2890⟩⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,⟨(R u32 Z1426 32),Z5183,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2240 u99 99),(R (R Z6122 u21 21) u85 85),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3127 u57 57),Z7310,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z736,(R Z4741 u36 36),Z736,Z736⟩,⟨(R u32 Z1581 32),Z5309,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3324,(R (R Z7489 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R Z1037 u116 116),Z4923,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1896 u33 33),Z5539,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u52 (R (R (R Z2649 u36 36) u50 50) u51 51) 52),Z6961,(R u52 (R (R (R Z2649 u36 36) u50 50) u51 51) 52),(R u52 (R (R (R Z2649 u36 36) u50 50) u51 51) 52)⟩,⟨Z3534,(R (R Z7639 u21 21) u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1327,Z5096,Z1327,Z1327⟩,⟨Z2110,Z5825,Z2110,Z2110⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7200 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z588,Z4197,Z588,Z588⟩,⟨Z1479,Z5220,Z1479,Z1479⟩,⟨(R u112 Z2285 112),(R Z6194 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3167,Z7355,Z3167,Z3167⟩⟩,⟨⟨Z772,Z4773,Z772,Z772⟩,⟨(R u96 Z1643 96),(R Z5363 u36 36),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,Z7524,Z3375,Z3375⟩⟩,⟨⟨Z1141,Z4953,Z1141,Z1141⟩,⟨Z1948,Z5570,Z1948,Z1948⟩,⟨Z2744,Z7033,Z2744,Z2744⟩,⟨Z3594,(R (R Z7666 u21 21) u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3852,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1362,Z5132,Z1362,Z1362⟩,⟨Z2159,Z5863,Z2159,Z2159⟩,⟨(R u115 Z3033 115),(R Z7223 u74 74),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z634,(R Z4473 u36 36),Z634,Z634⟩,⟨(R Z1518 u85 85),Z5261,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2318,Z6288,Z2318,Z2318⟩,⟨Z3210,(R (R Z7411 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z883,Z4842,Z883,Z883⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6614,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3430,Z7563,Z3430,Z3430⟩⟩,⟨⟨Z1180,Z5001,Z1180,Z1180⟩,⟨Z1970,(R Z5669 u36 36),Z1970,Z1970⟩,⟨Z2787,Z7078,Z2787,Z2787⟩,⟨Z3642,Z7689,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R (R Z164 u2 2) u3 3) 4) u36 36),Z3706,Z7752,(R (R u4 (R (R Z164 u2 2) u3 3) 4) u36 36)⟩,⟨(R u32 Z1221 32),Z5053,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,Z5731,Z2023,Z2023⟩,⟨Z2833,(R (R Z7117 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R Z405 u68 68),Z3879,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1403,(R Z5156 u36 36),Z1403,Z1403⟩,⟨(R u35 Z2204 35),Z6062,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3105,(R Z7274 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z695,Z4681,Z695,Z695⟩,⟨(R u96 Z1560 96),Z5290,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,(R (R Z6402 u21 21) u85 85),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7449,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z989,Z4904,Z989,Z989⟩,⟨Z1874,Z5452,Z1874,Z1874⟩,⟨(R u112 Z2482 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,Z7609,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3763,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5071,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),(R Z5775 u36 36),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4049,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5192,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z6130,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3135,(R (R Z7320 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z740,Z4745,Z740,Z740⟩,⟨(R u96 Z1601 96),Z5332,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,Z7494,Z3328,Z3328⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z4930,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5544 u36 36),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2682 49),Z6968,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3542,(R (R Z7644 u21 21) u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z308,Z3821,Z308,Z308⟩,⟨Z1338,Z5104,Z1338,Z1338⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5831,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2999,(R Z7205 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z614 u74 74),Z4285,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1490 u21 21),Z5229,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2295,(R Z6230 u74 74),Z2295,Z2295⟩,⟨Z3182,Z7375,Z3182,Z3182⟩⟩,⟨⟨Z777,Z4778,Z777,Z777⟩,⟨(R u96 Z1647 96),(R Z5375 u36 36),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,Z7539,Z3395,Z3395⟩⟩,⟨⟨(R Z1145 u85 85),Z4960,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1953,Z5575,Z1953,Z1953⟩,⟨Z2754,(R Z7042 u74 74),Z2754,Z2754⟩,⟨Z3615,(R (R Z7671 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3858,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1375,(R Z5138 u36 36),Z1375,Z1375⟩,⟨Z2167,Z5879,Z2167,Z2167⟩,⟨(R u115 Z3043 115),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R Z641 u9 9),Z4501,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1522 32),Z5265,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,(R (R Z6301 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3233,Z7419,Z3233,Z3233⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z4860 u36 36),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1749,Z5408,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z6646,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3445,(R (R Z7567 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z1194,(R Z5013 u36 36),Z1194,Z1194⟩,⟨Z1974,Z5683,Z1974,Z1974⟩,⟨Z2796,Z7091,Z2796,Z2796⟩,⟨Z3649,Z7696,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3713,Z7811,(R u1 Z201 1)⟩,⟨(R u96 Z1236 96),Z5059,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z5744,Z2027,Z2027⟩,⟨(R u52 Z2847 52),Z7125,(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,⟨Z1409,Z5167,Z1409,Z1409⟩,⟨Z2218,Z6090,Z2218,Z2218⟩,⟨Z3113,(R Z7283 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z707,Z4717,Z707,Z707⟩,⟨(R u32 Z1573 32),Z5298,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,Z6418,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7470,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u52 Z993 52),Z4910,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1881,Z5497,Z1881,Z1881⟩,⟨(R u112 Z2487 112),Z6933,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3769,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5082,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2071 112),(R Z5780 u36 36),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7185 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4085,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5201,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z6162,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7335 u21 21) u85 85),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z761,Z4757,Z761,Z761⟩,⟨(R u96 Z1606 96),Z5338,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R (R Z7502 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R Z1119 u21 21),Z4935,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1924,Z5551,Z1924,Z1924⟩,⟨(R u49 Z2693 49),(R (R Z6974 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3560,(R (R Z7649 u21 21) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z320,Z3829,Z320,Z320⟩,⟨Z1351,Z5109,Z1351,Z1351⟩,⟨Z2143,Z5840,Z2143,Z2143⟩,⟨Z3018,(R Z7212 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z620,Z4361,Z620,Z620⟩,⟨Z1504,Z5242,Z1504,Z1504⟩,⟨Z2308,(R (R Z6246 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3192,Z7381,Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4797,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),(R Z5380 u36 36),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R (R Z6491 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3413,Z7545,Z3413,Z3413⟩⟩,⟨⟨Z1155,Z4973,Z1155,Z1155⟩,⟨Z1957,Z5603,Z1957,Z1957⟩,⟨Z2775,(R (R Z7056 u21 21) u85 85),Z2775,Z2775⟩,⟨Z3619,(R (R Z7680 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z360 4),Z3864,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1381,Z5142,Z1381,Z1381⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨Z3052,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z660,(R Z4565 u36 36),Z660,Z660⟩,⟨(R u32 Z1532 32),(R Z5270 u36 36),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,Z6310,Z2332,Z2332⟩,⟨Z3248,(R (R Z7424 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨(R u66 Z926 66),(R Z4864 u36 36),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u36 36),Z5418,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u36 36),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u36 36)⟩,⟨(R u48 Z2466 48),Z6698,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,(R (R Z7573 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R Z1198 u85 85),(R Z5017 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u35 Z1984 35),Z5692,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R Z2808 u51 51),Z7099,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3665,Z7711,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3677,Z7727,(R u66 (R u65 Z67 65) 66)⟩,⟨(R u32 Z1206 32),Z5034,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1997,(R Z5712 u36 36),Z1997,Z1997⟩,⟨(R u115 Z2819 115),(R (R Z7108 u21 21) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z382,Z3872,Z382,Z382⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R Z2187 u74 74),Z6046,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3081,(R Z7246 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4613,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5277,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2337,(R (R Z6353 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3258,(R (R Z7431 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4876,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1866 u68 68) u99 99),Z5435,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2475 112),(R Z6902 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,Z7578,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z247,Z3735,Z7830,Z247⟩,⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),(R Z5761 u36 36),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2882,Z7151,Z2882,Z2882⟩⟩,⟨⟨Z512,Z3989,Z512,Z512⟩,⟨(R u32 Z1420 32),Z5178,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u99 99),Z6114,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3121,Z7300,Z3121,Z3121⟩⟩,⟨⟨(R Z723 u74 74),Z4736,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1578 32),Z5305,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z6451 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3321,Z7486,Z3321,Z3321⟩⟩,⟨⟨Z1016,Z4916,Z1016,Z1016⟩,⟨(R Z1892 u33 33),Z5534,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6949,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3528,(R (R Z7635 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3794,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1315,Z5093,Z1315,Z1315⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5808,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z565,(R Z4149 u36 36),Z565,Z565⟩,⟨Z1466,Z5211,Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,(R (R Z7341 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z767,Z4763,Z767,Z767⟩,⟨(R u32 Z1631 32),Z5356,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2401,(R (R Z6477 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3359,(R (R Z7509 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z1138,Z4948,Z1138,Z1138⟩,⟨Z1942,Z5564,Z1942,Z1942⟩,⟨Z2738,(R (R Z6980 u21 21) u85 85),Z2738,Z2738⟩,⟨Z3579,(R (R Z7663 u21 21) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z334,Z3847,Z334,Z334⟩,⟨(R Z1358 u74 74),Z5122,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2154,Z5857,Z2154,Z2154⟩,⟨(R u115 Z3030 115),(R Z7219 u74 74),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z628,Z4409,Z628,Z628⟩,⟨(R Z1514 u85 85),Z5253,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2314,Z6268,Z2314,Z2314⟩,⟨Z3206,Z7401,Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4817,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1656 96),Z5396,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z6566,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3424,Z7559,Z3424,Z3424⟩⟩,⟨⟨(R Z1170 u21 21),Z4995,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1966,Z5660,Z1966,Z1966⟩,⟨(R (R Z2783 u114 114) u117 117),Z7069,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3637,(R (R Z7685 u21 21) u85 85),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3701,Z7731,(R u4 Z158 4)⟩,⟨(R u32 Z1215 32),Z5041,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2017,Z5727,Z2017,Z2017⟩,⟨(R u115 Z2830 115),(R (R Z7114 u21 21) u85 85),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R Z401 u68 68),Z3876,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1400,(R Z5152 u36 36),Z1400,Z1400⟩,⟨Z2193,(R (R Z6054 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3101,(R Z7265 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z680,Z4649,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5287,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,Z6362,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7441,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u115 Z971 115),Z4888,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1870 u68 68) u116 116),Z5439,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u112 Z2479 112),(R Z6910 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,Z7592,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z262,Z3760,Z262,Z262⟩,⟨Z1255,Z5068,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z5768 u36 36),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2891 u116 116),Z7167,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z531,Z4033,Z531,Z531⟩,⟨(R u32 Z1430 32),Z5184,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2241 u99 99),(R (R Z6123 u21 21) u85 85),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3130 u57 57),Z7316,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z737,Z4742,Z737,Z737⟩,⟨(R u32 Z1582 32),Z5312,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3325,Z7490,Z3325,Z3325⟩⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z4926,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R Z1897 u33 33),Z5540,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z6963,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,⟨Z3536,(R (R Z7640 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z302,Z3810,Z302,Z302⟩,⟨Z1333,Z5097,Z1333,Z1333⟩,⟨(R (R Z2130 u97 97) u121 121),Z5826,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7201 u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z601,(R Z4213 u36 36),Z601,Z601⟩,⟨Z1482,Z5224,Z1482,Z1482⟩,⟨(R u112 Z2286 112),(R Z6202 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3179,Z7359,Z3179,Z3179⟩⟩,⟨⟨Z773,(R Z4774 u36 36),Z773,Z773⟩,⟨(R u96 Z1644 96),Z5366,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,Z7527,Z3384,Z3384⟩⟩,⟨⟨(R Z1142 u85 85),(R Z4956 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1949,Z5571,Z1949,Z1949⟩,⟨Z2748,Z7036,Z2748,Z2748⟩,⟨Z3595,(R (R Z7668 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3854,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1368,Z5133,Z1368,Z1368⟩,⟨Z2162,Z5866,Z2162,Z2162⟩,⟨(R u115 Z3034 115),(R Z7224 u74 74),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z638,Z4485,Z638,Z638⟩,⟨Z1519,Z5262,Z1519,Z1519⟩,⟨Z2319,Z6290,Z2319,Z2319⟩,⟨Z3211,Z7413,Z3211,Z3211⟩⟩,⟨⟨Z894,Z4843,Z894,Z894⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50),Z5404,(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50)⟩,⟨(R u112 Z2437 112),Z6616,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,Z7564,Z3434,Z3434⟩⟩,⟨⟨Z1184,(R Z5002 u36 36),Z1184,Z1184⟩,⟨Z1971,(R Z5671 u36 36),Z1971,Z1971⟩,⟨Z2789,Z7080,Z2789,Z2789⟩,⟨Z3644,Z7690,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R (R Z165 u2 2) u3 3) 4) u36 36),Z3707,Z7765,(R (R u4 (R (R Z165 u2 2) u3 3) 4) u36 36)⟩,⟨(R u96 Z1229 96),Z5056,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u99 99),Z5733,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2837 u117 117),Z7118,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,⟨Z1406,Z5157,Z1406,Z1406⟩,⟨Z2205,Z6064,Z2205,Z2205⟩,⟨Z3107,(R Z7275 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z697,Z4689,Z697,Z697⟩,⟨(R u96 Z1561 96),Z5291,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,(R (R Z6404 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7451,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z990,Z4906,Z990,Z990⟩,⟨Z1875,Z5459,Z1875,Z1875⟩,⟨(R u112 Z2483 112),Z6922,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,Z7610,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3764,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1281,Z5072,Z1281,Z1281⟩,⟨(R u112 Z2065 112),(R Z5776 u36 36),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R Z7178 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z544,Z4069,Z544,Z544⟩,⟨(R u96 Z1445 96),Z5196,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z6132,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7325,Z3141,Z3141⟩⟩,⟨⟨Z747,Z4751,Z747,Z747⟩,⟨(R u96 Z1602 96),Z5333,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,Z7497,Z3333,Z3333⟩⟩,⟨⟨Z1095,Z4931,Z1095,Z1095⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z5547 u36 36),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2686 49),Z6969,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3553,(R (R Z7645 u21 21) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z309,Z3823,Z309,Z309⟩,⟨Z1340,(R Z5105 u36 36),Z1340,Z1340⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,⟨Z3005,(R Z7207 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R Z616 u68 68),Z4301,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1498,Z5230,Z1498,Z1498⟩,⟨Z2302,Z6238,Z2302,Z2302⟩,⟨Z3184,Z7376,Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4779,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),(R Z5376 u36 36),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,Z7542,Z3397,Z3397⟩⟩,⟨⟨(R Z1146 u85 85),(R Z4969 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1954,Z5576,Z1954,Z1954⟩,⟨(R Z2757 u50 50),(R Z7043 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3616,(R (R Z7672 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z353,Z3860,Z353,Z353⟩,⟨Z1376,Z5139,Z1376,Z1376⟩,⟨Z2168,(R Z5887 u74 74),Z2168,Z2168⟩,⟨Z3044,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z643 u9 9),Z4509,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),Z5266,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,(R (R Z6302 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3234,Z7421,Z3234,Z3234⟩⟩,⟨⟨Z920,(R Z4861 u36 36),Z920,Z920⟩,⟨(R u66 Z1751 66),Z5413,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u48 Z2459 48),Z6676,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3446,(R (R Z7568 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R Z1195 u85 85),(R Z5014 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1975,Z5685,Z1975,Z1975⟩,⟨Z2797,Z7093,Z2797,Z2797⟩,⟨Z3651,Z7705,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3715,Z7814,(R u1 Z205 1)⟩,⟨(R u96 Z1238 96),Z5060,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u99 99),Z5745,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2864,Z7126,Z2864,Z2864⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3885,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1411,Z5170,Z1411,Z1411⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨Z3114,(R Z7290 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R Z718 u74 74),Z4725,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1574 32),Z5301,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z6424,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,Z7472,Z3317,Z3317⟩⟩,⟨⟨(R u52 (R u4 Z999 4) 52),(R Z4911 u36 36),(R u52 (R u4 Z999 4) 52),(R u52 (R u4 Z999 4) 52)⟩,⟨Z1885,(R Z5511 u36 36),Z1885,Z1885⟩,⟨(R u49 Z2501 49),(R (R Z6934 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3501,Z7616,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3771,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5083,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2073 112),(R Z5784 u36 36),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7186 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4093,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5202,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z6163,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),(R (R Z7336 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z762,(R Z4758 u36 36),Z762,Z762⟩,⟨(R u96 Z1607 96),Z5339,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,(R (R Z7504 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z1121,Z4936,Z1121,Z1121⟩,⟨Z1930,Z5559,Z1930,Z1930⟩,⟨(R u49 Z2698 49),(R (R Z6975 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3561,(R (R Z7650 u21 21) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3830,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1354 u74 74),Z5110,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2144,Z5841,Z2144,Z2144⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7213 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z621,(R Z4381 u36 36),Z621,Z621⟩,⟨Z1505,Z5247,Z1505,Z1505⟩,⟨Z2309,(R (R Z6248 u21 21) u85 85),Z2309,Z2309⟩,⟨Z3193,Z7388,Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4800,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),(R Z5381 u36 36),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,Z7548,Z3417,Z3417⟩⟩,⟨⟨Z1165,Z4975,Z1165,Z1165⟩,⟨Z1958,Z5618,Z1958,Z1958⟩,⟨Z2776,Z7058,Z2776,Z2776⟩,⟨Z3620,(R (R Z7681 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z365 4),Z3866,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1385,Z5143,Z1385,Z1385⟩,⟨Z2183,(R Z6034 u74 74),Z2183,Z2183⟩,⟨(R u52 Z3054 52),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z4573 u36 36),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),(R Z5271 u36 36),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,Z6318,Z2333,Z2333⟩,⟨Z3249,(R (R Z7426 u21 21) u85 85),Z3249,Z3249⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z4865 u36 36),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36) u51 51),Z5431,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36) u51 51),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36) u51 51)⟩,⟨(R u48 Z2471 48),Z6887,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,(R (R Z7574 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z1199,(R Z5019 u36 36),Z1199,Z1199⟩,⟨(R u35 Z1989 35),Z5694,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R Z2809 u51 51),Z7103,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3666,Z7714,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3679,Z7728,(R u66 (R u65 Z68 65) 66)⟩,⟨(R u32 Z1209 32),Z5035,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2006,(R Z5713 u36 36),Z2006,Z2006⟩,⟨Z2821,(R (R Z7110 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z383,Z3873,Z383,Z383⟩,⟨Z1397,(R Z5149 u36 36),Z1397,Z1397⟩,⟨(R Z2188 u74 74),Z6048,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3094,(R Z7247 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z671,Z4633,Z671,Z671⟩,⟨(R u96 Z1548 96),Z5280,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R (R Z6354 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3260,(R (R Z7432 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4877,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u116 116),Z5436,(R (R (R Z1867 u68 68) u99 99) u116 116),(R (R (R Z1867 u68 68) u99 99) u116 116)⟩,⟨(R u112 Z2476 112),(R Z6904 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,Z7581,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z251,Z3756,Z7831,Z251⟩,⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R Z5764 u36 36),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2887 u116 116),Z7156,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z518,Z3993,Z518,Z518⟩,⟨(R u32 Z1424 32),Z5181,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u99 99),Z6118,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3125,Z7306,Z3125,Z3125⟩⟩,⟨⟨Z724,Z4737,Z724,Z724⟩,⟨(R u32 Z1579 32),Z5306,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,Z7487,Z3322,Z3322⟩⟩,⟨⟨Z1017,Z4920,Z1017,Z1017⟩,⟨(R Z1893 u33 33),Z5537,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R u115 (R Z2626 u99 99) 115) u116 116),Z6957,(R (R u115 (R Z2626 u99 99) 115) u116 116),(R (R u115 (R Z2626 u99 99) 115) u116 116)⟩,⟨Z3531,(R (R Z7636 u21 21) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z293,Z3797,Z293,Z293⟩,⟨Z1316,Z5094,Z1316,Z1316⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5817,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z7191 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u4 Z567 4),Z4177,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1473,Z5213,Z1473,Z1473⟩,⟨(R u112 Z2280 112),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3164,(R (R Z7342 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z768,Z4767,Z768,Z768⟩,⟨(R u32 Z1638 32),Z5357,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2402 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3366,(R (R Z7510 u21 21) u85 85),Z3366,Z3366⟩⟩,⟨⟨Z1139,Z4950,Z1139,Z1139⟩,⟨Z1943,Z5565,Z1943,Z1943⟩,⟨Z2742,(R (R Z6981 u21 21) u85 85),Z2742,Z2742⟩,⟨Z3589,(R (R Z7664 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z335,Z3848,Z335,Z335⟩,⟨(R Z1359 u74 74),Z5127,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2156,Z5861,Z2156,Z2156⟩,⟨Z3031,(R Z7220 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z632,Z4417,Z632,Z632⟩,⟨(R Z1516 u85 85),(R Z5258 u36 36),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2315,Z6274,Z2315,Z2315⟩,⟨Z3207,Z7407,Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4818,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1657 96),Z5397,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z6602,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3427,Z7560,Z3427,Z3427⟩⟩,⟨⟨(R Z1172 u21 21),Z4996,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1967,(R Z5666 u36 36),Z1967,Z1967⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7070 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3639,(R (R Z7686 u21 21) u85 85),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3703,Z7744,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u32 Z1216 32),Z5045,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,Z5728,Z2018,Z2018⟩,⟨(R u115 Z2831 115),(R (R Z7115 u21 21) u85 85),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z403,Z3877,Z403,Z403⟩,⟨Z1401,(R Z5153 u36 36),Z1401,Z1401⟩,⟨(R u35 Z2200 35),(R (R Z6055 u21 21) u85 85),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R Z3103 u116 116),(R Z7267 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z692,Z4657,Z692,Z692⟩,⟨(R u96 Z1558 96),Z5288,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,Z6394,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7442,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u115 Z980 115),Z4892,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨(R u112 Z2480 112),(R Z6916 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,Z7594,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z263,Z3761,Z263,Z263⟩,⟨(R (R Z1278 u9 9) u57 57),Z5069,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),(R Z5770 u36 36),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u116 116),Z7169,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4037,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5185,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R (R Z6124 u21 21) u85 85),Z2242,Z2242⟩,⟨(R Z3131 u57 57),Z7318,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z738,Z4743,Z738,Z738⟩,⟨(R u96 Z1599 96),Z5314,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,Z7491,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1039 u68 68) u116 116),(R Z4927 u36 36),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1899,Z5541,Z1899,Z1899⟩,⟨(R u52 (R (R (R Z2651 u36 36) u50 50) u51 51) 52),Z6964,(R u52 (R (R (R Z2651 u36 36) u50 50) u51 51) 52),(R u52 (R (R (R Z2651 u36 36) u50 50) u51 51) 52)⟩,⟨Z3539,(R (R Z7641 u21 21) u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z303,Z3813,Z303,Z303⟩,⟨Z1335,Z5098,Z1335,Z1335⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5827,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7202 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4221,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1485,(R Z5225 u36 36),Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R Z6214 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3180,Z7360,Z3180,Z3180⟩⟩,⟨⟨Z774,Z4775,Z774,Z774⟩,⟨(R u96 Z1645 96),Z5368,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,Z7528,Z3385,Z3385⟩⟩,⟨⟨(R Z1143 u85 85),Z4957,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1950,Z5573,Z1950,Z1950⟩,⟨Z2749,(R Z7039 u74 74),Z2749,Z2749⟩,⟨Z3613,(R (R Z7669 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3855,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1371,Z5136,Z1371,Z1371⟩,⟨Z2164,Z5868,Z2164,Z2164⟩,⟨Z3035,(R Z7225 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z639 u9 9),Z4489,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1520 32),Z5263,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z6294,Z2326,Z2326⟩,⟨Z3222,Z7416,Z3222,Z3222⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4847,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50),Z5406,(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50),(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50)⟩,⟨(R u48 Z2456 48),Z6618,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3437,Z7565,Z3437,Z3437⟩⟩,⟨⟨Z1191,Z5007,Z1191,Z1191⟩,⟨Z1972,Z5680,Z1972,Z1972⟩,⟨Z2791,Z7082,Z2791,Z2791⟩,⟨Z3645,Z7693,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3708,Z7768,(R u1 Z195 1)⟩,⟨(R u96 Z1232 96),Z5057,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2025 u99 99),Z5738,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2840,Z7123,Z2840,Z2840⟩⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨Z1407,Z5160,Z1407,Z1407⟩,⟨(R u35 Z2209 35),Z6082,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3108,(R Z7276 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z705,Z4709,Z705,Z705⟩,⟨Z1570,Z5292,Z1570,Z1570⟩,⟨Z2346,Z6408,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7452,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z991,Z4907,Z991,Z991⟩,⟨Z1879,Z5473,Z1879,Z1879⟩,⟨(R u112 Z2484 112),Z6925,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,Z7613,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3765,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5077,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2067 112),(R Z5777 u36 36),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7181 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,⟨(R u96 Z1446 96),Z5197,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z6138,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R (R Z7332 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z748,Z4752,Z748,Z748⟩,⟨(R u96 Z1604 96),Z5334,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,Z7498,Z3335,Z3335⟩⟩,⟨⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z5548 u36 36),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2687 49),(R (R Z6971 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3555,(R (R Z7647 u21 21) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z310,Z3826,Z310,Z310⟩,⟨Z1342,Z5107,Z1342,Z1342⟩,⟨Z2138,Z5836,Z2138,Z2138⟩,⟨Z3006,(R Z7208 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4333,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1499,Z5236,Z1499,Z1499⟩,⟨Z2305,Z6244,Z2305,Z2305⟩,⟨Z3189,Z7379,Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4789 u36 36),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),(R Z5378 u36 36),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,Z7543,Z3399,Z3399⟩⟩,⟨⟨Z1148,Z4971,Z1148,Z1148⟩,⟨Z1955,Z5577,Z1955,Z1955⟩,⟨(R Z2759 u50 50),(R Z7050 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3617,(R (R Z7678 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z354 4),Z3861,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1377,Z5140,Z1377,Z1377⟩,⟨Z2170,(R (R Z5907 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u115 Z3045 115),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R Z644 u9 9),(R Z4557 u36 36),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1530 32),Z5267,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2330,(R (R Z6304 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3235,Z7422,Z3235,Z3235⟩⟩,⟨⟨(R u66 Z921 66),(R Z4862 u36 36),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u66 Z1756 66),Z5414,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u48 Z2461 48),Z6686,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3447,(R (R Z7570 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R Z1196 u85 85),(R Z5015 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1976,Z5686,Z1976,Z1976⟩,⟨Z2801,Z7094,Z2801,Z2801⟩,⟨Z3661,Z7708,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3716,Z7815,(R u1 Z207 1)⟩,⟨(R u96 Z1241 96),Z5061,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u99 99),Z5746,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2869,Z7133,Z2869,Z2869⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3886,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5172,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,Z6098,Z2225,Z2225⟩,⟨Z3115,Z7293,Z3115,Z3115⟩⟩,⟨⟨(R Z719 u74 74),Z4733,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1575 32),Z5302,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z6444,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,Z7482,Z3318,Z3318⟩⟩,⟨⟨(R u4 Z1001 4),Z4912,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1886,Z5521,Z1886,Z1886⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6942,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3503,Z7630,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z289,Z3773,Z289,Z289⟩,⟨Z1307,Z5087,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R Z5785 u36 36),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7187 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z561 u73 73),Z4097,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1456 96),Z5203,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R Z6174 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7338 u21 21) u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z763,Z4760,Z763,Z763⟩,⟨(R u96 Z1608 96),(R Z5342 u36 36),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,(R (R Z7505 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z1133,Z4940,Z1133,Z1133⟩,⟨Z1931,Z5560,Z1931,Z1931⟩,⟨Z2734,(R (R Z6977 u21 21) u85 85),Z2734,Z2734⟩,⟨Z3566,(R (R Z7651 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3831,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1355,Z5113,Z1355,Z1355⟩,⟨Z2145,Z5842,Z2145,Z2145⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4389,Z622,Z622⟩,⟨Z1508,(R Z5248 u36 36),Z1508,Z1508⟩,⟨Z2311,Z6252,Z2311,Z2311⟩,⟨Z3194,Z7394,Z3194,Z3194⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4805,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5390,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6494,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,Z7549,Z3418,Z3418⟩⟩,⟨⟨Z1166,(R Z4981 u36 36),Z1166,Z1166⟩,⟨Z1959,Z5657,Z1959,Z1959⟩,⟨Z2780,Z7061,Z2780,Z2780⟩,⟨Z3632,(R (R Z7682 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z366 4),Z3868,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1388,Z5144,Z1388,Z1388⟩,⟨(R Z2184 u74 74),(R Z6035 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u52 Z3060 52),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z4577 u36 36),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),(R Z5272 u36 36),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,Z6322,Z2334,Z2334⟩,⟨Z3250,(R (R Z7427 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨Z936,(R Z4866 u36 36),Z936,Z936⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u36 36) u51 51),Z5432,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u36 36) u51 51),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u36 36) u51 51)⟩,⟨(R u112 Z2472 112),Z6888,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,(R (R Z7575 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R Z1200 u85 85),(R Z5020 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u35 Z1990 35),Z5695,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R Z2810 u51 51),Z7104,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3668,Z7717,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34338 ok34338)
