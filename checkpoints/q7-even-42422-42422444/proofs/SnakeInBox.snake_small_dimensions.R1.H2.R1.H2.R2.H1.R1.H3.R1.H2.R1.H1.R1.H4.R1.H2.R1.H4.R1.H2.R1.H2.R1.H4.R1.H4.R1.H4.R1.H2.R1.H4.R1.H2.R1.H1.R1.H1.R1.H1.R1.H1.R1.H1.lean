import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s41665 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 927831143100301328) (lf 891797393312612378) (lf 1138821)) (node (lf 130304007577741) (lf 8855274910680699322396) (lf 9076743949046417866822) (lf 130304007577741)) (node (lf 8634058123378647646346) (lf 141303619682340) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389599349) (lf 6125012664882062114830) (lf 8389599349) (lf 8389599349))) (node (node (lf 25840603766799) (lf 774711505823563816) (lf 1098969576328445988) (lf 25840603766799)) (node (lf 65424767508519) (lf 7527172396562072010796) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855378520966094717072) (lf 1157560358258262098) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 114852675792886373586534460) (lf 7748542316153569624078) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118209782210711) (lf 100066497855542) (lf 9076680881059448520742) (lf 118209782210711)) (node (lf 4094074925) (lf 8855355999663247949896) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 882780298319118344) (lf 8120901657) (lf 8120901657)) (node (lf 3359007) (lf 111055640805396) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431771) (lf 6420169578360718196752) (lf 945863679390810162) (lf 52231030431771)) (node (lf 1663171) (lf 1157516373229092878) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 747674506776330252) (lf 1925283) (lf 1925283)) (node (lf 3359063) (lf 909809593067274262) (lf 3359063) (lf 3359063)))) (node (node (node (lf 84122371432581) (lf 819744752580083736) (lf 84665751126042) (lf 84122371432581)) (node (lf 91277957943850287122169870) (lf 8043537107742221467678) (lf 1098989367538335818) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 141300800765994) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827109511255) (lf 891790796242845710) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1187857) (lf 810742501865848876) (lf 7382384676) (lf 1187857)) (node (lf 855785096552431766) (lf 7600959373956556062766) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762974726248130400632852) (lf 7305541231908302716936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 115457138711704186097745982) (lf 82466190835732) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 828750302635278472) (lf 918844288233209928) (lf 9076861025044543668262) (lf 828750302635278472)) (node (lf 9298010295745849426076) (lf 1144027563506466894) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694859) (lf 1062924286232985608) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244331) (lf 909834881834975252) (lf 3244331) (lf 3244331))) (node (node (lf 270365) (lf 7379481334988652527632) (lf 1098989367538040882) (lf 270365)) (node (lf 954875284410613892) (lf 17247272980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16846266603) (lf 882782497342373900) (lf 16846266603) (lf 16846266603)) (node (lf 3285391) (lf 882787994900447254) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10403029131) (lf 774708756574732316) (lf 1098962979258777626) (lf 10403029131)) (node (lf 7583703085) (lf 7600896314765679738910) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 135247849472033) (lf 61028197556239) (lf 61028197556239)) (node (lf 13872528070710259286072) (lf 9224119712466432475150) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 114910844559497) (lf 900815593925050414) (lf 1107994367903711268) (lf 114910844559497)) (node (lf 12416639157) (lf 9298113875234985246772) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 909801896485748744) (lf 65426781003799) (lf 65426781003799)) (node (lf 3252619) (lf 909811792090447892) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603019) (lf 1144026466477916236) (lf 891820483057057834) (lf 120407060603019)) (node (lf 12819292335) (lf 88519813005320) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 76968230027276) (lf 6241869901) (lf 6241869901)) (node (lf 3506491) (lf 111058056986644) (lf 3506491) (lf 3506491))) (node (node (lf 161631833538599) (lf 6715425574329711493144) (lf 7453376426261984362564) (lf 161631833538599)) (node (lf 12101460469257547055112) (lf 1157516373765963798) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104396091597) (lf 9076689873965052117004) (lf 139104396091597) (lf 139104396091597)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 86321394720901) (lf 783715955963707422) (lf 9076707896060143026202) (lf 86321394720901)) (node (lf 3959873587) (lf 9372026940224896368670) (lf 3959873587) (lf 3959873587)) (node (lf 5436448841) (lf 141300532625478) (lf 5436448841) (lf 5436448841)) (node (lf 139105067032763) (lf 1098956382189010958) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3557007381) (lf 954862087988478004) (lf 882796790993469478) (lf 3557007381)) (node (lf 67623924883483) (lf 8043699252721969889338) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804116066455) (lf 74770146426888) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375377) (lf 134148203511828) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 117658683899990) (lf 1107996566926999594) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 88520081686540) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 693631311784656908) (lf 8523604047) (lf 8523604047)) (node (lf 3424585) (lf 6125012669280108625942) (lf 3424585) (lf 3424585))) (node (node (lf 12416524425) (lf 8043492070646436053020) (lf 9224317900536851087428) (lf 12416524425)) (node (lf 14564270217) (lf 141297579835418) (lf 14564270217) (lf 14564270217)) (node (lf 111225898279995991998988336) (lf 909805195020632078) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359103) (lf 945838392502534166) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597579) (lf 1080953530431176720) (lf 1098962979258662938) (lf 1597579)) (node (lf 129754184654988) (lf 7822338307344378200092) (lf 9076861042636729712710) (lf 129754184654988)) (node (lf 51132458688581) (lf 91270269976614) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121131061) (lf 7305604285601620901902) (lf 8121131061) (lf 8121131061))) (node (node (lf 1216014783430656015) (lf 819747502097350696) (lf 107756703268900) (lf 1216014783430656015)) (node (lf 65424633258007) (lf 9298113870836938735660) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 1157560360003092588) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664527037) (lf 8707809036785230168078) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117659959279767) (lf 900822190994817082) (lf 8707755006783841157158) (lf 117659959279767)) (node (lf 8389107757) (lf 9371873843126332932172) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1062924286098292744) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 134148203560980) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798350) (lf 8043483056850111528976) (lf 1107993268392067122) (lf 86441664369572614550798350)) (node (lf 5167980613) (lf 891801246435426318) (lf 5167980613) (lf 5167980613)) (node (lf 958573) (lf 8707610877302113878028) (lf 958573) (lf 958573)) (node (lf 3539291) (lf 1098960780235407382) (lf 3539291) (lf 3539291)))) (node (node (node (lf 110511187370117) (lf 918823944382414872) (lf 945840589646413850) (lf 110511187370117)) (node (lf 104465417232550) (lf 8043555122140730982430) (lf 9224480033421971603530) (lf 104465417232550)) (node (lf 130306155323589) (lf 141303753916458) (lf 130306155323589) (lf 130306155323589)) (node (lf 1684415537923153974) (lf 78072707842062) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 44531361882121) (lf 918828892922937388) (lf 891820483057057828) (lf 44531361882121)) (node (lf 1107989974220062870) (lf 927837188803641390) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470319301) (lf 9076428662987640897544) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153061709118619838) (lf 909809593067159572) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 972878685320454280) (lf 981894680869027912) (lf 9076897053841562697766) (lf 972878685320454280)) (node (lf 4228341791) (lf 9372026971011221946454) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 5682236762817187397644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391789) (lf 1098986069003108372) (lf 3391789) (lf 3391789))) (node (node (lf 1319069) (lf 8043618164838932889616) (lf 115456103563314) (lf 1319069)) (node (lf 1468220762757857351) (lf 107762944606228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1941613) (lf 1062926485121548300) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 1098960780235456534) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13624369291) (lf 837759151358033948) (lf 7748515301152875118618) (lf 13624369291)) (node (lf 11879702701) (lf 837756400163045406) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 945863679390810145) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827377979451) (lf 909805195020812302) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850312) (lf 954858789453594670) (lf 1062964968028782628) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 9297996782744185028662) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 1098953083653881864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 1098962979258581012) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868939) (lf 1080977171206242382) (lf 107759522054186) (lf 120409073868939)) (node (lf 17114325167) (lf 1157532865501102088) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 882782497342128140) (lf 8389369941) (lf 8389369941)) (node (lf 3408193) (lf 115456103563284) (lf 3408193) (lf 3408193))) (node (node (lf 100067236438178) (lf 9298122867041077215256) (lf 9002902928456405270596) (lf 100067236438178)) (node (lf 13490512069) (lf 1157540563022135318) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416012) (lf 8707809035685718540300) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3187075) (lf 882787997719232534) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552868493) (lf 878304192522305566) (lf 9002956948562189631514) (lf 112711552868493)) (node (lf 64324987412517) (lf 9372080988917983051816) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 1157540566511796298) (lf 5436416017) (lf 5436416017)) (node (lf 138004481663163) (lf 7453367389375915655182) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 46732801187861) (lf 98966986227764) (lf 882796790993535014) (lf 46732801187861)) (node (lf 138001528610971) (lf 8855364999165921312826) (lf 138001528610971) (lf 138001528610971)) (node (lf 1108004270018969750) (lf 1125974681820889096) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490065) (lf 91262820859924) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 119857707155546) (lf 1098993765584617514) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 1157533965281181708) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 9224065668171392303116) (lf 778329) (lf 778329)) (node (lf 3195211) (lf 7305604289999667413014) (lf 3195211) (lf 3195211))) (node (node (lf 163830319906859) (lf 9371657643955939688476) (lf 1098986069003452484) (lf 163830319906859)) (node (lf 1486237360290627659) (lf 10804871204) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175177905) (lf 5682272792713718054926) (lf 16175177905) (lf 16175177905)) (node (lf 3539327) (lf 9003074039953478221846) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 13221601413) (lf 734172511369134104) (lf 7231871359099246788634) (lf 13221601413)) (node (lf 1433647) (lf 8043735265026314502172) (lf 9076897071433748742214) (lf 1433647)) (node (lf 59928551710733) (lf 1157536166049300518) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576213) (lf 693632415322816526) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113810124972175) (lf 927833893154439208) (lf 134148203560996) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 7600869301964008489006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089988771796639938) (lf 1157560360539963508) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1153060609204256956) (lf 1062927584767868942) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 48929945329673) (lf 963872585778118714) (lf 7748542329347709157414) (lf 48929945329673)) (node (lf 12685107357) (lf 1144026463994839116) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 1125974681821003784) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 111055640870932) (lf 3227943) (lf 3227943))) (node (node (lf 105014032031887) (lf 7379409277394614468624) (lf 1062958370958917682) (lf 105014032031887)) (node (lf 117111747322053) (lf 1157554856136638478) (lf 117111747322053) (lf 117111747322053)) (node (lf 958501) (lf 882782497342308364) (lf 958501) (lf 958501)) (node (lf 3440993) (lf 7231871356900223533078) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110512261177481) (lf 981874339165716504) (lf 1107970178647670810) (lf 110512261177481)) (node (lf 104465350049934) (lf 6715425577628246376478) (lf 1108000964973805650) (lf 104465350049934)) (node (lf 1062963875027697860) (lf 108862456250418) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140204310192311) (lf 7231871352502177021966) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724190736521) (lf 981879287706239020) (lf 1098986069003108388) (lf 79724190736521)) (node (lf 3825655833) (lf 9298140893534214635566) (lf 3825655833) (lf 3825655833)) (node (lf 134154915848402) (lf 639585921259388936) (lf 134154915848402) (lf 134154915848402)) (node (lf 1056895) (lf 1098960780235292692) (lf 1056895) (lf 1056895))) (node (node (lf 50029859676187) (lf 1144024267454660680) (lf 108856349179946) (lf 50029859676187)) (node (lf 8523341879) (lf 9372081016405773746266) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 639588116256112652) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424565) (lf 945864778902454292) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 9372026932528314974224) (lf 129749754937394) (lf 29140078370853)) (node (lf 118211393167559) (lf 111061479538708) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 7453367388276404027404) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506545) (lf 891795194289471510) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42334217707533) (lf 954852741669879836) (lf 9076680874462378754074) (lf 42334217707533)) (node (lf 11879686313) (lf 8043681222930297585694) (lf 11879686313) (lf 11879686313)) (node (lf 114363102478478) (lf 1098986069003108385) (lf 114363102478478) (lf 114363102478478)) (node (lf 1702429936633724986) (lf 1107963581577904142) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 417813) (lf 95668451344430) (lf 129749754937380) (lf 417813)) (node (lf 33539064487979) (lf 7896134305132256542774) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804250415315) (lf 675614718278418440) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178761) (lf 2818867220) (lf 3178761) (lf 3178761))) (node (node (lf 981886983818403978) (lf 963886879429279828) (lf 945864778902454314) (lf 981886983818403978)) (node (lf 516145) (lf 725157614727577612) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 1098955282677137420) (lf 8389369885) (lf 8389369885)) (node (lf 3522881) (lf 1099008059235991572) (lf 3522881) (lf 3522881))) (node (node (lf 10920724719606218145800) (lf 6346391615862070296604) (lf 909834884250943556) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 1157560354231730198) (lf 14564270279) (lf 14564270279)) (node (lf 1135039063399170220) (lf 9224434963340837355532) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342715) (lf 9002902903167637831702) (lf 3342715) (lf 3342715)))) (node (node (node (lf 112711552966797) (lf 954852741804097566) (lf 9003074042152501477402) (lf 112711552966797)) (node (lf 12617973941) (lf 6862999537914772619308) (lf 12617973941) (lf 12617973941)) (node (lf 16174948559) (lf 141300801060938) (lf 16174948559) (lf 16174948559)) (node (lf 9372081034554964132026) (lf 9002893891570336563214) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 47832447000599) (lf 900819991971561526) (lf 91266847490086) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 8855419042361449857082) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 9076545756577952743432) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 945847186716147732) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413228684) (lf 1135039058432458864) (lf 1126029657402867754) (lf 846764701413228684)) (node (lf 1515681) (lf 141296640311308) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 891789696731217932) (lf 1777873) (lf 1777873)) (node (lf 3342667) (lf 693636813369327638) (lf 3342667) (lf 3342667))) (node (node (lf 26941055131685) (lf 9297933718055750565916) (lf 9224480030123436720196) (lf 26941055131685)) (node (lf 120410416455883) (lf 141300398063652) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 675618012786769934) (lf 16577896691) (lf 16577896691)) (node (lf 756694357259911184) (lf 1125982378402889750) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 40133852274697) (lf 878296495538143256) (lf 747682207921127450) (lf 40133852274697)) (node (lf 25841409253391) (lf 9298140883638609985564) (lf 9076743951245441122378) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 1157560355305472038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 134706416484532) (lf 747675606019506190) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 783713206245908618) (lf 92369916461096) (lf 108856349179940) (lf 783713206245908618)) (node (lf 105015642742935) (lf 8043618181331607306286) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 6124949611188743929864) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243663455) (lf 1125977980356378638) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 84628054252200188107194376) (lf 102265521111098) (lf 9002956955159259398182) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 9298140911126400680014) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 891787500392595464) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424553) (lf 134148203626516) (lf 3424553) (lf 3424553))) (node (node (lf 855771900802187406) (lf 7379472327789397770256) (lf 1126008766681628722) (lf 855771900802187406)) (node (lf 954875284611965122) (lf 88520752545812) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1966248) (lf 1062926485121482764) (lf 1966248) (lf 1966248)) (node (lf 3539297) (lf 9002758787979561713686) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900812294115631236) (lf 1144003925751349272) (lf 909811792090644506) (lf 900812294115631236)) (node (lf 3288719377) (lf 8043600158137004769310) (lf 1126035154961088622) (lf 3288719377)) (node (lf 1695823) (lf 141303082745906) (lf 1695823) (lf 1695823)) (node (lf 139654554370230) (lf 8707610878401625505806) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 114908697059465) (lf 1144008874291871788) (lf 945864778902454308) (lf 114908697059465)) (node (lf 8120639541) (lf 8043618184630142189620) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 747672307484491784) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105599) (lf 84665214124052) (lf 2105599) (lf 2105599))) (node (node (lf 50031738740763) (lf 981896879892283468) (lf 7382384682) (lf 50031738740763)) (node (lf 12819325111) (lf 137449759055994) (lf 12819325111) (lf 12819325111)) (node (lf 137453652033690) (lf 9002650696090946486284) (lf 137453652033690) (lf 137453652033690)) (node (lf 3522871) (lf 1107994367903711252) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 8043483061248158040088) (lf 135247849963570) (lf 1368103)) (node (lf 117661570228418) (lf 17247879188) (lf 117661570228418) (lf 117661570228418)) (node (lf 8389500973) (lf 9076680866765797359628) (lf 8389500973) (lf 8389500973)) (node (lf 3277175) (lf 82470754467862) (lf 3277175) (lf 3277175)))) (node (node (node (lf 112709673787531) (lf 1134996726765027356) (lf 8707755000186771390490) (lf 112709673787531)) (node (lf 16174686377) (lf 8855419026968287068190) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 909835987185123398) (lf 5436465229) (lf 5436465229)) (node (lf 140204713140411) (lf 909805195020877838) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 679959) (lf 837768497676632116) (lf 135247849963556) (lf 679959)) (node (lf 34638576115755) (lf 9371909859828724056118) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415255) (lf 7748326140072920563720) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326221) (lf 111055640756244) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025429) (lf 1135023665269669972) (lf 945866977925742634) (lf 33537051025429)) (node (lf 466993) (lf 1157507577001721868) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 8707538819708075819020) (lf 6376087583) (lf 6376087583)) (node (lf 3227975) (lf 1108019656671526932) (lf 3227975) (lf 3227975))) (node (node (lf 101716168335497) (lf 7526983236581629083676) (lf 8707809066472044118084) (lf 101716168335497)) (node (lf 114912455598217) (lf 891797397272313882) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 747675606019375118) (lf 69826438094895) (lf 69826438094895)) (node (lf 3441021) (lf 9002920917566147346454) (lf 3441021) (lf 3441021)))) (node (node (node (lf 7527046286980976582794) (lf 1080953531370700830) (lf 91262820859940) (lf 7527046286980976582794)) (node (lf 16376103093) (lf 8043618180232095678508) (lf 16376103093) (lf 16376103093)) (node (lf 14027432081) (lf 1157554860700041298) (lf 14027432081) (lf 14027432081)) (node (lf 114852675792889672658419804) (lf 8707754993589701623822) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 47832447049751) (lf 954863187500105782) (lf 7748515307749944885286) (lf 47832447049751)) (node (lf 4094124085) (lf 9298239979323086733370) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 74774173007880) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 1125991174495322132) (lf 3391773) (lf 3391773))) (node (node (lf 34636696870935) (lf 139648916504696) (lf 1108019656671526954) (lf 34636696870935)) (node (lf 2105505) (lf 141296773791758) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 76973196214284) (lf 1712289) (lf 1712289)) (node (lf 3490125) (lf 82466190950422) (lf 3490125) (lf 3490125))) (node (node (lf 59926403964941) (lf 8043591149838238384156) (lf 9076707920249398837318) (lf 59926403964941)) (node (lf 129206509461643) (lf 141300800765988) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880275) (lf 7748308128972945932302) (lf 16577880275) (lf 16577880275)) (node (lf 819744752043212816) (lf 747682203089272858) (lf 819744752043212816) (lf 819744752043212816)))))) (node (node (node (node (node (lf 1335429) (lf 954852740864573456) (lf 945840589646364698) (lf 1335429)) (node (lf 130304812884109) (lf 837755300651417628) (lf 9224317901636362715206) (lf 130304812884109)) (node (lf 8634058124478159274122) (lf 141303753916452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 693632410759413774) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43432789811215) (lf 783718705078321192) (lf 1107976775717404708) (lf 43432789811215)) (node (lf 34638307680295) (lf 9371864818334892130348) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 1157562557281550418) (lf 1728595) (lf 1728595)) (node (lf 139105067245805) (lf 8707773007988211138574) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100066162573463) (lf 1135007172595253302) (lf 9224254833649393369126) (lf 100066162573463)) (node (lf 4094074909) (lf 9298077857433082495048) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 891787497708077064) (lf 14564384981) (lf 14564384981)) (node (lf 3408159) (lf 115454224187412) (lf 3408159) (lf 3408159))) (node (node (lf 86440483642843358226989070) (lf 6862891436130552741904) (lf 1062957271447273522) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 141296773971982) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 747674507313201164) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 945838390623109142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92918464454789) (lf 837759151089598488) (lf 882790193923702810) (lf 92918464454789)) (node (lf 97318524477583) (lf 6862963501421172195358) (lf 1107996566927294538) (lf 97318524477583)) (node (lf 130305886871749) (lf 141303082745898) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827109511223) (lf 909805195020763150) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9346855575561) (lf 819749701120606252) (lf 134148203626532) (lf 9346855575561)) (node (lf 1107989974287311014) (lf 9371864819434403758126) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 102762974726248130400518164) (lf 7453115184498247565320) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138711701987074490430) (lf 82466727706644) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 972865490711134344) (lf 927851485340483656) (lf 1098969576329035814) (lf 972865490711134344)) (node (lf 1564735) (lf 9372081009808703979598) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1098953083654619144) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 945863679390810132) (lf 3260715) (lf 3260715))) (node (node (lf 270361) (lf 7527055287578597376016) (lf 1107996566926999602) (lf 270361)) (node (lf 1630279) (lf 10804936724) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 891789696731332620) (lf 15906726091) (lf 15906726091)) (node (lf 3309935) (lf 891795194289405974) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13624254603) (lf 783715955829489692) (lf 1107970178647736346) (lf 13624254603)) (node (lf 3288670225) (lf 7896044219945569435678) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 141303753916466) (lf 61028197523471) (lf 61028197523471)) (node (lf 13872528070710125068344) (lf 78068681359374) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6493974569610265067656) (lf 918829992434565166) (lf 945866977925742628) (lf 6493974569610265067656)) (node (lf 12416639145) (lf 9371900851529957670964) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907479) (lf 945830694041583624) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 945840589646282772) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 954876381639639118) (lf 909834881834975274) (lf 120409073885339)) (node (lf 12819292319) (lf 141296371138568) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 747674506507747340) (lf 8389369947) (lf 8389369947)) (node (lf 3522875) (lf 1098989367538040852) (lf 3522875) (lf 3522875))) (node (node (lf 100617059377319) (lf 7896017195049270280216) (lf 7748524331441874059332) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 88520752775190) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104396091565) (lf 8707773006888699510796) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473785) (lf 7453367393773962166294) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112709673787525) (lf 810737553727979550) (lf 9224281848650087874586) (lf 112709673787525)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1157559257941311558) (lf 7583965261) (lf 7583965261)) (node (lf 140204578791643) (lf 1107963581577969678) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 29139004497941) (lf 963869287243235380) (lf 909818389160345638) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 8855355991966666555450) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270019068102) (lf 74774172958728) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3408145) (lf 135247849357332) (lf 3408145) (lf 3408145))) (node (node (lf 85837127537679366701088780) (lf 1135024764781297750) (lf 1126010965704917034) (lf 85837127537679366701088780)) (node (lf 1564833) (lf 882794047046451212) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 7748326142271943819276) (lf 6375989279) (lf 6375989279)) (node (lf 3457353) (lf 693636808805924886) (lf 3457353) (lf 3457353))) (node (node (lf 828759099802173576) (lf 8855148809891132719132) (lf 1062957271581818948) (lf 828759099802173576)) (node (lf 7969930299079227113608) (lf 1157562553523453978) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13577380161132323012656) (lf 945833992576466958) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3383707) (lf 9002956946363166375958) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 106663500660868) (lf 89619862323216) (lf 1107970178647621658) (lf 106663500660868)) (node (lf 1062952877965025420) (lf 8043699236229295472668) (lf 9224434995226674561094) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 141298384584742) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528305913909) (lf 7453178238191565750286) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1216014783430770703) (lf 837761900606865448) (lf 108856349114404) (lf 1216014783430770703)) (node (lf 65425170161703) (lf 9372026947921477763116) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605092925651) (lf 1157562559026380908) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153060609606975724) (lf 945833994456023054) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1253401) (lf 918836589504331834) (lf 891803993067012134) (lf 1253401)) (node (lf 8389107741) (lf 9298113888429124780108) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 74774173073416) (lf 14564368537) (lf 14564368537)) (node (lf 3522847) (lf 135247849406484) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550765582) (lf 9371648630159615164432) (lf 1126007667169984562) (lf 86441664369572614550765582)) (node (lf 5704851525) (lf 1157533965415399438) (lf 5704851525) (lf 5704851525)) (node (lf 892997) (lf 747674511339733004) (lf 892997) (lf 892997)) (node (lf 3318163) (lf 1107967979624366102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111941) (lf 927831143637172248) (lf 1062934181702877210) (lf 110512261111941)) (node (lf 96768768655502) (lf 7379481342685233922078) (lf 1062964968163213394) (lf 96768768655502)) (node (lf 114912724033677) (lf 141304022384682) (lf 114912724033677) (lf 114912724033677)) (node (lf 1684415537855774774) (lf 1098956382188896270) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072140) (lf 927836092177694764) (lf 945863679390810148) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 9298086850338686091310) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 639585916293333000) (lf 134704738771141) (lf 134704738771141)) (node (lf 140754603163838) (lf 945838390622994452) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1269787) (lf 1080973872671359048) (lf 9224471006431507546150) (lf 1269787)) (node (lf 8523341883) (lf 9372081014206750490710) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 639588115316588556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457325) (lf 1107993268392067092) (lf 3457325) (lf 3457325))) (node (node (lf 1319065) (lf 7600959357463881646096) (lf 1098993765584617522) (lf 1319065)) (node (lf 179225630408775) (lf 141300398063636) (lf 179225630408775) (lf 179225630408775)) (node (lf 8389533805) (lf 1098955282677383180) (lf 8389533805) (lf 8389533805)) (node (lf 3441009) (lf 1107967979624415254) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1155085) (lf 900809546141335580) (lf 8707745992987516633114) (lf 1155085)) (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 1157540566109143108) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727731871803) (lf 1062927584633110542) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252833928) (lf 963865988708352046) (lf 115456103563300) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 9371783759039157452854) (lf 12416524441) (lf 12416524441)) (node (lf 103367511405016791359471638) (lf 1125974681820758024) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 1107970178647539732) (lf 3514795) (lf 3514795))) (node (node (lf 837756402579759242) (lf 113260637388878) (lf 1098986069003108394) (lf 837756402579759242)) (node (lf 17114325151) (lf 1157536164036034568) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 909804095509004300) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 1098993765584617492) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 9372026936926361485336) (lf 9076689904751377694788) (lf 1384489)) (node (lf 110514274869385) (lf 1157554856673509398) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399415980) (lf 1062926485256241164) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3219847) (lf 9002893895968383074326) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293049477) (lf 900809546275553310) (lf 9076743924857162055706) (lf 95118293049477)) (node (lf 64324987412501) (lf 7600842279266732589100) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 1157554860163170378) (lf 7583965201) (lf 7583965201)) (node (lf 9372081034555501134042) (lf 7748515294555805351950) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 891803990382493734) (lf 1237015)) (node (lf 104466222637210) (lf 9298086856935755857978) (lf 104466222637210) (lf 104466222637210)) (node (lf 1108003719927611542) (lf 747672308289945608) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522833) (lf 882796790993436692) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186381) (lf 1135026963804553306) (lf 1108000964973576234) (lf 103914386186381)) (node (lf 1548449) (lf 1157536164304470028) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 747674506507878412) (lf 761937) (lf 761937)) (node (lf 3244363) (lf 7453178242589612261398) (lf 3244363) (lf 3244363))) (node (node (lf 163831125213227) (lf 6862963500321660567580) (lf 1107993268392411204) (lf 163831125213227)) (node (lf 181424653697099) (lf 17247322148) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507057660081) (lf 675618011847245838) (lf 132507057660081) (lf 132507057660081)) (node (lf 734170311808974864) (lf 9076861016248450646038) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 107761535877253) (lf 734173610880778264) (lf 7453232287984164061210) (lf 107761535877253)) (node (lf 26941189349415) (lf 9298113862040845713436) (lf 9224480031222948347974) (lf 26941189349415)) (node (lf 44535388872717) (lf 1157540564095877158) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664330421) (lf 9002704740385986658318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198713999) (lf 954855490918711336) (lf 135247849406500) (lf 113811198713999)) (node (lf 101717107859607) (lf 7822230230848925761582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089990970819895490) (lf 1157562559563251828) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2089087) (lf 9224434964440348983310) (lf 2089087) (lf 2089087))) (node (node (lf 84628054144109948558278664) (lf 981886984287633466) (lf 909818391576526886) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 9372081008709192351820) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278171) (lf 882780301137838088) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260711) (lf 115454224252948) (lf 3260711) (lf 3260711))) (node (node (lf 105014031999119) (lf 7526983229984559317008) (lf 108859033698354) (lf 105014031999119)) (node (lf 112713432342661) (lf 141296774529038) (lf 112713432342661) (lf 112713432342661)) (node (lf 565285) (lf 891789696731267084) (lf 565285) (lf 565285)) (node (lf 3473761) (lf 7305658333195195957270) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110512261243017) (lf 1080953530968047640) (lf 1125984577425588250) (lf 110512261243017)) (node (lf 1450033) (lf 6862999530218191224862) (lf 9076897078030818508882) (lf 1450033)) (node (lf 936861435992506508) (lf 111061479538738) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139654554599638) (lf 7305658328797149446158) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 97316511015053) (lf 1080958479508570156) (lf 1107993268392067108) (lf 97316511015053)) (node (lf 8120639543) (lf 9372080992216517935150) (lf 8120639543) (lf 8120639543)) (node (lf 134154714497220) (lf 675614712372822024) (lf 134154714497220) (lf 134154714497220)) (node (lf 1056893) (lf 1107967979624251412) (lf 1056893) (lf 1056893))) (node (node (lf 50031738724379) (lf 927853684363739212) (lf 111055640870954) (lf 50031738724379)) (node (lf 4228243487) (lf 1144046255204139120) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 7305550241306580729868) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359031) (lf 1062958370958917652) (lf 3359031) (lf 3359031))) (node (node (lf 3020234789) (lf 9372080975723843518480) (lf 1099008059235991602) (lf 3020234789)) (node (lf 963883583378350274) (lf 115454224113684) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68727060930605) (lf 7748515293456293724172) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539313) (lf 909809593067388950) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42334217805837) (lf 963859940924637212) (lf 9224254827052323602458) (lf 42334217805837)) (node (lf 11879686289) (lf 8043699237328807100446) (lf 11879686289) (lf 11879686289)) (node (lf 114363102445710) (lf 1157559257807093828) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204713140467) (lf 1125977980355821582) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 679957) (lf 1135002774548742190) (lf 1099008059235991588) (lf 679957)) (node (lf 67624059232307) (lf 927841586850152502) (lf 67624059232307) (lf 67624059232307)) (node (lf 119311441748119) (lf 9076473698983914684424) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 3355738132) (lf 3326217) (lf 3326217))) (node (node (lf 981886983952621706) (lf 981901277938794580) (lf 1062958370958917674) (lf 981886983952621706)) (node (lf 499769) (lf 88520081440780) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 1107962482066096140) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 134148204118036) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218129416) (lf 6420178592157042720796) (lf 9002920942854914785348) (lf 10920724719606218129416)) (node (lf 119310502125705) (lf 141297579278362) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574799) (lf 1107962482066833420) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375485) (lf 9076689879462610255894) (lf 3375485) (lf 3375485)))) (node (node (node (lf 6346382602072256233604) (lf 954870333990141982) (lf 9224434971037418749978) (lf 6346382602072256233604)) (node (lf 134153036562613) (lf 7822230229749414133804) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448465) (lf 1098989370558283850) (lf 14027448465) (lf 14027448465)) (node (lf 9298289549712696230074) (lf 9076680867865308987406) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691241495) (lf 918834390481076278) (lf 1098969576328544294) (lf 3691241495)) (node (lf 137451571470490) (lf 981886981401952314) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901719) (lf 9224119709167897591816) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 91266847391764) (lf 3490073) (lf 3490073))) (node (node (lf 103364831715468) (lf 1144046257687216240) (lf 134148204118058) (lf 103364831715468)) (node (lf 2105529) (lf 1157559254048997388) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 909804095509135372) (lf 2105561) (lf 2105561)) (node (lf 3375437) (lf 9076491721079005593622) (lf 3375437) (lf 3375437))) (node (node (lf 33538124898341) (lf 9371720694350722990108) (lf 7748542346939895201862) (lf 33538124898341)) (node (lf 129206509478091) (lf 108862456250404) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 7231799294908138962958) (lf 16846332147) (lf 16846332147)) (node (lf 774708755769425936) (lf 9076897045045469675542) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 40134926016521) (lf 783715955561054232) (lf 9002758790178584969242) (lf 40134926016521)) (node (lf 61026049810471) (lf 9371927859933582409756) (lf 1062960570116702282) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 10804936746) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135041812513849524) (lf 78068144439310) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 927828394321764490) (lf 1134999476013858856) (lf 111055640870948) (lf 927828394321764490)) (node (lf 135802505322663) (lf 8855274920576303972398) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 630578717441228808) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243663423) (lf 693636807732150292) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 101715094462601) (lf 1135009371618508858) (lf 9076743931454231822374) (lf 101715094462601)) (node (lf 12684992669) (lf 9371927887421373104206) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 909801898902110216) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506473) (lf 135247849472020) (lf 3506473) (lf 3506473))) (node (node (lf 855771900802154638) (lf 7600833256674315042832) (lf 945866977925742642) (lf 855771900802154638)) (node (lf 7822338331541218279556) (lf 88521021014036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16107765928) (lf 76973196263436) (lf 16107765928) (lf 16107765928)) (node (lf 3211631) (lf 9076545764274534137878) (lf 3211631) (lf 3211631)))) (node (node (node (lf 900812294652502148) (lf 734173611149213724) (lf 945840589646479386) (lf 900812294652502148)) (node (lf 7583703087) (lf 9371765731446508404766) (lf 9224480056511715786868) (lf 7583703087)) (node (lf 61028331806795) (lf 17247879218) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144050111280234678) (lf 747675610851360782) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 97316510998665) (lf 810743601377476654) (lf 1062958370958917668) (lf 97316510998665)) (node (lf 3825541145) (lf 9297996781644673400884) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 74770146295816) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105597) (lf 84665750994964) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 1080976071694614604) (lf 134148203626538) (lf 6107389979)) (node (lf 12819325103) (lf 725156514947497992) (lf 12819325103) (lf 12819325103)) (node (lf 137453651968154) (lf 9076437672385918910476) (lf 137453651968154) (lf 137453651968154)) (node (lf 3359035) (lf 1126008766681628692) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 6641539518842936737816) (lf 1108019656671526962) (lf 30239724216359)) (node (lf 1646665) (lf 134148203487252) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 9224254819355742208012) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 1098960780235522070) (lf 3375481) (lf 3375481)))) (node (node (node (lf 95118293049483) (lf 1144003926019784732) (lf 9076689881661633511450) (lf 95118293049483)) (node (lf 16174686353) (lf 981871588239163422) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 1157536168196784198) (lf 5436465225) (lf 5436465225)) (node (lf 139105067229403) (lf 945833992576712718) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 417819) (lf 900818892459933748) (lf 1126034055449444388) (lf 417819)) (node (lf 32439015923739) (lf 9372026953419035902006) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164807) (lf 8707556831907562078216) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211535) (lf 115454224138260) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069845) (lf 1144030864524427348) (lf 1062960569982205994) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 88520081571852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 9076473701182937939980) (lf 6376054863) (lf 6376054863)) (node (lf 3260743) (lf 1126034055449444372) (lf 3260743) (lf 3260743))) (node (node (lf 12416524455) (lf 7600770212876601507868) (lf 945863681269973060) (lf 12416524455)) (node (lf 14564270277) (lf 1157536165243994138) (lf 14564270277) (lf 14564270277)) (node (lf 1648379043718479918) (lf 78068681179150) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3473789) (lf 9076707893861119770646) (lf 3473789) (lf 3473789)))) (node (node (node (lf 7527046286980775231620) (lf 89620801847326) (lf 882796790993436708) (lf 7527046286980775231620)) (node (lf 134153036562613) (lf 8855274919476792344620) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 141301337931858) (lf 16174948553) (lf 16174948553)) (node (lf 114852675792889672658419772) (lf 891790798927478798) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100615985504407) (lf 963870386754863158) (lf 8707745999584586399782) (lf 100615985504407)) (node (lf 4094124077) (lf 9372026955618059157562) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 1098953083654062088) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 3355787284) (lf 3440925) (lf 3440925))) (node (node (lf 52228882915351) (lf 1144052854756982908) (lf 1126034055449444394) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 693632416597884942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 140751985574048) (lf 1098955282677268492) (lf 140751985574048) (lf 140751985574048)) (node (lf 3293523) (lf 82466727821334) (lf 3293523) (lf 3293523))) (node (node (lf 59926403915789) (lf 9371765730346996776988) (lf 9224281872839343685702) (lf 59926403915789)) (node (lf 8634058124478226456770) (lf 141303082745892) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 675618016813301774) (lf 16846315731) (lf 16846315731)) (node (lf 837759150552727568) (lf 84665214205978) (lf 837759150552727568) (lf 837759150552727568)))))) (node (node (node (node (node (lf 1597573) (lf 963859940119330832) (lf 1062934181702828058) (lf 1597573)) (node (lf 103365905588364) (lf 9297996768450533867548) (lf 1062958371093446726) (lf 103365905588364)) (node (lf 1679437) (lf 137449758998564) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 693632411296284686) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863553039) (lf 878297596123529256) (lf 1125991174495322148) (lf 43433863553039)) (node (lf 30239992635415) (lf 8855364991469339918380) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033618231379) (lf 141303082762348) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067245757) (lf 909805197436993550) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117658348617879) (lf 1144014371850010678) (lf 7453376409769309945894) (lf 117658348617879)) (node (lf 8389107765) (lf 9372026963314640552008) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 909801896485994504) (lf 14564384969) (lf 14564384969)) (node (lf 3440927) (lf 129749620178964) (lf 3440927) (lf 3440927))) (node (node (lf 86441664234464075638292494) (lf 7379400270195359711248) (lf 107759522054194) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 88520215904270) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 7231871351402665394188) (lf 1597603) (lf 1597603)) (node (lf 3359067) (lf 1062931982679572502) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110510650499205) (lf 878304192119652376) (lf 891797393312661530) (lf 110510650499205)) (node (lf 105015105872015) (lf 7527046288075924013086) (lf 9076897073632771997770) (lf 105015105872015)) (node (lf 112713566560397) (lf 17247879210) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528440148023) (lf 945833992576598030) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26939175854093) (lf 837764099630121004) (lf 135247849472036) (lf 26939175854093)) (node (lf 1107989974287310998) (lf 8043708253324154880046) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311307530437) (lf 8707493781512778776584) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204578889919) (lf 882787994900283412) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 972878685320454294) (lf 954873083104755784) (lf 1107976775717994534) (lf 972878685320454294)) (node (lf 4228341815) (lf 9372026969911710318676) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 1107960283043577864) (lf 67626072694811) (lf 67626072694811)) (node (lf 3309867) (lf 1062957271447273492) (lf 3309867) (lf 3309867))) (node (node (lf 270353) (lf 9371729694952907980816) (lf 1126010965704917042) (lf 270353)) (node (lf 47834058006599) (lf 17247387668) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 909804095509250060) (lf 16846250187) (lf 16846250187)) (node (lf 3342703) (lf 945838390623158294) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10403045515) (lf 810737553593761820) (lf 1125984577425653786) (lf 10403045515)) (node (lf 7583703081) (lf 8043618172535514284062) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 141304022384690) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056315) (lf 882783596853936142) (lf 2056315) (lf 2056315))) (node (node (lf 7674566190327676371080) (lf 927837191689322542) (lf 1062960569982205988) (lf 7674566190327676371080)) (node (lf 12416639129) (lf 9372026952319524274228) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 1062924286098046984) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 1062934181702746132) (lf 3416479) (lf 3416479))) (node (node (lf 120407194820747) (lf 963883580894396494) (lf 945863679390810154) (lf 120407194820747)) (node (lf 17114325175) (lf 141296371269640) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 76968632680460) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 1126010965704917012) (lf 3350935) (lf 3350935))) (node (node (lf 95668787273890) (lf 9371765728147973521432) (lf 8707755023276515573828) (lf 95668787273890)) (node (lf 114912455614661) (lf 141297310908438) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057627309) (lf 909804097925365772) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506553) (lf 7748515298953851863062) (lf 3506553) (lf 3506553)))) (node (node (node (lf 95118293082253) (lf 819744752982736926) (lf 8707809043382299934746) (lf 95118293082253)) (node (lf 33538661834789) (lf 9371765736944066543656) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 1157562556476244038) (lf 5436448785) (lf 5436448785)) (node (lf 140204578660539) (lf 1125977980355887118) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 46731190542357) (lf 981883685752750132) (lf 945847186716180518) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 9371864826031473524794) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 972895731106496662) (lf 1098953083654012936) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3440913) (lf 137447141048340) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280084) (lf 1144031964036055126) (lf 1062964968028782634) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 1157532865769537548) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 8707556834106585333772) (lf 8523603999) (lf 8523603999)) (node (lf 3539273) (lf 693636809342795798) (lf 3539273) (lf 3539273))) (node (node (lf 32438747504683) (lf 711654511084814364) (lf 9003074065242245660740) (lf 32438747504683)) (node (lf 1663051) (lf 91270269943844) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188794928) (lf 78072707710990) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3441023) (lf 9076743922658138800150) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 9463472261) (lf 1134996725959720976) (lf 1125984577425539098) (lf 9463472261)) (node (lf 129754989961356) (lf 9298077833243826683932) (lf 1098987168515080262) (lf 129754989961356)) (node (lf 42336231399437) (lf 141298384650278) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566517) (lf 7748326143371455447054) (lf 8389566517) (lf 8389566517))) (node (node (lf 96216999387275) (lf 900812295390167080) (lf 115454224187428) (lf 96216999387275)) (node (lf 65424633159703) (lf 9372080991117006307372) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 141303619682414) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153060609606975676) (lf 9076743918260092289038) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13745439023113) (lf 927843788759089210) (lf 9076689888258703278118) (lf 13745439023113)) (node (lf 12685107381) (lf 9371927886321861476428) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 1098953083654127624) (lf 14564270233) (lf 14564270233)) (node (lf 3162407) (lf 107756703334420) (lf 3162407) (lf 3162407))) (node (node (lf 87421577519247) (lf 6346391609265000529936) (lf 909835981346619442) (lf 87421577519247)) (node (lf 5704884293) (lf 1157536164438687758) (lf 5704884293) (lf 5704884293)) (node (lf 892965) (lf 9076545758776975998988) (lf 892965) (lf 892965)) (node (lf 3375457) (lf 1125982378402283542) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92919001391241) (lf 954852741401444376) (lf 84669777657882) (lf 92919001391241)) (node (lf 104465417232526) (lf 7600842271570151194654) (lf 9003074072938827055186) (lf 104465417232526)) (node (lf 130306155323533) (lf 107762944606258) (lf 130306155323533) (lf 130306155323533)) (node (lf 140204310421719) (lf 1125977980355772430) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82209907429036952849072136) (lf 954857689941966892) (lf 1062957271447273508) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 9371873826633658515502) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109380) (lf 6124958618387998687240) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140754603131070) (lf 1062931982679457812) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 2080612379) (lf 109962102505544) (lf 9224480013630762303526) (lf 2080612379)) (node (lf 4228309039) (lf 9298239996915272777818) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 6124958620587021942796) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506477) (lf 1126007667169984532) (lf 3506477) (lf 3506477))) (node (node (lf 1319057) (lf 7600977371862391160848) (lf 1108000964973576242) (lf 1319057)) (node (lf 179226167279687) (lf 108862456250388) (lf 179226167279687) (lf 179226167279687)) (node (lf 7584194637) (lf 1107962482066341900) (lf 7584194637) (lf 7584194637)) (node (lf 3457393) (lf 1125982378402332694) (lf 3457393) (lf 3457393)))) (node (node (node (lf 24740957921293) (lf 918823944650850332) (lf 882790196742488090) (lf 24740957921293)) (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 114363102478534) (lf 1157554859760517188) (lf 114363102478534) (lf 114363102478534)) (node (lf 69827243499579) (lf 78072707891214) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 188437) (lf 981880387217866798) (lf 1098993765584617508) (lf 188437)) (node (lf 833265998702641304) (lf 9371846809433940754486) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038939215052822) (lf 6124994647185017716744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3547567) (lf 1125984577425457172) (lf 3547567) (lf 3547567))) (node (node (lf 981871590655615114) (lf 1135020366734786638) (lf 1107993268392067114) (lf 981871590655615114)) (node (lf 9371806279240076607646) (lf 1157540562082611208) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 945832893064839180) (lf 8389369933) (lf 8389369933)) (node (lf 3473729) (lf 1108000964973576212) (lf 3473729) (lf 3473729))) (node (node (lf 26940786663461) (lf 1143997876692516888) (lf 7748542345840383574084) (lf 26940786663461)) (node (lf 14027399367) (lf 1107967979624341526) (lf 14027399367) (lf 14027399367)) (node (lf 1080994218401956012) (lf 9003074034455920082956) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3277179) (lf 9076680872263355498518) (lf 3277179) (lf 3277179)))) (node (node (node (lf 112710479093893) (lf 918823944785068062) (lf 9224317877447106904090) (lf 112710479093893)) (node (lf 64324987297813) (lf 8855220876281263800364) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 111058056986657) (lf 14027448525) (lf 14027448525)) (node (lf 9372081034555501134010) (lf 8707745986390446866446) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 30238650343447) (lf 1144013272338382900) (lf 909818389160411174) (lf 30238650343447)) (node (lf 137451705696443) (lf 9371873833230728282170) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 7305658325498614562824) (lf 1777753) (lf 1777753)) (node (lf 3375385) (lf 891803990382395412) (lf 3375385) (lf 3375385))) (node (node (lf 87971467575436) (lf 1144034163059310682) (lf 1126015363751493674) (lf 87971467575436)) (node (lf 2105533) (lf 1157540562351046668) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 76969169682444) (lf 729169) (lf 729169)) (node (lf 3260747) (lf 7748326147769501958166) (lf 3260747) (lf 3260747))) (node (node (lf 163831125229611) (lf 7379472334386467536924) (lf 9076897070334237114436) (lf 163831125229611)) (node (lf 181425459003467) (lf 10804936740) (lf 181425459003467) (lf 181425459003467)) (node (lf 16174948529) (lf 6124994650483552600078) (lf 16174948529) (lf 16174948529)) (node (lf 734172510832263184) (lf 1098960780236013590) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1122313) (lf 756694357796782104) (lf 7748380193164053757978) (lf 1122313)) (node (lf 26941189349391) (lf 8855419025868775440412) (lf 945866979804856394) (lf 26941189349391)) (node (lf 59928551661581) (lf 1157554857747251238) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554908754132) (lf 9076491716680959082510) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 113810124955787) (lf 963862690173468712) (lf 137447141097508) (lf 113810124955787)) (node (lf 135802102669479) (lf 810743598491795502) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089990970954113218) (lf 630578715964833800) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 69827243729007) (lf 1098956382189502478) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 84628054252200188107210772) (lf 981891933633462330) (lf 9224281855247157641254) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 963883578008715342) (lf 12685058221) (lf 12685058221)) (node (lf 51133398212635) (lf 9002893888271801679880) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309863) (lf 129749620244500) (lf 3309863) (lf 3309863))) (node (node (lf 720663361889681550) (lf 8043492064049366286352) (lf 1098987168514752562) (lf 720663361889681550)) (node (lf 117111478853765) (lf 1098956383061966862) (lf 117111478853765) (lf 117111478853765)) (node (lf 16174882985) (lf 909804095509184524) (lf 16174882985) (lf 16174882985)) (node (lf 3490145) (lf 7748380190965030502422) (lf 3490145) (lf 3490145)))) (node (node (node (lf 756688309946753156) (lf 89620399194136) (lf 882790193923768346) (lf 756688309946753156)) (node (lf 3288719405) (lf 7896017198347805163550) (lf 9224480037820018114642) (lf 3288719405)) (node (lf 1062963875027697804) (lf 141301337702450) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654554599606) (lf 7453232281387094294542) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 114908697059469) (lf 94568939716652) (lf 1126007667169984548) (lf 114908697059469)) (node (lf 3825639465) (lf 7896026217641687826484) (lf 3825639465) (lf 3825639465)) (node (lf 134154915848388) (lf 693629111150739464) (lf 134154915848388) (lf 134154915848388)) (node (lf 1056889) (lf 84664811470868) (lf 1056889) (lf 1056889))) (node (node (lf 3959676955) (lf 954875282128011340) (lf 115454224252970) (lf 3959676955)) (node (lf 8523341871) (lf 9372081028500401651824) (lf 8523341871) (lf 8523341871)) (node (lf 137453652033738) (lf 8707502790911056789516) (lf 137453652033738) (lf 137453652033738)) (node (lf 3424567) (lf 108859033698324) (lf 3424567) (lf 3424567))) (node (node (lf 3557105701) (lf 5829873772398985314328) (lf 1126029657402867762) (lf 3557105701)) (node (lf 113263121064130) (lf 115459526115348) (lf 113263121064130) (lf 113263121064130)) (node (lf 62129722466349) (lf 8707745985290935238668) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211639) (lf 945838390623223830) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1207006484530069517) (lf 981874339434151964) (lf 7453376403172240179226) (lf 1207006484530069517)) (node (lf 16174686381) (lf 8855364983772758523934) (lf 16174686381) (lf 16174686381)) (node (lf 113813011087502) (lf 1157560357318737988) (lf 113813011087502) (lf 113813011087502)) (node (lf 140204713140459) (lf 882783596854001678) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 221207) (lf 1144009973803499566) (lf 1126029657402867748) (lf 221207)) (node (lf 67624059232299) (lf 9371873831031705026614) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804250415303) (lf 693629112224530440) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 107756703219732) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1080980469741125716) (lf 1098987168514752554) (lf 1286173)) (node (lf 499761) (lf 141296639574028) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 675616912335618060) (lf 6376087631) (lf 6376087631)) (node (lf 3293509) (lf 135247849963540) (lf 3293509) (lf 3293509))) (node (node (lf 97318121824393) (lf 6641539521041959993372) (lf 9076707919149887209540) (lf 97318121824393)) (node (lf 13490512009) (lf 88521021210650) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 693632409685622798) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391869) (lf 9224263832052555104278) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7526974222789667537028) (lf 963859941058854942) (lf 1107970178648227866) (lf 7526974222789667537028)) (node (lf 134153036562613) (lf 9297969755648862617644) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432137) (lf 1157559258209747018) (lf 14027432137) (lf 14027432137)) (node (lf 9372076526007534436538) (lf 7453376396575170412558) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 5838725143) (lf 927841589735833654) (lf 1107976775717503014) (lf 5838725143)) (node (lf 137451705688218) (lf 9298140900131284402234) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973401625) (lf 74770146476040) (lf 5973401625) (lf 5973401625)) (node (lf 3522841) (lf 1098969576328445972) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 1144046259834699888) (lf 135247849963562) (lf 1302559)) (node (lf 1450145) (lf 1125988426924900364) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 945832893064970252) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 9224065673668950442006) (lf 3391821) (lf 3391821))) (node (node (lf 24741897609229) (lf 7600842270470639566876) (lf 8707773038774536716358) (lf 24741897609229)) (node (lf 129207314784459) (lf 141300532297764) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662547) (lf 7305586271203111387150) (lf 16443662547) (lf 16443662547)) (node (lf 783715955024183312) (lf 9224470997635414523926) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 40134926082057) (lf 878297595049787416) (lf 9076545766473557393434) (lf 40134926082057)) (node (lf 61026049810447) (lf 9372026939125384740892) (lf 9003074068540780544074) (lf 61026049810447)) (node (lf 114912724082885) (lf 17247387690) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554908508340) (lf 78068681310222) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 927837190414786698) (lf 1144006675268616232) (lf 115454224252964) (lf 927837190414786698)) (node (lf 135802505322647) (lf 9297996778346138517550) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158293) (lf 630578717978099720) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138711704186634747966) (lf 82465788182548) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 119307280507017) (lf 1144016570873266234) (lf 9224317884044176670758) (lf 119307280507017)) (node (lf 16980091053) (lf 9298239990318203011150) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 8707809033486695284744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 137447141163028) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 8043555114444149587984) (lf 1062960569982206002) (lf 1318945)) (node (lf 918844288368394372) (lf 141297579147284) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1638568) (lf 1107962482066276364) (lf 1638568) (lf 1638568)) (node (lf 3244399) (lf 9224119716864478986262) (lf 3244399) (lf 3244399)))) (node (node (node (lf 900812294652559497) (lf 878288799225069596) (lf 1062934181702942746) (lf 900812294652559497)) (node (lf 3288703017) (lf 7379535385880762466334) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556295) (lf 134151224066098) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259515480) (lf 9002758783581515202574) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 114908697043081) (lf 819750800632234030) (lf 108859033698340) (lf 114908697043081)) (node (lf 8120639529) (lf 9371783757939645825076) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 882780298318872584) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 882790193923571732) (lf 2105585) (lf 2105585))) (node (node (lf 102815008792731) (lf 112161125761100) (lf 135247849472042) (lf 102815008792731)) (node (lf 12819325087) (lf 630578723279699976) (lf 12819325087) (lf 12819325087)) (node (lf 1126020317460381850) (lf 675616911396077580) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391803) (lf 945866977925742612) (lf 3391803) (lf 3391803))) (node (node (lf 161631296618535) (lf 6862900447727854010392) (lf 1126034055449444402) (lf 161631296618535)) (node (lf 44535120453701) (lf 141303619682324) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 7748524300655548481548) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408249) (lf 1107967979624480790) (lf 3408249) (lf 3408249)))) (node (node (node (lf 112710479093899) (lf 756694358199435294) (lf 9224263834251578359834) (lf 112710479093899)) (node (lf 32439284441139) (lf 9298140884738121613342) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 1157554859894734918) (lf 7583965263) (lf 7583965263)) (node (lf 139105067163867) (lf 1062927584633176078) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 679963) (lf 918833290969448500) (lf 1126035154961088548) (lf 679963)) (node (lf 67623924949035) (lf 1144014369366933558) (lf 67623924949035) (lf 67623924949035)) (node (lf 118211661586583) (lf 9224065665972369047560) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 129749620129812) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069837) (lf 981902377450422358) (lf 111058056986666) (lf 51129237069837)) (node (lf 1564861) (lf 141296639705100) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 693631310845132812) (lf 8523604055) (lf 8523604055)) (node (lf 3293511) (lf 1126035154961088532) (lf 3293511) (lf 3293511))) (node (node (lf 11342766217) (lf 7822131141761518780444) (lf 9002956971651933814852) (lf 11342766217)) (node (lf 13490495625) (lf 1157540563290570778) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740299874350) (lf 882783596853755918) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3506557) (lf 9224281846451064619030) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7527046286980976582788) (lf 1134996726899245086) (lf 891803990382395428) (lf 7527046286980976582788)) (node (lf 1499191) (lf 9297996777246626889772) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1098993765584617505) (lf 14027399313) (lf 14027399313)) (node (lf 114852675792889672658288700) (lf 9002902898769591320590) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118208171548823) (lf 981884785264377910) (lf 882796793812254758) (lf 118208171548823)) (node (lf 4094124061) (lf 1135009369001230394) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 1107960283043020808) (lf 8120901705) (lf 8120901705)) (node (lf 3473693) (lf 107756703268884) (lf 3473693) (lf 3473693))) (node (node (lf 34636696870927) (lf 1144052856904466556) (lf 891820483057057842) (lf 34636696870927)) (node (lf 1614019) (lf 88520215789582) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1107962482066227212) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 882787994900398102) (lf 3391829) (lf 3391829))) (node (node (lf 90673421238059478307651596) (lf 7527109337371195686940) (lf 8707809067571555745862) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 10805428260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126035163149394130) (lf 9076473702282449567758) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 900809545336029200) (lf 84665751076890) (lf 900809545336029200) (lf 900809545336029200)))))) (node (node (node (node (node (lf 1335435) (lf 981874338628845584) (lf 84669777608730) (lf 1335435)) (node (lf 129754989985965) (lf 9371783744745506291740) (lf 9003074066341757288518) (lf 129754989985965)) (node (lf 59928820162635) (lf 141304022384676) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121131093) (lf 7231817309306648477710) (lf 8121131093) (lf 8121131093))) (node (node (lf 43433863667727) (lf 810740302842593320) (lf 3355787300) (lf 43433863667727)) (node (lf 65424633258023) (lf 9371873825534146887724) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522266157846528083) (lf 1157559260491448428) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067180221) (lf 9224281842053018107918) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 117659959230615) (lf 1144021519950659638) (lf 7748524314949199642662) (lf 117659959230615)) (node (lf 4094009373) (lf 9372081006510169096264) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 945830694041829384) (lf 14564384921) (lf 14564384921)) (node (lf 3473695) (lf 7382319124) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614550798358) (lf 7600761199080276983824) (lf 1098986069003108402) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 78073983025166) (lf 46734412161093) (lf 46734412161093)) (node (lf 133056612024482) (lf 7305658327697637818380) (lf 133056612024482) (lf 133056612024482)) (node (lf 3391835) (lf 82470754353174) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92919001325701) (lf 900809545872900120) (lf 909811792090578970) (lf 92919001325701)) (node (lf 855780697969049742) (lf 7600833264370896437278) (lf 9224471026222716846154) (lf 855780697969049742)) (node (lf 130305886871693) (lf 141303619682346) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826975031351) (lf 1062927584633061390) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175854089) (lf 900814494413422636) (lf 137447141163044) (lf 26939175854089)) (node (lf 1107986675685179542) (lf 8855364992568851546158) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134704738771155) (lf 630578722004631560) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754603163894) (lf 891795194289242132) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 7969822190145161576584) (lf 963880282359513160) (lf 1125991174495911974) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 9372081013107238862932) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 9224479997138087886856) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326251) (lf 107759522054164) (lf 3326251) (lf 3326251))) (node (node (lf 1319071) (lf 9371765723749927010320) (lf 1062964968028782642) (lf 1319071)) (node (lf 1468220762757857351) (lf 107756703195156) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 137454793089226) (lf 945832893065084940) (lf 137454793089226) (lf 137454793089226)) (node (lf 3375473) (lf 82470754402326) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13624270987) (lf 819744752848519196) (lf 7305793443383040573466) (lf 13624270987)) (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1157533969039278148) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827377979483) (lf 891790796242894862) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674638256168252850316) (lf 927848737299611694) (lf 1098989367538040868) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 9372080995515052818484) (lf 12416622761) (lf 12416622761)) (node (lf 103366625961301253300994070) (lf 74774172827656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3449251) (lf 84669777526804) (lf 3449251) (lf 3449251))) (node (node (lf 120409073901723) (lf 981897979403911246) (lf 1062957271447273514) (lf 120409073901723)) (node (lf 12819226783) (lf 88519813251080) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 76969169551372) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 1062964968028782612) (lf 3375425) (lf 3375425))) (node (node (lf 100066833784994) (lf 8043618169236979400728) (lf 891820485741428804) (lf 100066833784994)) (node (lf 119310502125765) (lf 1157532866440626198) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127393965) (lf 9002920912068589207564) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539321) (lf 8707745990788493377558) (lf 3539321) (lf 3539321)))) (node (node (node (lf 112710479126669) (lf 837759151492251678) (lf 945840591525789722) (lf 112710479126669)) (node (lf 29140480991253) (lf 9372026945722454507560) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 945866983227408458) (lf 7583965257) (lf 7583965257)) (node (lf 138005018534075) (lf 7305793436785970806798) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 46732801155093) (lf 1080962877555081268) (lf 1062940778772643878) (lf 46732801155093)) (node (lf 138001394393243) (lf 8043708259921224646714) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108004270019068054) (lf 1107960283042971656) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3457297) (lf 91262283989012) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 1080983768276009050) (lf 115456103563306) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 891801246301208588) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 9076491715581447454732) (lf 778333) (lf 778333)) (node (lf 3162443) (lf 7231817313704694988822) (lf 3162443) (lf 3162443))) (node (node (lf 1342104577880981547) (lf 9297870667660967264284) (lf 9224434994127162933316) (lf 1342104577880981547)) (node (lf 50033081294923) (lf 141298384551972) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177937) (lf 1098956382188765198) (lf 16175177937) (lf 16175177937)) (node (lf 3506559) (lf 9224317875248083648534) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 13221568645) (lf 1144003925214478352) (lf 747682203894595610) (lf 13221568645)) (node (lf 1062952877965025420) (lf 9371864809538799108124) (lf 1107994367904038982) (lf 1062952877965025420)) (node (lf 59929625469003) (lf 1157532867514368038) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727329169461) (lf 8707556835206096961550) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 918826693899681832) (lf 7382319140) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 6862999539014284247086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 981902380739748034) (lf 141304022384750) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153060609606910140) (lf 9224317870850037137422) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31337759285257) (lf 954865386523361338) (lf 9224263840848648126502) (lf 31337759285257)) (node (lf 12685107373) (lf 9372026965513663807564) (lf 12685107373) (lf 12685107373)) (node (lf 977398781112287384) (lf 1107960283043086344) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211559) (lf 108856349179924) (lf 3211559) (lf 3211559))) (node (node (lf 105014032031895) (lf 6862900443329807499280) (lf 945864778902454322) (lf 105014032031895)) (node (lf 1459212463857270853) (lf 1062938032275816462) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 958533) (lf 76969169731596) (lf 958533) (lf 958533)) (node (lf 3408225) (lf 747680004871340054) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110511187435657) (lf 963859940656201752) (lf 1098962979258712090) (lf 110511187435657)) (node (lf 855780697969049742) (lf 8043564129339985739806) (lf 9224435001823744327762) (lf 855780697969049742)) (node (lf 130305886822541) (lf 141300398063666) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805995245751) (lf 747675606824828942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82209907429036952849055752) (lf 963864889196724268) (lf 107759522054180) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 954858786567913518) (lf 3825655849) (lf 3825655849)) (node (lf 118761551708356) (lf 639585916695986184) (lf 118761551708356) (lf 118761551708356)) (node (lf 2105473) (lf 82470754238484) (lf 2105473) (lf 2105473))) (node (node (lf 32437673631771) (lf 1135017068199903304) (lf 107756703334442) (lf 32437673631771)) (node (lf 4228309023) (lf 9372026973210245202010) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 639588115719241740) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457327) (lf 909835981346619412) (lf 3457327) (lf 3457327))) (node (node (lf 1368227) (lf 9371864802941729341456) (lf 1126015363751493682) (lf 1368227)) (node (lf 179226167328839) (lf 141300532297748) (lf 179226167328839) (lf 179226167328839)) (node (lf 7584194605) (lf 1125976880844259340) (lf 7584194605) (lf 7584194605)) (node (lf 3482023) (lf 882787994900512790) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143965709) (lf 927831143905607708) (lf 9002893898167406329882) (lf 42333143965709)) (node (lf 16174686383) (lf 7600959365160463040542) (lf 16174686383) (lf 16174686383)) (node (lf 936862535504150670) (lf 141300398407748) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1702429936701104218) (lf 1098956382188945422) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 221205) (lf 1080959579020197934) (lf 1108000964973576228) (lf 221205)) (node (lf 1531963) (lf 9371864823832450269238) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 675614714251886600) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 91262015537172) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952629915) (lf 1144027565989544014) (lf 1126007667169984554) (lf 981886983952629915)) (node (lf 516157) (lf 1157554855733985288) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1062926485121302540) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 1126015363751493652) (lf 3506497) (lf 3506497))) (node (node (lf 22542605918217) (lf 9372080980121890029592) (lf 8707773037675025088580) (lf 22542605918217)) (node (lf 114912455614601) (lf 1107967980363235350) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930401964) (lf 9076861010750892507148) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3309947) (lf 7748524306153106620438) (lf 3309947) (lf 3309947)))) (node (node (node (lf 112711552835717) (lf 927831144039825438) (lf 1062934181837635610) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 9371729710346070769708) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448521) (lf 111061479833674) (lf 14027448521) (lf 14027448521)) (node (lf 9372081034555501002938) (lf 882783599672721422) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 47830836387863) (lf 837769597188259894) (lf 945847186716246054) (lf 47830836387863)) (node (lf 1126004373065261210) (lf 8043735281518988918842) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401685) (lf 747672312316477448) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 909818389160312852) (lf 3408153) (lf 3408153))) (node (node (lf 103364831715482) (lf 131952335061104) (lf 129749754937386) (lf 103364831715482)) (node (lf 1515697) (lf 1157554856002420748) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 882782497342259212) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293515) (lf 8707556839604143472662) (lf 3293515) (lf 3293515))) (node (node (lf 1417261) (lf 8043555121041219354652) (lf 9224471022924181962820) (lf 1417261)) (node (lf 181425459019851) (lf 107762944606244) (lf 181425459019851) (lf 181425459019851)) (node (lf 1153054011597390000) (lf 675618012249899022) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 734173610343907344) (lf 1107967979624972310) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 22541666230281) (lf 774708756306296856) (lf 8707610884998695272474) (lf 22541666230281)) (node (lf 26941189316623) (lf 981870488727535644) (lf 9002956974950468698186) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 141298385141798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554908754100) (lf 9224065669270903930894) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 113811198828687) (lf 981877088682983464) (lf 107756703334436) (lf 113811198828687)) (node (lf 135802102669463) (lf 7600896323561772761134) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 630578717038575624) (lf 1744981) (lf 1744981)) (node (lf 69827243728991) (lf 1107963581578461198) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 84628054252200188107210760) (lf 1080966176089964602) (lf 945847188595556390) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9371909873022863589454) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 8707754990291166740488) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326247) (lf 7382384660) (lf 3326247) (lf 3326247))) (node (node (lf 855771900802187414) (lf 6420241635954756255760) (lf 1107994367903711282) (lf 855771900802187414)) (node (lf 117111747289221) (lf 1157562552718147598) (lf 117111747289221) (lf 117111747289221)) (node (lf 1966280) (lf 945832893065019404) (lf 1966280) (lf 1966280)) (node (lf 3514795) (lf 747680008897871894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900803498022609028) (lf 1134996726496591896) (lf 891797393312727066) (lf 900803498022609028)) (node (lf 3288719401) (lf 8043591150937750011934) (lf 1126034055449444462) (lf 3288719401)) (node (lf 1062963875027648652) (lf 129753177489458) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 135805928128694) (lf 7748380186566983991310) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 97316511015049) (lf 1135001675037114412) (lf 909835981346619428) (lf 97316511015049)) (node (lf 3825639449) (lf 9371765743541136310324) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 74769206771720) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 747682203089190932) (lf 1056881) (lf 1056881))) (node (node (lf 6107160603) (lf 963882481382768716) (lf 129749620244522) (lf 6107160603)) (node (lf 8523341855) (lf 1144052852273938552) (lf 8523341855) (lf 8523341855)) (node (lf 120410617757850) (lf 639588120282644492) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506487) (lf 1098987168514752532) (lf 3506487) (lf 3506487))) (node (node (lf 3557138469) (lf 6862891440528599253016) (lf 134148204118066) (lf 3557138469)) (node (lf 117661167575234) (lf 141303082745876) (lf 117661167575234) (lf 117661167575234)) (node (lf 8389501005) (lf 9002893890470824935436) (lf 8389501005) (lf 8389501005)) (node (lf 3252619) (lf 1062931982679687190) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1207006484530167821) (lf 89620667629596) (lf 7748524308352129875994) (lf 1207006484530167821)) (node (lf 11879653521) (lf 9371873817837565493278) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 1157562556342026308) (lf 1712209) (lf 1712209)) (node (lf 140204713140443) (lf 891790796242960398) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 417815) (lf 819754099167117364) (lf 134148204118052) (lf 417815)) (node (lf 67624059232283) (lf 9371900852629469298742) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441649815) (lf 693629112761401352) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293453) (lf 108856349065236) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 116559172272212) (lf 1126008766681628714) (lf 15944730714125)) (node (lf 499745) (lf 675616918576742412) (lf 499745) (lf 499745)) (node (lf 8523604059) (lf 675616913275142156) (lf 8523604059) (lf 8523604059)) (node (lf 3211591) (lf 137447141654548) (lf 3211591) (lf 3211591))) (node (node (lf 11879653543) (lf 6862900449926877265948) (lf 9224281871739832057924) (lf 11879653543)) (node (lf 14027399365) (lf 141297579343898) (lf 14027399365) (lf 14027399365)) (node (lf 62129856700463) (lf 78067741655054) (lf 62129856700463) (lf 62129856700463)) (node (lf 3416479) (lf 7748542320551616135190) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7527046280383705464964) (lf 981874339568369694) (lf 1125984577426145306) (lf 7527046280383705464964)) (node (lf 16376070325) (lf 9371765739143089799212) (lf 16376070325) (lf 16376070325)) (node (lf 16174948557) (lf 1157562556744679498) (lf 16174948557) (lf 16174948557)) (node (lf 68727732084845) (lf 7748524301755060109326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 927848737836482614) (lf 7453367402570055188518) (lf 5838921751)) (node (lf 1548349) (lf 9371927876426256826426) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 882780298319052808) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 1107976775717404692) (lf 3375389) (lf 3375389))) (node (node (lf 17044242358287) (lf 138549404860536) (lf 137447141654570) (lf 17044242358287)) (node (lf 2105521) (lf 88520215658510) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 1062926485121433612) (lf 2105553) (lf 2105553)) (node (lf 3457357) (lf 747680004066017302) (lf 3457357) (lf 3457357))) (node (node (lf 59926403964965) (lf 6862999529118679597084) (lf 9002920943954426413126) (lf 59926403964965)) (node (lf 129207314800843) (lf 111061479538724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846348531) (lf 7453160223793056235534) (lf 16846348531) (lf 16846348531)) (node (lf 810737552788455440) (lf 9224480004834669281302) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 1188989886728896521) (lf 810737553325326360) (lf 9224119719063502241818) (lf 1188989886728896521)) (node (lf 61026049777679) (lf 9372080982320913285148) (lf 9224434997425697816650) (lf 61026049777679)) (node (lf 130306155323595) (lf 141300532297770) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 882783596853886990) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354310794) (lf 783720904101576748) (lf 129749620244516) (lf 927837191354310794)) (node (lf 135801968320663) (lf 9371783754641110941742) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 7231754255613330292744) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186634616894) (lf 747680004065902612) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007063) (lf 918844286085726280) (lf 1062940778907402278) (lf 119309428007063)) (node (lf 16980091037) (lf 9372026966613175435342) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 9076743914961557405704) (lf 67626341195803) (lf 67626341195803)) (node (lf 3195179) (lf 891820483057057812) (lf 3195179) (lf 3195179))) (node (node (lf 270367) (lf 9371720687753653223440) (lf 111058056986674) (lf 270367)) (node (lf 954873085387358340) (lf 10804822036) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16107765928) (lf 1125976880844193804) (lf 16107765928) (lf 16107765928)) (node (lf 3260783) (lf 82466727870486) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9597722763) (lf 756694358065217564) (lf 84669777723418) (lf 9597722763)) (node (lf 3288702993) (lf 7527109338470707314718) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 141303619682354) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950812216) (lf 9076545759876487626766) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 114910844559501) (lf 837765199141748782) (lf 1098987168514752548) (lf 114910844559501)) (node (lf 8120639513) (lf 9371864822732938641460) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 891787497707831304) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 891797393312530452) (lf 3219847) (lf 3219847))) (node (node (lf 120407194837147) (lf 1135019267223158860) (lf 137447141163050) (lf 120407194837147)) (node (lf 17114325179) (lf 1157502079175065608) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 693631310173995020) (lf 6241869909) (lf 6241869909)) (node (lf 3473723) (lf 1062960569982205972) (lf 3473723) (lf 3473723))) (node (node (lf 161631833489447) (lf 8043492068447412797464) (lf 1126035154961088562) (lf 161631833489447)) (node (lf 40136939708425) (lf 141297310793750) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 8707754992490189996044) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424633) (lf 1125982378402398230) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112711552835723) (lf 774708756708950046) (lf 909811794506760218) (lf 112711552835723)) (node (lf 3691421747) (lf 9371927861033094037534) (lf 3691421747) (lf 3691421747)) (node (lf 5436465169) (lf 108862456578118) (lf 5436465169) (lf 5436465169)) (node (lf 139105067163835) (lf 78072707956750) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 679987) (lf 927840490224205876) (lf 91262820892710) (lf 679987)) (node (lf 67623924949019) (lf 9372080996614564446262) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164759) (lf 747672307484622856) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293455) (lf 7382269972) (lf 3293455) (lf 3293455))) (node (node (lf 51131384569883) (lf 1080981569252753494) (lf 1098989367538040874) (lf 51131384569883)) (node (lf 1564857) (lf 141296639754252) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 693631311247785996) (lf 6376054815) (lf 6376054815)) (node (lf 3342663) (lf 693636808403271702) (lf 3342663) (lf 3342663))) (node (node (lf 11879653513) (lf 7895918118056491204636) (lf 9076743947946906239044) (lf 11879653513)) (node (lf 14027399305) (lf 1157554856941944858) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 891790796242714638) (lf 1974385) (lf 1974385)) (node (lf 3539325) (lf 8707809041183276679190) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1171471) (lf 1144003926154002462) (lf 91266847391780) (lf 1171471)) (node (lf 31339772796967) (lf 9371783753541599313964) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 1157559258746617938) (lf 16174948497) (lf 16174948497)) (node (lf 114852675792889672121417788) (lf 9076689875064563744782) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118209782161559) (lf 1080963977066709046) (lf 9002893904764476096550) (lf 118209782161559)) (node (lf 8389107771) (lf 1144016568390189114) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 1125974681820938248) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 108856349114388) (lf 3490077) (lf 3490077))) (node (node (lf 52228882915343) (lf 5829873768000938803216) (lf 909834881834975282) (lf 52228882915343)) (node (lf 1630403) (lf 78073982910478) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1125976880844144652) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 891795194289356822) (lf 3424597) (lf 3424597))) (node (node (lf 90673421238059478307602444) (lf 8043618171436002656284) (lf 945864780781600838) (lf 90673421238059478307602444)) (node (lf 8634004080183119200394) (lf 17247879204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007157) (lf 693632410356760590) (lf 2007157) (lf 2007157)) (node (lf 918823943845543952) (lf 882790193923653658) (lf 918823943845543952) (lf 918823943845543952)))))))
set_option maxRecDepth 524288 in
private def p41665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29dc1ac8577269e1c641ee84368e33012c03489a7034a2b2a0e9c3590d722b7435e8adb0d762b7c3578b4f07aa0f749a78ad50f561b1c3df935503a62b5c30184f90c85074e35c8add06b22d3c9aa83d507ba1af456d934f15aa1eac3638719189a4d4c28089c5006629942c981d2a6ab0af415f8a65006627129a9c359169e0f541ee86b90d7a2b6c9a78ad50f561b1c3df8add0d5e15cc32193518bfe12d256ac3590d721af456d86af0aee1794231845d08d62b3c56a89a7086e02c4229534f848a091c5328031134d4d362b9837906e604a29a5c3590d721af456d86bb15be0e4456785b107ba2d3a937c12b06b21ae456e86bd15b61aec56f86af0aee15cc1bc836d096a05bc2ff89fb0c864d140ab87bf0b6616c43638a77159e1b9421b8069134e2b361238acb88d602ba1acd26f0d722b7435e86bb0ae61724565835909f213f456b8acd072212ba634c52718d14d26123846b0bc94a0e182868086b32b2c35e86bb24de17242e586b906f20db49418359268f27ec038817286b316a435c8add0d7a2b6c35d8adf0d5e15cc1bc83730aa20c2c34093450faa0d6415e82bf0d8a29944e287a902521794019846715994a0e35c8add0d762b7c2b985ff0c064a0a9a2c30b0aa2190c34093438f7a4d063eb87d4a67f04a44e2533d8aee0de41bb806901954b5e30184f90a92190c25092d70f791d563c5875495971af435d926f0b961ae456e8adf120a241c1b9836d06ca4cec2c385fb257e2adc302933715954cee2fa8586a66b1b3437a526f86da0dcc2be86bb24de4cd2015c02b00154ce612285e495970bb456553379926309c16e8c3ea66b1ae456e86bb15be0dcc1b6827b156e1814997cc01265e2ef2999cc2316de07d45fd533186f20db40b9532f84ce30fa948c5fb252130566118c8504363052996c04502a54cae17681528f9306340a6470d8082002a368c01f0e1a1f2436852918d761ae4335853117491c5e38b929107594ca616e8c38a64f13741dc5325808a002a991cbb901a631ea990cbb901a230ea98fc6b90af54bde97a92f6a63b09440f149f1a63a0bfc17d89f0a63b27ac1848a04a6371ad427985530add4c6627986b505660cb43129304a62f4b7c3a543b986fe0ee297fc47525fd4c5696e8168a6270d940cc5311808201da987c317261b06a40b752e18ade4b843c852d98ade4b64251530b8d6214fc32693078ade4c1c34f53098ade4ac4983d2d10f194c161ad92e10e951f863f087e30fa54c0e0d4831106720dea971c34125c52a865508536a47b0dbc1af923ca60317cc2c352ff87220f8a97ec3d70af54bbe28484b096cb0df423792ef0af60fc428483a096c72d8c5b2837a974317dc1524b9f97422e7c1bd52fb87e2113a97cc74906b54bbe23792ef0af52a8624784910bf614ea527c3f1086928ae5278085010628aa527ca4f01022a8297bc1c903c50e7e1be839ea5a74b4c1ad52f5835e078a979c37d07414bc62f88634a5df0f1c22752ed86fe002a975c2851ded4ba60208072a5cf17dc31949cd8d621ad44e652e58d9a1e62971c1c305414b8632092df8d8e1efa96ec56f0df21f5c3c752db8fae1ca296cc78f25af1f5c3be47958d961e542b74779a18212fc867472d861215342de81ff08361cb43cb8778a5ab0ab4313835b25624b4e3a392d18fc61f82967c3f10a6d4b365f88bef06f54b2e16f912ea59316842e752c78b421732962cb5d16b60dea961c251062a0812602cc05180e0dea398c1ab024e15cc1bd426f84de1bec3e08730a58317dc2c352bf862a09ca95ec31504a20dea090c1ab02414aee2d0858698133024605837aa4cf0fac93381ea824f06ac09346db8db61f2c3b452b986fa161a3e7c78b0f9d4ade04586dd0eb14ad604587110dbb1edc36e473b8fc61cea959c3e7082d1b0636e86c10e2206f21d9c37f07651a8e35885610d454ac635886a2a55f1f5c37c52ad8d6e178c955c35b0f5a1ebc3a652a98fae1ea23c0c7e30f014a9e93383eca54b1c3c0f44b1d8d7a1aec35c8b230baa2c72951c21b043e2e0a950c37706ca08a294fc5770016003c0068436a497492c1d5475d8f161d7294ec21903d94a6e01f923e8d871b0c393529987de4a5e93381eca4bb49741d552958d861c5a949c717075e4a46361875ea51f1f2c36d528d8d7a165c2cc83bb03960eac0de924b8eba1e2c38a4757a4960eaa35fc7570d7e4a2e3b483ee8ed71edc3b55289a50a314c943c59318014a162c8858f17e14a0e2588ad6a5030e040088425074149fe5f5858d18451dee3c5877aa4fb0f242cb527b843607a293cc21f038148fe008800a974b48fc5eb80cf174949de0738bbca4eb0a145e84c758b2231d2939c6bb24e30dcc1b6926f84e2185a36ac7c90da949b6058926b807e0272590c625164149a693283eea4cf1c94932c78b0edd498e21e926187de497e1d7925da4a21da292dc6b909b618ca92cc6bd0b2d02562bb857306f20dcc26e83b70772041c0848451012a002c0148128a4af086c609870f8e3e1afc38781bc80af07ec208815700ad495601f800aa4a70f740f152518f961d5a390c7b70e41493e35f870f0381493663f858918f1492e1dd8596a493086c60992478382491638f92438f961c3a920c43d075d304e10d81ec9793037c06b8c13053e2f2291fc0d101b62e7291ec1af044d) (ReplayFast.packedGroup 6 0x13f458284f3165215a43778abf13960ae43a487030d762cd418581a10d9e1abc5ac80fd01fe29840e9832f06b6062c12180a714ce00cc59f4acf8d721af459982b90d762cd43028acea4ef1abc3214abf8572068428080e302291b3e35d86b90d7a2cd4599804b0d9e272c0d18501057e2c24562927726c60de41b6816f0d721af455f897312ea1c3293bc6bd0d721b3c4e5927714c22c245628abf12e625d41bc836d001600fc020935f01c62e740bb8b78a553068c95452f18d724bc29b4c6bb095217d430a474b86b6045c3a586f18f821bc255fc6b90d7a1b3c4e5837306da004455f932f84e21ca255fc6bb0d721af459a8b330ae60dcc1b68abea4ef49dc35e86b912e61aec59a897516660dcc1b6800b002209c456286050e524cba9b1ca1d0aa2038c9a68a0f02294d863a5835aa4ef0de401f9276956f1b1455b535f82de28729adc37306da09ea55fc4b504f62c9455f8ac4a62f4c5c1ad4ad78346046405786f10f821b9239cc6cd0e711b3e9ad935901d6012c35e86b912e625d41bc836d06ca002c01f804100862b5c9898a1d14c24d7c9b181d301fe2ca42af93610d9d4d9e10e8c168d9f1aec35c86bd166a0c2c2a881a10d5e0db41b281670dee1bfc36786cb0e021f740c3867d065219149b2c2f115f54d8e35d86b90d7a2cd4185855103421abc197936302ce1bdc37f86cf0d961c043ee81870cfa1564322853b165d4d8e35c86bd06da0d949b047338fc61cca9b0c12f05d62bea9afc6b90d7a1aec59a8b3306e60db42ff935d8c0a09d4562535b8ae60de41b9800d02512b5e1bc836d15ad4d661bc83730ae6049296ed2dd02cd4d5e15f863f02324d563e293538f2e1bca9a8c04700154d3e07f8126a69b0c2c0b452838c0a4a0a9a5c6bd0d7618542be85caa68f15bc05586c90f254cfe998878c8dcf1bc43e087908d931b2437347898d9a1e2299ec7a726631f8c38046078d761ae46438b370c0e2c9a954c119141e05a23dac7cb0f6949d635c9274a53f1ae431a527780824c4a93ac4e10c652d3e35d85830c2d2c3e35e86bb0d722c3c5a78b34a4df1aec35c8b370c4a2caa60cc56f0c864b7c3c84b4f8b6a2a32587c6bd0d722c3a588cc4324ea3062587c5b10b7a2a2a586c6bd0aee15cc1f18596957f181493b49af8d7a1ae458786bb162616ac4d78c3917f61ae45848abf04ce2eda584c37306da09c2572c3dd07392b7635e81dd0b312b6e36686ea95070ddc35c89af0d762c4c35e8b0f06da083c54185b326652b660e58a768e531aec2b986170c3a17d425741ff848216cc18481ff0bca4aa43944ad7808205ba56ac35b0e961b1c3df8642959f1abc55bc7bd0c852a8e2bb837906ee00c40654a778d7a16624d7c9af134f1aec35e89a70ba1299635e86bb0c2e15f42e44a0f8df21f5c37749af8d722c4435d8b13135e18144fd8abe935f1aec35e85d1009616a435c8b0f0d5e15dc1bb83650b9216842d18a65141e01944d781a5048e11ac2f287b10d961ba4055807f045a114455180851611299635c86bb16261abc1b683650342154418586810fba1b2c37f816702560bc429d8ae502662c3251dc6c90f5927ee1b9836d138b17fc13d49a786ee0db4102490786ee0db410347638d7a166401985968e3b1f0c3d7876286b31b3438e41d3a4b20d6435c8add0d7a2b6c35d8adf120e2b3c2d881d315ae180c64387db8d760dcc1b687a984e218720e9c9c5070a1ae435e8adb120e2b3c23186bb15be16c42a68add0d5e0dcc1b681d30096106c3ba87770d8a1b243d487db0bca0d5434085ff0c0a09ec55b41d38d72241c56781d3002a15dc1bc8377019629944d349c583a600542b9857707c61ae435e8adb0d762b7c4838acf0b620d641bc8373176e04a425789c5021a2f2c26e8106920f27ec1ac8a3b190e241c1ac86b90d7615cc56b86150be217d46448c7914ee31341e48c5d09c612f456c4a7789362eda483c35913f628ec64381d3002a1ae448289070aee15cc1bc837307224bfc2188bb7025212bc4e285f5021a161c5e583f3264d28ee35c8add0d762b7c2b985ff0c062b5c1c884b493f7074c00a83590d721af456d86bb15be15dc2b985b315aa29dc99e89a7169e10dc025807113f649bc56b929f26a228ea94fc1d3002a1ae456e857306f20dcc280933e94771aec35c8adf0616154435e8adb08d6091c0d28add0d5e0de451d526f8d761ae456f830b0aa21af456d846b048e069456e86af06f2180c27c8a3b8c861ef43df86c50d8e1be4372879102ce02ac2b7812b02fe01fc9898a3a969f1ae435e8adb0d762b7c2d98a7715aa074c00a8add0d5e15cc1bc837306da0e141c88ad70c0613e42a486430f7a1b143be84a302522714072934694cb1ae435e8adb0d762b7c2d8835916de013c99889fa8e33012400541d386b21ae456e86bd15b61aec56f8905120e15dc0e985b30b6229dc5678ad514ca4d2c21884370086012c0348071134e27ec0d282470aa20c2c38c86e30d8a1be40b3816924de14044e2929f26992b5635c8add0ae60de41b982bf26aa4cfa565c05f0015299635c8add15ae13e435d8adf0c061af456d81d30b622b3c2d98a7706b21abc1bb836d0c861efc36386e514ca4cf44d382470e32083a532c6b915ba2b5c27c86bb15be180c35786430f7e1b1c37286bd15b6074c2d88acf0b66)) (q (ReplayFast.packedGroup 6 0x286c503813913d10e4e1c98a4d02622bda365c37f0b0d18be31786cb05be0b8460e46cb98560b6c62246c782722f8a362c6cd0e1518be5e98be305ba2f5a053c6bd0d7626bc2e88b0f014d128695585e4872704cc0978a5e814f1ae41bb836d16de082c053898b00a6267a053c04f00a227ca052c6bd0d720de41b686cf014a05cc50e40a58d9e1ae435e857706f20ddc1b9836d06ca0294075839301961cc44d889cb014e26bc0278b3f021a2d52054c5d1161e2dba053c6b90d7a2ccc1b683730d762cd4054935d0aee1b3c05384350b521ae435e8b3306ee0d941b68373014a03ac1c9873113960afc28086bb166a1abc9a240a98aee1b3c0538433086a16a435c86bd16660ddc1b2836d06e6029407583930e62272c15f850106f2032c4d886bb166a0c2c2a881a10d5e15cc2ff93690d021f54362878f0f7a18fc30f84e7165213042618b6d169a02a42b74393814e1aec35c86bd166a1b3c59986af0aee299c4e58501057e1b1c2ff8393150610d42d493448727068435d86b90d7a2cd42a8830b002a0e4c59284a10c5e059c367837706da014c545820b0d9e10144d346c78d761ae435e8b350aa20c2c00a8393164a128453389cb1666140415f856901c64d6c562462f8d721af400a8393164a299c4e586bb166a154418584a11666140415f856901c62b141b9836d138a1be436287bd0d721af453389cb1666140415f92768ad3068431744a1814e029407586bd0d7215cc1bc837306ca04ac0cb8a61025e04c457d8b2f0a7619a43a44393814e029407586bb0d721af459a830b0aa22ccc357857306f20dcc1b2860309f20e4c095819714c204c4597853b0a6e1914241867d0fb21b1c3bf84a101ca1b2a1c9c6b90d7a2ccc35d8b35014a03ac18585510ae60de41b989fa814f029407586bb0d721af459a830b0aa22ccc2b9837906e60e4c09580a7002a15a459289fb8d9625d627c81a1057e0394317c119141e05922b4c0a707261af435c8569165e14bc0248573095e1af435c897312ea003c005414581062e42053c6bd0d7205140538b24828b1ae435e8b3306ee0d941b68373014a03ac39889cb057e140435d8b350d5e180c55b8144814f1ae435e8393009225cc4ba800b0d721af41bb836506da0dcc05280eb0e62272c2bb83790d9e032c4d883930ad22cbc297862f160a006459f804f1506029c5a28593169118be2b98395095d15a62888393009205540a885690c5d1df610285ca8c5f0db41b282ec8ad3144405280eb0d761ae435e857306f20dcc1b285a50cd617dc2fd82a509ce074c59480f10d950e4e05280eb0d7a1aec35c837906e60d940cb8a6107262cbc0988a67139603b40e9856917c616945d0866a8ad31aec35c86bd166a0db41b286450c964d921c9c0a501d61ae435e857306f20dcc36583930d721af41b280a501d60de40cb8a610d7615cc07780ed1652074c2b489fb164a122429c84e70b4a18bc33645698d721af41c9877d0ad22c944fdc0e517390e4e35c86bd06ca02940758379032e29841b6817b025e2bec4fd8b2514ce272c07283930c8a0bc2533c0a501d64d624fdc6b90d7a0d9405280eb06f2065c530812f15f61df42b983730e9315a4365c125139515a635c86bd06ca02940758379032e29844b989750ae603bc0768b2903a612243a484e688270c2c2a8867d268618fa1c9c6bb0d721af459a830b0aa206843678b330d5e15dc1bc83770c0613e433e87d50fb21f7436286c70d961bbc3c7877f0dfe15bc251934d08262a0c1f88b1f08be116c4d88b0501962a8c017801514ce272c15e8118814f1af435c800f07260e5c5828b25014e15a23bec36d06ca169417847498c5e161a052c6bb0d721af459a830b0aa22ccc357837306da029436287d50e9216a49418681138a2b123a4c6cf0d7a1ae41bb837306da0d941078a8b0e921df496281f716bd1df63a486b90d7a1b3c1b68377041e2a2c0fc81fb17d51d2635c86bd014a1b143ea86bb166a0c2c2a88b330d5e4a0c34089fb158915a635c86bd0aee0ddc1bc86cf019626c42b9837302522d0c00c89ca828b1ae435e857706ee0de436780cb13621f543be86f90d762cd4185855103422ccc357860309f21a042d480a7269a128c0278385086e2a0a053c6bd0d7215cc1bc837301ca04a44e540a58d721af459987bd014a2b1405389cb0a020afc3578748814f15cc1bc8373024a1b3c35c86bd0aee0de41bb80a71362032c016802f0b3d029e35c86bd1666029c59480a5158a15a45ac82bd028a299a5acc6b90d7a029456280a716521ae435e86af0f7a2ccc279874986e60db413d85ff0c8505161bc83730ae604a400a86b90d7a2ccc279878f0dc61aec59a8551034225cc4ba86af0066009c58284690ade4c6c056855f165e01fc5309313028a002a053c6b90d7a1d2435d8b350616068459986af01fa03fc53081d305660cbc1ad86b90d7a0294562857306f20dcc09480a70ad226c4567c02d0b3d15a636786bd0d72090c11f8a6725862a2a053c6bd0d7200bc01989b10486299a052c7490e061bbc35d86b90d7a2cd418581a10d9e2ccc357857706f20ddc15c8abf13962b3c2b484f309fa2ca4582935901fa03fc53081d3065e0d6c0c5807f018e26c405386bd0d7215cc1b9835104860294533818b0066298407e8126814f1ae435e8b33159e) (q (ReplayFast.packedGroup 6 0x4ce23dfc253018d1eb62ed83eb0f5749943d141e7850e0b740e0924503cd1ea623f825b01911e2618f868e8e0311b497d435583121c043f186e10dee02ac1aa81668ecb11d42bd45e38d6e178a3b1c1ab01fa066a38dc47d018d1c5e309868c82e706a40b9470b861619fa379d3310dd91bae0078ae48dd303fc162805a8dcf1414237857a8d9b0e1c230841a8d5f15bc99f818a8a53061c29487890e15181e0d08307009a05a22f2c6b30a92183c340451984d209b478743a1857e140413dc56f0dce0452053c04307f9016e28381248047008c35c86bb014e016c01f85e4814f029c00683a08047029c01186bb0d720ddc1b682050d9a2a346008b7303ea309a053c05b00fe1aec35c80a50d7a1abc1bc85770ae60ddc1b9836d045e09ec303803f008a011c0b88a1f03421bac06589b3048e11ac05385a926921ec43cb86e9015a00a40278b130a3204a44e7801901ca2c1c97f8b26814f15dc1bb836d041610d405346eb87ba165a28cc05b04f6181c01f8b5500462ef435d86b9008a0db41bc8171143e08bc59b85770ae60ddc1b980cb02522d0c4d989cf002e0064027804d14d22c1c5898a8d25fe4b0c28c427b80461aec35c8b3706f215dc2b9837706e60db4007801102e6032c13d8129143e26cc56389cf01c62ef45a1860b00322c9c1ca8b068c0f1aec35c85e592f625f4005456d8e2e06fa231c2050866174202dc05b24b20f541e483a180461aec35c83790ae60dcc1b6827b02521b3425a8ac7139e2ef40738b26845f0f2492c41458bf2496a02dc6bb0d720de42bb857306ee0dcc11780c91366016c09489cf08c62d545a180a316f1016e35d86b900b60de4117857306e604a44e783a116f22ebc3798bb880d71bac02ec7530ec9016e01186bb0d7225ec4be857300d6298c02d805d001501ae01186bb0d7225ec4be83790ae60d940cc870d00bb0044036806b096a181c546405b8d721aec2bb837706f208bc06489b3014a1af4021805b00ba113c54685d116262c8c2da81448743008c35d86b906e60db41d0446380461aec35c837906e60db40b983a184f6287c0718ac6845f1aec35c8b3724b226bc92c876307ba118c35c86bb074226cc0d28015045e1e5c37480ad015e15b43d687af0f862cdc3578ad914d200cc4e785010d9a190a2b6c04b014a1aec35c86af0aee178c2f286f30b5226c4623422f8d721aec1d089b324b21d8c00a8b370e3608bc0dc81dd14d20af40e843a1a4b20f7400a80230d761ae459b83790aee0ddc0638031005e012c53489cf057a14041d0856d164e181c5468065143e15ac181935b158d181e35c86bb1626008c05286bd03de16d42e886068adb008c2b984b487431aec35c8b370a02012c011857300d2019c5468a1f060e0e842b5c0e50a964aa2231c01500461aec35c8b37014a0de42bb857306ee15b42b5846b08c626cc58980c7006200bc0348067009629a44e78a8d143e0af418392a901ca0e823b1c0a50d761ae4122824714d200c44d946f38d761ae42bb844308a62c8a117c57706ee0d9411746cd80461aec35c8b370ae60dcc1b6827b096a1466563860b164d0e8625a8b26845f114c11786bb0d722c8c0528ab30bae1aec35c8b23156602145c9416f8f6202a63cb86e88053091c23580aa804717fc35d86b9166e1af4357837906da02a492c802302e6287c01489cf057e140432187bf0f821b943d5816f154616620b7c1a1002a029435d86b90d5e0ddc1b689b3048e11ac0b740298ec602a2011c0a924b2008c56e80150d761ae459b897b12fa0294357837706ca012c01489cf005e00cc4d98a69034a091c23582bd015e1ba40058797007e1c6c3d8822703a2178c9518ab28053012c05480150bfe1aec35c8b37014a1abc0d182bf0a02190c3df87c10dca00a456689b2805302a492c86bd00621662011c0a9002a17fc35d86b9166e029435e86af06f20db40068173143e06840148b070b3e119c27e80270046273c4d982bf048e190c3df87c10dca1eac0579349009a16a44838a8c80531aec35c836d06f200340b98a1f034200542ff8b37014a1abc1bb8029004a273c4d982bf0a02091c23586430f7e1f0437287ab02df02bc9a4804d0b52083c54640a986e60db499786bb0d722cdc1bc83730ae604a44e78501057e17fc35786430f8a1e5c37981a30d9a03ac08b92590f7e1f043c887bd0fae1dd42bb837706da0e149b487db07420e44589816f02e6032c50f89b3157e005c0278ac714d24b0c054416f814a118c35d86b912f625f4357837906da012c386816f143e153c2b7841707ca14dc59885190a3a2f721d0c6bb0d7225f492c87db0d5e17fc1bc83730ae604a44e78b370d9a03ac3a4836d164e0e840728a1f02e601743d447db872a1f6a366d2590d9a0f24394cb090e511b3692c86bb0d720de41b985730252273c2bb83e326d215cc27286b90d9a27a62f886328d9b1aec35c837306ca1b324e5c541256526c620a8437162526be15e82bf14d200cc4e746cd854a1b324d3c1e314ed1b363668ade9317137408240a98d7a1aec05489ae8f531aec1b9836d1316002c1cb87a893170dcc1b68271169d1f561bf800f07960e72366c6bb0d7249bc3668b2a8e93068c15f8501022a4d5432147318aa20c2c34081650dff1f7437cc7970dfd1b3e2f885868d9b03c45e843938726) (ReplayFast.packedGroup 6 0x49be36181e8a4b70f24599523f878a0ed2647c4050b7616b40f4871f0e4a1e6c3bd85db07ce121c24b8c7f87920e62338c3c9076919be338857d0cdd31a625b8bdc969b16345a64c63808a29340c6809908e6113262bc21d03d13156007839e989f125c623c01125e50e9e21e83a6988b0a340e04c278b1a162c5a24b198a22148c58c4c1d8e120d6a607d2df0fc930363848740981708640e04be381be4262145d24703d10a0614582810ea12f860698d4697bb0f241db4bdb87760eb25ebc58d01be41e25e9c5030af52f4610388b897830a8c5dec2c502092ee639081e8975f08640f44ba181a63c5a5cec43f24be0faa5bcc045031a02625b9c1c9038a06445b7c2c305492db617382e906f52d6618f817296ab1ef49a0867c969f028c02a4b4d81be42825a4c4bd09823dfa5a2c0df212d2d0e25b843907712cfe022818d149a026c11180ca966f010491f4b35863a1a42599c43907692cc6020801106fa002a597c3eb077610141ce4b2d86fe1c321e5c3cb006d2cae20883ea965310fc1d74b1394761e421aac1a106a92c1619892d4812b0e0c04a405d89fe0172294c19f0a5125f60d0931492eb0cac98547e388d225f2209c6b308250e860d183a08faf1acc9a247c18d6a4d5a3d7c2c325c51e663228b128ad713ec2b547978a9625d2398c1a10e6107fe35981fe8f271acc96b478b80922c123a4c6b50e911b362a386cc8e171acc38547538d6a4a0a3a2c2c72579190e35a86428c831ad4320463d8d6a18f20b3c1a102cd05960d0816482c306840b041638342058a0b4c1a102d11a7e358869e8d431ac4350469d8d621a7231fc6b50c7d19ee359867a815f069405740ab834a02aa08cc1a30231044e0d18112822b068c08a41178346045a33ec6b30cf91a0635986808cf31acc33c467f8d6619fa2f0c6b70bc11d0e3a987428e131e5c38446d98e8a1b62369c7450da51b5e3c586d68eef1ebc3bb472f8f5e1cba395c7af0e551e0e3e087828eff1f043bf47618f821d8239ac7c10e691e1e3eb87868eeb1f5c3ba473d8fae1cf23c2c7e30f0915be3cc856e8f231e4c2b7478f8f2215ba3c6c78f0add1d3e3c6856e86b71d3c1ad474d8e9a0d6a483c37d253506160cf8184830f067c0c34189833e06220c1c19f030502b60d280ac8317067c0c5446788ce241a38bc6bb0e2d1e2635d87888f7f06b43df471b835a1c6a02dc1ab00b5029e1c080a68bcb0c142f24029834a00a2593c6b726912c9628492fe96470b1c98e4b21858e4afa58ec9b31639032e0d680ca818b06b406240c3835a030a064c1ad01910e761be839c818f06b4063416d835205b20b8c1a902e10ffe1c083fe8337069c0cd4197834e065a2f7c6bd0bdd0e6e1be839a89230e0c248448f8706123a1ccc37d07310ede1bf83b6876b0dfc1da44938706124a24ac38309290fee1c083fa88070e042014129835604a2091c1ab024504960d58124838b06bc0e243fd87020ff2200c38108011a4635d8690838f06bc0e341c9835e0722356c6b90d5906560d381948333069c0cc46ab8d721aaa354c6b90d511a9e35c86a68d1f1aec347468d8d761a32345c6bb0d151ea60d687a88dd70df437546e983561ba23a8c35b0ade4b943a847478e8e0d6a58fc35b0ea61d4258dc18d01352c667bf9001162f06349964b1581620262526c045149908c625e852124c108ae115836104612c4e1b683650a760bbc4fd46bf8d7e0e9a586cadd16192c461be930095a7070c2cc476f8ede32442c88c0294c72ffc2c68c848f9f17ec2c3476f95a61ae453146518ca21f3c3b74a1b95ca10f45c649fb93f6287435d86b914352c3e006870c96134ad40e046df8f161b7a583c4c5075d2b4e35c8ad31642074a569c6210c4e2b4a582c52f08052c0e5fa859118c51ee635d86b90a5a19aa3d0c7a10f711f363d087cc94c7298c58b4ae595ce2b946304b019602086410f8c2496034d9c6054afb875e2ba6928871e95cf11042218c5a95cb10fc6384adf95be31a45ee4adf8a4a14845ed4ad98a4a2bda568c6bd0d760294596864915e12b3692581c094d329dc1d747b794d21d623cec7b70f392b1e601859318a92b1601185ab01492ace5598bf4951b2a345f34abf86ee0dcc1b68365180a164c62b4ab78d2a1942559c593188d2a362c98c0e95172ffc2c98c4e9507149c1f74a818b1231fa53bc75914db1a54534c7b70f3a1772533c1f503d5298e56886231629297e52f8bc116220a246064a61831a04223e8c9b30d7a1ae457485d515d91c9e39386510e8a1f4252fcb11050e0a345e24a578d761ae45568aab0c92191c94c4a558d2a1772526c18d013d1f2e3b485dd0f371f2c3cd4a2da526070250fc4b7075d2876326864b0045286e4fd8b1b0c922c62503cc85087a31724fdc6bb0d722b9c576864715d51b1e53685d314d50de61bb807f06ca08b41f2836d05e214ec3638379152e2b9c10e89ac86f30f9429d837900fe4c4c22089ad148a021c54c46c787ca14ec1bc807f26261aec35c89a3043a11044d88aad15562a9432486c693e710440fc89cfa54e07aa4d9c5d90bae02924d6cbe10a4e323a4d1cbe105c2323a4c9c9a3135a021c4c949b18d7a1ae452b8a550baa28b24d7c42f0b9126ae5818a810b662c0237aca2b1355017608c83c300ba1bd24bec019047e013456b49078d6e)))) (q (q (ReplayFast.packedGroup 6 0x2ab660f8bf503ea2da2552d25d07d52a36220843d171529be580928c94af087410d8b8086f31af42cc859726fa15dc22683790da649b41ee8a57254629bc5594a578d7a165c2cc837914371b4c1ee8a8c8da70ddc1b981e286f3007c35e857726fa113435d8b0d085e17242d08a8706f2307c5c58c6515ce087452b43798aee113421e814982920df40d78b3682930db41b2853b05e227ec6158379172d007e35e85990396165c1dd857726fa11341bb836d18b630840a48205143626cc10e8b8d24da49ac5a580a1003e0eac369875e94370db49be8377029208140f78c2118b61af42cb83bb0aee11345378c11161a2a1c50d83ab15d207a2543c1af120d29be35e859906ee0dcc0dc928d03c649b450d4149a6fa2fe46108c5b0d7a165c2bb844d0d7615cc2e885cb0afe168463b86c703ea2dac2178b0d07c63044936800d0436286c0a446c78d7a1ae436349af8d7a1aec2c089af0efb1af435d837706da16043be441b8eea106a0a4c6bb15561ae455688c506da0d943248647152e2a9417881490015118e35e86bb0aee0ddc1b684628d8f2a143638a6e950b26cc35e86b9150a1754543537f8b46010c21383fea6fb168c35e86bb06ee0db42e585c9084e08129bdc5a307fd4de61e88596a6ef093c2f75375868e06629b9c5090a060eca9b8c5fb0a62124a9b7c3bb0b354db6824936b81b646029b4c34126cf0b14151536581a63af29b1c24d01954a9610d92a48db31b643b845ad888208742d6535fa6824be29aec0db20994d5e0688f26a69b0cf4175531b896e4c2e29892a8a5fb0a346f852e388720eba96bc38326494b4e2988674a54f126477a52779fc203347a4526f8592496e2858124a0f709542f74d6b81a23c8a631c7a10e25311e0c68a610206141c2714bf381be03748204be7a5be190a5f2c47107692f4e96986a096b7096c04e4a1f88f21efa174c0df01a63ba2154c1f900a901f62c6858b265e162403e82e90b1a0aa450f85ad087a11045f98bf5217e12a49858bf517e62f4c9ae931a969349bc3b84a1f85521634174807d0422086c10e8b5b0b1217ec50f81f916922f9421e8be697cb0f941f592670ed249445f28be7160e311c2548f8918c64bf2623c5fb092212dc9204be7835e17ec1c190bf0952161c249865d0c292f962fd8e2b0952124c29892e2969341f4840843d09520fac2488769096e2d2250fc5fb17ca06bc5e9843d07d61da49288be7120e35ec2548a1f09212f9e6958e2b002212a41d583bb073d2f9670c8be717ca35ac840890709524c2a5adc589080a104483d81af188e241c2fd8b5b16ba35ec25492d70731311e6958c471c5541ee6b58c4721012fbe1f585b50bb52f4e71089071ae101f62c682a920f601f42c585ad17de2fc421c8bd280fb41ec174858d055208742c58bef17e2387c03e8bd3a5ca0ed203ec44917e22fbc9a68bd300f941ee154925b20f616a410881c507924a9c338507b85d21634154858b24ee41ec10d85ad08724c9c7be80cd1da949de2c482e90b1a0aa493b9356a6bb1dc40fc926ea6af2f9c5f29081079219c42549356a4ef086c92dd25b0b590ba62c682e9213a16ee0688eda8b5b49dc2d685bb0bb607a49adc6c30f4931561ee8c54a6b3137499383b708de01f29abd2fb08da0e62971cdff05b6387203ed2e3076d01e603e800100f14d365f78bf125f717ec97d8490a63717ec96b931aa69319b41a286aca68b19d433583130d214d0e006803aa67f0c643485313a62601d299cc3cd07692cbe21f8b2e855316342c58589055217ec85790d70952124c2989007019e3b7a997d09701a23b5298ec0d11dc14bf685180db20114b5e248850525f90aa62c692d6854f0aa41af82a6965f2cbc1d5531b89260e6498ac511080a0fb2989c31b040d4c2e001839f25e60f6c3b252ff89520e7a97dc4cf0af54b961e692e387a215ea294c5590a51311e2548c46a5af0ba486552d589524bca962c287199d4af61e492b380220e72955c4a909214aa62fd849485d3162c1744d55816601ca5a2c1db03890ba62c682e916892d360ed8293038d2c660b5814a8ef71dec1498129020a063422842e99aaa2c645a682e9191f10f41f587691693494492042e985d216345a68c8f17c52c666aa82e90b1a2d3464784b7097a13045a480dd17ea2fcc0d783e520024aac0fc92a903d249dc39284390882499471083ed14c2293458c829304462db2954c211043a318c7104d55a5521044174858d169a323c0d783e525661c942dd81e90422087406e81af01be03646aa8ffca5570df49554d55966234ac6318d54a5670df43ae80dd24824aae6b88b3720014aa620882e90b1a2d34647837d035e12f46b880110e1a03748004c8f8b520f241da8439191e49dc10881c5254f075c94dc597250711c42f74c8f880a10441ce801101a63502634c0d301b23a72627c1d70389309e0a681a90af52f5e0698f0c8ef7071c08381db025116be36f8724890f03647d842e9984e2f5c2c68b4d043631a4647848701ba16bc38f8725248649941f583ed087210f422090011c4231140228f7f1632063452682e90136093411445af843607a42d787ad087a2f8a243c21b080a10442dd85ad03d21c7c392879b0ef6176c21e83e71ae2313c2434c8f98d212f45f14c69843631a4647925b24ef0fac3d687710b5e) (q (ReplayFast.packedGroup 6 0xe041b6836518720bb416e8145035e161c1fb83f9043a2e4406b80db17962c5c5ef43f9845e0e040d7858707f20fdc21c8a85003e036c5ef8c230e5a0b7435c81ed0e3e1e6c52a8c890c6618d44d98406828b007c642822f07021aec35c837706ca08a460a8a9f117e2a74323858707ee0512542c58924e61634600472d803e1cb46454a63886a00442184a298aca0cdc9834a23866e1a823b7c58b0edd2876298814c9437274451481331445281e24485369363020c0408aa2935b16042c1866b028e19b24d1c0b1006d1df60b380290dfb1b2437e440781ae2f2a117c4070d8e08bc4d1858d17e11dbe2c48c528eaf0afc28086410eab178c51d87c28d8f007c5db80d1187115de17081ec880f1b1c2038ba5008a06e42bb837706ca1134114809d0d7a0ddc1b985990b2e00c40f146c7880e06e455f8577089e1d543ab8c1f0d8e2e0a3abc1b906ee0d94113801f0d7a1aec3be928d154e2aac62e85b315151d5655f8a8d15ca2e4a203c577089a101a396c58d180d101e20386bd0b2e286c2cc4407803e2afc2038a070e5a1634549472d880e007c55f89ad140d101e00f8a63157e1af42cb83bb161a2b741be836d06ee007c10381af06ca101c62e83ab0eb21c843b583ef150a1d5459b890703322f7c11681371361101e5868385080e1d643ab858d17e9101e1b68377003e081c35d86b90e421dac1f583ef0822101c288872d059e2874337876f150b2a140f4472d83da07ac11a8b1d03ee1cb256ec01f24fd2b46262828d0ad91d5e35e8756958f0eec1d54a8b954616c45534a57803e2a2a3beca570ef92afe5fc801f0b1a31aa558c04516352abe57a812f14312a9626e84949537149c170929880d701ac1e14a99a5be1e3a549cbf9087a2fd2545cc8903ee300a537c0490a5e1002532c5af01151f463e88a6e935f010c21283fe935b16345ff4799887e2a923becb0117251dbe00f837706e60db41b28c8b180a07dc6154755a6661d545f581f916b91d560fb81fb16bd1ca60b9814a88c71a54646443b83420c1c02992dc871f061c362856e86f3003c1ce41ff850e28b204ad29707d5007e00f83bb24b1007e35e86bb06ee0db404a801f0b9617242178204803f07fc9be89ad012a08bc0ff801f160610f41bc8bfe803f1ae42be86bd012a166400f8377045e0d9411481c30c6a0e3c9be8577089a08b40ff89af0b2e0f743b786b90c6a15dc2b984e9120e2cfc3cc438f8b4207fc6498591180d07fe04a89af0d7a165c2cc801f06ee0d9454c8a652586241c1164095803e0ddc1b28095161a08a204ad285012a164c3948c52812b2a4c94280950d7a166400f81c308c6012c9be82110d760ddc1b9836d06ca2fac5fc92cd18024bc4601838f0e4a1e8c0f481ef0b9616845ff8c050efa1a5421d80a503fe008a1c7c405003e2a2c1bf8755071e125c54d934a812b4a2400f837706ca1aec35e85c90afa166454981c315164df42b9837306da18542578095155e164c5df80cd173d2abe5e380cd1755118e9be8462955b122429a4aa396920faa532c6bb14ca0e4430e4a998d7a1aec2e8839126952a4e950801e95170ddc1b281af045127ee5518c248f7317ec3dc477d97fe300c52a8c068e4f1c9c0f642a58f9a1c8a015c2a5038d007e01585a3155e007c1bf86bd0d76161c2e484270ef9269e10f81bc80570ddc1b98a8b134e1ae435d8aaf00561684336866b152614dc0a38ae708c6010454589fb003e0dfc35e8577001a1c342e485cb00d202642288aad118a2a5646a85d3119d2a4e01585a125212a2e01585a1155e007c52fc37f035e161a015c02b15ce2afa4fdcae7151526ce1b6836502024caa015c02b2641051635d8ad10baa051454c477ba6821e32317cb2702de00a20a2c5d5156100ae573802b028a2b1a0e9d2690e4900ae322836d06ca0bb45738aaf003e1ae42bb83730c3e1a543948a9508c609cc01581c903a6297c4d98095264e137448e845114c218ba015c64506fe15dc2b9837306ca0a8c15281af038a26cc99384dd08a20edc24a803f00561dec29d49b3804619141b6836505da1ae42bb8573095a14d454989b313f6114458b862f15be2bda0a2c373155e007c94f836524ea0a840dc814515ba2f2461a4add81be03645e246298c0218a2557c01f045e4a1454a89a3003e08bc2fa8adc952b268c00f822f18a52a4e54a8a93155d2a56301860f15292b9e117801e95bb30bc06f8c4a956319245584a9787e214d2537ca970d7a1ae45378a9e9597191c20949a39346163c9434a938c0a2a4a559cc810d2a320a556c37706e60db41b292a314ae3022551cc2b0d2a30a254dc06f159529be2e98a9a935b31d45fc49a3870a1ca2369c101032d05262fc9322803f05241bb86bd0b320dcc2cb937d003e494c231401f803e4df46308149182e1b1c5c986bd0b3215dc226926d0da51b1e5728a6e82934df400f8c71184a1af42cc85970aee113435d837706da0d945ff814915ca2e4c3638b71154608140fa809d0b9601142d089ad134614ec1788a788d8f007c9be814915ca2e4c5438b0c8293007c5ff8b0d15ba4df463886bd0b2e15dc22686bb06ee0db43638205085e172454385a102911b1e35e86bb0ba22c949a583798b22323200fc6bd0b2e0eec9be8577089a1aec1bb836d003e0de410285d10d8e1014556843d1549) (ReplayFast.packedGroup 6 0x4bc0d38a5b142e04bc0d389bf035a26540ce8c1105fa4d84378835b0152307c528859514b22c7c3ef87c706d629743488b218bfe190a52eca1705fa04bc09681a70352300c52e870b0cfa18142d985ff146e2c8450d4c1f803211a408c8157015d30460d386b514b5285e0d48c11143226fc50b82bf0a0206a450b86b506d61a442ff81a713c20ca40d68989033a15e41ba86430bde1f1c50a8247163e0bec10389ee982f0d8c32a86cf0d5930460d381a913c20ca40d68989137e15e417f8a171822140415f86b303520dc40ce836b163e1f1c32185ff0c0a09d44fc4c158af20dd42f74c11847e091c4f7907b142930263c78783099129261b186aa940706b40d3898f048e291a4dec1a7035229240988a028fa3069c0d487d0936f069c0d481ab136e04c44de4c078052055c08a412d8c8a0d8c355812c980b285c0978a5a980704bc2a88a5c937f069c0d481ab137e04bc4dc4c018d6a0afc28092e0825b069c0d4812d07252fe6364874c825b0dac322868f17f62fe40d38a45035204b44ff4bff81da0ac460e818a97f7069c0d4864d0c9226ca5fcc1a70352191c3e8c7d114952fd616f852715061a543284bf195ce09e25f5c0cf01ba3b6a5efcbdf1dc2126c8584bdf8932127476a4bcb85922f262858128978f08742ed4bc5818e4d0c0644bbf80e205ca5dbc25301952eae2558278974b108c2004b9f876e11bc1dc4b97862a09c25c9c31d172309241024a6594ca07b25c6c40108da100a5c5c5a10be61a0c3394b83841222a23e4c0010f912e062be849496e315f430a4b6d8b4a4d125b5c46d0bf64aa44f6849296d3003492a4b6586520b94606818896bf0f242cd4b5d84520262563c1cb0b391d763ae8ac6969706b40d3844b01352d262c98bf69317069c0d5898a967f159419b8188966f0c2c33e4b2582ce1bf40554ac388e62b0a58ec57d062a0c642e74ad1877e2b4258dc045031a1ca2106c3d507690826104836904192c3601d80350a0a11f413c4b03848e11ac2f14b0188e2113257fc3470d592bf628284e295f30204199818a95ef11942a3878e95d70afc31f4ae78a12140c1db4ae5868a2a3238bc3190e2d2b8e023844b07fd2b7e14c81c895bb1d641d54ac5958a2b6656c84410886463256cd19f087e464a569c34b03312b263028fba958b397c72b843d1cb12b0e1268093018d2afe33286a8957b0d24356466f8cde19d42f9869095670ed454583b8955711b42284aa78d2619d254fc2cb02052a7629692a8952707740e24a8d8c621ab2545c50506e52a1622083ee95030c440a1930c94ff0d0c080819a8db711041f786db011529f6128830f04ed29ee176814a94af30b4502c59317d927ee18c868c93db140c13c49998a5a10024c2c40b07d51f6e19e8147032d1ee618d930c8edf137c2fc84908ecb038c27a81148e8b0c9415692f88e6f154402985bd02ce1bfc33f472d8572181431f46e7868a18c435446c788464dea35ec31d0b8e1a3a35dc6bb009e014c4cc46bb93da01444c246b984b6032a33bc5050a1a041a300d3010d2116e61ed859c8b6f14b42fd84928b5710bc959457b80f601d412980c88ae7076c14a81c688c73ed424c8fae803f007c9724407803e4d621fcc01f184d0dee00f92fa86ef007c5b64373803e1d921b6c01f0dcd0d9600f8b6485eb007c3a242f3803e4c0a13cc01f0af509de00f837a845f0b741708eba82930bcc1ae82f4814b09e41b382768047003408e89a2803f007c01180a50be6052406f8c3e82931624363401f804602942f9822f0b4a1ee400f924c828b189c2ee40a5845e008c2d286bb0d720db41b2866b0cda14cc17540238292008c05285ab06da0d940a2837705da05241b98483003e30e41fc822f0092160c1c0800b0d7a165c3ed840686ef0db41b282ed0292008c052801f06ee16ac64343778e5a05240118377003e19dc9948c2286ef052401180a5003e1ae41bb836d08c6321c2d9820714fd118e35c814915fe18040114149803e052461c80df06e505260a2846306da0d9417685f10e5a15cc0a48649045e007c35e837706da1dbc2dc85b714f62b8c212820a8ae716ac0a4c14508c605242f88589266d052639681490d361a641b6836508c60bb41b98483045e1af435d837715f217542e98a9d15d608a411681b900fe112c04b8a4b15a61aec57e861f0d7215cc31c8ac909ca0acc075829103161c2439b4149828a0524231c3730e5a037c53e4373828a1cb400f8373140a17d42fc846313f6321434a8c8888c7118c64849fb86e6051450285f913f61cb453e82dd0cee295a53eca851875295e1b68365028a281417683730bf227ec396801f0d760ddc1038a7d03ee295c34a8bfe940b0dcc00f814518f22a0450243738046029400f83730b5631e21b9c023028a1cb400f86b906e60db41b285f505da2b146118c39190e0b7457f82730c0a2af2540c5f115012a1634a8c42940b2acc63d49b3955e29723e8c1311409101e00f8bfb18f2313435c857306e60db45db8271095e126c1338ac287f31cb400f8bdf05be007c5ef872d0d7231e429c8ad8828b051400f8a85190a308c396837706da0d9461c82ed05ba1f44114801f150a308c3968c3905ba0db41b282ed0d761ae41fc863519121a540118aff0c0249c464343f98d7a2b4a0a2c01f150a32143968c23045e))) (q (ReplayFast.packedGroup 6 0x26ca250c14f0fa2067405485a9138a0b5c17e89bf057e06b40d3812f132a06a413a8b8b14920e4c19584a113a61ad42e085c314a6286c03c804f047e2dd43a682e10e5607f2250c6b5048e11ac25042d78fa2271435a80a904ea2e2c2ff814f035a069c0ce81a9035627fc4c489b913c2140415f8a490726159416b82fb05fe0be44f78a1913f2171c3098a0b14222f9c57b42d785ae069c0d487d113c2053c0548275171629241c9856513fe0ca44e281ab13720afc28081ad13121ad42ff85a9033a260c11f8247107a27bc4e989b30b8a19ec505934108ca15343c649838d6a067456a42d7834e06a40a780a904ea2e2c3e88a49072627fc4f08329138a06ac4dc82bf0a021ad42ff819d05ae2fec56a883d835206b44c489ff029e02a411f824713de170c4e947d1815209d45c5814f034e06a41b187d11306193441e4983829e1f4409981a7035606a409c89b513ca0afc28086b5035a25fc0548275171617fc0ce83631306276423285410c861f143ca85571079260e0d381ab035226d44f282bf0a0217fc32181a9035a069c4bf85a90f7a1f0c9a08a3b13ba279c2e08b2713c51f4605482750bfe053c2d481ad035226dc4de8501057e263c4c189d513ae27f432187bd0f864d0451d8b27140217043e889dd8a8619e24ebc1a70352275c2ac81ad130626dc15f85010d6a06742328541183127560d381a9131e275c2ac81ad1306053c4db89bd057e140435a82750bfe067428b89d513fa119460c49d5829e145c0d381a9131e275c2ac81ad130626dc4de85010d6a09d42ff80a90b5206744ea87bd0f8a4d043ca846b140217042e287d113e21a024eac14f136e26f415f8501164209d24c7c14f136e26f415f85010d6a02a42d481ad034e06740988545131e27543e889dd0a4e147c4ef8a3f0b82291c2358b13164d277e232804f0f1a1dd420c49dd834e06b44c780a904ea2e2c2ff814f0b5206a432187c314762c9c52385c10b8601e451f8a1b00a22dd24eac14f136e26f415f8501015209d42ff85a90fad274e0d381a9142a04bc52c49c5829e274c57949b3829e069c0d489b2907b1aac1c94275829e20f41b8836b04ea053c0d381a9138a2774099813913aa18244f249dd834e06a44e98609146e04bc4fc49d3834e06a460249c5829e27145798609157127160d381a9137a1824519813113ed245616d828711dd20f606d8c3c8f63069c0d581048e87010c20046fd8e861f7a329c65325711b962fc84db092919be3118a2c8bc3091c2f046018dfe059a0a7c1a70352053c3008bd48c5b1a543154601834e06a40a7851a8a3b168c02184270801146e0688b9a841f12a4105c5f50925060637e80ae8153069c0d4814f01522e6c0688bd482ff150c325852a82fb0adc2b5415d88820874551412d857e140498240a9815206a40ae817d0272069c099836b0d22279c17f854302fe06b44bf8c1513c611ac35b812d033a0dd40c0878d268219fc2d98207143506060d481a7035606044da40a982fe06a40ae817d027206b40d3813312fe30544f1846b0d6e06ac4da812d033a17fc05489e70a860bfc33e87dd0f2a060628089e4815317fc0bf81a902ba05f409c81ad034e04cc4bf8c1513c611ac35b81ab136a0674054861313ca277415f85010a7e3062054c36b0d1e05fc0d4815d02fa04e40d681a7026625fc60a89e3048e1adc0d589b5025a06742bc837506c6275417c82b703020e4c337832b0b4a0d6c58f80a90fd21a842ea89d3045a01fc014804b086a082c4ec8051143506060d481a706d61a3c2f9883d107619542c3417f82ba05f409c81a9034e04cc41e883b06c6154c2ab851d0a3615544ef8393041e276a0bec1ad034e15e41ba817d131e05fc23585ef148d05fe2bc83750bde05744db89bd0a0206740d381a902fa275c2a2817f03020e4c2ab87950f621f1415f81ad131e291c3218589164d06060ae89b7137a069c0d4817d13ae15140ce836303021ab430f8c00841f1ab4355862d041e16942c3420f8af2113426d8c66830305f40d3815d0aaa290460a8a030aa6290c4db89bd0a020afc43381ad131e06a44eb886906d615e41b186ad0d56187c31686410f8a1b9451e83b1089a169436786910ce505fe0d3817d10ce21a409681a906d61ac43598b3907262974525417d826e0576107857906ea05742f78af082f71594511417996aa190a0aec1ab041e271c5798501057e18040d489ff035a26a40d38a45033a0dac1ba8179155e1a3c348815d02b60c1c1038a7882bb244c48a81a7148a06a419b8c170725056e0bd846b048e1d441ad815b02ba02a49a9802902ee04520bdc24702f505e61238501057e0c2c0bc817b830205fc0bd835b01524d4c60341798616154423582470a020afc3a8856f02fa05e456d802902ae0e82300c20f122624540d38a45025a06a41b586b10d662ce41c98aaf0caa1802372d353015213fc60f420f834e26fc50b812f041e140452d420f834e285c09781ad132a26fc1b8836b145e288400b82430576305452c846b14b6083c56b80af01c61b9451b92df138a190a107c1a703520dac1ba804b009a083c50d4a2f834e285c09789bf145e0afc52d4a2f942e04bc0d38a51064e0c945178a3903860dd41b1822894bb305c3484a51942e04bc0d681a7132a15e41ba8a51048e17bc52c4a51942e) (q (ReplayFast.packedGroup 6 0x532990c30d04e14c1e54592f2a60b000c1cf81af0a1616e4083859704b24c0e16181e2a5f70b1c2ce52f991b6237c1d288e2a5e327b41cf52e583f6229a5f2c3cd17ca165a970c42507394b768a4821f21c14b3610c821d222d4b26467889f0b66234a959c1af0015300e24c8c02a557086410f913899bb0b7466e52a380923fea2b6c3bf039e15b24dfc32f137d26f62ae89bc93731ac44dc52a1835e4b0294fc1af0d9d1f3e1c087ce93a716944e9439388ba0e4a1e5c00f07952e960248ba4956701245595297859209ca948c2dd221d2b8e1c08ae2a51b17cc2d08a5ea5130c3c17552878d0619aa1eac3d524a94a161c081af0b4a4c0293fc1dd038d48a62919228a4eb08341ea8c349313112c4c45273835e49c61c0935098f7112c1dc4c6b98d631ea936c683259149a61438c0aa4c3164489d525d8b223f4292cc6830b9531ee9289243075631ec0de4ba58b4a2e92559c5a5156549560ee859ca4a70a34605524d8e760b928ffc5030c6d47ee14d82250391439e23b90e6a22b1674873c2590bdd382e2f886169c13168c3674d818be21852649c5a30bdd32462919162991b14948fd4c8b8d061722644c58f2145321e2c78c858b26428a641c4050b9d320634a872698f7072c9b74c7985860a8a63bc34b0d5931d62c9908298e308742bb4c6b8bbe176a633c5a1260131960f785cc98431a0c6108b8a98c30a1c93c4c5d8b1e38aa62dc58f21b5314e16f9170989b0b2c0934c4b843a07b2621c44504f130fe2068c3d83ea273a54dc2dd253113363c084cc938b086c54d42ef86c60dac17789c49877148c88a4c39a62e18fa5dcc21b177130661448c1893130ed44c483b8986b165c2ce8259250530be9bb8598985717c430c4c298316309e36287e895c71694960498993122a2c5714c25895e1862611c2dd203d2c4e31b8b130c6530863358c1f867e1ab2521c5a5148530667b982852039305e16d82df21291f3e2d287ce982b0b6c1429248982709ac85f47398e721f1a608c29314051c761468f1a8787190438e83c2980f10b413c4c0583ee07a2601c49f1e053006224827897ff11048ff4bfb8a6614725dfc361040d2e962998400973711043d64b758d5618d25b7c341044d2d2e142927896730b7c8ab4b378c6e2c4e1a286aa8db30a2431640578822015c36c83ec960b0cf40cb4af7887e498257ac2dd03d92bce0ad8af1a6aa045a577d2df02b52bae13691b28e67095c3994ab989362ae2570d3350fbd2b6e1338d508f6707441ac87b295ab09a41338f08957f439c0fd8d80957312647844ab5a56e0eaa559c53308052abe1608270953f1b740454a79a29e414c16d918a94bb02c401a4a5b816201ca52cc2fd0ad5294e1df83aa8247141c091474b8e9600e2528c24d04ed292e1a38196949312f41d74a478a0612ba522d30d00e5290e0218a2904f211141ff4a4184aa096c03b4a3f862a081a51ec503096928e61868272946f12dc31b4a358d5a19b2015c36106de075c0154a3387be00e2518c3490c6928be19c82769453108413c4a2383922dbc0e247b98f7201da510ca0b07f1284619c8a1094370c449864a198cc20c4c3464a17971a09e250ac293153e071a508c33b0391282e2b884b4940707640e349c1956a28c407789c09387382c708843d1c1126ee4dd8a3501da270a500cdf11bde0b6c6f449ff858a04924ddc0f901e226ea4fec075063601da4fcc4b5092127de21e8e8293e30d1c0cd49df93be379c1338e6093df0f441db49e786921aaa4f2c6c50f8d278e0a5853a8407080c100827693c3034c6ed49df84d209b46ed49dd95660ffa4ecc2e11825275e1e884d7076d2756269849093a714b44ca8b6b0805272e1ea83b6938f13841db49c58a7202a24dfc1a317fd26f63588b04829f068c0a7412d834604b24dcc19f145110ee2a7843a87f301041fc405d834601724bac55712e9128619284a08e8b0be43a247e389fe1f8a1d0c6b507411f060d187c08e5711b439549b78bea4aaa2f0c2470bc10e4e11d83928ecb0adc3b2473786121cda4d1c00d13451cc63598730936b11644e5415b8a02056a4d9c551166d26a62d18ba49333140457549958b4a26623c5c3830f151c2e2a8870a8da70d0c369498f86362efa4c4c0471695260e1a586a8907b0d2c0cd46b988fe1ae23e8c33f157d1dfe28884b709291d2e16581248e6711cc063472b88de0e72340c443043e28b2334c36106de0a822f0c46b015605bc2f045e3853e0722251c249044d128617c82ad0e990e4e2eb85e2871b092c1a081c3044d0b5e1b7836904e10a4608b82910e661bb213ac41d073a11bc1ff419d8cd20bb20afc69125761a320adc2bf0c8105663788116829f140415f874a8153053c05481ad034e06740d481ab04ea17fc5c587d1138a1ad416b84a1148a271c4d48a490a020e4c2b2815b060e0c0c0af8159061629e455c8af50c26171c5778ae1071a2bdc3bf84a282b71f440d384a1148a06a40a780a904ea2e2c5248393066e27140d589c7057e14040d689a90d6a17fc0ce815b14f208fc56a415b8fa212840ce814f034e29140d689a905ae06ac4e389c50d6a0afc0d480a904ea2e2c5248393066e14040ad8af10aca17fc2d485c30b8a26cc57085510d0211943bd44a185ae1f444e280a904ea17fc0a785a9137e140415f84a10fae) (ReplayFast.packedGroup 6 0xe0c054836b06c60bb400392bb000206b44c5804106e2040c26f82a307c600dc2bc80490aea0fe42198045089e00141ba85870cbe17bc03786bb16ce26ac4c58579089e25fc0688b4087c715d40d6857903562ea41f1404193a20f7402043a986d60d8c02482ea872b2bdc5d840419356069c0d58041072a1224082439593a201041c889ab131615e41ca8b6706d60dd41b180a9279e0bac3338049089e001411680d1168225fc5a9404193562d444d5876f06e2069c1b181ab00820a8c08140419356262c2bc89d1072a2d9c1dd8371034e0dac0d58105096e12344ed851b0cce0104024800125e6101421a85bf17120ea413887590c2e1dac1f58c730b222fda5b1c5310a350e564d589d106e2069c1b583630356041408184df054606bc483839516a212344ed819d1636146a0cec36b06c606725a8c36b06c602a424985fb05d90e560d38371135606ac08284df06c6040c15181af07060dac1ca8489264a4f2a4e8c9ab034e06ac4e8810516a22d8c5b3c0d116ed2d8e000836b06c601141758bd5073d2d464d589d1034e06ac0828b6307ca2d9c0008b8f16a202a25c7c36b06c60baa5b3c07f1356262c2bc89d10356069c0828b6307ca113c21f84b7000206b401b8041000a03445a08b530146261c5ce4b6396ce2d8c02480d117612d9e000839e96c70dac1b1848927952d46503839e9677108c1ce49d193a2146a1cbc3970925276e0d792b893a3199c4d546c18d8202224e3c1cf037926ae06f80d117690bbe17781a703520dac1b18a7b05da01240a5499b8792271a4c9c271184926360fa82671141260600081a7035202a40a5853692ff06b40d3897f0146264a4bfc1ad034e266c4d5897f00a62634043899692ff06b40d381a91302021c4bf49ab834e06a40288083009e27424cdc987009e276a4c3c1ad0352266c02989868d770dc41b5837506c62cec5b383bf16c501be03781ad03522d445c786bb1355317e022814c98b3110410e8a549747035c0668ba2971331bc62c8b8918bd31be21f844318dd4f465d78c31a48a302a4edc1a7035227d404089da94f70dac1b182ed0a6a02a250ec0450131199e0d381a906d60d8c50e8a7a85e31444542405f8b424ae2004c3dd0b5500161ba836b040a017c0d681a9000a01d4004820700820bc42d080070cce161a5c4c43d08822e22333c2f10bf614dc9e741d383a607a2002c003000a0dd41b582050002199c10381a703520d8c95d8a7b05e12ff60f1859a97d3000c002858697ab122405442f18a760bc25d4c1dd0069017e02f837506d60814103842f185a03445d44b7d853e138a5a4caf7186128ae0f1859c80bf0dac1ba805f040901be0d681a700dd268610c81bc85e302a42ba81a706d615e41b182f0932314bc37ac6f50a37036c28d46f59746033c5ea406f945601bc4d08087132101be0d681a70de9017e02f836b06ea081c2138b4880bf0e140f784050af20f94219806f00be2fa45fe859316fa278e0d681a70af2113404d4667834e06a41b58363279e199c2fd82ed13c5199e0d381a90a6e14d4333814aa79f15d40d3836b0af20d8c05483f905d50bc61fc82f097fb06bc9764be98af20e141f2843300be10140d681a706ea0d8c114809903de164c5becbe917fa05745be53cd843610f455153cb85d602a202dc2cb00b54f269e08124a78f011c04f53c5838e092c0e453498b424d229e1c1d5044607129e0c5070a1612429dfc33b15bd4ef612b80caa77738d471d843d1c654ee617093b785ba3ff29dac041008614ea9d9c35f27630d7413853af8686041c0ca53ad820e065a9d5c6370d514ea632c89828fc31574324869f0fc219f2901c39d095d01ae27e801b00d602b2646d20320aa32348f95203a752480c2939056a753148c290905c8e330e0438c478d87ce15043c687870a5507460e88640a74f010c00553a586864e8e07d819a903b209440cc819103a002a1acc36f040907460e883590f8d15fe1c0857f06fa172c2e7847708654e860d782a0903b205c0f2881a903320640f2881c904b208c412800aa70b0c6c1024a518682294263ec253040921ce4398871001521a643388690015314618882ea8f7f01943df4c4980ce05c25ddcbb30b351f665f387d8976711fc9c24ba7974e31245d9849f18f92e9e5dd8ba7093a31425ddc49909362eea9cfc31704e14e7623c8432a7330c6c13b825127314e6e214839ca733094c01a5397862e05ca4e0c2c513814d3e162934ea72b0ccc0c44a2f858228ba9c9c21b03794e4629b8b8aa23b0a7c0e349c18a0e4d3a4ddc9bb138144463bc8f8a97e32fc42295013a24e40642939112987730ec88e90150a4e444261dcc3b0a4a14848094c3b9876407a9c7c3f10a754a9e80c81771f2d41ee2e2907aa2331da451dc79b14a91cfe51d873ea1ff446487c90ff093a3baa88cd119254e3bc288cc49f093644629c6c4eb09ce14141da538b832e026215ac2f905694e263128f8a856b0ad43a35387812206529c2c25b018d4e0e26b812902054e0618e868ca6fb140c50b5333a6661852983d307073d4dee237936f88e2165a9acc93f17064d462d9893aa1bf06bc86f80d11dcd4d2e23b934588ea165a9a1c11d023e4cde2ce93358b2e096497a5333863209c2995c34305452abe30b8637062e2aba994c2c10c2d4c8e0a482ed067a))))) (q (q (q (ReplayFast.packedGroup 6 0x92c11353f38a12141424853f1885e4bca9b4c1af020a4da408453ed81be3f92371c6e327da09e29f7c5911fe54fb67c5859307ae3f32371c6e31f154fae2c98fcc8dc7164c1ed8fcc8cff11942a680ab0cfe4d0437153e98432086c2f053e78b8a01a410453e581d2039c40853e38006001c2c0842107fe11cc03a52b5a56a22829f0c97712b2182c47553338b0602941649332a7bf000c0038913026221a29eece9d01b23b6a9edc50d05964cd29c4c10712ae254441688f901e24e229ecc25125e94f5e4a583a512594ebe9d78198a7ab0c4c17653d381a23b729e7c91d0bb222fa9e5c9830696137c0cb53b58b1e425a9ccc2dd1dc94df6135909ea6473b740fc8d40a63f4ee49834bdf97be42ac866849f1db54c1e8538c172019499e001800704120c3c93346ff8dfe0592978c26d1a8d4ba62d481fb08222e0a938c52724e14ad645680e9108149c61708912a4cf01d41298206a39f164c8975171a27609b477d4c039806451424e8efca233014c6cc4ab99572452a862c0d11e954256764826720813736001800725e601ec6da8dcd093e353a3ebc4fb057e180c3eb4dd184a236be18782049b230b2c001800700f601d4128802d25e935fe2c991829adf17141044d6581ce04623ecc2b90ea618143ec45c3863a170c672c255040d2bae672826715d5339678a82691ea132460039322990706bc124822898ff07d46c44c738b2643a2637cb6f119931962c98eea98bf08640e78882988732448b64c37a04e14848144a5b8006001c52d4c338dfe26ca618c007061a4c8a616cc1b1b5e0b6c6b44c1b85c20b746b04c07980e07dc6c8840b1b29301e6b7840b1ae52fde6d482db1b312fc648589410c922e245fb81fb03f242525c4cbf117124352600c60302f11be61ad86f902c92fde6bf81f71b3d2fc66e88da905ba3662517ca2f20512fb648d89190c06243a5eac851070e21325e1cbc303f607d48154bc39aca07dc6af4bb5915a014c49a4bb1809a013c4544bad8b0208242e4825504092eae0488450975315545d1c4590f192e662c991ce971f2e3c0fa915b081a451a5c7d0ad081a43125c4c1f522e12e166da85931aed2dde0d78eb11dea0a1478c4b6b88a214749414b67848e02b2090c2c902412d8e0bb92b487970414084850b07952d860c6810496a7053418882ec8c732e7c13c4055853e13840e4805513ce18e2393c44122320fba0ecc69505c2086c39341d583aa076413b4b51863e4c325a4cb4919c233941358cb696932d24686826d19752d26134826719912d1e1eb839c96830e7423689ec961b14ec24a4a8b8b264d9253ec5f514f712a45024a65870617ec95d4a578a06138a528ca1d1ff5290e2c590c8945f41b416e903a945308645324a278b1641c240cc819104a1d2448c4819944a20640f287491169289640d874911a128762c9902291ef23d447b800a942f16944c44a05800a1242490d2930379247e48f89210b0d0016002930693e7001452849ed800a4bc24f1c00526f927760028a1693a700144f649d1800a28ba4d8c00517e126ae0029398933b00146034997800a310a4c8c00513b9262e0028c00930f00145214981800a274a4bfc0051451080e00282028f6300145d546f5800a2c32379c00515151b460028b6a8d77001453e401f800a007a203c005080d0dee002837a86ef00141bb4373800a0dca1b6c00506d90d9600283648ccf001498f42f5800a0bd213cc00504f109de00282768af310742bc865f80020ffa2bcc3c50aeb10741ce451b884631fa245c79d0e42110c10e8bc703d2177c63243f9831a29841f1c10507970b1409443a986fa4a7a1bac5a125410dae324841286c7136c98542ef88461b1c000839c83d7003c93841ad887a2a0a0d4c4230b461722002cba30009069e10c889e815307d40f44005800a2e6400280d1178501be379818280ab17dc31b4041839e1b440df40058082015400293cf16c1001602a80a906d60d8c00282eb034e06a462f400580822e1403783a905de001402a80a9059e01040d6857918362fb45a381f5014607ac4ce87250dae2d3c1f38451130d01be037837487530bbc0208c3280df003c1ee806e872b07d493343758082295a1b8c6830c2d0bbe02a80a9034e06a41b5836305d60ea40a641ab814607d44cb419d98624a7202ac5110082069c0d586f505de30cc02a8371170a0dd408240558dea0bbc53d8041072a30b46198005183614445f68055002226045b082cf0cc206740fa89f3139e320c61b405580822fb42ba81ad03524ba45b081f500aa10142088c370b424bcc2e78683096101562888041035a069c1f687670ee21b54361805503d2084450e851107da1dc436181e90ece1b540d681a703562e145a789b1168e021451283cb0e02289a177c52f0a660bba1cac04114090dd625b804113162d221b8c0450ccd01064d5898b008203445d6406f835a06ac01b40419356262c020806f0f6212dc4c8800113c614441ba406f808214444d5838306e2069c1b58363035601bc0828103096e137c15181af00164ed4176839513220dd60688374872b0dac58d92730a750dd61ca8b7680df26ac5b180418dea069c0d489ab029a06ac1b8810306c6041426f82a3008a0dd4020822d038901060d381a9029a01140d58103071a06ac0d389ab035205340828b510916) (ReplayFast.packedGroup 6 0x348e344827697a750c47514a4f89f6293a3c8c4610a8e4b623bbc6b117a51b362a384f70f221ddc3664c039a26331c24f8d229573300c55c91689b873c4c78c84991e1935ee76d8f4b04d23c4a56dcd7b15b636aa6b9cd951867370c0fb8d728d3f0cdc34f41679866059aa8bc57109c9497e23b827887d3497c1f45515883a09e267dc59119f52c762cb859d04b2078a30ec6890c2a2c7430e52878be616849434579888a15e2a89c0470f62111c36355118c6a543e19f86aaaa1b011c4c04181847e06023dcc7b900e9542e16b89d099ef164c67b550988de11f404d5507888e0ffaa82c3b716820ed2273c4e7076d540e4eb8278a5c300449705501895217d41cc8397073d53363e494cd162d53fe2858278a9fb0edc5cf867704f153ee2678278a9f3144457b4adf844a2b7aa7bc0790b9e4c445a854f58f520324a79c4790b99355601f8d54a9e3040c26c8128a9df14942939158a9db033c06a8eaa8f971f2c54254eb8ae2113a02cc1dd00b12c6613b8377163153a626d94e7892253965cf8ae704f1538e2fc84db13f1538613391ab0936461a3a2c2f904ba1d14a6fc73d05c5537687f81cf17bd536e286850b0ae20e7c21954d9856203c408a549986761aea507c6ab0d5a114c22884d5130d274618689d08ecb038c1818765141e0592959c65725cd30d623682789397003c4e58c55041a140c395827887bb0f2426d83b6876317c458983b118690236021898080b307141be83dd001e1bac01c84792566023402c9498a9af0d741b48226a9ab17e424884d104f1534e20e946aa9a3054ca67c14d299b0c440b954cb95ce0e7a574cc570757110c57483aaa99311cc13c54c7a6fe109c0088b3b0e564bcca62c50904f1530e220840d07d5530616082a306ba09caa5fc4231f8952f610e8088852f0a5c31b54bb8b4a17cc52f54b995be0a641a38102a96f0a1c2b654b587be00daa59c14d1b260542a58c36906de09caa57c40b0f310f4e26b83d3076d52b64f18492a957094c06154a98172026a583cb9f0ccd1d6e29684928db32c1c262875b0f421b62a53c34b032d51ee2ae947a9ae315746b854a5a662061aa51c259058609da0c0c607009a060213dc1a30a96039413d54838c16520a3d9c0911079119e233801b0f65528616581e2a8af0e4c043833328ad527e2ab83310c46303e34f8c0f0c81059e2a8830b02cd5276072854b02c5526e1ae83690459526612680c6a92f19c44eb8996a01350c49758e9e9ad30d243544d5f84ce09ac8044c1b9abe306c6b454958b922e4c2e64b03967e4cf458154938b1a41c2a48c5912329523e2828278a91b0ce435d548b862609da9dbd3b71ff52b5e23484ff00320adc0718ad6a913013c0718c9482df2c0c0b78b66a90f324c1f885ce8ef706842a8877b0e154b6627b838725b152161ed839ea9070ae4321548186d20d7435586870bdd51fe1948188a8fb17042f7547b8c421a7aa3cc5c118aa10da5e1cbc31aba3fec0fc9004815b020411c80aca82303b4158811689f313e4a085475833e117c0419474a8ef12142a98c08a8eb158c3575473825e157c21d4db584c6125c305861d070e03a47944d93867a066a592c0fb032d1f263e4932486a30d441a78b249ae3189c34f4b6788d62d9a6b2cd711aca454c0fd8d929ae342ec6b881f9211535960fb81f51b7d293e15b8d648cb7141c13c45d188da293a1cdc4050b7a0e1c2e8839b1b69057e0af865b0d1938de71b92cd21c951c610f821b1ca551be06f80dd207151b636389a906ca2ceaa35c4a504f151a621e821b25314ef623993bca8cf036c0678ed2a8cb189c465546388de09e2a2dd44d04f150f6a1c943d0fd54bae14492eaa247448c13490f0a58b516c9628cd2a8c323144a485d5129d517e562825d279d51762c080070806251ca1d8ac4903b000c003881ca8b706bca20828d1a1d507ea0f8820a8b30be4182891aa8af4cf40c5545588fe166aa29c35f04514ed69da90a2a8a3206c00b87f4a89f38642c88e3ca89706340814ce399c6512c685544d88e2166aa25c2691a45512614394479f6212f47da54459f7a3e2c1348ff2a8870064446544185120a14678461b8912186aa1fc92308fa2002a1ec01b104d2fc64548bf1127d50ee47e88e504ba244a0bfc3e702fd33fe16f82db19fd50e600b801d0ff950de27d84ff1249296644388db108a238400e8a5899e706bc86f82dd19e54bfe00192fea86b04bc7b25433910606c444f5431850a0a1c759542f91560e94457542da85a23ec0768874a85b03bc0788864a857073c65954299096214c1d2884ea84f039c0718850a84b3cc4a11c0df1e1d50867c98f9b097a3e52a0fc8150376206a52cc81f14b22362a0ec8a300ca211aa0dc89f00ca210aa0cc2fd060e0c0c538541785b21594a0b53fb835e0b0c9fd4c79835e31e2a0bc2db05ba309e0c38c270d3d505635b82450e8d504e2af856512c9504630582b90c7d48c606f9230954707dc551540f86724d9aa06c4bf2461502e7de80d11d655026003814906762d4aa03c285117950169f58f8aa563309c95853f38b064fcaa01c3b709ae262a090ccfd212644f4785826721be06bc1538fab050a043446b81211041500616b81af276608a29ffd13d01a23c2a9fec2c527f70d1415153f98a06134c9b88196a7ef23ec1d288f0a7eb)) (q (ReplayFast.packedGroup 6 0xa8c33683230e7a04ac5e6812f26d203ac89e81af21ea504cab2869f0fce1c240c5821916a2210a39ec1af054e041416282a306ba0c8caa680eb2826309c0c3891d0e0609c439e88ed05f20b8a109c5830426124497387e48fd303e4142891105b6437a3f2c0d101be3d3231cc3b70a1a18e2122c59323bd084e0e6941325ce160c2c0864504261f943368b150212241447d869f0fce1fa4968870927fe23bc5e7954724de235c17c83370d62067c16d8b3f00fe496c15582cb247a2c7c10a8244979f505c7d54b15839a4b9c0d78645054e03ac08282c505460c8c06d8b14979b247445f821b0432550a5dec1af21be420c16d859122521a0c890820703ee229258ad413184e061c4b289790e0a13cc3c195628fcb4b9c3f28bbd02111f9610981cd25ce06bc32282a711f603d4a0981af054e241434f87e70e120cdc7cd8fab184e062c095807f04322f3445e4213839a067c97381af04fa0cbc08487e512ca03e47cd827f18824fbc0958b1511722f3ca22821311d92f3e7d58f8b03ee07c45e786450bfe2f444bd830926be19ea58acfab035e3e6c003830f25120d7c1b0833b040a23540dd8219113a37f458a92f497a33e2c7d583130d060bac7f5836103ee2f429f7c9652826061c38292df27de17fca3d8978a7df4fbc7c54c418b061604336891d04ba55ac47647e5a82606bc322869f0fca4b7ca078f9b1f563e2c620827f282e24442c8891928f713cc31f540f835e03b407c8285105e420c937956f11c53106a09869f0fce1c2419781af1f363eac7c58c27031604ac03f821904262f34ab788ba979b06bc19d94d705d5084e18682eb06be09c20e6d2e7035e191443a887f28f60a9c43283310c4e35c43f286f1188255b40e68813285a13d415894d9022e3e6c7c581cf04ce217443182c726410736973887f281e21c4a3d8c412ada21d432281af054e21941988d710fd2189c358926f10c655c40d782a710ca0ab45e68f9b1f16099458f8fab042607c40e6886110be21741659498aae321d40d782a710ca189c14290832adf099c804556d90ea06bc15388650c4e03dc7de4c4190ea191443f92e7035e51ec1538865066235c43f48627281e21c435885830006001c2c0866d10d255b4a16881324de218c17c82ad04ba310487a913d214a2c7c11981f1039a217c42e85c3294200b443c82470fdd55b6003800310d206bc15388651f7a0974431956b8c260292a3dc87f10ea157497381af0c8a03ac9b48861066a21ec31084f328f61f943c184c901be43d489e821b2371503e43f887525ce160c0d78581092e1244a07956b0cea21dc242956d054e2ef65de954caadb21d40d7810910ca189c8d6911b050a3f92a07c87f25ce160c2c0940f0cd955360d7954ca81f21f424b88750b0606bc30a887b0c061884ab6956f281e0422ab7d1bb035e44a41538ff3050a2192ab6c1af020a204c153942d1fe555ae2c18497092221d4277887f25ce000c0d780070c8a1984434832b10f61884a3d87e525be1bc427c88632ad6041440982a7285a266415f8fe5093a0452ab5c497266555a60d78447045513de27784f7124d559e2a58547109955965a8885a848b22ec4419565048a08f446785c3113d559645f82b51105558e06f84c898a3050c628546190ea21bc43584cd89e20e9422d84cd0e9d309ea098337184d4df62da85bd12e12bae5758edd26fa434a54ad46112e72a542ec85d712e555867488d37082a39ba8f4c59123d1557e1ff853689ef13dc2788950a4cf4a241878143175a080c933555d8a9a153c42c53dfa7be04cc0978876aab71adc35a896eaab31a840bd855d10e9555e1a4833b0cd955562b19456aaa70cf40a38198a8573a7ca158e9caaa306ec2eb8e3aaa9f01a463e554d86720a8aaa5c34b013d55266568cef088633b2aa3c175096e50b407c8820aa8b15c421955438aca30a434e55418aca1e425adc24f16b554fe34185f30c2954f695588c6aa77130414688faaa733abc7508e9f1d4e51a475455378b263f02a9acf830b263f129aac55b08b61acc3bd429b9de23c0c7a48f3128d23cf20adc15b0a024d5408a429585360a5413b55338b4a14b41fd55319a5607e4713552f95b609ac1348d408ca71954329507b88ee41ea51dcc4b043a28ec38f552d8bf21252154cb2b0822028c3b386d5055154ae01f80b127151c3e10c870f175d54a61258341038608a2a93c52f009229bc1fe857d088a124c4e984949ee3549c06d80d71ee1549e7dc80d5207d549614381beaa0b1a0c21a4b3b8886269c10f87110f3a176a56ec3c92a09122e22180010b462cec21183bb09162b72525c09b14960272a91c00114f92c2e866826b2139284e7538a131d652b865708eb11f96126c7f14ae195763aac24f8fc495833e247bd826b1d392aee24e84991d492a263c086ec94eb02440cd4a7194e229d417d8aba94e30c2418282ff14e129ce5398a8906022b02539c309060a29ca527c3a5010639fa137c2b70606038c1378164942712f475545e5949e2b842f24a0d860628324e4c731060603a44e48a0d856e15a2398c60f01d21cc2504ca13141215242a58a0c9413284c50485511615284e2a3854d0a9e284aa44c01929115486173866caa3f099c1368fbaaa3b53745a4551b8d624c22a8cc5c108614b6607180e511c145a642f8af90fe5) (q (ReplayFast.packedGroup 6 0x195c4b184b98c2e2b22164c961042624440e68583035e0b1416488fb0c6e238c12e82b50cae258c30b86051f760d4e879828d23750ad64888875035e001c4ae81530272410c7b2828d201d084e0e6865912c6084c25c8353285a20bc33c82c9056919e610981cd0cb2258c25c8353285a20bc2ff8a3911c6183c306d25b12a112e64b0860d042621d40e6833f0cca257431085590cb2258c2a186450cf223eca16832f056620bc34f821505ee0c1413888e2842b1acc0cf81af0cfa1f4c3ef9331163e0624119807f042a12e234fc6b3033e06bc16482cb11c62254182867d0fa61f7c9988b1f031208dc11e807f1196128c45746798cb2258c359833f033e06bc153866905420b0c30f89d104520aac162889511c6232c4178305066608dc98b89988c1b084c0e6833f0cca257432c89630a8606bc322867912c2183447d86690542274415582c511c620bc182850102f1183686f858304fa183233cd0df0426073432c89630b060d4c47d860d850a0a3431b913c86a706bc33489d1056b258430288e2842707343328583092a084c7d280df1f3d084e43a81cd067e19944ae86210cb2258c15a860d11f617fc10983528c4304ac09882eb0622214a1a9c32f0ab2150c32281870e061c149a087870e6a19f433c852b06a601f4147460d839a21d415a88fb04263dec2c88fba856b19944ae865912c6150c19f819f0b0606bc32286690542274411482ab12c2238c30b88cb0c0a0c14199869f1f31084e197827d0cca257432c89630a860cfc0cf864504260ad413f8621014a238c182860d0d3f1acc0d7867d1fda1f7c10d8b1f119608cc114462192c6150c31088e3061a0bac09580df0a5118862c182630c2d12e613b94d711950ad62c181af0c6e3e6a109c5830cca12540d782870c4107360d792e704260ad44b281cd0971188606f8f94839b18840e682b512ca0cdc34f941325ce160c2c0864501d64da4084810511960b14aa6866d12220b6c0f28187115e1c242e187e712be17543504621839a0ad44b2833704261a7ca0992e7035e191486f828711f60a9c0758105058a5534151891106ba188447182f9181a04ac097930d10a518860d782c527620a8a15ac213039a4b9c0d78645056a31041538105058a5534151832306ba29443104639a61a2112310c1050c7203aca0992890c4209c4a8e82f9181a04ac986524d8b861662606c187181a0b92310d289000e052c926812f10b6188442b5289923a188448c524da04a12f48144a51835e4b9c62082a7020a0b14151836106ba0c8c2c085832a9a19b49b482b5042607340cf86452616124452886b50c42247446a92890c261a0ca8e8207261a0be415c88b910b608d4097924d0e8d4a2697381af188251ec1534a51a5ce160c62081af054e041416285812a9a19b49e0827905460d7415a81cd123229449cd869094a34c2c4db930d10ae04bc5284feb8b263fea620cc4104252f3625e84c11f450ad610992e7035e3fac10992e70b0606bc2c0936902120414162954d054619b41ae8361056a1a0c1038bcca243247446a81e511712f3694489790c4224740f288d492f324640f288d0856b06bc9738109020a0b141518361064655349b480eb0d3e084c0e69413033e5304a8e8bcd03c625e435886211232234444c82db056925e60cf891d11aa25e444e82db0d6a0ad611b94a505692f3610992e7020a04240d794c12a3a0b14151835d0b02160caa6866d0d2218e434f8bcd148a12f4609cc1304ce09a479b4c1398263b5a5e6c105023a503a522cd7b1616099c6bd469f84264b9c0d7869f179a12f48908109148a5304a6c909d23563c4c136951d91da188447454d9a5ce084c34f8bcd224204240d78a4528f7041416282a306ba16042c1954d0cda1a449e0940fa73609e29f7c89d0c4222629cdc583020a4f04248800313f20f2c1ec939a948b4b9c109869f179a44840828109058a55340d782a306ba0d842c085830cda12f434182072512291484392fd8b1a44da522c1050b06000c00392fd213e469c0fa930b09224f0413c8a451b514bf608285830006001c0fb81f9213a35b49858491278209e4522ca45017a0f2a944c8b90c4222d2890c4bd098a3ed49858f65019e3a8a5e6c69f04264b9c0d78bcd1fd70a9c620cc27185318843128904984f25e43138900979b1a7c10992e726d2041431c8bcd17a3235431088d0979b06bc5e64bcf81a63c3a5e6d13121d6086c8c94b15835e3ec414690ea8e7b160c00181af162a041234fc96504264b9c2c18003035e1cf434f810527822c56285850d023a4ccc4a8839f27b6238c30c951d112926e60d792fd1c5d1cf60d789b904564b9c0e682131372232c39e808701022514a6488048e7b259419b9413035e19147218e2f0e7a086c0758c2902f526e610992e7000e1cf49b4809f2992026239ec9650d3f06bc25cc2a711f6188c4b04213839a4b9c109869f02123ef4079821325ce1a7c0848fbd039a23ecaa384b920864c2c8d684bf0c72465a25cd2e7039a084c34f81091f7a1cf4322890511f6551c2c1812b1436211c09888fd0cc218e448191970aa212fc25c89b9235a115c3f2d3c104f11cf647d95470b06160433688ef0c72465c25f91ad2616410c0978b51108d1a7e9738213227a06bc87a81cd0b06160432282a701d64da408282c52a9a) (ReplayFast.packedGroup 6 0x1acc423812f0ef6409403e90548d834c341b3925a88c7187c0d784630d823d8406d8f8e8d830a1c7cf8f7b1f6601f47db86c108521bf62c98fae8d8316042f385c8898f160423684710b91118e0d782a7000e2194477846311ea2af423988bd0ff202640408a0088c7219419481af08c6280404386fc88c721942af800700fe54240c588f10e0a13c41d28783098d085e30f81af054e05645cf801b039a001c2c084b90932219410b8463097a2f3436088f50e6a026c04f847908fe02d4a4a8d650412228a39ac1af1bea086437ec083117a1fe41a4824d849a089a360c1af054e001c55e8473117a026410c8df488c706bc25c82a7000e3e947e7846311e20e9447a8abd08e622f404c82191bf1118e43280072a1211f423784631bf1085e4328159173e006c00180072a7613148a890b90b26470c10b839d2a1211f42378e7708c71fe404188f4842f107421491f300fa47f20acc01b0b06000c0d782170212056423183b704f24f042858637073e12e4122849b2a76131485c84f58b26470a24dc5832782511c0688a12848b160c31b93c1076e000c285839f048a3ef47c58fe51f9a284c999849b04ce2382122c5832782091406c9200848b000c285839f0b064f0425f8245219d130699986188973508425c910d097e446a25cc4c1098a441a24cc287051a511a231c15906a7143413c42b5835e5084a2486e282b307340ac83b707a22c1a0acc1cd042e188400d82d10212118c2ce859704b2056415a84f306a50ad60ac8463039a085c310801b05a204240d784b9056a508424c8f928973118c10b862100360b440848fbd1f62511c24cd3d7153a113215ac287056a2af4468821b1fdd0d4e0e581af0c4a0acc7de8fab1f363e2c7e9864105061eec99884991026209c2af83a503160d4c10c86c0893319043e293530f7606bc0ad811704ce005425c81e3058e218a0acc2171042240415f801b09ea21942af846311e216742cb8259039a1884168810904f2143c24c88f5157a22f4356845306660d7c03f92f7031600540ac870489330e947bf85911fa212aca9b4463839a085c310801b05a20424001864505ca1bf432b866504f213b4284948508c6208448088f9120623bc15f82ff0a923002231c5830c2a06bca10873d0e761cd42318499050e3f3239ecfbb050e3fca37ec01b042e0b44310810905ca1bf239dc957271218949f546fd835e50843719447050e1bf447e47359fca0a1c7da46fd800609e4284948511f21214a9a469f835e001c114822b049a026a310c5830c6d12e62af933101b6061a1a9caf9157a206a172d3f304f10b46aa3942d1025085e00d81cd035e0d1410b836f05860b04162810504f208a416893f30b390b462c181af0b72167428483e10c320b4457088e111262b04a8f942a85a306bc15e82d117be43fc55c821b1806073c42e80ef10290b4643880ef10590af643080ef1035085e0e68345035e0a84082821384f202b6286934280d74f6c2ce401b8b06084c082801b04f24f0439e401b839a084c08481af068a041416282a312c2187c056801b03a201ac97a41d18b3a11ec2cc406b86d2232c43a8003000e1604a51825704a2257c4028099115e4d2c04089370b9a01dc2da80511a69006e22b827d035e001c108822b2a5208a4126807f2a12026c44a8233100a249c21c82bd00d613f400d8a2d03a1060e10b81af05a102b60e681af042604241a28353119602b40c18215042e0b4625c8e2e842f06bc10c821d21e1085634f90de8307001c39a40ad839a084c0848345035e041416282a306a6232c4b080eb10ea160c32280ad05a224440c1812b025e214c5a88963273e2abc10a4183a1be0ccc0c188e304e20c5c05282f70632214c2ff82e512c61bf44d9418386661ad40cf82b905f20b943a0873b0e121d1c10b818285a325842c186592a16258c30b821591c6181456a9090815b21d40e6821302120d1408282c506a6232c19989610c8a02b448886590cca542c4b1895d11c6150c18286050ab2188415c8214815b005422b89610d6a21d40cf82cf06520b6c16881e5115e2e5c47182b90f0e09dc11980c10e9a201436480ac8f0f238c4b08583000e0c7418d89630c2e052c3028d5f1d910d4e0d7835304510b2611588ca842707342c182c904261a949d086368e6b02e404c469fa556390a25cc21b1cbd0d4e0608003035e001c115824b2a1200e2109c21312c10ad686f82871f55084e0d782a711f60b24109891110ea073400384b906a6195c4ae8153056a04e460c4353835e0a9c47d89110b06258c34f88e30c2e097430283528d3f258c43a81af054e23ec076882f1222160c003926f273e254430a814b10a6180c0978c19208112e61648213122221d40e680070d3e195c39a84b9273e052ca1a88528973258c2c184b911c51cd60d782a711f6244443a800704ba238c9cf814b10a604bc33c469f835e0a9c47d891110ea001c4ae8153056a04e433ccf61050e3dca164c87504262444194819f06be0dbc1558961059220bc33c88e3058e225439a869f05f60bfc457924d12c51cd60d782370452232a34fc5010d6a2c7c3e38b21014919e6164882f12c21ad41b7835f10ea084c4888329035e0be433c82a70586187c44a8229119608dc096467984c60b244178961042624440e6858311f650b431b825d056a)))) (q (q (ReplayFast.packedGroup 6 0x1d5663b801a8e9f04f4339474d916616c445b4741859607422a9c581000e0ffc2a988a71156227ca1780851cfe39e4723807d1ce9154e001839d0b02001c1ff85831aca154c48f83a51265154e0288c070aa51cee40287f310021ff439ac3a51ac90ad607882b48dff1d5432145bd91e624ec48585bd11b91b1600393a90cae0542231c84708c6240a360c8eb11ba228439b88448d5f23d44a4890d11be16f635b856f864a1d122a9cdcf097a372228ac28317f1144e8cb84bf2359118e4d985510dfd0e3e4248845108e50a412e9196866706bc003824b03c652a41134217849608a20e6c1af1bde37b410d8dfa82b3056443080850fdd061623a83fe82b3021c04187f482ab000c23f847b0071006e0aa8159039a160c1c78333030a055410b8159173e15c400d81af054e0b440e882cb024e0054019802d08c603e447887f90b2e11c452788f488c7118c432887b10d60acc2cb845708e221bc266c3a507850cce0aa8159066607320c2c15502b207340c2833384ea0d24199418582b207340d78185069212ee113824b03a106160c28155042e06bc25d82a71f7a13bc45e8261117d12ee0aa8159039a160c1c7c6a5071d06160aa821702b207342c1833f0976061426688d1071e13be0d78fab1f3608646fe44cd8976130e0d7822a897705640e6833f02aa09d4199c583035e1ab411486690c6d09d6003809908e6027a0c2c1af0456006c0c281590b02001c0e68665171a19645cf845704ea4d2c27986b50aa624fc43688c30a86067c19984550d5e021c499427582b207342c1833f02aa085c2028275071f18dc9d0834f8586074213ac0031f161b8c1ce93ea830b0734332833f0cb2085c0ac84570036001c43b896912d6067c2af86b509e609d449c854d0ade1e3c36292df0e5a239418682eb025605340c38185273e0ccc197807f058248f445e42758036073433288770abe056419f846d08ee1a7c1a74155842e05645cf857108ae006c0e685830b0219140758109020a0d141628155092a0e3c339827526421acc30b84bb10ee25a4472819f0abe13cc39687c50f2a15242588952897715c422b85430976133427984ef098513360cf85430aa61acc3c7947725be130c39684b111c1130e2588956897721ec43184f3060a1cb43028b54871f0d14322865926f60e3a1cdc5450a8221321c7d34b000e054c2c08b8d08ae000c34f809f073611fc23d85c300ee0e3c43b89471252201c49c88b1074a020c0288d32871f001c04f84bb071e21ec436886b10de1fbc35a8541034a13321c7c463071e1ad448c93d702722f621cdc4bb000e054c2c08b8d08ae0e6c23e84c309e625a443d891911a2252c49e896f02720f9c2eb905e8987556c0038153069e001c04f838f10da21bc43c87ef10c20f9c2eb80851d090e6eaad8007013e12ec0a98463069e0e3c436886b10de21e4430854107ce175c63684cc871f067c1cd890d126604e41948541071d0e6e0cf839b117e230c09c878c88c713cc278892c8737067c19980870d5e270c28a85131d010d3e43b894712ce515c46642758ae2115c2c185810ce625ac4bb93210aa61ad4279861704ea11b423b869f0d8109d643e819f127e1504a3b84b112b105560e68109035e0d1408282c5054603ac10b815908ae006c00385810c8a195c332846304ea130c39a834f02aa052c29b83ff2ad24f8c238846f08e6131c104955b073621f448d893f28e622da1cdc1551412000c2de855f10e221b443587ef10be013c1cd45bd834215bc3bd86c5259245a42de93508e6b130c2b8845706e611b423b84790d3e12ecaad86c10e6a21c43f78549034a518239ac19f0e821cd44aa873b12911d0649288c112461ff42a4833328e91cd60cf87351192231439dc54909991cd60cf833328ae250c400854901021aba360c87d129a25c4a2b88d2869f130c0848105058a115c1a7887d12b221644bb893f033e157c2a3939f0d6a1e3c47592df09f10d3e2618109020a0b14257834f0abe12ec43d883b10da11c49cf887910c616c43ec434f8212041416280eb08ae001c2c0834f025614dc9bd83fe86af11bc2cb434f8b06185400180070b020d3c9cf92bf0296173c03d8bc310810d3e257834f033e0d5c43d887110c61cb43018b54898713cc27789568977157c2ad886e869f1acc257856f0f1e1e5436292df0fba0d3c43d872d10c50d3e0c3834f06522fb433e44af8a92153449a42758ae2160c00382750a6e052c55784b084eb15c400180070b0209d42574463839a199432b8109035e0d1408282c5054603ac10b815900361914241930b153a1dbc23184bb098620ec42c819f0abe215c35a845709921e043a7854d26962132261c5830006001c55783cb02da282c05e842b0f7112ee001800709e613c442b892d08fa11d43dc816c88c703ac5cf845708c612ec2af812f0652061c381870526821e0c26484f309e225dc49689b3079617fc1ec8a0a8977068422b887b10fa1ad427985511812156c437846d08e211cc22a886d10f21fbc03f85b1009e18ba231c1a110ce246448d855f0d6a13cc2a88c08842f07340d7861f042e04249fe8104842f187c0ac8b9f08ae006c0e68583035e0a9c10b848326162a7495484910cae199423182d1098a130c25d86c10e6a2c5481b886511de04bc42347358c8a0a24432890311de) (q (ReplayFast.packedGroup 6 0x282e474884511d629c4470854b18011f1e155885112b2255c2a8860502f116c69f294271059061605f818506de17bc2cc456b8a1216720c2c35f00360b0c083818514ea0ee4001836706de081c003801b017e0b1c0c2856b00f60b0c08385830c6e0d7c13c93ad03364c2c55980b1086252141ed87b10b621cd4575858d0d891e36a8f8ea28d8b06bc56086c520f254ec84e46c5958206bc52286c52a763b3a39ac1af11c6235c24c84b88d8b06bc5858ac104d654ec84045b1824216c485280df219d16c62d8858d15d516c61dc88a125f207dc904456b86de07840654553876e160c31b8787152a293a0c2c003058e0b0c08385830c6e0d9c1b78207017e006c00380730aa615ac39b81850f0e373c2c68d7c8ad70d7c2c185d1086e10d43568b6d0f6218622a9c00700060d9c1b7820700e60d7c05f801b0aa610d455981968aa7001c001836706de081c03985830c6e006c39b81850f0e36b406b8d5a830b160c32294a702561b1436086172a5e2b6c9788d6c817f006c2c180030ae202fc39a847708f60e745ec81850aa60d7c1b38bf70d220744a5182c7275a4c2c61245538e6a11fc001847b030a00dc2f68bd908ee0e742c0800708e20ffc05f8b9f003606bc97a85530ad6170c03b85b1163e1e34a1c87370fbe326c6518c9f1942326464b8ca703ee102c9e6456b8e6a17b423f800308f6061401b92f517b211dc2c0800708e202fc5cf801b0b0619b4335833d18a2499c03a87370b621e34a1c87df0b1a325a2a9c7350bda11fc001847b030a00dc97a8bd908ee0e742c0800708e20ffc05f85710b0a160c2a9866d0cd60ddc25a8aa08aa711fc001847b006e11dc1ce8471173e001c2e18691267e01dc17b831f0b621e3439b87c7057650e42b58a0b169223820c2c7350bda2f64001847708f60e7423f8471017e2e7c2b8801b0b0606bc003818517f2170c348807706ba0c7c39d8737045202749d181990c764c2c25685530f0e249c49b8951070e36e25fcc73508fe11c405f8bbf0035061639a847108fe02fc00d8bbf0e821cd42f68bd908fe11dc05f801b0006001c2e18685030a01dc58f418588ee11fc67287370006001c03b84710bbe2e7c2c181af04ee0d0c1a3863b013a2fe40e58787030a36346e08b3b1a752fe62b8815502512fde1b3835f0b061604336866b028e0baa5ecc5e70e692efe2c185810cda0cf45df45b18b6220aa5e6cac916a12efe2c181af000e1604336866b028e554c9a6809d06d208a25d8c5830b021aec128866d063a09da5aac35d177d20366bc8d9b03ee372a39bc80d0e6e22a2590c95f1a892c7e2c18581159205c434283110cd92c562c08c8a9593160c2c0813f027a19d255ec1af15911cd605f801b0b0618cc39a8a510f0e1d1455e8357155e2a52583c1cf15f307d49524ac9812e08aa55ec00321b22abc0c2846d08de0e742c991ea955f085c2cc4185800e02740c24a51835e0d0c9b34185973e06bc00385811d2e45d490791250432232c46283a5087e23040c292228f0f1e1c6138960949f46e486c920f1eaa264e13392f88e6b1d142c180bf0c66006c00185990d6e041ca5a81af042e1cd40cd835f06c2078a3c3cc2912ca188c47d46b7868631e210bc1af068e085a05fc01b0f0e1adc05f8ad3132616620adc2bf02b5264ea9487450e6b001c1ab809c817f1adc3c3801b069606bc05f818d05420b0c2cc45b1905e209c39a8816817f16c400d874f063e1e1c3aa834b107a0a5c13b80bf12e309442cc40bf8b62006c3a7831f06961d5441e829704ee4c2c2b88583000625c405f9311133a10ac4c9869092e316c400d896796b21d3a40cc003000e20622d8c6b704fa1e1c5cf801b035e001c2c0864512ce25c49a581d10b2e0f7c161952908de0f5c9ec83ff013a17345698a130b6616c43a68737059e1fbc6c4819d1b31284e00386570cb205424d9c8411142038c40b4737901a1cdc42047ef9d0639b42068d348b63160400383ff0b6616c43f7497192ce000c003934b00e9259e3c3874588fa165a35bc6210ea904ce45988a3108222943f988a111621adc1238325034204cc3a2484d8b021734003800300e605445e1880d109a30cc4b385231b9207dc6ba49679272244c4b385b517ed21366ca8d8f1b2e148ca1d480d909a0134406484d8fda0144426495fa64607d40fb8d4e90d71fe412e87fa8d5f20040d286ae907711544a488ff122e239c12e8ac48e9f160c2c0813f0e9d203639b87fe8e9b4df43a647df835e36246bb81cf19491cde5d880530fe519fe23a859a8b6316042e482090b6221044278d6526fa014433f45b18b0217241048bb10b6222dc4a68d6526fa19fa2d8c5810b9208240d785b100fe08ac569812b0e6e22ac042889e8b6716042e48003000e01d410487ff127624cc49f884d170616cc5d88d650cff35cc21e8dca8b6308245d8955d061619fc45988a50fbe16c45fb467f847e4df433f47ef841220243fa880d0ff61fb43f981e50b6244623efc8b310821df65d8877c8fbb1fcc00c88168fa706bc12b802d03c51f1e42094291ac91e1e3aa801b0696160c003847108fe1dec04e883d0bda0a5c3c386368f1f179c1044787800e11fc238834b0ef602749d18786852f160c14b478d912a2204448873511191e1e23f800308f600dc3c1d2f503a11dee0d7824f0451) (ReplayFast.packedGroup 6 0x1514564818503220ad422c8d55296206bc0c682a10f0e160c55980bf04f21604a6d8c270a1232843ed8c290cd532862c18581185219b222cc5830b020ddc13b86870cd90ad600d8545159206bc0048191030a06341508ab3261604ac05f8279000619140d08431086a355452d92f50b7106861dc81af0b0618dc25c878709da000c003807b18da2c2c39b808f034222d442b805312790686001800700f60ee40d784b9161613b435a82b3056a22ac420889f115222e42b081a1065a176422c854f26110ad61dc8d65194250a428682b5102132860d0830700a624cc46189410ac20cb42ec82350eed31b648088f5120a211c45188f3181b1ad42b084590875300624c8b0b9ab60a146d646f9846a1be239ec2850a2511760c88583035e061422e41fd8b0618dc0fe850e8a8b006c0c280090322160c0d7845d831a0a8431b86ac83fb1cf46008c0c801302fc13c801b0a8a20f400480fb1745002600d8545107a0d2c559812b017e09e42768185035e191408382a30c3e08ac004845d014a17fc16b82712a162e5c2f782f729020c5c2d4953f24da1ec4aa2804b148a18f43de934125b619ec45b88d3123608d40f281fc948b25dc0b3885692b3087c10e90de88bb00240528545030a002405f858316161854509831f04e100262a2818500360d2c55980bf04f2160c0018007001218641b887b10c2e1a14284843114262d6413b8a410b2d00260d78545030a006c1a5883d020e0a8c115861f01d62acc1dc930b017e09e427680090a12256422e849d128623244aa8ac50bae327c134826b1dbd12760d7822b093a252c41588c50c16039c64f8f09043a379a24ecac5148a304c6048c9f093a09a476f4c09888610f44ef8e2288bb556c47188e9103e238446f88e7057e068c2ad845d04f6211409f88e50a7e51da4acc3e10b2a14240d7822b0f520f6c4ac40098b2e4c2c0d78185017e09e428784b30006167412c81e30bde002406380368a8b4b9c2a246138b624b6440f45458a8a006c56480bf04f206142c1858114a22e8c0cd8d9306460d741b083470cda30246368ca10c2609ca650c0bf04f2142498580030aa617bc1b885c1073a12ca636c58304e230ce30c8c26981313b4286850b048a249c4a8885312ca251446581a10a96116c2b085d92a352e8e0838677268529460d7932a8a8b006c0c281af0c3e4cac3c342e58c3e29443c34185817e06141a981850596167214bd43d0fe2510c40a41858a8a006c1af93ad058616740c2854500360d7c1b3934d275a0b041b882c3033202fc13c836f0b0606bc2c082e50a124c3414b8bf70cea16e429b8ba3259e170411489c9152a327c2d88bab8b223b7a5d1c0030a12001c2c083ff0122025c01a8959939231b44018b48852f151400d835f032e0a5c3564765835e437c87f890f115a0794464475391d2207c47588e10fae21122a2c185017e30cc2a294c52a7d15160528c3318124c2c095836f06be02fc00d81af04f214243a985b90a8a22844708959157204f446c81e5045222ea2a2c1850a8a2fec05f8c091866006c13c87530b72000c28484ed261604ac00386450eca04fc3a7889300ee2eac5d1882d12ae24d44a1895303462c7a5d1c4ed174e300c44c8895112e223c5d18890912717042cc4803905a224c00b88028ecb151405f8185181230cc00d82cd04f21d4c2dc80030a1213b498581af000e19140398765031a023c15392e7142631b453987c68ecb0dbc2c083e129e9151605f8185181230cc00d82cd04f21d4c2dc8509261604ac1b3836f0b0606bc2c0817312b216c42a284330b9e284c31982a7031a1c6c39b952f1a8d151698585090b6235ec09585330a8a22544498485112d151628485b11806254441688ad10a2254c0d8854527ba03ac3b24959835e23a440f88871142238442294dd060e1e5a3a9cc33017e09e4284818506ce0dbc001820527e20dbc61980bf0036302416682790a1213b498582ab06be06bc3228753054e187c11489c918da255c926874f12b221443028412993f3d4c8db8c9b84ce435a636c1af157243fc60188151132220c073860b04363d4a601c1af29ba0f845a449c98a1206bc44388bb11c2537455c90ff04360f8460147539812166400d818d01d60d9c1b78205009630cc05f82790a1213b409581850b52000c00385c30b8a1d3c504857b002a31043a9895111c627244294c41903e20b44088731106d1d4e15581170dde4d049578753108a527447047538eca215c3a988589747156c35a8ba2986730242ce43718b060dc2604d30b030a006c00182c3058e30245fb8ac90f0e1a0c61392ef09660e74614c5c10b2d309e08385830c6e30346138835103e20b4410860b0b622dda613cc271202235c47c860b01ce3d62613c1af01e23e6c5e9944525b22112606c10712c223ec4a888e30c164f945bb4c098586160c31b835f0d59300615a890111ae23e430580e71e6e3ac42628f588e7b041c2c18637035e20bc41a881f105a208425c860b0c4a484491984bf0e792fe67e9944525f106161b780bf0bde06125d4c90111fa23cc35a8ba911e92f661dc81af097212640788fd31f163ef44c98bd2963f1ad45d44185830a0d9c1af801b163e1a445fb874f294e4eb414b93fb0b312c7e2cc8583058e186405f8b0b84f214242cb4a7581222f12538c56b04f1))) (q (ReplayFast.packedGroup 6 0x4acc2268665004600a44b088e927ae045e6098263232900a6052802912c6238c488872d05fe18143de93410cf619f42d4854d086224da014c2bf014a00a415c88db0c7a4be408b8a8909950ae6302892f129a0e9460982638a324262014c9990f761ef43c093410996132497c85670ab6516433e894c804702944178835103e209c41b882b0c0a0e9460991948013006c1c7834b0012160c0c280bf04f203a40fe8637164a2b4c30f84ed08ba008c4178835057200a499b88270006005401b80911056116c2664029906a098c03f85830a1220b430c84f90c161f0c64f86c90b0a54a42ca881b1066175c41580910fd62d9c014801500964f640b68ca68b0b142441682630b06186430388148047006c1a580090b0619140c280bf04f203a40fe8637164a008c28783e1030a02fc13c800901d203ac322801b03fa187c569834b0b0618dc59280230a1e16141318619000e16045a486390b62039c986816d16a20c4440180670ce60244aaf4639856e13b408a93530f8a190413185830c32255c44c86078b72300a2c2c2b709da0f8497a93d906d2095c98685b1022a056c37792af0aa7255c42b880b116a152c3034023856e0d2c2c1827903fa18dc5928ad30c3e03ac27680030a12167499a8015006e008c0ef8117012205b42cb827726a617bca4087c50b52190431c445d80360e3c1a580090b06061405f827901d207f431b8b250c3e03ac276845d0aa614242c288e9103e236c15f8af30c7b005400e8019110e1fdc12b92f48b0b02fc13c850900360d2c00485830c8a061407481fd0c6e2c94569861f01d613b413880a505ae0bdc18b83190bfe167400192f50b2e005401b85ef012216a431c863d0b0a1ef441b93410cf518e64b0894b125a215c9aa89768b0b18f415f8af08aa71514470445d80360e3c1a580090b06061405f827901d207f431b8b250c3e03ac24b854511d2143c40f845d035e0f840ad81e325b20da431c445d830a006c05f8279001203a40fe838f0a8a0d2c2c18637164a143c30c85b90b321dec4e4438f8036061405f827901d24b9c0feca51174503a6004801b0b0606bca53819706860d1c31d80e903fa2a741c7855308ba46b487a913d232e3ef410d84bf1195117600d80bf00122c142c08583294e19b40cb835d06c20d0c33a81fd153a11749c392cf0aa60e3c31d930d000606bc0038075040a1cdc6b38d5b1b3a30546c64553a94e1e1a1c7c1fd153a160c00d8009294e065c1a1863b071d1176a538583032e0d0c31d834706c2001c2c083ff28fa2a541c7c38f0f0e48c21c7c1af23723ee48d4953b21e107f6074801b0012529c2c18197068618ec2c08b050cea0d1c1b0835d0cda02fc13c84ed030a161400180070a6e113455093f3094e12941398691261a1e1c2a98a4f071e170c2e0807b03fa126c22e86c5a14a164c8c4445d88ba2ef224dc8f5117a1764482445d835e40240ab8b0a83fb06bc7b99043183231b2074c5810b06006c00494a7160a19d40ca80bf04f216145738a171541002600d845d01d202fc13c86c500120f4422940e9817e09e436285090b0606140fe80e9172e186400d81af03220634150849b184e1ab43c3498da7b21672362c3b7001202fc00d86c50eab063422946c5830a0edc00d81af0eaa0644150862103fa061407480030012006c1db8755012200dc9ec81910b361ab45ad40e9817e09e428683b7261602b407441fd803607f40c680bf0012114c0fe80bf2a0507f605f827913de07f22a2c583131907f62a280bf04f206142c186c50a1a14240fe898d814a09c4342861483fb06bc0c2801b0eaa0644150930b017e09e42c1861903f91b160d78185003615143aa8191054218842a2800900361d5404886c48303211c45188f111f21fe423480e50a9600640c04755801202fc003844f0a6652ca362c01b0eaa26b40c28a510f0e1b1405f82790a1e1514004930b0006001c03980370242303c1388c0d194e328c7c58fbd131a3aca651cca31949329e4088817009a1faa652cd1f01be343a651c10d1e9a037c78d4c0d981a356c654810d1aa5303e001800705ce303c3438151096617441ce46c58a8a4c2c074c0e9093706142c181af25ce1a94150863681d302fc13c850b0b064ccc30c8003073e061400d81af14a203a425c82450d8a126a074c5830c32258447d885312a2238c0748ca18c162dda362c7350d8a0a34a9d8d7b04da538447c4545803611765648009017e09e422e883d13ae151222ec01b08ba2b22606c1af105e2084600cc01097125160d281a30fd5151605f845288b308a404e42b5863e1d3a0d0c00704a6092404e4009835e006c0048191030a06341508ab3261604ac05f827909da000c32282b508b215145648c0f04ee35544d686832a0a06844b0885312ca25144578c0d126d303e2c185810d0a548222cc583035e006c0048191030a063415086370d5a006c0048191030a2ec45ad8598856b160c0d7801b001206440c2818d054218dc1dc930b017e09e427686450a8a1e1c15a845916b6320c54a920f281a3fba5adc5830b02170c12a83770cd911663c38458856b06bc00d8009032206140c682a10a8a1e1c05f827909da191415a845992c223ec4b2894505660cc42b08c0e856b151400d8009032206140038581056a11646508b5b0b99328600480030036) (q (ReplayFast.packedGroup 6 0x4cc3a781fc8303140c0c041fd800600dc0d7930d06d207f2057c133000600dc00380af00ea01cc2cb82550b8a081c1b3898c8343160c30a80a4830312245038575095902be0578133000600dc183416788e211dc1ff40af8342000c0b381330012160c0038581015e140c13c847108ee0ffc1ce9203140e12d430b8685269a19d4a538ad309be2bfc04e40af8b061864057823b03de03a409981810562000c22c84bb06e200dc2c181af0b02106c1ae835f067a0d2c0f1866d0d22170439b952f14b1106e0b3819701d608ec0f780af01d204cc0c08459056250dc08a86ef255e07bc2a9800309760e7c0d7815b071f319476743718266068412c859c8487000c01b9336847704cc11d824304a209542cd423b8266000c01b88a70fba08ec1b88307860e16721b8c9b3198a163465b423b855e029411d42af80121604341953f24da172c281925e84770dc411d42438266000c01b81af040a07f61b38a2a815f059c0998003006e251407481af0c8a208441387eb102202bc40b82090b5207f440f82ad06060abc1028daf06ce1a1c41181e3106e0c9440a86b30e16090c9af42af846609441248255102a507c233883283fb0c5416b8204815f209c3f584691022000c01b8945009a07f41838815287a0abc0574307835e0b1c16b81e283fb1fac408804d047e07bc4138469000600dc4a2881f03fa50f440a830725ea0d7c1b38199269a20d403f88230d6a02ac36484a0860f0da4125934d103a208c12e8d8e8477000c01b88a711421f745a440af967a02ba0fec41b192e099c64a4167825604cc001803701d206bc32281a104760c1c99a825906ce0b1c102838f02ce24b441388f110961ff446d804d01c612ec0ad8d4282cf03a409986450256068411d8307000600dc99a82c704b20d9c102838f02ce20d4405885703fa23a411f8ad682cf03a40998003006e191409581a104760c1c99a82ab058e09641b38205071e128c4a286b509fa117426487eb194e207c11f856f1046051c418949f1072284c0b38605106d13260d780190fda1fdc07184bb02b6437c6a181f51d9d12ee6a38ed303ea3bea0adc285050e056a251c8210ff2211c46b80e30fc5117622e841b09fa1ad44a284190fd6204423480ae88bb06bc86f8cdf03ea326220dcce119ea07d464e4419850a0a1c579438f800600dc0d788a3116a229c4d988a1102e1f7465b8cb9197609a41428748860f000c01b89451132222444688150fe220fc35a82bf003211a40578881071e0822057c1af060e08fc02680af1932145464e438f8b52170c2e2889b111e1534185870b009e180211dc133158d07f64058857009e013449e8d6f116906862cb81338012001c2c0850504f211ec23a81a104761064099815103fa17346e881d083fb07f4099818d031e04ac20d800901fa10640d08581000e0db4282827908ea0ffc23d85830c8a082439b838f034e2a5450986ad0c2e1b0426f84e1093a54bc2588ac512850e3e004850504f207f4099818d031e06bc25d4133883208ec0d080090a0a09e423d841b03fa1604003836d08ea0ffc07485830c8a0e3c9a686730cea2b4c04e8b930266213426f8c76871f141413c836906ce0e3c3c1441983420e164b3816c8477068420d800903fa03f42c0850504f211d423d85830476195c2e48617070a04fc0b6438584121604003836d07fe000c39b82cd25e611645908d4b1a92353c20588a8859b1224977423b8342106c004850504f211d423d836d01d2160c2c08635177e08ec2e6845d06d21a4430c8489184a0f14271423b80120db42828279177e0684100c31d040a09440e841a180121604003850504f211d423d800300ea06842e48bcd0006001c004850504f211d403b81a1040211ec2c085c90b5201d418d804b083607f407e845706da03a4322834b0cb2195c13b82cd0476066410b809c84770d2c07e89450b02001c1ff81af0256063425186ad09c2517441d823b0b7a1abc1f38384847708ec12387f4870b16f435785410aaa132420c41a18006001c004850504f211d403b80750636012c20d81fd01fa251423d836d01d2160c3228b55040e08cc0d0819902562b2409f813d0e9e1ab42de86af166a137c2708c2528ba0e142aa83e70a8226d4264c52b0f0a1dca22ec2090012141413c847508f60db40038185177e027454a81a70e6e2b2418f8170834f08240d78d371b3620340d38d8a8837106c004800706da1174a00809c88bb4ecc0cc441b83fa06340c7812b001203f42c0800706da141413c847507fe11ec22b80e90b06000c0d78645014a0b5c2ff8b15044e28fc03b93970e6e11744d68615148a059c35682bf0a02187c26f84e10c7e291c2d987bd070a1d34aae841a88bb160c5098635152a374c6cd8dc500fa372a22cc5b10c2621121c7c50507be09e20fec0070012141413c81fd06da0d840cd809d042e074215cc051180e1f7a0b3c83702ce2042131c5830b02065441e8d9325a507f6004850504f20db42c180070b02061404e8195107a364c33a8531079a545a0c2c1af068e08a2074c009035e001c0808a7f068619a4074836d0a0a09e423e845881d3002408081af068602fe15080298586167200dc4490769002605f827909da061400d85830c8a03a407581fd0c3e00242418a9d255212449e093f3094e129457380a50c66) (ReplayFast.packedGroup 6 0x2ce104858104021722057c209096a1722047c0af0006002404780b304c611f45d9859681670ad402580bb0166023c07480090b06000c003857109da140c2838505073e11740958531027e0584075818f016e01ec2bd80150dea0bd422c8463142628240b18113105220d4408881f105a36d441341638dde4d4c95787c502c6211442b948310a1118e0f08bb0816f160c00480e9011e02ec059845d0a62058402580af00d202da0b0d38d107a18d205bc0b308ba04fc00485070a06000c282839f01762acc2b884312a7e029422c85a90a6204ac276808f015e191407580b70f52546400a8c4102261bbc9a092af02c102de057808f08ba063c126800909b2000c2828503073e02ec5598571086202cc09f83b50a0e16042e58c77016d117600485050ae202ec04780b32aa6160c0038581032a066456984d306c219b429b83ff06e351f42cb40bb811e02bc004847304f202ec0ca813389ae114a05dc0af011e11cc059853308a102ce04780af001204cc1b680b301760c863d485968167000c00480af011e04cc239826304f202cc2c08ac900ce1ecc3a184d729d502ee0018009015e023c099847304c602ec19082790a0e1bd428180b30b06001ca59815109ae0c4c1bb844f058e147430c869086430024057813308e609e405989ad06960dc43d9426384f2141c22e4133815e098c04780b3026626b41a58009000e1d3c1b894b282c3068462084590b061854250832114e60584428432197be2ae4a4e81f3108a216442b860b0cf504ce0478321015e0d2c00487630166000c23187a904b61bd40f08132895b32148c344638642023c41e80af001231dc26c874504f10c8615a80af011e16042c18675067a09340048763000615c4190845d818e031412b86f4849b06bc126432181662b24001808f001216042c18675067a1d8c28185050ae227b46c984d709b213b40038403025603a40d78645016e15ec03d84ad0dea170c17a8a9508b23c5c7aa82871de502de00485030ae212dc2029519086254fc54a80a508b237947a08b9d1e6902ce04785830b020664569833d0ce9023e0578009056a02dc19080b3011e019c50994a709b231da047c00901d202bc048808f056a02dc19085070a0a268c05986590cae0d2c9fc83b5000615c44f6850309da160c00386450b2e167418385c3266a186403d83670eca4c34095818d095a104c22e882d103a2ae222ec5830c32160400384030346118c22e893488c72b846e1810d01ce342c6828d03087a237a22ec94312a62c7c4ab4413850a2b84470825d121d02ce00482b50a0e141419089a3266e002415a85030b06185405284130a0e141405b834b27f2000c2b889ed09da02bc047864506ce0aac05980eb031a4c341758459141651643e38bdf1572370c13488188167002415a85050a0e0c8428185830c2a02940748597015e02cc05b834b27f2000c2b889ed09da1914a53812b0e9e11642f783050b521d4a209c009056a140c2c18615015e0c8405985070a0a02dc1a593f9000615c44f684ed01d2191403281a108b2104c13b82070b521d4c63b84d9294e04ac182c45d060a0c0c42c445d835e1f1c5ef90ff1b862b84134828508c5104e00482b50a0e0c8428289a3070b0d9c99b432180120ad405b834b27f21414283850309da15c4057809101d2160c003858108ba18541908bb718fa082412993851b5e005418a85a90ce611642cb875327ce31dc1ff8a0909b214dc0958c41141a211c42c88570c0a2dda190c009056a140c2c1845d0c2a02dc1a593f90a0a000c2b889ed0a0e02bc04880070b02104c052838508b20c8426484cd0cca100c9ce85cf12be2e0c45388ad116a21046da88a08827002415a85030b06117430a80b706964fe428280030ae227b428384ed01d206bc32284cb034213242728817114622dc45688b510822284158860521fe0a1c20944e580120ad42818505000615c44f680b706964fe42c1845d0c2a141c26581a10992116426680af0b02257c2e5825b0d7209dc0f086f4899b3b4455c8ad511c1128625088a089971d3c0b844c98b0618540d0845908cd12d618e8c7c895b20840d18ba888bb02dc00482b506960e1450994a706e3136435640b780120ad42828597015e0dc405b80b10006002415a85070a0a15c44f685030b0617bc2d4953f014a0e1422c845d273a51e49f3875b0ea635ec251c0df08cd128640b88b70bca22b2233c4bb1b8622b222ec3710006002415a85070dea02bc2c08571016e07842f7858308ba19b433585cf067a499a22ec581000e02bc04883ff00120ad42818371016e023c2b885ef2a7e141c00186f503c20294058838508b2160c07486350a0a27b40d785c30d0e09dc0c9841b093640247868d471e2212ec20688a888372eac7a94371815e002415a8505000615c4003859704b61ae42ce933517ee2f342e1947d00f50ad6057826384f211f411dc47f0b2d04ce003827706ee0ad40a840af801202bc283827901fa04cc003859703a211c41da821709ca027413141fd8fee18bc47340af8266000c01b8307015e04cc004858303fa0c7c11d8ac906e20e1430c869117f6106c13c8c77069615c42ce84d909aa085c0cd844d24d5106e2f3859686e3002405781fd13a60c7c09981730006001c1b8934b00ed0dc62e18596847702bc5a881fd815e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee12980b3000e023c04f8075001202ec70e81831c0a390c44f8861117e04e40fb81f5119a3974698937f0606281c29b83b508f60dea05dc0b3000e023c04f807501760c841ad889f10c2231445e856304ba22ec0f88e03025e4c3c42141f1865e067c17d81af05b638046ff8b7b031209fc0f88c1c86b706bc1ad82db04363802190c8bf0642086c1adce4f0b22386a190c1af289d094e0598007011e027c03a82530642171426580bb0b620d6c45588c511ea079412e90df11be06ec16388908b8b001c047809f00ea160470e8e5f0306381472185b1113e218409c81f7119a397432b85ca899702cc1298007011e027c03a84cb0b620d6c45588c510de23d40f2825d1c06237c0978273062e213a1add55b0b8a21e44b788b311fe233c0cf8563065e0acc17d823503ca0d6c86f8709050a062a2e2c5d7117a09742dec0a5117516c648b88bf0bae2432265c0db1c210c862c181af152a18d47088e5f1c9a38ec48a8e9684a70024047815902d2165a059c007011e027c03a80030166094c1908a95067e0bac1b4831100f6132c38d85968997000c003807b013e056439b8d3101b634a2190c007013e000c50d807b1766056439b8d390b2234aa129c0b304a6001c047809f0012160c00181af269609e428185070a0a0e7c08183b508620c0c190849b0c6a16c4175835f14724c3426545b1835e0c3418884cb88b24022190c5a9001214141da85030a0e0cfc60f865905d61344186831108b250943a98c09093a250a129c08f0012160c003858113020ffc201866502fa497c54a417d8a0e18d4081938c816702cc003808f013e002405d815908f209e42838252818722ec46f808710c502ce0be8007011e027c03a80030b02030c19086910b9a286c03d8bb301650c86003808f013e05f42c080c305d60d7c03a85cf1436000c003807b1ee2069c08187370fa62eea061c075011e000c003858106d20c4c18885cf00f6069c39b8bb301863dc4567810282fb01d4047832106d20c44265817c86430024047807505d60d84282930d06e605f2129c1031ee105f6003809f000601ec38d80b382b21cdc69b4075801201d405981698a0a11f413c415b90ca23d404388bc8167165c059807502b602c405e800300d20e74032825303de00242c181af0b8609e428185070342186422c859d03c2130c2f785a904061d4c0b48453099e135c26a93dd1af60a9c4ef845d02fa25648048dc3119105a600480b300ea056c05e82790a0e140c03281a10ea6116427680b1002a01a402581ef011e160c0d780070b020ed41ff8169059e523419f8635020619ac288953902fa4bac181cac5030623120bec901283a23e441087d7120505a60d084590b061864504945900060e740be81691daa3c341348f2882fb209c425817d124905a65ea81690dee1bec99892df060621c44648943121e021c2b1812f28fd0c0e1c385b082b7056c2ce93d90b2e0d7c3bd415b80ea0c84059807500ca01a4129804b011e0024322827504f2140c283815b0b3a000c283850309da0e740d793d91646165c22c85c30bde28242d487530b660c0c49687d9125d16ce0d785851dd50c0e5048bd5060605a43e386fb070e4b7c2d8d48312791616793821b1df9056e0018069073a07bc0d7941b1186230446488d110360e1c0728eeb197a3c3400e888327b2056c16188bc8acf0ed40d7856f0ace15d41df8e310af7086c7224575835e38cc10d8e468acf24ac2eb892283fb164c73740758166023c00485830006001c0fe85710a06141c28289ed006e159c10880990b3a165c183825127b241ec2f7861906ce0b0c03a930d02062fec9b8845102b207342ba8e6f0b1e3a522bac1830aea086c1428ab911f115d60d780d91c6d15be0d78caf043632b22b3c00903fa14140018507006e15c428181af0b3a09449ec8b230b2e0d7c2e185ef0ef6234c2d487f51182232440d88bb003217922a9c59122a914662c891f689cb386c10d8e18842b393c10d8e3c8307060c10a41fd801213942e1816109ca0c742e18519011e06bc003809b0456056427285c30aa62a5472f8e290166012c2d486831d2a09a405281fc8aa713942e18597000e160400484e50cae277413c8659011e06bc04d822b02b20c742e180b300960f7c2b3835f151a154a2b3d3d90b31154e1e683df077606bc1b7820703a216a4591883b0c5e15363fb943f10d62b120bdc17b0d3a21ec311886489cb02cc001800704f2139423b8a4100ea0c6c295c5e7040d139613c934b01661394001800700ea0c6c28cc971040d14562c185810cd6314433644e58b0226742e444cb8de60022264c46d098f114c231c4d504f108064f68432816708040598373041202cc2e28596856b11e413c4201841202cc2e28201001102ce10485a903de023c0048583000606bc2c080b30b8609545d68daf270a0d7418a866d19060ad423f86b904f2274c28392f32a7e1bd422c8ae50d5a072c08184d10ea64f746bd845d08c612d677492a51df5118e0d78269099a4a9477a445d81be3c5a15ac5810b0619b4339808f0012001c04c82b507fe131c13c845309aa1ab215ac08f000e052c00485370d5a13442f3827882b30564437880101022312059c009016609e4100c5050b2d05861b6859681d3219c3fd8081117d02ee74a85911c5102de73785931c51) (ReplayFast.packedGroup 6 0x1dc03d847306e211445d28009261a2d441ae8a0f0a290dc6004804d000601d4003807300a601dc23982790a0e0db44d1838500a60024026836d000601d4003807300ee11cc13c850713460dc4183804d000601d4003807300a601dc0bd808f001211cc13c85070a0601ec1b6839d261a2e949b880bb0d5a106c1808bdf0866117e13694e08867000c1ce8432860322b4464887111f220b44ab895b060208d419786230d6a04b2219cdc301be35ea20dc10310c6235c470881f01da2b821b8c053001201341b6800300ea001c039807708e609e428389a306be4cda0bdc1af012608aa029c00900ea0134039817b00a62b0c39b800306da0e742c080a506b628f422c850704f20dc4238956911c217346e688dd180e4ad21b8d52f15b609b46b6435b8e6e0dc2029c17b001201341b6807300ea023c1ad82790a06141c08180a508b20dc4001839d083616cc2198bb508be0e1c02988a688bf029446e88f3194224f2219cbd51095106e44f884300a6230a1b8cd510b2235021adc58108e611c413a87370b9a069c10a889f119e230c2da8aeb0b7908560d789591a5a086c697417b80e60024026836d011e001c0bd8215277a0c8404c933500120db41b381710b2e2e942388450864306bc125945303c50856004817b000601341b6858100ea01cc9b78214860b423c10c907e855b07ec0fa916e84ff217c04087f284a7227c3fa8051118508561b682790a0e00dc12b85970bde2d642e7417b801201341b6859c817709e426a844c80e70024026836d011e000c003846d13da01cc05d816d08660fc4a6840bb80e60024026846d04f2141c1b6800300ce00dc99b808f035e001c1af836f16ba05ea039c08f0012013423682790a0e040c28184ed06da000c4f68075000e1914052845900e604ac0a59371029a19841f88451040210c46aa85a906ee0c143a94073801201341b6846d04f2023c28381030b3a072c2818003014a11644f6843900ea12dc2c1800700e610cc21b898127ba16a423384cd0176005401b82631586285c27594250c6a085432c84a103ea54bc3a94215814a1d9420989211146079447740bb88da00241b6800313da10cc1f885830b024cd42cb835f06de0d9ca3e82eb0ce501ce004846d04f2140c1b680750b06000c003858100e6095c05d835f06ce0bac2cb85ef28fa109c339844d06f64b3a0bdc0090b062aac26483f1084e1ab45b640bb84ae11b499a80b10b2e2aac5b585ef28fa521a026c075011e00242c181af000e1604026822b0d3e026c1ae835f06c20cec1a4955704e619d43488169015609e44e9817d0a624c341b882790a0e116408185830c6a05a400181af000e01ec065841b0dea072c059900910ca23d446b890511e223e448088f3033e158c358860b0f2102ce0d784bb096902ae23f94f2809b01d40478007013e02cc09580bb02f6085444f8861118a22f43fa819f065e158c22f823f03121c1c99886c901560134421827f04a622ec18082ad0e8e2e545c3826916fd09fe45e88610206206c13f80ed03ea37ba10ac0bb011e001c04f82148613079442f41f191b2237c43181f11141094e18b929682f702ec0598ab3000e023c04f800902f6052c0b483b50606094c10ac2150481094e0b488bd117e097445d831725f609ca11ec57b1cdd07c62b182fb03ca2d920bdc007011e027c05980bb02560b9c0bd82ab04a607c494b810304fe08f410ac591042908f6003808f013e040c13f8075113e218446288bd047a234440d85630d6a03b44df81f31bdd09fe0d78e191c3a0904a038dea84a7001c047809f0176094c71582410c122342129c17b017602cc003808f013e01d4110889f10c2231445e823d11a250cc18085630d6a0b2c4df881a8443060c134821483e3001c047809f00ea22ec46f886311ae22844748241033e0cbc2b182350d6a4e5438393310e5e1d1c18481f311d6088432c85d911d905ee05d80b30256001c047809f00ea06bc51c837704ae096c0bd81f1042a090413488e711be235caa88886848306bc2728e28842b06bc10a8e9483e3227c43088c5117a22ec44188cf033e0cbc2b182ad06025054998818882f738740c19433117502ee0598ab3000e023c04f800902b202ec12983028177023c0ad80bb04ba07c205dc08f02b605640598007013e01d405d8861118a22fc1978321047a09fc0bd82ab055a28e4061423d80ea227c119823d04820ddc44188cf03c21ea2190c08f118a05645598009088611040b483b50a3242da13fc89f060207c605280c282f7023c4308563033e0024322877711aa1964332816911a6233446888c10d66150c22d84fd0ea102ee047815b02b202cc5598075001206bc4ac832d017607c4437885f046a05ec42e81bb222610fc885825382d20ed20bdc075011e217c0ac864504ae0ddc15582cb058e21ec40980c30d6a068c28083010e8e4d8496892df02f621fc60f86590c3e1cb443e41f192b2023c0ad81590166001c04f8075010e22ac0f8825306ee16640f087450191094e4ac8159035e095ca588891018606ec0d8907e83e3023c0d787a904b60ddc0f0859d112200bc0dd8103105603b47cb40bb83e2219a059c007011e027c00480b304a602ec0ac815b08fe1ea412d8bb302d209e42f7937f076a140c181859d03c21514061825d10ce22fc0f8c0871219)) (q (ReplayFast.packedGroup 6 0x28ea2f2c5a51621172e2d780888b8b17148d78527233517162918525234916f60668fc08b6b0b3c55345b38b3a439c2cb45b1a22a165a11ec5b1047a38c22d8d2dd0432087487e457b966e27a22aac21f173515169c181088a8730b460d8d8f05be367a29bc5d30d4513ee14f810889671cac91f427b89f609ea148c2b105210bfe17f87e0848712cc121422184420902181c45506050d6e1ad867882ff15540bf4519878e532a28ac4410f9514061ed9304896b168425a435b81d63062089c49702250cde19b835a89ef125c27b44e581ba53b2265c3311ae112ee2fc94e886ab14241b9435186a20d5225ac5f31841128e2f88615063230aa250c20904a24c4a24ec58d2095119ea8b89d288bb163479f443384ce38a2218c479086a10c4031839e885b0d1c1a08102882b000c0bdc17b006d0d3e1638270855f068c4098827105a273441c954110510ab615882bf120101d691e8270809b40d42c98ffc8013002403a804d0b06140c30c86150d0a141413fd2fb04e1059e499886d01061ffa047c85f1156020c3f9407582ce0024156841504fe059c0268075011e002413c82af0cfe001c1a795090b350d3e2c0800707fe06bc115889f118a230c46785b5069e48fc1da83cf02d20ae220ac27f02ce013403a808f000606bc003858104f20abc23f815508f611dc04d839d07fe08ac15c4385aa6207d40fb8d348573000c00380771106227c46182b90fe909fe13f827886e309c430c427f800e023c1088371013e09fc0b3804d00ea0abc1c284770cfd0e1600180070b020ffc1c28077017a11f423f839d0ace02da1c2c003168e08521b8c16700120ab61b6945a84ff0c144ac807f0422059c0268075011e000c0038279055e0dc4239846d00ee09fc15681a686e308440ac847d28a9092e18281af0432447c889910b03ee10fc455416782ce08440268075011e06bc0038279055e09d40c1824b13020dc41208385082a163472544158436163471c438581be3a2a1b8c0071302060c0d7895906e2037c8b3437181be4b32182c959035e0c12125c08f02ce084413c8275009a01d415780090006001c125836d08e611b403b839d042a09fc4ac880d055a43440fc908e842b08441208371042a0c2445487ef08221054734430983ea07ec725424b8496023c0b3821104f209d40268075055e0024001800706120eec0b4847502b201dc1208371042a175c455943f00a224ca1b8ce911d0a4ba40d343098496177c2cb42cd8b1a3a4214dc3bf02dd092e0478167042209e413a804d00ea0abc0048003035e001c12582cd06e21654238847f073a0ed40ac807704820a6c45488ab0fde55849dd821504364ba4724429b861224cc14d880086e3084413a8003000e21e4459893b06e20db4239839d00ee0a6c40443719292021c120933906110b361088275155611dc23a8479129222cc1da815906120902125c04d00ea0abc13c8167011e00249a5821104ea000c003858107fe0db42398471073a01dc43c88b3101224ec0408051042a55820b3c009000e160412582cd04f20dc40b388ce86e3177c1b8816111890dc62ef8279000e160421c934507fd0b3603a824b113e01340478279055e09d4166847d08f211fc23988c3119e23141da85b5069f0d3c1b89205088247d21b8c443087e486a1a7c3091c4d0b3613a889f059a2aac23a88c502b20ed41848e291c4610f471043098612391c0fb8e7886130c240fb8e4d087a3922184c9f71d210b363fa889f0006001c03b88c3168e0a6e0288c071709092e026808f0b0606bc00385810456092c19082292aae1a0c13c950901724a6c04d42739142205c07388ac8347067c0d188128227044c9f0860311d109ae0d7833b27e9090e05284cd1df507c6249938c83031acc35a89768227183c9f040ff8a0a1672029c8df0bb222ea026c053009a0b0c07f8009291e167207fc053069e0132039c42d00ed014e004804d15ca014c03a8583000606bc003858100e60d841b48669054603fc26c84df09c209e408982cf05d6060434885150cd6144429984b108b2090c14d807b25e6128a0c0c5810bd64d2c2e64113835e01340048ae500e60d84151866909b209e41b480750b06160433686910bd6165c379847b0b9901ce03985810b06013413b83390cda1a4433a83410646014c0048075011e000c32286e902264c340b9812b0a6614c413985cd29ee11fc0b489d30b3a4bd40588451041a0c0c0c0849d182623244a18871181207c40438de483e309ac64d41819176030c0f841138006001c0a58181022609ce3798c2883030b340c089d28227000c003807b0dd212dc0d7845925e609cc13c85050b3a072c97a8015006e098c03f809f0872044c15384d509a2119c3b29425099a248410d845d1e91044e2768003000e03ac2698467099a448440e81130dda4cc41ad8861061221a21adc565031509ce2c08003000e01ec055835a80e70134004808f0b0606bc003858106ba4e8415180ff09b2137c13c827306260c7c33a814b0a6e090c0394273835e01341ae82a300124e8426c827909be03fc2c185810cd619b4173853704e6090e23c8475048509ce0d7804d054600249d084d904f203fc003858100e70ffc1b684730485014e0048583035e1604a5882c1298227441398631063219b2026c0750006001c026807300a6) (q (ReplayFast.packedGroup 6 0x16040038401109e24d4326864b0a2e0ef4004897b0d7a22e228bc00903ea07dc2a1851d109512ce42790210a4a44d21dec04d0012160c1d0cb130d4d0a3e2c080090b0606bc4c481830456233445f8b130c9a1a9c46a404d8036001c2c08b8d109e00240a481af009a048c4c48463051d01362c0800700362774283840306da2e3400189ed01c6213c0048149009a0e8448982e10b890e8600180070a4a145c28f9181226a0b844848919104a0ef406a80cf0741048e00d80e3109e00240a49037101a463c292891281c7160c0038581295a125200dc84f001205242c180e30966048c447801b161a1a2c81b927122611a2e2c184930a0600240d786e513160a3e353818304562354466864d117d006e071888f024612cc4278009029206bc48a8913101a1a2c1b6885500360a3a42ac84f02462454071888f0d160db40048149122621b400189ed0ed7164c37d468b896600240a4888f12261b24406428f830608ac466412389660024091853b051d12ce07180090b06000c2598b0d06da14ec43684930a0609e4236839d0d161ce62c9917e8d17038c2c1800909662c341b680030a76124c281827908da0e7443684b70872213c1d787590ed62a0c31fc593206912ce4278009029214f409184b324e2171606e9134896700244278123122a038c21c8583207608c41f790430ed249441d784b71625048e004853d029240e409185c512250a3e00481490b0606bc876918d02462a943728fb3054e468c14688ee8247213c81c82e12265038e447886d0b26038a088c90d129e19244a640e381c6213c0048149206a45fc469912e81c70024071909b0a762232071c879124a213c00481490d1614f448a886d1226251c071895d077220341d2892907ae0f6c13c410f80060012071c84f122a23a4433810f11ca04440718855261a0da41b3831b25ea22c40d8889681c700240a481af01c620c409180fd17924f7c165900f039e225a088c5830c31043e00481491226213c00180050bfe002400184ab17961c5c418896912d60434088810f0c9225b437388fd04f20c9425984e30c3e18fc39c828e8d17213c00485830006281425480a5111e21b424a8867115a22a447288df0c960f9c47588dd0d1610a44e9489b926a213c8b882e1113608ba49ac009263e421a499c0a50006001c46c8869122220940778ea32a3e3dea492c84f0012052466b8cf51a0a234e29d927090f321e4447888d11a6219a48ac5210a4e40ea469c879111e223406788d301a640ea474c867109e002405288ad115223942908527145d234e42780090b06000c502820f10ce029445488ad11ca192c475868b06f251aa456c867109e00240a4826d227649c484a48a9909e00240a4891311b2149c44dc26d208122364278009029240e489982e1122617141078f11014a22348d0488f801214ea446c26d11b1221e052800902922034442c11711b122062c8904090f3519c7fe48718b223c62436c84f001205247fe908724e2426a433c84f0012052475d92711df521762c193c109a621669d7810490af4ebc1e548518b26462a427c009208a00240678f1c909b17e424989e32a59212e425884d18a640aa426c2dd05b641ca425d137236a0b8481e424983ea1c3a114ca55168618b2103c24904520d7410343c5878a11141da47b980861ee2420cb8114dd0bbe238847b05dd20fe25489b706da0e6241bc5a303524e042e6483387ae0e62414c44704f1209e413821f043a438a413ce350436392240cc47f0139205e008804328d90f8e1f18108902b081c4fe82089027003c96b480d901a44c459c9024901b204c40682e12331204e81b82dd20b9204604880368a33003c28c480d85be0b6c8ab480b9016133c4cb480ba47e53ea395c72b1b9207d4864472b83f21cac6ba47ed86be078a3f0c5710fc11f8e0fb870e8fc312c43efc3c5073211b491f47d7879216c23e5d5150f8f54cca31839c8f870f24a8047bd843618aa3d9c00926011e468c5869523091e060048a648eef168c28d857913a51dce02395068ec70844549465f87324bcc237865e86f310a41ec83788eb712a4a9f455987b20e72194c2190516302c0ce8b0905f61c54194926507de0fac2ac8541030e14a438180df29bd1b265cf86c9076d1d4e2c590048ea31634815474f8b261d2606f8ffc8e8f162c84f44e589061392397c0d91ec91cb62c68dc88e5707ec0fb8d968e373f7c06b91a68e17163c513448fa9f6123a383c41f04f11bfe53c86fb8df60b8416e90348df74b2c81146f781ae3c3237ad4bf1fbd18ae1468c4518c618aa377d065019e3d1a374c58b0b12163485844e581a6139406c8e9a870b034c78a4309870a34bc1848e1a86e70dcc1da46c987a209e2360c405169d1ace27e86fe8d5f164c79446858be61a1430b416582ca2bbc37d46ad897a2ca2351d1030a4243e234ec5f90af51a4625b8a608cff2d640a8467d88862bec625467b887e08c233cc28705ba067233ac5410a5119b625b8bda8cd701244c04665936e083c25b94f88cc3087c5b18b4a801b0034317465981fa065a32bc33b2915158e4428883001506262b1818880d301a450f463d808a027a012c02508fa032a31cce93241610fc90f463183aa0712317c381274d184e220821d2531183e4c1853502a5181e2c58f848c03163c86645eb85c2) (ReplayFast.packedGroup 6 0x56c09c82a710de213e372843f1019211600d8009108a0b6c16f8fac908b006c0048f6305ba3dd2291c1950166148c500888f128e21dc261808711991fb60048ff105ba3e9a291c0b3001214ec291476b8036002481682df22ed0af615e88ca8a7b19a45b7452382ee0654059801b0012160c0d78495128e20c443b80ed11fa0a9c33486e70dca2dbc4b688cd010e17644e182db1c9905de0598195001214f400d81490006001c3b5891310d21fb40bb85270a4a035c7eb4177908a148c74781771fcd211674381771fb91fb600481490a7a244c00d87ed01be41b23f6c7ed01ae3db23f6c52128dd1ee600487b9186e40ca3dcd4ef0012310a3b5c0090a7a006c35e876b05be458c8b68fad1ca6148c0bb88768ed71af430e80090a7a006c0d78a2f20663d8c8138e030a420a144a3887711fa021c3348c6e8d7b006c00482db0cdf037c517461d801214f400d8149035e30ec86f891305b6308a059c009000e160420180b30a7115de74680d91bf902ce2c0800707fe02cc2bb438b8b1a345a059c581000e4fcc1ff80090b0602cc25386190c2a0c64347828f84e21704163859a81674fcc1da800910ba013c40685710036160c00181af014a02cc97c825d037a0a9c3348633068a0a84161803b178a0a5c5a441bda7ee23d2059c0a50b02001c201885d009e4fcc2b883ff0012000c24484d113da1bfc059845902da4c3421383690bde165a059c1af054e006c80488f1071623e2027d3f3076a16040038403003600240a48003035e2424412890d009e029444388d9074a244424484d1121e0a9c073900911dd013e2b8801b001205242c181af094e535448782a70c2a23bc5a89009009b0394424401b837a060c026801b0012160c29c828f10524f04059804d001214e400d828f1052160c24884a7014a0ef49c781490006001c30e881101221ee40b6804f1216242441287fb11b25224424404f81660134004853900360a3c414938f00061ee40b685830922129c052889b0a862374422804f0fed1876059804d001214e400d828f1052160c24884a7014a2c4c3538149035e041415389330f0e226c4dd8fbc851f02cc2c1804d001206f410885390922006c2c089890292001c1ff809d051e0d5423c8909121a244413c83a5094e221a059c1bd0422013400d8009035e001c29c848901660fc430e809f013a11e415a865b09a6065c1ae835f189209c435e461d830606f2259c2730422079440e8161921e039c46c40b3803601340048539091206f416a94d5035e09e426982a7099e160c9e080070b020ffc1b682110292114c3538161096617bc2ce81cb0cde02441a6876b2a5607840b682770c3a0294059476b803601340de80090a72001c2c083ff06da058410882d504f2134c2678453096616742c193c1091206bc18381e306ce4c3435ec4591df63ba410d8f168cdf000c0d78007271600dc3f644b3800e0d8412d938a82c3006c003858102c20ffa059c45901663c5a16ac5810ee6060a0dec2d500120524003801b0b0212cc1ff8919037a15de9a58278837b01340de80090a72052416a88bf035e13442698d69054e24744778623208603547de44b38012052416a804d037a14e4244890f0b06000c50284b7117e006c0d78439271e279c1b6956912162474484827929aa0e1c26790e922fa462433789188723082445241bd8012052416a88bf13ce00240a482d5122222fc026801b109e160c3199289208644f42bb871f248606f4ab4853904f24fcc35e41bd835e43d48528911000e16041ff83b9121a465c1d281bd1212164c0e791891a1e0e4462a42d58036001c2c084b305aa0a3c1ff46fb92ca0e9449842d589661bec25988cb05aa213c2c1863317a2410c170913c8df70024026801b0b0614e424883bd2ad209e435ed3c102f51a2e31190f482f7000c2ce817b064117162cb85c10b6512ce0268935109e160c004853900061224502876a85ab013400d884f0012160c00180070b0214e42598489140a1bec2e283ff05aa35a49a594d485ab001c00d8581009a12cc4278583001214e40018489140a1bec2e283ff27964f1c43082d52042390c0978159108611e4033826285ab213c2c1804d001214e400184b30912281437d85c5000e006c2c083ff0de60ed440688c1077e4f2c9e388c905c20b54702815908f2098c033865b11a2210c3cb881a8b8b002429c8489271e279c1b68517918623241c388c0896701340048539126a006c42785830006001c2c08491051e0ffc1de839d0ed50ef623794c4851f002402685390b061244a72880d126a006c1f88355077a1c1c4bf828f1096150c10481fb285d0ef600485830922539440684a7014a226c97c428f80121c1c4bf884b0a8608249724123918a232c1d288c0809b006c42780090292038c026828f024612cc489895d0a2e0b8489a84bd227a0ef428fc5830c65145e00481490966244c49a801b0b02001c200884f2042145c45886bd12d619241de896c896700240a4884f0036038c2c08007080212cc28f85c50422279c48e864712361af4452868b1ffa07d40fb85931ac240f421790348d1706bc2928577213a43bc38f9243036606f22e2c51f0036038c259884f001205240d788bf0b8a1494877821b2351171628f8009029222fc00d80e3096606bc807821b207d147e00d80e30966)))) (q (q (ReplayFast.packedGroup 6 0x5de0fd80b308de000c236839d08e211cc447801b001205242c181af08aa0b9455286e5054e05dc16c835b11de22f437d86bc82ef02cc2388455111e0b9437281af0b062a9415381fb08e6006c004814921be19844228543050a40cc0bb88fc8cc322fc074891d122e17547264543a1be02cc21c801b00120b7c29188450cc2394a172c1fb027202cc239800308de00dc447801b0012052417287b90fca244c4188929100e006467f42e58c3a07ec059846f000611b41ce847108e6223c004814905b21dac42a42d9911e006c004814905b6245c4898543121507ee09c80b308e6000c237803708e206bc0cc835f06c22ff209cc0b3027206549d280fd29fa115409c8ad30b0602cc0ca80fd274a18ec9ba81fb00060b6433787e904f2142c28682e5073e4144425c59320151fa600481af000e1604237846d171a14443f49019203e1af480e895919011fa6001839d0012052410c88bf089f2304461833387121bfa16cc13915a6160c0ca80fd274a18ec9ba81fb0036437c7019031050e219c45e413983f602cc00184c302723fec16c846f08da0e7450e42d984f23fec001850b0a1a0e7c50e413985b207ec05980090b06000c337844f263e04e49e080e304f24e3c237839d0665113e0048149035e22fc074821908e61cec071891304f24054283850b089d19be0fd801b001205240d78e171c020b743f488be889f2444242890e85b307ec0048149035e130c16c88bf0cde113c70087e984363842227c4c30012052416c844f016519be004814901660b6426181fb1c06113e33780e885b302cc0fd80090006113c237846d073a1bfc7f580b3001207ec261844f08e611bc236876b09061af4447801b05ba0b6437d88cd10c2230c2a080d70a511dae0048003073a1bfc3b587e5911e380c3dc8877119a0204403476b8b264c7a37dc2dd0432385a35ec01b001206bc61190de82ef006c004858305ba19343258ffb0f7225ec249871702ee23b2337c473089d150e3fd8009035e08ac45f80e9047a209c206840b0a4e4fa4720444f84f2113c283850d076d0cce2c986fe856b002400385810a722e320fdc0db003501d60d794d700e905de1338eb8816707ec15a801b001202cc19982db05be458c0bb8e52866702cc00481fb056a006c19982dd1c2e05dc831433383f60ad4701902702ef110429141398036002433740b3801207ec29d82b5128e02cc35e87b8816700240fd853b0166251c15a801b0b0606bc2498495027240cc70b901f043208ac46241398012000c003864d0c96253c4a686e70e2e23dc12e88de8167251c0fd82b50166006c16d81390f7205dc43741fb856a02cc00d8009000e16041ff840306661cec210841f0412150c42588ab03f6305c5e143338b02001c20180b306661cea2ebc6fb0bb2048a1c8c01b001205242c181af0c760424422839111f60d6c3f488748723006c00484bf098a28bc16d916a8667160400383ff056a00240d7842108ee107c23a83b5101a08ac1998209056a227c291844306110cce10482b50a46110c2eb830911650ad605980090292001c2c0890d056a0ffc20184c3117e1dac39d8421083e0ccc1c8473b8012160c3f28538866707bc1dc80070b020ffc2108479083e11d4199873a8ed7196c2838707084211e410487fb114a0cce0428308856b002429d800700120524001876b10d22434059891310da141c15a8279066622fc043882707ce4d2c4854827835e209c7424333a47a0d2419981d0856b00240a4800700061dac43484c3056921b60d7822b001205242c1849512261ee430e8855917e086c436476b832a00240a4888f122602cc0bb87b915a62474486858301fa03ec1dc89110c7623bc646862710aa1dac914923490ab385421f90608ed749c4292921882ef160c0ca80fd092902ce0048149035e02cc0bb885509861dac48688bf279e223c489901310da45dc8ae8527205921b600481490432384474292711d311dae059876b0a4521560048ad3109f041437381028ed7006c004884f21be215416f91631ca651c43b54855a04e380c4ac876a909f006c00481af05b60b74831901f1c2e086c3b5c4411189148e00d80090ed60b6c16e9076856b00240a4890d117e4f3c0438e111d0a3a649388e4c82ef02cc00481490006001c0bb82b5104a148c29d89128a47001c0048149032a000c434890d0a4622fc043884f1ca6380c2938e48909f00240a4890d000e065400188690a4622fc043851110aa21b447780ed109e49c46fb486d801205244868007032a000c43488bf010e160c24a81af054e1b9c37293cf138649c47424855921a22fc0438009035e390410d8e988a4714440038009029206540018869035e535c29e88ef01da148c427c01b035e3dac1ad8de9087e1b947b44523a7be4c3442442b582ee0654059801b0012148c2888845109e14f415a90df050a23d44328139204e380c819843f0c9a203448286e51ad10ad62c18511092a124c281801b001206bc16d82dd20c6385c80f828511ea21941f3808311e60ad43fc453d835e14f2427c8450a22065400d8009035e215416d82dd20c6385c80f82850432056c462884f054d215642285830a2212540ca801b0012437c142885505be1934701815b0dce2354433c95920592156422801b21be0a142888195001206bc8b18e532066) (q (ReplayFast.packedGroup 6 0x45404f88ef0212189c7c58fef1fa6174c21e83a50b26245c7ed89091f9a11ec3639376826300240a480bb0d4e013448892890176002435380b302922434034801b0262064c0a780db20e9053e48e93cf0ba61dec48b4131817600243538149016624340278fef032e0d1c9e7410b8012001c35589e72a9502ce02680b30c4200240a480b311de042c004832306621aac48e410b8012052405989190216208c026891111de189415984f300d2006c0988109012e024445f87fb034a05bc0ca8239029e20a40c588d8832b013400481490b06223c586861d0562244a0c5c50b266505be0d7908321b2086c849414f8d6a09a41328c38826300240a480b311de006c0d78130821700240a4804d11de006c0d7810b020e04c606d835a8167013c0048149009a2444034801b000606bc00380b3012e02441a18131117e1fec35580fb0472247441286b1066a02ec1518c790582222c01a89192512236400b814f04ca339a05dc009017502ce004804d0b0602cc5898139835e2f0415340b3801205240268911000e000c434855f009e01a403f8583035e0c8c1af83450682062c48e88bf04ea026438487e701660a9c082873b0fa6125448981390a1a167209cc069001220a44c5861d0f723234158821b097a55648338527242902ce00480b2826306bc1538583294e18ca08ac007013e0d0434f404f81d606bc00481490036013c14288ef054e02ee02680b38b062c4a027c0eb009a01a42c180070b0202cc05d8495022a0ffc525847904f21cec0274115809a160c07580b3017600240a4891100d2000c0d7800710524f044128b1301e20a9c47740bb80d201340048149122216044c48583035e2c4c25c40b3801201342c18b0d0c3901360048149009a22fc03480b304f202ec23f847d017202fe190859a817700240a480bb121a013445f89e7123a01a403f8003000e292c04d87fb0326085c07e877b1116209448b80170ba605ba05dc0b304f2115c0048149009a22fc4f3891d0d6201a403f8003000e20a41b6847308e211b455e853b12121fec48b890b10d2244c0d282470a82159405d934709fa246205dc90b035e16040258051292a081c45240b38012052402688bf0a0e14140bd80090292000c0038507104a013445f89e7123a02cc47783310272160c31a8503271a124c027853a816700240a4804d117e0d0436980bf0d3d0136034807f0012052400181af000e160410880b30dce1b4c48e809f04ea0264434817706da13b42838503104a243c48c82bf017e0d7405d82a701d6500c2698337089a14e438284010de231240268114817702cc0348211000e1b4c04f8177017e0d7c1ae80090292000c283882512320afc281890f10d2067c373891d066a1ac404c82750b02134405d85390802244c624954f0a7e2124452827102620394a0c86f8817f0db40d780bf06da1364077cc790b3902ce10880690012052407788230a0e02cc0bb865904f20d2c0ca417784ea09e2059c009029203bc41188ef042201a400d8007050a06ec059888b01fa0b2c3e9809881df00240a488ef065a0844034801b0b06042c077810303261aac48e813904f205dc0ca853b050e244c31a82b180120a449ff821b2472149c83a4291a2c2086c911413981d6006c0048149035e13b426b84d909a6140c2828539021e246448489130c4604e4158829120a247c429291de8563416c909852524010a4615883bf083104e61489101077e4432077c009029223bc00d8003035e001c07780ed050a0a2443494a70272065413c850309a2043c16ccc75220106560048149123a084403481af02ee14ec4899013279e17544868471122d05de00385810ee6111c23c809c8273529c03485830b0218744c4863509d503be00d81af0166036c7b040b39ee2086c7bc85911f5203bc05981338b263e82077c0091f5a3d8c0a48fa50a4a14e448940b38b06000c53d40698012052400181af000e04e4034819505b2209443480b311de03b411588bf039a256409992a681670b64004814900d214f445f81af054e02cc077836d121205dc00180070b021324200839d121614e4244823d070e243a099c2191f4d03be0348177027202cc00d80090292160c00193af0266038c248938f077a0e7416c890b01de24241c480db1ecd0b660348845057b035c00d42b58036002451782db05be45b2077c003000e03bc4124133816604cc0bb82b508a50666a1682d1105d04ce09c93af00d205dc05980090292160c00181af000e111411589b109222c4c35382a70f0e15dc0998825117e50b42774133835e08ac0348139108a148c4ac82bc80d304e442c80b302660db4a268133016604e4034810303320d841af836d14ea0b92099c0b3027201a4081819906c20d7c1b682d900064bdc01b8473026609e2034c0b306da05dc09c800300d211cc23882b5006e137c2cd82c325ea0d8463c406981660db416c827910ba135c26c802902ee160400380b3001214e420082790a060db400189ed04fa12dc09c84390292160c0d782a306ba0d841728069178a072c1388619110e1d940dfd293037d0b9609c8003035e00dc51542d982ee04e405981af247a55a4216819904f2041408184d9054505de0d7822b02ee114405940ef922203bc43441fb904a242400c87fa82ef05dc059888f0012115417286e50d4d) (ReplayFast.packedGroup 6 0xd601a817b00832704071401d808200d400e8041022a04bc2c08989012606bc05f80e319da0c8414b412f8a22437c21c8009035e14d408f90eb221e2a6c882411f899e262a08ac097003604549964041803a00240d788c1008202fc45e80e31036047c22484630d4e234446a86231dee3e6c0868cf0823f06bc7c98ced01da006443080910fe9038e00485830a0e049c4c584e906be2dd2020c01d21be00240d780410a0e038c4c588bf252243aa020c01d000606bc40889a304ea05dc4f6804121d6035c7c940418a06002400181af0b02262426782010a6a145c46686a321ed007600e8015008201fc00d812b0012000c01a88bf1182038c40d881109fe05dc430850311a2232415f950f11aa2cfc38292df0de21d843218119093e0f02085c009023d038e03f801b02560024001850704f205dc238846d08e606440a3813d119e00e43fa82ed119a210c1cd82cb0d760bdc3be40358006024c01b803180b600e200ec0410012160c05f801d0ae2112407184e8803b02fc004858104f2141c08580351312133c0188535022a230440d88bd258a007400c88830fea095c97a811f86be0d9c17641158012025ca04403584f2140c28385830069042e05f80410012160c071c63513ce544445f40bf80124dec05f833905da0d9c9d04041859e01049bd80bf816206bc33482a7015a0024373827909da140c26880bf02f606bc153861f1182234440d87f5057e11a400c83c2817f01fc00d812b0012001c04980910196230446a886111924cb40a5804b00ce2cfc29a88c30a2e1c0c1f284610a8e1dd420b40b1835e0a9c056861f00121b9c03f801b0256000c408803b006e1ebc23989d311a2206c46a8861286e0afc59f89e50c8102b6283804fa6de09e2020c2cf006200242c180030082141c13c84e908da0e7402788bd13ce18d2027c0ad009901061678031009a000c020827908e211b4239839d009e02b614280a1a13201a62c9917c809f000c01b80bf117901061678031009a140c020817b1179010602080930122206c0768860809b00247d88fa305ba3f52020c583000600dc01ac30702f622ec30c81168063006c0048003035e16044c4898b0892133c23185350a0e0a9c996809701222044460881b117a1fd400c92c48037002400181af003601a4026816f008208440188439012602844228285015a00d425b8a2d101a262c22484630a0e0a9c01b87f911e2208400c804e806b02b40b7801b009a0284422828500d201040188093012e10e410880090b060edc4068a2d097e0ad458684911052142c01a87af033102b60b7801b009a02844228285008201a40188097087208440048583035e0eec1b68acd101a262c2868b130229028602080690062025c21c821102de013400480a107760db4084810504fa1434566898b1019028603480410062024c21c80a1042205bc02680090006500c40680ad096e24840e581cf0072013a056c069008200c404b800913ce160c31993688143013400d8009182e4edc9834035800600d40278297009a002428493f310060ad429c8485112e20c400b8806809f013400d800919fe337466a4031808201340348009000e042c018824f0ef606141ae835f0682026c23f8279009e16741e8816927e60e44406404f808205bc026806900360c843e98015020602c44228171050a066442388211202219428182fd025e1e5c47c4031808201a4003804f0136166419080310b2d013e5578041809a01a4020804f0a46042c54a404f8036013402780ad009a01a40048583000602844478b0d09260db4281827902ee11b49e58523073a1bfc07185d512820e2449840e3809a0024001839d089d02860268009015a01a4001882901c64fcc9c7839d0dfe028446083891185028602680690a46111c414816f003600242c181af0baa086c050849129aa134c3538845054e0a1448240a180d2038c41480090b06122425380a501422c4c35388ec815b01040b7804d00d2002400188cf015a04c408f882901c64fcc9c78523125624ec1ce821b0dfe0e1c4aa84a7014a0284473411f809a002405681310082160c001888f161a124c1b68503125609e4236893b073a0cca056c041009a01a44a48523021625ca050c04d0036002456a8c171ff501060b7804d001202b40c5800700d20274050809f057a211405982790036160c291810b0c66047c2ce85b9077619dc286850927e60f8413e8a5106ce0b04986861900a611645a480410999047e35b8107023e1f4a05dc3190341014e02988ec815b013415e884500d202cc13c8007015a026409884d3017502b6034804d057a211405982790012160c0c58b13015a4f049f981070d6e1672056c279015a002429c8583162601342918069012210e413c816f0036000c083827d14a21adc1b782c1006a17bc28086c90b3a203422683bb0a121474566861902da086c22c84cc8317013403482bd108a02cc13c801b09a6013a0b7c04d0036437c16d86bc829f0a140df4131809a013c00d40bb8012160c1d08279009a160c0d7863301764f040828845022b0a9c0cc40bb8b0618cc05d404180824c7a05dc0090a72096c13c804d035e17bc364880d089a0e4428e82a70d72047408240b3800e11c440c404f81be0ad2026c06900120524003804d1222013c059890d077202ec353891d0262))) (q (ReplayFast.packedGroup 6 0x2c4098925b12b504c607480190b3a0b2c0988163a4b623e2098c121003a03a400c859d0596189c1228124825b189c36241218162160c00e80e90c7600642ce82cb0fa623ec4b289110c1a0466402892708d224dc001839d003604ac00384f70a8e0e1c08c88af04a212849618205270a0c742d488e310a61cc44b141198d62069400481af00a208fc17d8db91b0a36ec34b828081d302c400e8583035e038e31982a6816302c42ce40c980121aaa058c019003a00242c181af05960324004811880b718dc3534019803a0064074805b067e038a02dc01d00b611cc1db845301d2024c2c1801d0c7606bc00c859d00b6095c0f180b1000620440cc878727da3ef2074c1af0032167402d825703c611cc058801d0036002400180070b02048428f82a7025a09dc074881102a6052c54b89ab063e173c2d840e984ae06bc0cd8733044e03a2096c12100b611cc0d780190b3a095c0f1801d076e006c1538415069a064422941218032007400480e302330d1431086a681c700242c181af01930a849d5405b8032167400e80090b06000c0d7803725ea0d84334811500321674001803725ea0d84004836905da06bc334825904664f640bd80b1003a1aa402d82d70191016e0018037000e016c07180ed03f6000c01b80e3128a097417c81190fba079486f9135227a54ec7cf41199262249c49585d51379016e4a288bd11e2208447789050ff223fc23482b7064e0be42ea92ac8033167400e80090b06000c1af82c302160b1c31b86a90f0e165c3bd805b006e032400c80e31a1e349c47782dd19f90066076811911e2208400c87f88233251408c882f0fd620d44118239024104662c186370232006411c8927125a2424090c2f926310466402886b01e23ef2064c003006e235c46d881f0fee0064071405b8b3a4dbc00e82c300120d7c08585830c6e1aa43c382c706de07840648091024206647598fbd1fee3e2c133805a822b1aac31d40b1803a160c24a801b0a5e0edc580859680b70b7446c401d8b3a016c00e40ad8b0217343a6935880bb36a406b8d58803b0074027403185da1ca200ec0ad0a0613b42b88031003a000c5a0801b025600242c1800701624cd400a8037082a165c131804b0d4e04c46c9819b06460d7413886190d1a0174a598459022a01ec5048ce502c616a408c8c4080bb06042c18619003604fc3df8067092613ac3b283a300ba09cc0738ab91192256c4ab882d11f229cc11a86230259039e259881d1192039c45d405d848602fc40e88f111e60ab4230805c8263002405680b1266a1a9c001801d0ae200dc131804b03be105400a850300622d042c180e902620d7413886190d1a05a454087bf0926106c1808ae117be117c06b8dc282d3140c276801b02560024003814d08b20454504816f02c6046615681188263006c0048003000e09dc35d8311029a01ec08ac701099e2a5a074c01b000e052c1a68114816302b428184ed0ae200c400e8003168200241af836f247a042c163819b0d52078406480b101c603b428185830c3215c422980e9099e106a076c8c1103600643fa40e98442060c12e80e8815b15c400e84d508a500c600e81af054e165c23884c6803b006c00181af000e00743348093015a167416181e3274220444d18130803b00c4076801d0422006c00485830006001c2cb80b304f218d428386ab1022268ca88813186ba1ca2097c81d0f8225e445a403180624cda076c03101da4cda071c1af258a038c675411582d609da076c0ed04f2141c018801d04220024001881102620454353834c822b0d7413c85071346005419f827104f2140c28384ed00fe006c09580090b06000c003861902e61a340a68459022a120c297820102de0ab408c812f0dda01bc9988b3f120904c607682790a0e000c01d803103be268c40880150a0613b403f801b0012001c354827705ee04c418683130622053422c8115090614bc1008a0902d205be4168113055d05a600d812b055a04bc2b4806f108d04c607682790a0e000c408801b265a045408f852f089904be001800710f6218c439887d01ce1e4a08ac0090b0213ac4c485348063006c001800706be0d9c0858031008203b413c85071022268c39440418012160c5ba403186be00242c18b75008200c441a88210216208c1af80090b061aa4076883904f2188c281882d0b3a0b1c40f861904ba182c8dd403180621672076c571089213a2071c1af258a5104666403182160d9c1af801d042200242c182c70b2e02cc35582790c6a13b428186190d1a00c405892c5017e00d40868f9f04363ee205fd4310e3a2f4a058c3670012160c30c868d02160aac48088ef11ae241447c890305f2182c324854902f100d60048161006a235c47688eb050a0a1c3248ff6806b097407388f8806306bc018803511de236448780e7201100d601890df001206bc67982dd1f3a043477c4031835e3e3c675810d1dd100760048583035e00d4460801d0062010440d80b1117a167405f835f058e042c46888bb117e1aac12e88d50c6a1a2a05fc009035e4bdc1b0836904ae0bb43fa88bf003233cc67540b1835e19a4981859c8127042c19c93a0806300d4460807f003604ac00180150062204440d886109fe01bc05888bc80df0cbc076806f282100c6001850704f211cc018401d896e10e400e8ac71241) (q (ReplayFast.packedGroup 6 0xdc38b84a7018e165c2e2937f0b8614d403d945d27fe00641dc81af103a44840588bd9097223d445e88f307ce0a420c9c00906ba1a341af858313a60dc20c5c00906ba09e4346836106be06bc0f185830b3a05ee284837082f300241ae868d04f205a62c1850b098105960688de482c7006c0048007067e183a072c4331bc901462c98e66809f52dc737403b8fee228402888dc80330594072800302c600ec0f0804f0032058c1e9857100361d540b44113822603e44704177835e28946f382191de905a60b48019000603940b1803b082a072c02783d30872006c2c18007020a040c25b8b410a061364269827d18f255341ae814b04e218640b980650eca05c40df811682c705a40b180e500321ea404881030b3a05be161933482d3013c2b880e50032006c00181690a0e135c01b816f266a0b0c3aa810282e3238446c88bb1142079455c416f81ca16720b4c04f0ae2039400c801b076e05945b0845282cb013c07293430031058e0728596828f2d4c0a9404f81ca013a090c36106d20bb2072c46f04f2006c00c836d0a1a03940828677031e31e400485830261039600c86770a12039416080bb04e103961b680190cee006c2868b61020a063c09080090b060394085954d02631aac31941218012160c0d789e7247a18cc15140e58a12160c30c801900360db42868105031e19dc5b080090d5618cc52883670d1a007407c80e500b600cc9f7889481f3044c9f0860512ad016e2c186330c320204072803300b62f4446540e58b0618cc30c89112512208c0b08f5881033c2489d82672121016e0d7805b21e60864730405b80120b740da90da806700248dd923b05ba45e200ec8e311b2238445d951d11da23ac08983270a920bfa00cc01d035e0a9c2c1801906da0024589401d80320db42c1863700320db4004801d0d4e1e1a00ec033003a00641b6805b01ca4fcc07c83e101010396a31801880b70064237805b04f20f8400c405b8066240400e801908de0db400d812b0012016c41082790a124fcc47c808105a2260c482812111de04b447e8a97027e559c42380e505fa0592096c64d090a48d2090c01b0012160c0a3813d186230ca040c1af1f363e2c0e78cd280b70064237835280670064237827900320db4040888902421e1c02d8905003a2404286803310420b440cd8091012e1fe445e82390b2a23fc2ea846b0ead048623780090cce00cc3544081803a0064237836d001202044c182790f0e016c9f980f98d9203a60d7873d0971020600e801908de0db400482790a1a0b4402d87870c4a1aa4019889880b71b8c00c4033835e0d7c1b08032803b00641b680090b06007402d896480670f840f1401d80320db4349878700320db40198895003a160c349863b08de02041a980b08103257400d8009000e05446188c9111c60c3c18988af12c606c432390dc8067007400c836d0d2602043c380b10a1a00cc62640b192ba160c349863b11f600240d780b1122219348df912d050a3fda058c95d0aae160c349863b11f60cc400d812b001206bc09e8199281221d47d58f9b030e232c10d92b0810311bc00d8009035e001c0a88c9102160da40f183e104f100762c1801906da1a4c31d88fb08de06bc13c87870a1a14244178951003a214c0728f1b28623bda00ec5830d2618ec00d8143027e24440cc88751f56505c7de4019803604ac00181af003a0064058859d05961f4c0748121025a3744098839d01f2249c4028965126e22bc232805102c6051c0a1887510a6504c2a7835100fe0204164416385961f4c402893700a21ac423281a5000e1604200895d180e155c366860c81f337442c1863b05961f4c1db81af02c624144a08931101e22e423084f100a203e424a8c0081f3006c0958147028621fc42d855f01f22d5c21d41639ba2160c31d82cb0fa60edc00d81af02c6189c0b481430e6e2c2c6c641698396160c24a816882c715743588003073a006c09580070b0223c43fc88f3114613c423081a500a210ec423816302861b342008c068263167400c82cb026105a60d784b90c4e2c2c39e8fab1f162be47f7412d80321674165812d0263049407480190b3a0b2c3e980b1003a00242c184ed2782142c3c38a9726660914493880512ca25844a888e312ba11a40d286b109f214fc2ab8a98825b048400c859d05961f4c00e83b70036000c00385811b224c4409e81432932026420094eb0249048607480190b3a0b2c3e980b1003a006c00485830006001c096812113fa4c4413884a1024a496c30c85a909da1e1c346824512c6258447184af0fb104b607480190b3a0b2c3e980b1003a00242c1800308da09e427693c10a161e1c54b839f266609144ae8619124e20144b2891112a22e9c2348974824302c42c1801d01d218ec00c859d05961f4c1db8003073a04840988497092205a40b8812d0ffa1fe41c3862702dd05c60d784b9120a24c424c838723120a147e6412d825a05c4484412d834a13dc23285470d6215743ca87e7035e160c31d83b7092e124425c817111e2189c265812d05ba0a147d541718b0618ec1c3878702df462406b8fcc82d306bc0588583003a03a431d83b7092e124425c84f70032167416587d30012160448f88f30ffe242c4a084690c4e06944ba8245127209e429a88292ad2230c277828505a904c600c859d0596) (ReplayFast.packedGroup 6 0x35c769406f8b261bda026cea91d3a3a8469e8c3f1d4900a62c18105005201340cc863700de1e1ca05406f8b0618dc00d8009000e1f440a593ab06ba05ca026c01b0b0606bc0038118805300b4037801b020a160c0d78007009a024c1538669029618cc0b58345298a00a413b404d805a01bc00d810500320ee42c18007033218dc026814b02161f443c382791fa63acc7de8f8b0a12099c99092f8809b160c31b8199005a01bc00d810500320ee4004814302d601c4a6293ab06be09c430b80f9009a221207cc019035e06f497c8ac10f1a547c80440bb80320ee45fc40718b0618dc0cc810500320ee401680090f0e09e47e98fab1fee3ef428482dd022224241d2891080df041400485830c2a1244052806f00e2066431b80bb01f21e1c29a8fe5288a3fcc9408abb11c103e600d8143014a006400480070b02183c6b483ff2502027c033841b02b2277c56040718b06185405284910032006c00481af000e160404982a70cd2052c319816b068a14d413b83ff250201c4033809b247a05640b880f913be38aa037c01b020a160c0d7800700de046604982a7029618cc0b9834506ce0a82037c01b020a00242c181990c6e02ec0b9814306ba0c6c03740bb8b0618dc052801b000e052c61387d10f0d01be03786a90f0d020e00c801b018a4d8c31e407b8032160c28181f080df00247fb8fab1f7a3e2c6ad82dd03ea2292016c07b019201ec0cb8019003600242c1806f010618d40ca802d096e043c13c85050a0e0ed405d80eb031a130c08c812d231239cc8a691cb23e247ac0adc2dd0cf904b62c180830c6a00b403782790a0e006c03d81950a0a02ec0c684c3021e065c0758119025a164c86c412d8b06020c31a802d00de065408782790a0a006c03d850701760634261819701d60464096815b0a2e086c9ff415b805a09e428285c4825b06bc16c4119801206bc0c58183047a04640ad828721be0b7489389591c81046600c800911ea2084480890511f223c424d845b055a1ad42b0827b070e211c479831f0f12171c2e0868d114623fc2ff82350d6502ee00c810f0b0618d40cb801b271a124c09f812d0176046400c83b50b0618d400d812b0012186422c868d017e0bdc18e88f51042240448288f911e2235c42388a308b60ab435a85610c16045c2a5827b04de1e5c0d88ad11e5102ee0d7859d017611641c740bb81760d3a096c1bf025a0024852909321ba069416e88ee825b04b42c98f2a825b116408cc0bb04fd00b60d180830f0e06542c1849100320ee431a806f00f6065c00d800904f2066c016850f023218640dd813f0dc602c407488ef120a23e409688fc816302c44b241bb801202ec34780190036001c2c081510a6a09c41ff82c711250466004868d13f60c7c613402d8f0e160c31a800902d21434346859d00d6091418f831d005a296c48888fb12a225942e281188347020c5d18278832b020c4e9819529fe041a0cac08313a61e1c00c83b90012160c31a807b032e06547fb8fab1f7a3f4c16e8911121a0e943718908832b020c4e9878700320ee400487170b0618d403d8197035e09e40ca8509010e062497c81a321ea420c1349128834702fc14291bb04da42920cfc019077200240d790df097243d489682dd1221065600c83b904f21ec428484a70a16041c043818925f21b1400c83b9035e402412e8267222224420c4c1af1fa644341429196810f00641dc88d7037a3ce48cb82672181020e037807b010e0b0c5388082810f160c0d782a32742040431940838012160c1b382c10c321a32037c07b032e006c0048583035e001c0a5831f0d1a09e40cf89d30c3201bc16082a309b24e82037c009000e006c0cb814b063e1a342c18619033e043c2838505096e13b42ff80190b0205f43c581950106056c0c4806f1296188c4a7406f835e01bc03f80870456062a0c4c87b0c4621fa037c325003604ac0c489e500dd056e48c8623123901be00d812b02b620d40378015060d056e159864281070024003801b032e052c18f868d0bfe006409588f510422404477890510ca1584156808328fe2f9c382408390ca006447a807f0106056c12687f8832b040c2c186350012001c00d819702960c7c34681a3003217fc3c481950a2206fc0dd88f510422404477890511f223c42b086b513320cac22d87bb0f8a1e5496885470a6e23cc2e088fe837f06bc7cd80d721e906ee00c83b5034a465c8d19263237106961429404833f17fc00c801b025600242c18003035e001c319813902121e1c0b481991fee3eac7de8f9b05ba2464411891111de21a448689990ab60a0c4f28186832f00249ea419580360024003814d02a60c7c176407b80f609e20c9c18b13720a240e640e58032001c04f88d70936056c072418b91aa234431188bc82f70a240bcc26711ad01ee03d817900120d74346868f06c20d7c00c801b0b06001c0bd8ae70a12140c38b84a7020a062c9bf853502a6195c19c833f013e0c0c8ff81990f0e3e2c7e989931d65062e0bc807b003605ec281810506ba0d841af80190b06001c0b9814b0cae0ce419f809f23fe06643c380c702b237f20bdc00906ba1a341af858306e101ee004835d0d1a0d7c2c1827902f60d0c1a581930f0e00641dc818b00120d743478347003609e42c18635031e0cf40c881790d1a0d8400180070a1e))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c1438e7f1ca2086c091403399623a5c7148e5f039e0a1c444402d81fa006c0c780fb031a160c0d7811b019218ec016822704ee1e1c019404d835e43c40688ef2806700641dc8005000606bc0038033152a177c23d815508fe11dc0e589fd0dd6179c02689590082048c886404d8412001c00c858107fe0ee473f82150245010610489591676359444f40339eaa03448dc402d800a030400181df14650016002804d00ca01ac00c8041077200cc002801b0012160c00180070b0218dc0378071107a09e435493c10a1614340b4802d06ba0cfc0b19333073e1cd40a583ff022e05cc4c78067037a1d940ac8287137101c6020806b0f0e09e4016c0410b0601ac0028637005a06bc285850d02d24ccc08980bb010e44a414291ba80df01042c1806b000a18dc019802d0012000c91e8075024a496c9e486170a1a044c6b4859d073e1e1c135819f010e104c8dd406b8082160c0d7806b01c6084c002406b800a0b1402681af068a0a84032c11d04f1016e1848215113d01360028353000a01ac13c40418cb60012019c0050cb600141a9804d000a006400d8583035e001c01986370c660b141a282a1031a2934558814b13e609e40b5811d010500ce00c801b000e01040198191013d00ce0208341069200ca020c005008200cc1628a51027100ce3c38032808300243544033805a006c530805b009a00142c1806512222584020926f0c2a25443018032808325842c186170081019600d8a61000a091413c405b80320ee44a68963125e240c02d8976809b00d4026405b874a18940c4404d8216001400c8007013a1f4c2ce40358046006419d81850d3d008e0048120803b006471482411c46388421e88c4800b00b40d7800500460d0c00e8093054e0a841b382c3058200d413c804d0ad6044a026c4ed0b06185c30f805b0ad6013202dc009035e3c647848ef51eb63b8416e89191046222c0e787c0809b006c2c18459027e05cc249805b01fe013202dc00314b90136068801907723eec8ca91ab1a1a12fc086882e806b06bc153858314fe20f4319402981be431200ec023000a04042c18009068604c400d800504f2008c080818d005a00244c186b714a2130c08582c10ad6160c30b80190006001c00e811300b6327c448889d0bb2158a011c005005a006400d80090b0606bc0038581004603ac0c6810704f2140c26c84d70c2a260c05284c3022600a409f813d08060c0c01a80f90066062c026912b28e248da01ac009035e3c2477a8f5b1bce19e47ac40298b061854052811308b205dc7844023800a00b400d8583005204fc13c80350c2e008c31b91ff09a2044c22c8f1901be3d2a011c035000a00a413c801b027e1f6c01680091306008c4e9845900dd008e2c1861700320ee43c38c270a12008c05d808701e224444b089630083238c3028032806b0014014827909da006c09f87db005a00242c180a5034217fc3d884a713a62b9c8ff89830f0e00d4a02819f001203a4142891112c6259432491be806b20844808903120a23bc42382ad06d500a6016801b0012160c0038029014a185413c8509006a30c40a84035a5f64e7a014c005006a0d1c01685830032006c00482790082260c03d8065077212543c3813d016200a4371850901d2144c3bc817900dd00d601685830c2e001401a827900ca47fc08984591e32035c758406589da160c30b80190012260c03d83b9092a1e1c61392ef004600a4156896112c6259442988e312ba18145654035800a006c09e802d0b06185c00c800704f213b401a861f0c6a18dc8ff846309a220f425b8113021e027403280810eca3cdc7848b771dc23ca42b6812e80cb0c6c0328c7c806b006c09e80190012160c4c1807b077212543c380b100521b8c28485130ef20074133806e805300641dc85830c2e008c5ec8086800b00b400d80090b06001c002814d02a650240858311273e0bb430b833f067218d4081802904f201ec0cc86e3017500a600c8007013e06bc0c5818301ca064c14380c3060a25648914005805a006400d80090b06000c00385810052274c002948f04f218540528113006a01c422c8143018e1364269853507fe263c040834101dd0206052817101ce0202063c583005a00a44e98615014a000ca478279022600d40388459003200240d780070b020a9c334859d09a21ebc0b78535013e00dc1ff8067018d01c613e8019003600240d78f091dea3d6c78c82dd01be06747a5859d1bce134c3d7863c806b00a44e9802d0b06185405281130006001401a86af1dc100d6016802913a6523c13c80350206160c30a8003000a0294089801900360024003858108b2050c07c807109a214d420d83ff0102263c4f380e680e302940198071009a03347dd404d809a029414382dd0102235a026c1af020a437a01ac1030b061854052811309da000c00281810032006c00481af0b0218d40be878b009a01bc07c803521be44ac082c2dd21e503e60b08822806b00cc01a84ac817f164c8c34035850e00d44104071801246f47fa817b21b501be2c186350c2a0294004806f017e240448188ef120a235c30286491eb501be2c18615001206bc86f8ef51dd23be416e8bec809b0294288801b035e0b3c0a18459009a012c03780bf20123ba2037c01911ea240c48288f1108e0c2c2a8856108b625f2026c04d00de) (q (ReplayFast.packedGroup 6 0x760268053005a001400c801b000606bc00385810bbe11ec23f84770bce17b4017839d07fe231404e80ed06060074aa4803905724c4444f81cb00820c2201cc003000e2052017c00508fe006400d81af000e08ac3bd8191013500b60168005000e084400c809d016601ba016c211002e001400c8009035e060c017804d009e0074029802d060a016c23e803902b2073c6c990df224e0b7401d405b809a005c00c805b00ca0564019819a80cb08ec002405b800a166c23f82968073005c0028019000e160423e847502b20ffc0cd80330071014e00280192671013e017801904220014004804f152a1aac1af83610f05013e4ac802f0032001400180070b0211ec23b83ff073a019a026c017000a15c43a08126805f0064002801b0006001c2c0804d08fe11dc0aa85e707fe1bac2509311005e256410a404d800a0f7c2cb402f803208440c18017005a05646c9803b005e1fb201dc019121a02143fd402f81ae060a016c183002e035c0e6401d802e035c6684017800e00642c08005005e11dc1ff801b08fe2ac400e800308f600dc1ce81af0456005c01682970076179c2f68815057100ee4ac856e805b005c00c801b000a00bc23f8ab1000e160423b83ff08f60ed40d7822b060600b400e8003006e096497a82c3058e042c24d805304ba517c48640178032006c002802f08fe2ac4003858108ee0ffc23d83b5035e08ac181802d003a000c01b839d0012160c0269311002e096497a82c3058e179c1b3810b034e1a3c5f8803b0c2e558443580a319c5005e00c801b000a00bc23f8ab1035e08ac003858108ee0ffc00e800308f600dc1da82971962346468d8017087e2002026c005005e11fc0038477000601344fe878e809b001401782550a5500e600b87f0805f01bc0174035800a11e42c080ae805f00b400e800508ae006400d8009035e001c2c08945156208ac54a859708ea0f341eb83df07fe0c0c01780b702b2005c0c788010fe21fd440787eb10120e4c11b8561066a0aec3d392ad25a20bdc35082ed05a61fea00bc019002e231444194511a3210fc68d4017803206bc042882b1122005c677821919f100be00c801b1562001400e81af045600b454a802f0b2e0f34003858108ea0ffc18183df0776160c00193d900660bd412884a106ce042c16185a9040a040c41d86350a9a012c0ba80650bc201340c58287010a23d2017c019035e006c558822b005a2a540178597000a00640038581077611d41e683d707be0ffc2e68d191a2632c468d94af1a4100ce002800306be0d84a5a92f4805b0024355834b005900be0d7801900362ac4115801d000a2a540178e4d1c5200cc69b81f50b261f7445383d7047a227a019ce29000a000c0038073059900be00c81af00362ac41158a95003a0014017934b060a001400c80070b020ffc24085cd079a092c2c6916e805f06bc11580050036000c2c080ed0fea11d405193110b9a069a016c01d0012213a00ec019000e00b4002802f08f2026c2b8847701d606bc1158159003a25fc20f8209061222ac42f889f2aaa22ca00ec005005e11e40168019000e026c0d7822b02b200742b8837308ee016a00ec005005e11d4001803308f200e400c8007005a026c2b88373003600241cf8379083a10ac10494d10a6a122497f8109014a0e340ac801d0612277c450402f806600140018559005a00cc01a8007003216041ff8005035e013ca84802f079e08ac0ac805b803a016c54a81fc80b700b400d8009000e1a9c355950f053a054c08484df0a69013e00c8005159e120201ac007003216041ff80050036000c0d7847b02aa11fc1ce809b0bce08ac25081592622016a019c02d000a15c400c801b0012001c2c08033006a11dc1ff804f09be14d403a404f800e00642c0800508ee0ffc038847f08f615c49a78007003216041ff809b00060e741da84b7001206bc11583030d4e056400e804f000e00642c083ff076a06bc115830300060e7424d8067118a145c9dd82871ce5019e00c83b5035e209c033856f00d608f2038c009155a00142b8801b000e01d201ac02d000a006c003807b006a1074215807129a100d60d78035045600b400c800500f611e40ac857106e611d400d80070102054c038897f0e0e0824184889f114e1fcc459856700ce0a6c11e4081835e008ca50859a80f700b400285710032006c003858107fe01c403ac153021604a2038c1af006a08ac01984b7005a00640048583000614d4993848909be0c0c50286a7152a01bc0ac801d009f38ec6588e7b009e3a5a037c745000900d601680050032006c5268ab10d3e00d405a835d163501ae21e83bf1245019e2ba8e7a806700b4002857107c500b60028571005a00cc1b7812880cb001c00c8581000a11d41ff83bb035e449474b9175241e488c10c843f156900ce07e801b031e03ec0048583022a006c0c7818d035e089c01694a1003203f41dc80fb000a00244c1803300ca38fc71d8e411c661a5454a894f08f6175a032c01b031a03ec07e802d035e52840c782270012260c0198065009900ce019806500ce01ac9558219060a0a1c67c81cf111101ae46a94651179019e692917518be4362032c019077200140038581152a126c4ac847b08ee235446288cb02460ffc220862723f100ce00c83b9000a001c2c08033152a126c23d847707fe) (ReplayFast.packedGroup 6 0x52437f904d0d2a10f4033851100b64144829904d0d2a082c25386a704f22bb42f3835680ff0204039807f017b164c04040ab8bea00ca039c5932091019e32883ee809b013405e8067009a02ac7fc9015024e01ca033c04d00cd02ae0268ff90b2602ac808407b8b1a40f2026c065009901ae21e80c125150136035804d002e01ec097906d026240ea09cc9cb079200da098d0672052086c06b8af51eda1c7c4cd80c120ad04be040807b0166049e05d83d7291e26da064c591205d01ee00b85f700be01ec09380c902330464056412d819a03447b241198bee12a42518d81185609c408c82c10c690326814906720ca032482b412793960f7466c902920ce41940e781f7254901ee2fb805f20063fec803900507ba086c80080c1087a1c7c3b48b2b07d649ec6ae840517de00441ce875d0f4501ae035807b26c9049692181b3272501ee3a7806b80d6049482480172046413410d86ff206a07b438f80c100f6411a092c06b0b26400c7fd8017201a401c10d8125200210f4061871f15ea3ff2092c40700dd01ae03593650e9e01aa001c0031025048e001933a8243000c2f2411f800618ba08cc0030ca5045e00194cc822b000c0af411380061f22088c00303d5043e0018718821b000c960410b80061f3a083c00315c504160018b688203000c58740ff80064aea07ec00325ad03ee00192b881f3000c59840f180064c92077c003162103b60018b2c81d3000c36740e780061c32072c00325d9038e00189068017000c00540c1843610f4061406b8096000c0358a6500ba000c532870b1ffd01ae035804b80964122035c003009a005c53280c100ba01aa011c4df00461252064c21b087a3014063c71f01871e6c635406b8bee3ffc80290072002102c035827d146e323a060c00307064b042fb840709b627a431b86a50caa4ca415040bd81a63ada055c37d0b22163480d8041202d0136026900f01a23ada039c59120350136026904301a23b2a026c04d00cb034c06f8eba809b0204032804d015601cc05940b781a23b22039c0b1002e12a462a80bb077601cc66b80d1196901ce0e780b7017a549406887111d723b1c3908072817b40fc81b9021087a492c9c940bb8a76540205bd04501a23b32055c0ab0167164476480d1208102ae05580b1a07602be0688ec281570f2425487c30ce24e3c1cc4093887a08c2040cffd01a23ad2032c04d00ca020404980aa815b1644a4940ab8b1a034c762409386fa01042c88bf281030204049809f8b1a4192049c37d010b01042c890688103005c0408084811f1444043c4b724c502160018a650b22163482c907120de40ac254843d0436315466d89b7039e12dc49040838fbe0dea040c003080e29942c68ec5019a3dba02fc00300bd0196805801700ca1d24801406580062994027404d809a4d940268065002e412403f9047202241448299035050e408c038904c80ff40d403dc40701ae3d9a03bc6950f7901362c9804c80e7086c57a404d8e92212c032804c80e3086c039406f80e23d7a026c04d002e164c037407589ba006a037d003201a3fec803821b00de01c47af8407200201ce0e0843d14da1c42038c0d71ff901be1438ffc80d7401c7fd843d130a086c9278768803300641db404f809e3fea033cff90b264042032c05315161d2202ec5930939016e2c8904e80a7000c0298fff2092299424e40538b26000c8018a650ea5013e03e9004809b164c7fc404b8b26400a01dc63513ce072201cc5f100762f942b981d700721ec425140418006319a01dc3c90b3900e614a82771462072201bc0030be22c742ce835f05860b1c31a8e0b0ca61aaa01ac443043e2482019c0030d9500b600185f907060a7ca96802d0c7500be0018586805b14ec33185868047000c1c1869d0d9e198c4f4401d894609c46154017802e40e200dc5f529cd006608f83b4802f0344760400da48210f43db400980060e047044007853e49fa002c00d00070074002800708ea000c23c8037002e15c43a540078036001c00c858107fe002400e802d002e00140d783df0dd6120405e80b9006a02ac02e822b113e301c461401b800e00642c083ff001200740168017000a000c23d847f02aa179c017839d0942230c03b889f180e0172004c02d000a012c00d800908fe179c017820904a5006e9a580048013008c025801d005a00140d785810066230ca4a8009017208aa004c04b1706082400c801b0012001c39b8789127e00e404d813d027e242c49c864b171100e65c1802d1186005c00c89f102ce0c22011c04b003a00b400b8005003200240d780070b0210141ff8039006a082424085c9292a0f3c18e809d060608141b080230cd2066c35588bf117a056454a87ed050a38ea01cc4050066001c00c858107fe012c00e8015000a006c09580090b9a00e4240873707b21e245c788b711561fcc459803b00fe026c5b3813d027e1b8445288b10f0a05fa01dc02d113e001c00c8581080a0ffc00b87ef13e2023a01cc581080a1734019800700320ffc00e802d000a000c0d7847d01720e745c7822b113d00ce025801d002e001400d8009000e16a410480ad0d1e1e24189835d0e6e052c05c819a803b00140e8801d009a0014190803308fa0192019c02d119e005c00c801b0256002400380330fea02740cd86ab10c2056454a8b0311a9))) (q (ReplayFast.packedGroup 6 0x4d409b929882771c7c3b4813b2539051610f843f24a2490c3cd8b29028a49e20d2c5932399066e2c6919c8333034c78840c38886087c06141798b1a05e20c0c591242d05fe2c68fde82f31644916413b82760fba0b3c5931cd1050e2c99142820f164473e40fb8bee017a057c5912341027e2c891e48087042c0578107039a010c04f80fb07b64b82083c043013e02bc2d2816701f742ac0de900317f6290a057c09f008602bc07d8381037a400c299811701ae3e0a057c09f008606f48018ab30872012429980fb015e389410c8107219e0a1c0f18b0881f7010c04f909c815f010c04f908c8087027c02180af0a662e945fd842515661b440c440af8b26010c2998ab3174a1b4407d8143013e0e0408b858d01ae1bd2021c0fb2a1a010c04f80af028703ec023809f02862acc5d285330da246a489a8593230226a4212872b254a073c0888d06828703eca868043013e40ea07dc0fb011a027c02180fb02862e945fd84250311050e2c985a502ce412207dc09f0b2605e45598ba50a661b4407d8e6b0846050a07dc09f0b2605e42998ab3174a1b4407d8db308461cb207dc09f0b2605e40bf853315662e943688049070203ec21181830b1a013468e40fb81f6066a0bfc53315662e943689145084606620bcc5930086027c0bc817f01a237520bfc1d7013e010c2c9817f02f206040688d3e830317ec29681f501ae12542498981096e140c00087cb1ece06940c0904c83af027c021859302fe05e42d283811ac638340fa810d20d60a1c9e84179a07617ec2968495092626042818001206a05e43e341a58bf614b45528495130205f4823417f8086164c04f817f015e01742fd852d092a26040be902282ff010c810417d89a605fa04fc381013e077c5598ba517f614cc21c842502fa069410a806d03ae422484b90af03fa3df210ac1a50746027c0ef8ba50842114c55941d781b2181a0d2c17d18d2027c0ef817d174a10940d281d72151069606f809f03be05f45fd874682fb027c0ef8ba5084a2acc21c853317f60e0410a821700da164c0be81a50b1a3f1c0fe91e2842f2e942128bfb070204042c9817d01be02ce72a8d010166460a10ac09f03be2e942128bfb15660854225815480db03c40368112842b05d404f81df070204045d2842517f6075c10981d70716073c06f8e570fc64642109c5932281027e04f80df0401082e62e8e1e840f163c86b420181a63b4a04fc1df0402027a102c58d22a50806299820083fb086c0fe4201808e53440c6817581be034c06c8ea281f716941c087b2813f034c06f809f0b4a08040ef8ab3174a14cc0248439084603ec97e81750325077e0ef80648403034c06f809f040a08040f881070a660124559843902eb0864a688f1b02ea4adc524420581be473a100c0df03be18fa0fec285097e28b20fdc5911c2507c62c98e548357164c703409f81be07840dc809f15662e94236842303e20824243822b2a2a146406280d91be2355c7cf8ccf255606aa0f8cba5084607ec0ac409f89ca07840ef809f03e2000456e41f18b4a07c420081fb93ae54520f8c5a50af209e426b83c707660fc41cc87d50a16215a0f5c59303cb03647d741e181be07820f1c17529a107862c98bd683bf120c0de41d793ae261a07dc5f701f506fe1f0859e837b010c5f541898b2606fa021c189008626040c481bd01ba033c2c980e31e4507460e59392839b010c2d2882912fe0ffa0dfc58d23b103a67f180e91fc906f60c480dd0b2616940b3808d26d506ee2c981b18b1a3f1a0d7c5930349069e21c8211124106962c691828347164c8c041a18b26066a0c4c18901ba011c4c08124833f1634915419d8b1a3c120cdc59123b906662c69164831306240cbc0db019e376a0c9c58d1cb906260c48193032e036c0678d46832f060c06d80cf1976033c06d86eb084606562c68f148327164c0c7c0db0317033c786418981b606160678efa82f310740bc4183839e09220c0c44315f649ea0bfc0010f9505f62c6914682f716347a3417993a62a720bbc443043e29aa0b9c591229505c606d80c181ba03020b7c5930b2239c20b4c2191809059e0088425135e1d0c1b2839c82c716442c6920682c316346df415faa2654fa0aac59302a905662c6919082ab16348e241438b1a3a2209fc58d23f904f606d80cf01aa3a8a098c593238d04be2c8920c824f164c2c891c8824b036c06041198b2246aa077c58d234d03060678f12817b469c68380b3839e1f8a058c59323b5023e4db808f041d02b6290843d04360fbc0e981250ed101fe10d843d00fd027e0698ebe80ff4904490875903662ee2037c2870651013e1978528807717c401d404d801e002a025c04d00ba0134397804f00de012c81d81271101013e03f80df0096013c03785f700be027c2fb805f023101fe025804f0bee017c03d806f80de0136027804d005a01fc042c0df015d01fe032903a809f013c0598080809f0194058804b009e049a039c3d7291d013e032804b06fa005c0279003205241ac03e808520c9013e2fd805f00fe01cc056804e80ff12a4077820f0cba2dc2039c0ad2015017606b812d1d35014e1118c4e8097014c545804a80a71d24025c04b00a640d402dc0d11d79014e0298593009a01bc016c4df0059014e040807300fe014c0408017017a411c02e905120a6) (q (ReplayFast.packedGroup 6 0x7f412c859322fa101c12442599e1e0d8c3c08f1b00fa3c5212ac5310706041408b82518482164c124c0cd1f5d09062c98f0c83fb092439c41cb8b26035c7e141a79f66053e0668f1082670254122930b096e14c41c18035008a010c0e58133009a083c0fe926119f6073c04d81a7029e034421e8f06834f16447d4413383960254122930b096e14c41c18035239e094467b81cf013604cc142856d0481026e022818d01e2044c08b80610132069c04d4251806a025412283830a62473c08281170467035c0688ea08397025412284830466020c2c881ca8467164c1194245848a00d404a8045031e0134128825504b2073c06880e304b7353457c8f4884b30344661425781a23cf212ac251048a094e0688f0284a3037c122c035012a01140c7804d03c2091468381cf23522be40718da6848f03347da4245806a0254022804d01a632ec07181cf1a8e2be478b41e1a26a034c77d418f83c2063c0f081a2846745041bf85910b1a452c020914683c710f410d8a2c831f164c6b540958086012c01a818f012a020c0f180db019e3c4478b80e3087a351c438875b041e26dc78a8511096e10441f441fd8b2216348af875b22b5078e06d813a812b02540218125824a012a0c7c5930086063c025401f8efe0fba00cc01f003105fe06d917c82e7164c8f441678b1a164c8f141458b2605ca09bc593230903fe0088adc806717cc0194095808601fe06e804a809f16347564035808601fc01a804f01be034409b804b0b22378c298820f1bcd00d603f804f008604dc0258645028a03fc04a80df074603442c68f3d26e2129401a8f3f08aa07f40f140ff828a01fc1be804f008604dc02580df01a2059c78585f701fe06720b3c2871e064c2c25b86811e0d051603f804f026e059c02180df028a020c11980d701a23d3407d899b02fd08ce1e48645050e035c0688f3d16660ca20a2c0df06fa05140688f390bee03fc119414584321914143926901ae1c5438892650e421634068824703d20ca494e81ef088216441678f37028a48120e5d15122aa12a49b84167809e037c06b80d1039501fe0278043026e012c129824502ce09442c980df1cd64c2c25b807f1cdd094e0278043026e1914122824904a2025610c843f01be035c194828304c2025494c867514510946027859301be093606b80d103e5092e75384df1e7109262c980d11e4100d679e83832616040425b8f411982073c01a42479e7e1e0479e4245809e090e2c9824181a23bf211ac6d70d8107ce78f8f23080e3a920e5ceff1e06101c75041698b263bf20acc5a124da496420285df0f5905165c5931524d904360fa81d281ef04e407740b38b1a0902027c10d046a010c09b804b01660e8c56281930c8a4aac09c814502b205a40fb8aa30e3e0a2c0e9840f24a24a3c594808b01ee013a0acc645234e46c498584b703e62ca20a2d139226e44d42fd930b044212dc0e78b9d19ea101420586eb225d04e62c68384817b2f3c8c740b3821a064c11a810d0166056409c81af0106272c05e4139a26a44dc041858b225d02ce0a282430272177c0e580b31336272c12281cf0b1a34220e5d139226e1554202840b082244bc95e8d8e82734bf409c80bf13362d7c0e582458fc603647db4139837204e4059d2750b2602ca121d191232616b489842418b2246ca0a2d2fd028a08de0698f1a828b01f41c2410d846a010c09b810d009502fe2c880be821b051472f823708aa395c562810d0486396c98584b7048104362d0810d1cbe06e41158e430436231a121ce5f1cc612f4120c07f1c8508de2d0837f0f66075e2c88e60828b16840dc8237074610fc22a8241028a04343c08243235105160a291a90a6212d411f41458b42087c0eb8245028a46b42fd930b096e19f42da800c828b051438f876918ae089c0f78405258e06cc2ef8b3a83af14442988a8503ae46b2122d1350a6212d49304241887e16840dc8241021a08aca9e4243843e08ac4634241887e090410c824323721ab425e875912421c840d981e88487034c03f84bd1e3501361be804c8483498489e84bd15ee144425a42378b4208dc120824306fe1e043d981188487463c29884b5292109062d085f700661e048c7423f8b2246da11bc2370477034c43842398bbe2f1a11bc5a10be600cc5e74235808604dc02582370a624c2c25b91331cb2191410c82350336463472c85a9233e2b140f983ae846b1e0420386e5233a3ecc8d1823524a508de02181998332466a0f9c7590dba1c843ce84431896315c5e380890bba0cac0f98b270e7e0b8a11ad24502d108ce2c68f32844f11041f54137826e065a0fec00f0bf60de4a358a04839b16442c991d282e30f2c248413781b605c40fe81cd019e17ec09b81cf1e2e08864d380350e2a12dc93282f1092904de09b80cf1975085e2c88f08839b010c0e641fd81b605c40fe813b0106035406782158b263a92041c7810106129493e82790bda4a0c338420d89b6538c248857108a24dca0fec171080e04ea0f1c5a104f20f5c21485e7090252ac2e641df8b223f2a09bc0db026d075e0a28768826f04dc02181cd087e04d40c241cd819e3c420dec5931f8504de09b89cb0277033c7874137819e010c0b881370276101c1068439026a0354750413b8b263c7a09bc5932382101c06a8fc2826b086409d928f0116) (ReplayFast.packedGroup 6 0x34476842d78a5e083a16ac50d16c10b4e10d81c0859b3b7c06990ca80ef131403b421f8886087c53442cb88862f1a163c4232a4620fc36342c5a6c62ac2151d4d305450b0e2d1804710521c1c1ff42a78b12435a151c82907f9096e29a8b1684a7037c01c40ed81a23bc201cc0190b76083415380190072094c15180d101da0b0c16281cf04b50b1600c8cc28587034400c8ef081db0044076403984a600641518591058603fc33883c9087203440148d4d251a00e41628f4f1e9a0b7451d8f48858b00647a58de3251a09947a787b105ba0e6420283948587163400c80d11e8d0a8e2c982a284a70064129422993960a9c1148bd70b260802114c01904524602153c9cb054d0afe25b811a854f037c153801901a2164c76d42b781ae3f12153c0df054700646b54269a71a0ee2114c5932139062e0c59034841b0f9405441bd84360afa08dc18d008a03c45b08a610236008415183410131024629d818d079501e60488078829f4c2c51e93708037168c4c440198032006a09bc531096902ae1628f80803709a400d4075888a4ce200dc01b015601d41538e5880eb01d405581bd080e3dea03ac0ab058e02ac03a8001029e26040de90a705a641e409b80d581aa3ff20dec14f058602ae05581bd01ae101c7c341378a5e04dc2be8991171a0b32055c0ab041a035c2038dea841b02ac16580ab01d60ada055c075097600040de80d7041a260416a80ab0452101c7c54229843e0a1c63087110e261e743d0822885ab0b542038f7685ab101c7be81df0b1617d47c285a314bd083606b801b041a3e02055d0b50b16163c86a80ab21b506f606b81bd080e164c2c681df01563f1a166c9b1091d04dea93852f14be124c1f98355076901d603a8137058f46142c990a0826f01d40a78137054f0b0c70e413780ea04dc0a782c7059a429c83c82d31ef6043c25d8ffd214a0a9c84342d3843e03547fe852f0dca429434a862b04160b4625b85f509290b3603a82c3029d0b262d1802e8587082c0d780ab8b4602aa153c2c30bd5081e06d900c826f053c1638075026e425c2c5909f0b46297c2fa8c88826f04dc25d810f03e2081c42891cf0b263ebc37f82c92311081e0758593054d01d606b8207059a01d46f542cd840e035c165c5931be601d603a816e840f035c16682cb215e3e1c03a820685970b3406b814f058e0dfc25d810f00160b4406d92a31ebe0b2c80542d19f1a42d403a8c5a859b053c166810f0b264d72166c0d7029e0b1c25d810f059a164c37f82d101b64142168c0db1ece408c164c2c9264d0b362c980db20a50b2e99382dd059310e451d41bd80360b2426e81bc8593539c2fa81cc858f042c0a742c581ae426a0a7c40700360b1400d80d7029d0b167e185931f010b0e21c932685833b842c48edc857f491c57a42bd8d862eba15dc0d721490ae60668ed2856f164c06b8df2856b035c7c542b383ae3872158c0cf0095077e158859303bd0ac67c4858f1ef9082e05f93b482df05bc105426984d22f7204fc6e90562027c85642b18b1e164c86942af843a1b6a156d03d01aa3eda155c13d1d750a9e7d780d520690a867dd80cd1e310a061408f9e853b162c8c441f385ba184a041c0d11dd5006e00d829d03e612ec041858b225e01f48c4429d83e61e042038fb7019a3c520f9c083080e120c1d180d701a23a742c981f2853712943e54269901609a214bc423106d008e2fc80228523107432f412d819e04b2145c0dd00c90a26297884084ff0e0c09142678912119a045c08b04cd09ee13d8f9c8037006c1f2826904fd0a162c691e68507004c00541b18b2606bc06b81b08503033477d427f84fe421c20380d71ef109fe1f2820d0b2644bc06b8fa084f7033477c42758b2643ea139c21d0e4d09ae2c590d4849b42bc51d90b28037006c1f2820d89ba2e7c22893268153036c025401b803602a407940f5888228ea079c0d701a23a72054c01b07ca09a4126408b81ae034474f401b811613740548bdd00364ed2054c08b09ba2f7400d80be811702a470e8f7b214e12ec85290a10882087452a87a30f3e1b7c3d0808b01e603d431640a987ca02a409e804a81530f9413580a909b617e42bd83dd041909c662c935b18ad02a612880f907ca16440548e610ce212a43ef8450815309c4139821d08821c9c52a85110f4a083c36180a91b5509ce7de80cd1e3509c67df80cd1e3909be10e8c5926b602a2136cfaf019a3c32135c3e5026e09a6338845108e249f2133cf8f019a3ba2132c449247d098e6d081051a010986298811684b30114026425589523152122c0d102f504ce06f81a0813716345cc409597ae460201ac095048a4c2c25b8531070600d402280430266026c041804d041e092412a825904c6034413281cf04c2035c75742659966331c14281e284c7098c066925c84c7035c75342598086025412a930b096e09641318265039e09840668fb884cb0334667426399763c5c0e78261843610f4490425984b209760668fb084ab02bc0fec0d103f90926071811683fb16447a1409b812a091498584b70a620e0c01a81fd049209542c980d1197a073c06b809b1d4909562988383020a045c126c59301a2035c752424983fa09142418593049907f60998035012a091498584b70a620e0c12a81fd0482164c68081cf013609220fec043012a)))) (q (q (ReplayFast.packedGroup 6 0x530c3d58c5881c3425c85a8e1f05ba0934070861281e710f40798141060208741648303021f33848528a7714a503ce84b90b51c3e0b74180824c805b00b4053c0f305723dea016c2fd0706043c082802d04020202016c2fd000a10f41f280a7009600b410690a7138a41e2016c3e5009610f401680db214e02ac85240a785fa0e0c0878105014e00140358113023635b4206820b191e008c15f411b8706046c0ef85f909be1dbc5b0850b0d3a27e208dc105087a187c08d84b703c642141788511022d078e10d81fe82270bf41c180f1021e001421e8027011a14441f787690f36044c85390a50ec62952089c11303bf0344771408d87060232089c43d05e20b02087c0a7000a0bf4035810f010214c49859371162e0b8c60f858b147a4a1c9e9909e821f10f41f282c9021e012c9dc80ab035a149ca34876924a2294c66f802d19cd043e21e8383021e044c28883ef24c61da425b925124862984529827d05a6337a089c0f100c2004a087c2c9087a0c0406a851107de1da49288a5305ee338206ac383162e044c18882ed06be0d8414c833b25ee071a055c6950a4e0b32046cb1702260c449df82ec800b00140558005014e0bf406a8081009214bc4c081e3011a21342d1860701ae043a046c1df0576023406b8e1c83bf3e2c0468dea81ab00140ef826101aa3dea130c0d701b63d7a0efc2fd2a1a029c0f1810f05fa0014053806b03be0ad42fc82fd0a5e0e0c0178493092a168c281852f008e20a413c83fd08ea16ca0efc2610afa17d40ef4261870600bc2d1826083bf1e2c21c86d903bd098606b860683c70e0c2c7858b21b6078c86a421f85ba0bd2002c00521360014153420187060982002c0a7000a0bf41008080840f137c2f1937509f5080629782e3009226041648141011a3b8c06890a4811b023417a41419c3a03446eb408d85ba043a002c08d000a0bf40638080821f0e0c2c58201190d031e1c1852f022d023604682a7213501860c6803f162e044c188806105da0cec04c408d814e0bf4035810f0506050404682072772031c6708ffd1c3a41e41df83ab13b1031e06d8ff91bfe086c22180c718950236046852f0a3a0b8c1358746828305040404207840e429c0219078840f081c02180db1ff1050614180490a5e26041718141214a429c70e9079043e0b4417f414181a23b9416e8dd7196e110c62585af02810a0e16c8383008e0a0a087c10f05121474297808085131d1c180808d051209ae135830385ba034477182f51bad043e087808085ff0bfc16e820a85ff05bc17ac44314750a2614482d980da0206a33808080db0e0c297806c85930b048534289802649ca100d09f03c717d416440a780d64cba036c06d0512029c269882882132acc04b81d4820706340818109023a138a013c29f0bc644740f193c5004e52e40c6822c83c70a7c88e802702050756024853329a106f6a4d81d4828335046eb80a32979043e009810e823f11e461a8ab081c31444171406b80d6428417a806b80d606f4843406b823e0b640de8ed3060606f408f909b040201ac0018e1d0cca02941d18ac508aa087402c822b15223b4c02680e113ea078c0a082e389be54b2035c11f00d60b66a33804a80d70b6410081bd1da60bfc83c81e30bf201ac28880cd092a137c7bd41e3837a41e410d8201011e0294851843d023e0e8c85281e31ef60b8c22a822b1522182455442e3811e428c07182e285ff338476982ff214a0c04181c0cd1ef50c062fc829f09be18da17fced3011e428c0668f7b01f235b417f82e31c390bfe21e821d0146022436e86df0eb21e8c62c83af2636429a171c43d0536144429883ef24c6429c3b4876d096e1a543da87cd14c2193c13e862885b306f408f909a851b1d7c3b88b2e840306f4100909c83c7131414681e2859b0b840334201837a080212fc21d14d106f616c80f3023e02a408f82fb059a0b8c07583a3011e0bfc22a822b014a04ac21e80d11bae3b3c10e8a9104be06f419442ff85c6038c068829b1d9e1444298939928d10b8e17180a900b203e421e80d1196e375c6a0821d0146022436e928f0eb21c7c9208af5096e4c2c77242e385c602a217bcce705e30b7434a806685c70634071843d01a20a6c288853124c63b9425b82dd00ce13ec34a8ee2859b047c153c0d11db10a6e1be8116841317cc2d089da83a3037c846411f823e42840e890d10412047c16641d185f60744153411f823e108c14d908705c60bdc4ca81f885c7011c2458e1c8537047c17d820983f2000621189950b6e000414d41f9858e108c14b82ef04f251ac0b6c3db0731047e0b6811f05f6074616b82e282db047c9e9811f0b124c720abc57107b616c2094c129031a0fe45be8102823f07440ab8011023d00ee14f803a82af3b4c84f9087041235b40fc858921464a1485382f10c8a35b4769908705ae05249dc8ffd02da055c4f542fd85f60bde100909c83a3074417b82e303a20b5c17dc0d101be3b6a17bced305ee0b5c17841d183a20be685082f581a23b7a0e8c1d120f2034476742c181a23b920e8c2f505c60b7c17a82c10436010c02486c7052e10e42ef82ef0bb609e43d283db252a07442ce42c181a20b0217ad0a31da6162484f82f505ef033c7fe42f58846168c7698a6f05e3034c84e42e580920132171c0d101b63ad216fd08705b3) (q (ReplayFast.packedGroup 6 0x1c03f91fb01c207ac005c00b030d01fe074807e81970824003403181be04e417e402784b201140c383a923f6014c2b9827706ee1a1418b81510cc600c2005d3c302120114013818d0196002c0a5938516b215fa084c2e706ee0a54501401380a601140c68b4d15be0ddc13b814b02d6004a074c00701cb1a0c2f985a100a603940e481c7044a076c1bb8a3481cb1a0c2f9932906ee4d22070d39105d61a1c9c8830d1c15032e9e18045031a304456f8b1880cb019417e80cb000e037694281a08197019417e80cb008e001c4d4815f05fa14cc2c88f4b019e41a2065c007250a05e2032c0dd05fa019407280070702032c5fd80410b220382072c00700ca0bf4939801301d24f0c02385a50a66075408480e503222d1431885f706ee07fc33940e987021644065804101c103960ea8109031a2dca070c593209d032e942809e80cb037400385a507024a840038065008e013454381090049031e3c891888173168c0aa40b5a26a00e48ac409985ba299a04bc2a5156d00f601e8093823a4272033d18b2312024c8bf402580ce06340124079808a063403c40678392288c1a180248063006c13389e8804b011431e8099277a071200dd1fb00a615cc2518276800f001c0338025029e006c789820d0061006e0a78025000e019c00d82b0807b069401c81a28037006c0c4844b0ce100960038067004a3b6c789803900633cf400d817a804b019c0038025007201140728031007a091a018c02507ca001c0338039213a00c40d1402580ce0094068919a804b053c0038067003631ec01281df0311019e1458007008a0394033803d02e9019e0698007016a053c06f8f171e363c4478e86950a420364751825b059e019c2c984390ce23c32018c00707922a1c0228007076a00c429a809729a100c61da83b704ca2a1c0228229031a2b7c0188a1506d215140a98a9713a60e6205ac28b000e009463d84e102e902c62c98284804b112c134844b076a043c63d4007800e009479880d1231d009600380d32845001e01280b1000e0492055c43d015502c6012807f000f02c4003824d1f6a034475540b1831a0114012853500f32c5c0f1814d02d607ca003c07902ea001c0c34079804a034c06f8f1b1e2e3c740498f1080c31634917402580c201e401281bd0b2605fc823406180f206f401280610b1a3ccc067905880f3009403c80050516164c9b64079804a0184002828b00c716343774061808e14e44d4403d804e061a012c061007a009485e858d240a00240974025807a15cc8fd806100f2018c012817524ed00f60309273007a42f42c692050b462fa42fe80b5026100f60309273000a01e42d18be90bfa02d401e8427017202c42c980d91f9102e65a68c47053203a201ed273004a00f400940b58b46108c130951302d901e6002806100f22a1c0b34079a4e601e4094801280f30184002819f04b2032c0ba4063808e0e042d1937f084e147400482030b9e286408a816b00f2052a030c381017204140308187029e2a1c2c8859302ea062400491dc80c3018405c8a87029e018c2c985bd1e3d018e543814f0b2606c49bf843902ea3f148ef91e10db24602030c0b924e6311c14c82930702018405a80c704f2018c1f880e10b6203a610185cf0b9a2fa42f48d230bf9038657e82d480c7011c558806307fd02d61fb8a4d1562088c0e180b51926166205cc02501c203a401ec03d058607741f0859c807b077493f803d152604440239377017206fc41440b9886e0ffa01ec57107be02e44ff803c81d30384012814f24e6004c074826084d712ac1cc40e98702276c1ed815708460e6425585fd0c3e05d42c880e9019a3d2a130c829008e54541ff412983ba2a4c92a83df185d040e2c8858d1fd103862d18025029e03842c6871a812f064404b8a2281c305d4012c04724e60634065802702060a640188369152607740708ab1004a1672070c82915860f8407040cb808e06349398013030e311c149829904c204a4018844706d2032c04c81c30b71098607985710251093606680d71e2507fe189867e83e72844176415382a60bcc0a641e3831a0114a678b1683bf0f1423141bd800a2f8c85c4187831a0a7c27d8a1529e1053e00282fd0032050676b80d1213104d62c490ba823b00e4861411b82260f143eb41138eee539428d410f808a0634a84948e81e70b1452640eb89461a3c6c040e1823a00f2063c4210ee50226163806f8d8e0a5c1778452803b15cc00e406d826e053a002c2f9000a0b7a035c06d018d00b62fa84a713a90016053806b05fa001401680eb00de0224079806b05fa0014037802d01d60224040821d0c8a10f4241812b261612dc33e9263191e4904006832b08120382079c58b0f02389a044c645087a120c84b8e1f043a022495484b70cfa498c6479241001a0cac16d854101c31d642948a9e81130f9428885310c260b6c025406f800a00b417e806b01e610f4070843d00de0b8c28883ef0ed21dc4361879b251e03ac2c582c90282087428a82af01120b2c638869b0d32061c99e8b2680df044c075843d00de0b8c28883ef0ed249445298cab19d207cc670406f887a01bc0a08303043a043a037ce2d214e4374842813500dd03ce03582fd000a10f401680e101e6044c26f85e3223a13ec1a381bc82270e0c0a08081059204041818d6d214a) (ReplayFast.packedGroup 6 0x45d29056816b108c5d2403d807202d406f8019007902d606f80b5003242aca5d8600816b037c00c80dc8073037c08d80390032095a049c0190ce21f84228401b803644c400d806380320782029c7b302c5006e00d908b0032074200dc05300c6084c1be859100364552031c01901be02d2029c0530236018a046c01901a2037c01c8f3c810f2ffc73b407f8b26037c8e1407981a2037c7984053a50a154a00dc0410409005e06b80d11d4d004e003800300260014029801b0bf2005c02f80cd0329014e00380030602004c002801b0bf2163437e805f1f6d013e89982d72041004e0028013002f001c001830100360942009c0070006006c00980050602013c0298591002e46da029c08f019a21c2027cfb90b22023c7dd40138026001c00183010279004e00d800700060c040d3801b000a000c003804f23f6004c0d7404fa4e6001c00191fb0026006c002804f0a5e01ea027c0470bf254b4249839713a6111c1fe401b8036001c08580a901ae001c001801b000a0e0c1ba800726e20c040dd8007060212a4081401b800a000c00380d701a2006c18082150602034406b8eaf011e00962c88eb08037001c00180d101ae00148fd83011d52004c02740178952006a009c5f905861aac26886328007005c0038019002600948989197000601f43c09190804b004c01280052272473c0098003002e0f94003808f05023bec04982b0804b005c0098003004a014c03e829c80a7001c0128013000600143c08d7e804b001c0098017000600142c68025007f1e040594025841e1d6c4db8511010e46c2009c003002e004c1f2800701520e0c082801926164dc410080248027005c1f280030152001c00c930b26e203f401280930952004a012c50309d1000e01280070032000c84c80190b2216342c991952322043c8be4003807e000c00b8007000a00942c8858d0b26014c1f2804b035a1db43e68527019e3c6c77d822f156d000e0028025002e001c00185910b1a164c02985930b2209b404782a08007001c0468511000a009400b8003000e14440028025002e0f941c185910b1a164c03c84b7091a498c0179185236e03848d84079831a001c00c83f902e215c42be844d01ca2a1c0794003870600540018a930422164c8c28263225e10f40864053a36246dc0879184807f001400380250b2216342c991bd236a043c8c54025804a01fc0a780070b26164400c803f01a23c7a01fc019021e034479b402580fe01e400b814f07ca001c2c88593007e10f4012804b00a6043c8a78bf52299014e8bd8bf522f100fe8b9810f22910096022814f0b2616440298017000e10f406a8145229e453436c8fa1031a2d3456f814704ee1444344803f07de1da43cd8a5504222a4c01240d5821e025e0688f0880f3005c1f280a9000e053c2c98591002e01e406a80e9012e03447a940e981a23ca204bc43d05ba2a1c02c802504222bd494c871f0a221e6c06b808d012e3fca06ac0d11eb501e60a7859300fe001c13f80d500f24d5c070c5f5003204244db84a909d214141cc85bf0c2901e60038017087a023c0688f2b01ae0bc4752851100f103560a7859301aa03447ab40d5800e005c04780d11e5901fe00b83e5000e169c1c1802f0bea01fa04bc43d14a901fe0a780318b1a16440688f50802f001c0188781000e00c40708017213616442c991a122fe04240d340178062038400b8007003201fc0a1803101c2005c003801900fe073401880e1002e001c00c807f039600c402980e1169a2b7c13b8689012e02a401fc0070706041401f85f5031a03540b580e902e20c3430d40978062038400b8007003201fc04b8511011a02a204bc59323ae47548e88db105ba025c04c4017800e006401880e100fe1644003803101c2043c91280d71fb2489c5438007003201fc9108dc722be0b7453380db0e46005c3e6829b0a222ada087c0190bea12a44db810909d214141cc86150b7e276a084c4a90bea014c5a68adf04ee1a2430a40e9831a052a070c0070f02053c2c8814f0b46001c0fc80e101cb0e0c09180be81c3001c0fc814f0b4603842c98383024647b2070c593000e07e407280e101b6413a072c5930b46011c00c838300d614bc3c589a9005e10e42fa8173024e3f2c36c91ee81c3001c2d1827e81270e0c98593710a62063410084d304922882018c0930061032e00290988127001c00c8591000a04d2018c0310126431c2c6921c8127001c00c80930166001c2c680d71fd201ac06d90708127001485f40318126032c01892850335032e0189285000e026c25493710151024e0189285000e006403fc005216d00c60a78593029e00c400385f50706169c0174031800e00c42c681af01a23c92018c3830bea00bc02384a902ae20a4005951507f9002e1fa883304f1001e003800b142e00c4049807f251a060401c811880cb473401c918080c74a140a24027a50a049a005c031000e0bf406585f7001603bc02f81a28017032c01882fd00ca009c0d081890016164c15b400ba3f6001c00580e0804f00c417e80cb000e17dc02f81790196001c2fb805f00620bf40318027000d032e01882fd00fe032c0d1800704120462065c03105fa032c0d0806500fe001c07280a881970bf403f80cb00531644014407f80620bf40778031048a0bf2018c06501be00c417e823b0196))) (q (ReplayFast.packedGroup 6 0x164c21f918500a6462c10585f504da44bc180821d231229a43bf872680a7014c05f405d803600a4018803b007e164c1f29185230203647d7820b00ba462c03385210be20a7c51b8af680bb00f4897403f807e00ec01880290b2645fc027c5a301c900fe01d8031005200042c9801b22fe46148c083810b46110c05f805d253e462c8c484bd14d20874897403b806200a40d74031803600a4000803f009e018c332837d008200c401c803b00d100e601d817480630df40208039235246b489a91af04e207d40188da6807308dc33d803880df016468340638036013c01f866500c501a61268fb4809f00fc00d8029000204ac1d18069136e12a416b84b726e2469400e91a315b2467c12f804e80d3006c0008029007e018c0cc8049874601242d186c708a60a4417781a90c22276a031c02901ed01865d091a8807f00fc03080290002018c032830101f216448de913b236e46ec1378daa80cb1644150403f80c600a401f406380520464014823a80c300a4000801b0746164405991a1009202d4037405f809201ba014c05f0b26018c032805f0052006c030808f02c9014e1c1805280cb017c014800100c216342c9806501a23782032c5f507060b5c01785a31cd9018e0688ddc80c3017c06880df1bc5017e014801b00be018403186650b1a164c06b80d100ca3c943c08f27043e3cb2032cf2b06023a92031c66504850186014805f0bea000400d80610b260194034809b0f0247448eb80d705ba0bd40314069870601244c0852f005e12542d184b70162056c0b3406585ae26dc25484b726e203447a282dd0cfa3d02031d1d506023f0a030c02900be17d4000858d0b2601848a18383005e168c8a3406185ae0344780405f8002006c01580df0b2603447918cc301f235340fa80a300c63d2202ec3810a660dd425a402b81a2037c7814029805216440688de6805300a4015859100ba017c06880d71eb63ac416e83011eb203d47a9405f8b1a164406887811ea101762c88096805700ac0fe40318022039a015c001005601740b7852f0062147404f4031828a19ac2c88593013e34546db80310b4607d4392823514dd01760158132806347bc04c8db680570004015801b07460124335806f006100ae00d800100920e8c06f802b00de05e2015c0490a6626a40bc400981a2037c66140018056006c02e8009009618fc145903b207e3814000807a8013065c02f802b003601940048061019e1994788400980ca017c01580690012081c2c682ac80d3006c015805f00ca033c02e8069250a164c37f918b23120bd48c24069858e0652032c02b018100061d1800109160222031c443043a172c62b405d805601748104061819e090202fc02b019e21c202ec185005700ac06d804b01be38340fd858d1c1e0b1c0d5402b8152006c01580db00be01842c980d100ba3b3416e8ec70cfa12dc4db8ebc80bb034402e8ebc80c3036c2c880b680bb2a744c0817d00b9017e06d802b00be2874163875080bf036c064402b81b60212013c0db00b9006e00d814100a2006e013802b1e1e033c81b801b01f201a200dc02b004e3c3c0668fb11cae44c402f801b2332368c180919703ea464c1388591231a16342c9919523220b1c8be405f804e02f4015c027005603446ef402b80be009c00d80d100563cbc77f8f3b1e720b7407a8f3480bf009c02f806100fe018405c827e80c3034406d807905ae3afa02fc027024e034406d80791d7e1634024852f13523cca015c0790602005a013c02700c6009c01580ff0b26015600c80948057164c013802b00c2006c00c8055233646bc6d3806503ea09347da899b235a09c48d440558072036402f917f1f5e148402a918904e6461202fc0d30ce23c446a384390a4207d40e9821d1e2d00ae013801b00be006401581a280bf018400d80270b26017c1ea8075018a021c0158da1230a07940fa80a3043a015435380c7134a267ca4d8b9080572f74338802b0eee0ec405940879a02525c0ba40638032278472d4061804e018a02fc0ff17ad01660698cba8073034c78e4027804e037c00c80d11bc5009e0468027003600e42c9801901ae037c7f0949723b500e62c980190072037c02c805502360ada02cc2dd18961c7c3cd821d003200ac8ef80d7190229547e281890a2210e44eb85a306e60fea01cc01901be47840898060805701d400c83c9292e044c01584e70bde4de2013c03901be164c00c91448037006c013909900a3006417e401b804e006c0348027003616348c8837d0082524200dc02700a2006c9468192803701449468027035e01449468019004e006c4e5812103362b743388011087204e468391a70552369a028c027041601441f2809280a3009c05780270236082a013c027029d00f62d08441043a05640f78c5702ba1c7c202879b0472322a013c03d004e01642f9858d1cf2017c0284059807a041c013c03d004e037c02c85f3010e1e0402f84f4810f04fc0aa807d802229f202cc027007a058c3c08127002216ac21783db09624bca029c375026d009e01380df007a05543c084f4804f037c01e80271b7a1e040b0402781be009c01e801b01b6035c068804b1e5e014c3c0807880a7016465f805326163ccc03e824a80a747f404382a8804f00f401382fb01b619ac8004027807a009c06f85a5070200f406d80530846) (q (ReplayFast.packedGroup 6 0xdc00c800d22621994721403985020034045403780fa00dc1198037002226dc26982790852053c068819c806f0044202806b136e000416e803709a6083c13c85110852053c068895f139e117201bc00105ba0044202806b014e034406b820f1d5234f42888c3c801712a40054011802226da00ec00d226500462548073073100062548001001700740014001800200dc2fa84a90032443c008820f0922134c0058055011e449a005c4a9001609fa008c03704f6000601b80670eb612a49b880190072010c00883bb2a02012c000851100fa01543328046802300442028056802300e402180670eb612a49b8801925aa26dc1078011096e1444025800100aa011c21f86be80af00e402180570f32006401c80710002442a02bc03900ce015a038c03900ce015c01c804300ce1d6c25493710bea0064113876924a2083c248807d0a2212dc0258001074e011a033c4a90b6d015e0008054807301f425485f5092201cc01c4047a212361c776805720f900e6a91950d09520e643ad8431041e174404e937114961dbc0018211080a1444025814f00aa01641f687710d8607a401c403780ca006401b9199003200dc0688f3a806f00dc2548c55199603446884037829e01f425480670ebe00dc4db866d073100de25485f5006e011c2148278808f0f6c1cc8615011a186201bc5f50952019c3af806b092212dc1d683bb073210d42b885f50952019c3af806b002a00dc00c8491096e0eb41d783bb0176011c2c6863880d717d425482c704fe055c005849280cf095403f806700d60b0494a81cf2a4a03447ae406b81a2332a033c00d227d018e01a80618b22016a02fc58f00b73bd406890f280b32afc0fb8c7e80a301440804055a1da0344777405381da43ba028c383029e0df40c7403f807e0252027c06300f501266f380d11cc1010e0008065007737640688e2e8073033c7734031800e0c0400140278b1a09d2006c0270b2600c402a800c8063003407f800d045200c4013800d003200e402c81cf15f20182018c00d003200c407f8da68063003400c83a3010e009c0068019039e2be48d4402780a20036006859321320034010c5930009007e5308021096e4b8c558400d829e009c00680950b1a013c8c1400d801a009c72a814f006a462c8be917f0416461400f80ad2301007e2fa8221003e06cc15e4027806202f4018803b029e009c03e82551b46060c681403b806252440a74031804e00340a7858d0062010c2d18817007609fc033803905ca060c037403b806200340a7858d008600d402f80a5001a053c013803b043200d40dc81490456164454791bd05c24102021cf1501a6033c8d3903d05ae02ca018c00d029e009c01d8219037200c40218049033210fc115845500c22a4402d81f5036600e44d0801100a5016e574817707762e5c18a85ab06b10126332807d04aa016a021c00d004e053c01d8219037202941158455158a2a4201dc1b5036e1c3a018c14f0b1a467478a80d3011202ca013c00d1bb6009c018814f0b1a397416381d6804f00346ed8e571cb2009c018c0d31cb5009e159808f1cbd0036006803b012a009c08880312352341c0e78af91b4e531c077403181c6019c03080d3007209645838cba804f00c4071837d006a009c033403b801a0bf2013c535022d00360138043009246248be9097006a462c006918500ee3ebc035803a801b425c01a918b231245fc8c280c7043601dc03880ab001a3ebc13e86910095012610784a90092083c4db8a7d029e00d429d84a90bea011c1ed857104d6185430c8a63011b1a24147404984fe0b1c0ab800a808f09e427480411065010e10580270092011c0658043016616442d18423135246f48dd8a6f0a2202440ec90408093009c0a780350092096402580910b2246f48d09195015646ea024c0e3029e16448db8dab160e3432013c049004e00ec035826c804f009c25482c7008603aa013c5f9011a053c013876f094a0b0c059408d808e14bc24984a5054501260248065806a053a024c065011a0124136408d84160196032807f84aa00de4db81b900e600da032c14f00fe003c0468064812308fc0a7407f829e0e0c2c8807e811b1dbc26f809105c5007e21f875f0ee2007c5944089a34e199472e4087a31e08a4683406381be018a03ac08701a201d2031c0d100c501d606d8ebe80c701d40314087827640da042c25d1e1d01fe78c80f1019e410203dc07b01a60a2c0788dda80f7018c0788e5a80eb03c46f1406d805e01b2024c4df009101a6765828724923b1a02cc0df00b1019e145806380c63c4c067903a80c7034406d8ec2805700ac0f0402f870600ba02ec6c30519016e68281831b49014e94a828c809317c42bd403b8076062a020c571023d00a6021804a804f009c014401380260002001c0030001001e0038000805f17e4017401b8b1a16447a840018036001400081dd24fe2a4c1a0822d049e166201fc0df1ad500ee06d805a80732f846d3403182ea01a2014c12d05550006014803103e200e400080290062397c00d808f03ad00e6014803103e200a40188e5b0002006c1f283a3158a00ec73282311cc6164401c8e6080770df401880290b22163473080411cb9000601480311cb200a401881f1005200c400d80010b22163473080491cb900c600d803f007600c4014800100ba) (ReplayFast.packedGroup 5 0xa78007000a002c0008003039e004400482dd01a2495c7a44009800e0034000801101a23d3a001c0090002004c001837d001e013a009c14f0002063a001c14f0002164c01f800d000e002c0008005002203447a782dd253a1c7c4e5800301863d22008c0df000d00360328004800f0014006800a800b0014000800680130004004806e80170004015400585d200040294003803a000600280010032000c0504005800a00040058003001a473a005c0130002000c6394001802200040a7800300160182008c14f0002006400980032921002e00692608007036c001804b01a2006403a80811d72004c75b80291d9a0b742c68ec50b4600bc034400381a2006400180371dad000e068800305be164c00840038006084400980d701a200640058ecf0b22164c02d8001007208f40168a4d29922de2005c0030436000c00280d10b26002c0008584801716447a9400381a2000c0058cb70b22164c66480011979002e00580d1002a000400b8051000a05a401a800101a2164c7968d4903ea00cc000859300463caa00bc0d701a2085474e401581ae034400a80251d3900560688015042e3b4200ac0510016034400a80fd040200ec16e81ed0e3e494492181c104fa007ca25401581a2053c03285930b2200ec794804905ba0b94007929d00ba3d0a005c01301a200c47674003800a008400980030b26002c87040038042005400980d1002e000c00d8026804303440a789c7006a1c443908593002200840f640118b22004477e4017802e004c0688ecf002e004c018c0d10016319200bc019007a00c400b403d804207b438f924301a2006465f80d100323bb44e3814e80430b74068803b0002006479d80211e5900ee7ad85911dc900e67e080131f2100de2c885931e3e00640008f368037000400d403383ce003200bc0170109007603c80bc80230004784400b80020182001c0330022002c008801d0066000c6394033806a007600e82fc801700cc06f805f001603b2019c0030105007600185a100d900463c080068017168413f400386fa000c05a801d00aa00cc12980110016037c8834033829e0df4001801d00221684875803300c10046008801d806a002c17e401186fa000c174837d01f6000c008805b2a7e12ac00580b500aa0e8c877911721ca00f406b803b1f2a01140c6804d14ae0f8a008c591029d002e1be800b00070dd4001400b8002018c0a74001806e01ac0058001003a43b2000c01100d626dc000864500721bcc05d4039801600dc0088405136e01f412a820f0a220fb43b386d50072134c13c84290082053c0218d8319d600ec02c8b4e8087)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41665 : (runProg 6 (evenMask 217) (s41665,get4 s41665 0) p41665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h82 h85 h89 h110 h111 h115 h116 h119 h124
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s41665 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4018,(R Z7402 u82 82),(R u65 Z20 65)⟩,⟨Z1137,Z5144,Z7780,Z1137⟩,⟨Z1922,(R Z6392 u82 82),Z1922,Z1922⟩,⟨(R u50 Z2957 50),Z7069,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z308,Z4254,(R Z7498 u82 82),Z308⟩,⟨Z1369,Z5464,Z1369,Z1369⟩,⟨Z2079,Z6648,Z2079,Z2079⟩,⟨Z3184,Z7145,Z3184,Z3184⟩⟩,⟨⟨Z557,(R Z4502 u124 124),Z7595,Z557⟩,⟨(R u32 Z1530 32),Z5757,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z6829 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3460,(R (R Z7230 u74 74) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z740,Z4754,(R Z7690 u89 89),Z740⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6120,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6959 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3716,(R Z7312 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z178,Z4074,(R (R Z7423 u85 85) u89 89),Z178⟩,⟨Z1172,Z5203,(R Z7812 u119 119),Z1172⟩,⟨Z1954,(R Z6464 u85 85),Z1954,Z1954⟩,⟨Z3005,(R Z7086 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z353,Z4318,(R (R (R Z7518 u82 82) u89 89) u119 119),Z353⟩,⟨(R Z1407 u89 89),Z5543,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2159,Z6722,Z2159,Z2159⟩,⟨Z3235,(R (R Z7176 u74 74) u85 85),Z3235,Z3235⟩⟩,⟨⟨(R Z612 u74 74),Z4556,Z7625,(R Z612 u74 74)⟩,⟨Z1570,(R Z5836 u124 124),Z1570,Z1570⟩,⟨Z2312,(R Z6874 u119 119),Z2312,Z2312⟩,⟨Z3521,(R Z7249 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4816,(R Z7709 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u114 114),(R (R Z6180 u74 74) u82 82),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2712 113),(R Z6982 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3823,(R Z7333 u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4130,(R Z7441 u89 89),(R u65 Z225 65)⟩,⟨(R u32 Z1216 32),Z5260,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,(R Z6525 u89 89),Z1993,Z1993⟩,⟨(R Z3077 u52 52),Z7106,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z398,Z4382,(R Z7537 u82 82),Z398⟩,⟨(R u96 Z1440 96),Z5636,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R Z6756 u74 74),Z2205,Z2205⟩,⟨Z3322,(R Z7194 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z653,Z4618,(R Z7643 u85 85),Z653⟩,⟨(R u96 Z1603 96),(R Z5962 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3595,(R (R Z7268 u74 74) u119 119),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4979,Z7733,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1842 u52 52),Z6244,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2774,Z7007,Z2774,Z2774⟩,⟨Z3861,Z7353,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z284,Z4198,Z7466,Z284⟩,⟨(R u9 Z1266 9),Z5309,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2041 48),(R Z6588 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3141,(R Z7125 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u9 Z465 9),Z4442,(R Z7568 u85 85),(R u9 Z465 9)⟩,⟨Z1486,Z5720,Z1486,Z1486⟩,⟨Z2235,(R (R Z6795 u82 82) u89 89),Z2235,Z2235⟩,⟨Z3392,(R (R Z7212 u74 74) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z692,(R Z4682 u124 124),(R Z7665 u85 85),Z692⟩,⟨(R u96 Z1645 96),(R Z6058 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R Z6935 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3654,Z7294,Z3654,Z3654⟩⟩,⟨⟨(R u116 Z1035 116),Z5068,Z7753,(R u116 Z1035 116)⟩,⟨(R u116 Z1864 116),(R Z6336 u119 119),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2864,(R Z7045 u74 74),Z2864,Z2864⟩,⟨Z3880,(R Z7379 u119 119),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4034,(R Z7408 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5158,Z7789,(R (R Z1144 u82 82) u85 85)⟩,⟨Z1929,(R Z6402 u85 85),Z1929,Z1929⟩,⟨(R u50 Z2961 50),Z7073,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4266,(R (R Z7502 u82 82) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1376,Z5492,Z1376,Z1376⟩,⟨Z2110,Z6684,Z2110,Z2110⟩,⟨Z3202,Z7153,Z3202,Z3202⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4514,Z7600,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5795,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z6834 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3465,(R (R Z7235 u74 74) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z748,Z4763,(R Z7695 u89 89),Z748⟩,⟨(R u50 Z1724 50),Z6134,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6966,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3741,(R Z7317 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z182,Z4086,(R Z7427 u85 85),Z182⟩,⟨(R (R Z1196 u85 85) u119 119),Z5217,Z7817,(R (R Z1196 u85 85) u119 119)⟩,⟨Z1962,(R Z6488 u85 85),Z1962,Z1962⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7091 u82 82) u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z366,Z4334,(R Z7522 u82 82),Z366⟩,⟨(R Z1412 u89 89),(R Z5563 u124 124),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2170,Z6729,Z2170,Z2170⟩,⟨(R Z3259 u119 119),(R Z7180 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z617 u74 74),Z4570,Z7630,(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z5859,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z6886,Z2318,Z2318⟩,⟨Z3528,(R Z7254 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4854,(R (R Z7714 u89 89) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6194 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2734,(R Z6987 u89 89),Z2734,Z2734⟩,⟨Z3827,(R Z7340 u85 85),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,Z7446,(R u65 Z238 65)⟩,⟨(R u96 Z1229 96),(R Z5265 u124 124),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z6541,Z2010,Z2010⟩,⟨Z3109,(R Z7110 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z404,Z4394,(R Z7547 u82 82),Z404⟩,⟨(R u96 Z1451 96),Z5661,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,(R Z6761 u74 74),Z2212,Z2212⟩,⟨Z3335,(R Z7199 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z664,Z4634,(R (R Z7648 u85 85) u119 119),Z664⟩,⟨(R u96 Z1607 96),Z5992,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z6907 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3615,(R (R Z7274 u74 74) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5045,Z7738,(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1847 116),Z6268,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2781 u114 114),Z7017,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3866,(R Z7358 u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z289,Z4212,Z7471,Z289⟩,⟨Z1316,Z5417,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z6604,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3151,Z7129,Z3151,Z3151⟩⟩,⟨⟨Z478,(R Z4458 u124 124),(R Z7578 u89 89),Z478⟩,⟨Z1508,Z5728,Z1508,Z1508⟩,⟨(R Z2240 u111 111),(R Z6805 u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3397,(R (R Z7216 u74 74) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z697,(R Z4698 u124 124),(R Z7670 u85 85),Z697⟩,⟨(R u96 Z1649 96),Z6068,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6945,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3663,Z7298,Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5072,(R Z7763 u119 119),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6354 u82 82) u85 85),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2879 116),Z7053,(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z3886,Z7389,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4050,Z7413,(R u65 Z68 65)⟩,⟨Z1148,Z5173,Z7794,Z1148⟩,⟨Z1934,Z6420,Z1934,Z1934⟩,⟨Z2978,(R Z7078 u119 119),Z2978,Z2978⟩⟩,⟨⟨Z335,Z4282,(R (R Z7509 u82 82) u85 85),Z335⟩,⟨Z1385,Z5513,Z1385,Z1385⟩,⟨(R Z2133 u73 73),Z6704,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3210 u110 110),(R Z7163 u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z580,Z4530,Z7605,Z580⟩,⟨(R u96 Z1548 96),(R Z5815 u124 124),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,(R Z6838 u89 89),Z2295,Z2295⟩,⟨Z3501,(R (R Z7240 u74 74) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z764,Z4774,(R Z7700 u89 89),Z764⟩,⟨Z1749,Z6152,Z1749,Z1749⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6972 u85 85),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3760,Z7322,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z186,Z4102,(R Z7432 u85 85),Z186⟩,⟨(R (R Z1200 u85 85) u119 119),Z5235,(R Z7828 u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z1971 u110 110),(R Z6498 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3044,Z7097,Z3044,Z3044⟩⟩,⟨⟨Z380,Z4350,(R Z7528 u82 82),Z380⟩,⟨(R u32 Z1419 32),Z5579,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6744 u119 119),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7185 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z622,Z4586,(R (R Z7634 u85 85) u89 89),Z622⟩,⟨(R u32 Z1579 32),Z5868,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R Z6890 u89 89),Z2340,Z2340⟩,⟨Z3566,(R Z7258 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z894,Z4900,(R (R Z7723 u89 89) u119 119),Z894⟩,⟨Z1796,(R Z6202 u74 74),Z1796,Z1796⟩,⟨Z2748,Z6993,Z2748,Z2748⟩,⟨Z3831,(R Z7344 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z263,Z4162,Z7451,Z263⟩,⟨(R u96 Z1238 96),Z5272,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2027 u111 111) u119 119),Z6557,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7116 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z4410 u124 124),(R (R Z7557 u82 82) u119 119),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1471,Z5681,Z1471,Z1471⟩,⟨Z2218,(R Z6775 u119 119),Z2218,Z2218⟩,⟨Z3351,(R (R (R Z7203 u74 74) u82 82) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R Z669 u73 73),Z4650,(R Z7653 u85 85),(R Z669 u73 73)⟩,⟨(R u32 Z1629 32),Z6030,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),(R Z6914 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3619,(R Z7284 u74 74),Z3619,Z3619⟩⟩,⟨⟨(R Z1014 u52 52),Z5058,(R Z7744 u119 119),(R Z1014 u52 52)⟩,⟨(R u116 Z1852 116),Z6288,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2786 u114 114),Z7030,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3872,Z7367,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z293,Z4226,Z7480,Z293⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5432,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2064 112),(R Z6616 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3155,Z7134,Z3155,Z3155⟩⟩,⟨⟨Z522,Z4474,(R (R Z7584 u89 89) u119 119),Z522⟩,⟨(R Z1516 u85 85),Z5743,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2247 48),Z6816,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3434,(R Z7220 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R Z721 u110 110),Z4714,(R Z7681 u85 85),(R Z721 u110 110)⟩,⟨(R u96 Z1653 96),(R Z6088 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),(R Z6950 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3670,(R Z7303 u119 119),Z3670,Z3670⟩⟩,⟨⟨Z1096,Z5100,Z7768,Z1096⟩,⟨Z1899,(R Z6364 u82 82),Z1899,Z1899⟩,⟨(R u113 Z2921 113),(R Z7057 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3986,(R Z7394 u119 119),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4064,(R Z7419 u119 119),Z159⟩,⟨Z1160,Z5185,Z7801,Z1160⟩,⟨Z1948,Z6444,Z1948,Z1948⟩,⟨(R (R Z2996 u114 114) u124 124),(R Z7082 u82 82),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R Z347 u67 67),(R Z4302 u124 124),(R (R Z7513 u82 82) u89 89),(R Z347 u67 67)⟩,⟨Z1403,Z5537,Z1403,Z1403⟩,⟨Z2144,Z6718,Z2144,Z2144⟩,⟨Z3225,(R Z7169 u119 119),Z3225,Z3225⟩⟩,⟨⟨Z591,(R Z4542 u124 124),Z7615,Z591⟩,⟨(R u96 Z1558 96),Z5830,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,(R Z6852 u119 119),Z2306,Z2306⟩,⟨Z3510,(R (R Z7245 u74 74) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R Z774 u111 111),Z4803,(R Z7704 u89 89),(R Z774 u111 111)⟩,⟨(R Z1759 u114 114),(R Z6170 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R Z6977 u85 85),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124)⟩,⟨Z3764,Z7329,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4118,(R Z7436 u89 89),(R Z190 u67 67)⟩,⟨(R u32 Z1209 32),Z5253,(R Z7851 u119 119),(R u32 Z1209 32)⟩,⟨Z1977,(R Z6516 u89 89),Z1977,Z1977⟩,⟨(R (R Z3050 u115 115) u124 124),Z7102,(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩⟩,⟨⟨Z386,Z4366,(R Z7532 u82 82),Z386⟩,⟨(R u32 Z1426 32),Z5603,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2198,(R Z6751 u74 74),Z2198,Z2198⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7190 u74 74) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z634,Z4602,(R (R (R Z7639 u85 85) u89 89) u119 119),Z634⟩,⟨(R u96 Z1599 96),Z5951,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6898,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3579,(R Z7263 u74 74),Z3579,Z3579⟩⟩,⟨⟨Z936,Z4916,(R (R Z7728 u89 89) u119 119),Z936⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6220 u74 74) u119 119),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u50 Z2752 50),Z6999,(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3855,(R (R Z7349 u89 89) u119 119),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z277,Z4182,Z7456,Z277⟩,⟨(R u96 Z1245 96),Z5303,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z6570,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3135,(R Z7120 u89 89),Z3135,Z3135⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4426,(R (R Z7562 u82 82) u119 119),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1477,Z5697,Z1477,Z1477⟩,⟨Z2225,Z6786,Z2225,Z2225⟩,⟨Z3380,(R (R Z7207 u74 74) u82 82),Z3380,Z3380⟩⟩,⟨⟨Z677,Z4666,(R Z7660 u85 85),Z677⟩,⟨(R u32 Z1636 32),Z6040,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6927,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3645,(R Z7290 u74 74),Z3645,Z3645⟩⟩,⟨⟨Z1023,Z5064,Z7749,Z1023⟩,⟨Z1857,Z6315,Z1857,Z1857⟩,⟨Z2807,(R Z7040 u74 74),Z2807,Z2807⟩,⟨Z3876,Z7374,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z297,Z4238,(R (R Z7490 u82 82) u89 89),Z297⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5459,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z6636,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3179,Z7140,Z3179,Z3179⟩⟩,⟨⟨Z531,Z4486,Z7590,Z531⟩,⟨(R u32 Z1520 32),Z5748,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R (R Z6825 u85 85) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3452,(R Z7226 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z736,(R Z4726 u124 124),(R Z7685 u85 85),Z736⟩,⟨(R u96 Z1657 96),(R Z6104 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),(R (R Z6955 u82 82) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3677,(R (R Z7308 u82 82) u85 85),Z3677,Z3677⟩⟩,⟨⟨Z1105,Z5122,Z7774,Z1105⟩,⟨Z1913,(R Z6372 u82 82),Z1913,Z1913⟩,⟨(R u113 Z2933 113),Z7061,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4002,(R Z7398 u82 82),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R Z7404 u82 82),(R u65 Z22 65)⟩,⟨Z1141,(R Z5145 u124 124),Z7781,Z1141⟩,⟨Z1923,(R Z6396 u82 82),Z1923,Z1923⟩,⟨Z2958,(R Z7070 u85 85),Z2958,Z2958⟩⟩,⟨⟨Z309,Z4258,(R Z7499 u82 82),Z309⟩,⟨Z1371,Z5480,Z1371,Z1371⟩,⟨Z2083,Z6652,Z2083,Z2083⟩,⟨Z3189,Z7147,Z3189,Z3189⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4506,Z7596,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5759,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z6830 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3462,(R (R Z7231 u74 74) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z745,Z4757,(R Z7692 u89 89),Z745⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6124 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6960 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,(R Z7313 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z179,Z4078,(R Z7424 u85 85),Z179⟩,⟨Z1180,Z5211,(R Z7813 u119 119),Z1180⟩,⟨Z1956,(R Z6476 u85 85),Z1956,Z1956⟩,⟨Z3006,(R Z7087 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z354,Z4322,(R (R Z7519 u82 82) u89 89),Z354⟩,⟨(R Z1408 u89 89),Z5558,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2162,Z6723,Z2162,Z2162⟩,⟨Z3236,(R (R Z7177 u74 74) u89 89),Z3236,Z3236⟩⟩,⟨⟨(R Z613 u74 74),Z4558,(R Z7627 u119 119),(R Z613 u74 74)⟩,⟨Z1572,Z5837,Z1572,Z1572⟩,⟨Z2313,(R Z6878 u119 119),Z2313,Z2313⟩,⟨Z3522,(R Z7250 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4817,(R Z7710 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R (R Z6190 u74 74) u89 89),Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R Z6983 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3824,(R Z7334 u85 85),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4134,(R Z7442 u89 89),(R u65 Z227 65)⟩,⟨(R u32 Z1218 32),Z5262,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,(R Z6528 u89 89),Z1996,Z1996⟩,⟨(R Z3078 u52 52),(R (R Z7107 u85 85) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z400,Z4386,(R Z7539 u82 82),Z400⟩,⟨(R u96 Z1444 96),Z5637,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2208,(R Z6757 u74 74),Z2208,Z2208⟩,⟨Z3328,(R Z7195 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z654,Z4622,(R Z7644 u85 85),Z654⟩,⟨(R u96 Z1604 96),(R Z5964 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R Z6904 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3596,(R Z7269 u74 74),Z3596,Z3596⟩⟩,⟨⟨Z967,Z4985,Z7734,Z967⟩,⟨(R Z1843 u52 52),(R Z6250 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2775,Z7011,Z2775,Z2775⟩,⟨Z3862,Z7354,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z286,Z4202,Z7467,Z286⟩,⟨Z1307,Z5312,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z6592,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3145,(R Z7126 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z471,Z4446,(R Z7570 u85 85),Z471⟩,⟨Z1489,Z5721,Z1489,Z1489⟩,⟨(R Z2236 u111 111),(R (R Z6802 u82 82) u119 119),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3393,(R (R Z7213 u74 74) u82 82),Z3393,Z3393⟩⟩,⟨⟨Z693,Z4686,(R Z7666 u85 85),Z693⟩,⟨(R u96 Z1646 96),Z6062,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z6939,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3656,(R Z7295 u85 85),Z3656,Z3656⟩⟩,⟨⟨(R Z1036 u82 82),Z5069,(R Z7759 u119 119),(R Z1036 u82 82)⟩,⟨Z1866,Z6348,Z1866,Z1866⟩,⟨(R Z2865 u52 52),(R Z7046 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3881,Z7380,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z4038 u124 124),(R Z7409 u82 82),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R Z1145 u85 85),Z5160,Z7790,(R Z1145 u85 85)⟩,⟨Z1930,(R Z6404 u85 85),Z1930,Z1930⟩,⟨Z2962,Z7074,Z2962,Z2962⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4270,(R (R Z7503 u82 82) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1378,Z5505,Z1378,Z1378⟩,⟨Z2112,Z6688,Z2112,Z2112⟩,⟨(R Z3205 u110 110),(R Z7154 u119 119),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z565,Z4518,(R Z7601 u119 119),Z565⟩,⟨(R u32 Z1535 32),Z5800,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3467,(R (R Z7236 u74 74) u85 85),Z3467,Z3467⟩⟩,⟨⟨Z749,Z4767,(R Z7696 u89 89),Z749⟩,⟨(R u50 Z1726 50),Z6136,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6967 u119 119),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3756,(R Z7318 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z183,Z4090,(R Z7429 u85 85),Z183⟩,⟨(R (R Z1197 u85 85) u119 119),Z5225,(R Z7823 u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1963,(R Z6492 u85 85),Z1963,Z1963⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7092 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4338,(R Z7524 u82 82),Z377⟩,⟨Z1413,Z5564,Z1413,Z1413⟩,⟨Z2176,(R Z6734 u82 82),Z2176,Z2176⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7181 u74 74),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z618,Z4574,Z7631,Z618⟩,⟨(R u32 Z1576 32),Z5862,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,(R Z6887 u82 82),Z2319,Z2319⟩,⟨Z3531,(R Z7255 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4860,(R Z7715 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6196 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2745 50),(R Z6989 u89 89),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3828,(R Z7341 u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z247,Z4150,Z7448,Z247⟩,⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z6544,Z2016,Z2016⟩,⟨Z3115,(R Z7113 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z405,Z4398,(R (R Z7548 u82 82) u119 119),Z405⟩,⟨(R u96 Z1456 96),Z5662,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2213,(R Z6763 u74 74),Z2213,Z2213⟩,⟨Z3337,(R Z7200 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R Z665 u73 73),(R Z4638 u124 124),(R Z7649 u85 85),(R Z665 u73 73)⟩,⟨(R u96 Z1608 96),Z6000,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z6909 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3616,(R Z7275 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z989,Z5053,Z7739,Z989⟩,⟨Z1848,Z6276,Z1848,Z1848⟩,⟨(R Z2782 u114 114),(R Z7027 u119 119),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3868,Z7359,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z290,Z4214,Z7472,Z290⟩,⟨Z1317,Z5423,Z1317,Z1317⟩,⟨(R u48 Z2050 48),Z6612,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3152,Z7130,Z3152,Z3152⟩⟩,⟨⟨Z512,Z4462,(R Z7579 u89 89),Z512⟩,⟨(R (R Z1513 u85 85) u89 89),Z5730,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2241 u111 111),(R Z6807 u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3399,(R Z7217 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z705,Z4702,(R Z7671 u85 85),Z705⟩,⟨(R u96 Z1650 96),Z6072,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R Z6946 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3665,Z7299,Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5091,(R Z7764 u119 119),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6356 u82 82) u85 85),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2882,(R Z7054 u82 82),Z2882,Z2882⟩,⟨Z3974,Z7390,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4054,Z7415,(R (R Z87 u74 74) u82 82)⟩,⟨Z1149,Z5176,Z7796,Z1149⟩,⟨Z1937,Z6424,Z1937,Z1937⟩,⟨Z2991,Z7079,Z2991,Z2991⟩⟩,⟨⟨Z336,Z4286,(R (R Z7510 u82 82) u85 85),Z336⟩,⟨Z1394,Z5514,Z1394,Z1394⟩,⟨(R Z2134 u73 73),Z6708,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3211,Z7166,Z3211,Z3211⟩⟩,⟨⟨Z587,Z4534,(R Z7608 u119 119),Z587⟩,⟨(R u96 Z1549 96),Z5816,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2302,(R Z6844 u119 119),Z2302,Z2302⟩,⟨Z3503,(R (R Z7241 u74 74) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z767,Z4775,(R (R Z7701 u89 89) u119 119),Z767⟩,⟨Z1751,(R Z6156 u119 119),Z1751,Z1751⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6973 u85 85),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3761,Z7323,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z187,Z4106,(R Z7433 u85 85),Z187⟩,⟨Z1201,Z5236,Z7830,Z1201⟩,⟨(R Z1972 u110 110),(R Z6502 u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3046 u115 115) u124 124),Z7098,(R (R Z3046 u115 115) u124 124),(R (R Z3046 u115 115) u124 124)⟩⟩,⟨⟨Z382,Z4354,(R Z7529 u82 82),Z382⟩,⟨(R u32 Z1420 32),Z5586,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6748 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7186 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z628,Z4590,(R (R Z7635 u85 85) u89 89),Z628⟩,⟨(R u32 Z1580 32),(R Z5870 u124 124),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z6892,Z2341,Z2341⟩,⟨Z3572,(R Z7260 u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u50 Z896 50),Z4903,(R Z7724 u89 89),(R u50 Z896 50)⟩,⟨(R Z1812 u115 115),(R Z6205 u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2749,Z6994,Z2749,Z2749⟩,⟨Z3832,(R Z7345 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z267,Z4166,Z7452,Z267⟩,⟨(R u96 Z1241 96),Z5280,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6560,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3132,(R Z7117 u85 85),Z3132,Z3132⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4414,(R Z7558 u82 82),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1473,(R Z5684 u124 124),Z1473,Z1473⟩,⟨Z2219,Z6777,Z2219,Z2219⟩,⟨Z3359,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R Z670 u73 73),Z4654,(R Z7655 u85 85),(R Z670 u73 73)⟩,⟨(R u32 Z1632 32),(R Z6034 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),(R Z6915 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3620,(R (R Z7287 u74 74) u119 119),Z3620,Z3620⟩⟩,⟨⟨(R Z1015 u52 52),Z5059,Z7745,(R Z1015 u52 52)⟩,⟨Z1853,(R Z6304 u85 85),Z1853,Z1853⟩,⟨Z2795,(R Z7032 u119 119),Z2795,Z2795⟩,⟨Z3873,Z7368,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z294,Z4228,Z7482,Z294⟩,⟨(R (R Z1355 u82 82) u89 89),Z5436,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2065 112),Z6618,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3156,Z7135,Z3156,Z3156⟩⟩,⟨⟨(R u9 Z524 9),Z4478,(R Z7585 u89 89),(R u9 Z524 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5744 u124 124),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z6817,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3437,(R (R Z7223 u74 74) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4718,(R (R Z7682 u85 85) u119 119),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1654 96),Z6092,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R Z6951 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3671,Z7305,Z3671,Z3671⟩⟩,⟨⟨Z1100,Z5101,Z7769,Z1100⟩,⟨Z1900,(R Z6366 u82 82),Z1900,Z1900⟩,⟨(R u113 Z2924 113),Z7058,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3990,Z7395,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4066,Z7420,Z160⟩,⟨Z1161,Z5186,(R Z7808 u119 119),Z1161⟩,⟨Z1950,(R (R Z6450 u85 85) u89 89),Z1950,Z1950⟩,⟨(R Z2997 u114 114),(R (R Z7083 u82 82) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4306,(R (R Z7514 u82 82) u89 89),(R Z348 u67 67)⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨Z2145,(R Z6719 u85 85),Z2145,Z2145⟩,⟨Z3226,(R Z7173 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z599,Z4546,Z7616,Z599⟩,⟨(R u96 Z1559 96),Z5831,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,(R Z6859 u119 119),Z2308,Z2308⟩,⟨Z3514,(R (R Z7246 u74 74) u89 89),Z3514,Z3514⟩⟩,⟨⟨(R Z775 u111 111),Z4805,(R Z7705 u89 89),(R Z775 u111 111)⟩,⟨Z1760,(R Z6174 u74 74),Z1760,Z1760⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6978 u85 85) u119 119),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3820,Z7330,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4122,(R Z7437 u89 89),(R Z191 u67 67)⟩,⟨(R u32 Z1210 32),Z5257,Z7852,(R u32 Z1210 32)⟩,⟨Z1980,(R (R Z6520 u89 89) u119 119),Z1980,Z1980⟩,⟨(R Z3051 u115 115),(R Z7103 u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z391,Z4370,(R Z7534 u82 82),Z391⟩,⟨(R u32 Z1430 32),Z5606,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2199,(R (R Z6753 u74 74) u89 89),Z2199,Z2199⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7191 u74 74) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u9 Z637 9),Z4606,(R (R Z7640 u85 85) u89 89),(R u9 Z637 9)⟩,⟨(R u96 Z1600 96),Z5954,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6899,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3589,(R Z7264 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z941,Z4924,(R Z7730 u89 89),Z941⟩,⟨Z1818,(R Z6221 u74 74),Z1818,Z1818⟩,⟨(R u50 Z2753 50),Z7000,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3858,(R Z7350 u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z281,Z4186,Z7459,Z281⟩,⟨(R u96 Z1247 96),(R Z5304 u124 124),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z6572,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3137,(R Z7121 u89 89),Z3137,Z3137⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4430,(R Z7565 u82 82),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1483,Z5704,Z1483,Z1483⟩,⟨Z2229,Z6788,Z2229,Z2229⟩,⟨Z3384,(R (R Z7208 u74 74) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z678,Z4670,(R Z7662 u85 85),Z678⟩,⟨(R u32 Z1642 32),(R Z6046 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z6930,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3647,(R Z7291 u74 74),Z3647,Z3647⟩⟩,⟨⟨(R u116 Z1024 116),Z5065,(R Z7750 u119 119),(R u116 Z1024 116)⟩,⟨(R u116 Z1858 116),Z6320,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7042 u74 74) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3877,Z7375,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z298,(R Z4242 u124 124),(R Z7491 u82 82),Z298⟩,⟨(R (R Z1359 u74 74) u82 82),Z5460,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2073 112),(R Z6640 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3180,(R Z7141 u119 119),Z3180,Z3180⟩⟩,⟨⟨Z544,Z4490,Z7592,Z544⟩,⟨(R u32 Z1521 32),Z5749,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R Z6826 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3454,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z737,Z4730,(R Z7686 u85 85),Z737⟩,⟨(R u96 Z1658 96),Z6111,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6956 u82 82),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3704,(R (R Z7309 u82 82) u89 89),Z3704,Z3704⟩⟩,⟨⟨Z1114,Z5137,Z7775,Z1114⟩,⟨Z1918,(R Z6384 u82 82),Z1918,Z1918⟩,⟨(R u113 Z2936 113),(R Z7064 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4006,(R (R Z7399 u82 82) u85 85),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R Z7406 u82 82),(R u65 Z23 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5146,(R Z7787 u119 119),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1924,(R Z6398 u82 82),Z1924,Z1924⟩,⟨Z2959,(R Z7071 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z310,Z4260,(R Z7500 u82 82),Z310⟩,⟨Z1374,Z5484,Z1374,Z1374⟩,⟨Z2084,(R Z6676 u119 119),Z2084,Z2084⟩,⟨Z3191,(R Z7148 u119 119),Z3191,Z3191⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4510,Z7597,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),Z5785,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6831 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3463,(R (R Z7233 u74 74) u85 85),Z3463,Z3463⟩⟩,⟨⟨Z746,Z4758,(R (R Z7693 u89 89) u119 119),Z746⟩,⟨Z1712,(R Z6126 u89 89),Z1712,Z1712⟩,⟨(R u113 Z2520 113),Z6961,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3733,(R Z7315 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z180,Z4080,(R Z7425 u85 85),Z180⟩,⟨Z1191,Z5213,Z7815,Z1191⟩,⟨Z1957,(R (R Z6480 u85 85) u119 119),Z1957,Z1957⟩,⟨Z3009,(R Z7088 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z356,Z4326,(R (R Z7520 u82 82) u89 89),Z356⟩,⟨(R Z1409 u89 89),Z5561,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2164,Z6726,Z2164,Z2164⟩,⟨Z3250,(R Z7178 u74 74),Z3250,Z3250⟩⟩,⟨⟨(R Z614 u74 74),Z4562,(R Z7628 u119 119),(R Z614 u74 74)⟩,⟨(R u32 Z1573 32),Z5849,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,(R Z6879 u119 119),Z2314,Z2314⟩,⟨Z3524,(R Z7252 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4825,(R Z7711 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R (R Z6192 u74 74) u89 89),Z1770,Z1770⟩,⟨(R u113 Z2724 113),(R Z6984 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3825,(R Z7336 u85 85),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4138,(R Z7443 u89 89),(R u65 Z231 65)⟩,⟨(R u32 Z1219 32),Z5263,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,(R Z6532 u89 89),Z2004,Z2004⟩,⟨Z3105,(R Z7108 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z401,Z4390,(R Z7541 u82 82),Z401⟩,⟨(R u96 Z1445 96),Z5649,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,(R Z6759 u74 74),Z2209,Z2209⟩,⟨Z3331,(R Z7197 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z659,Z4626,(R Z7645 u85 85),Z659⟩,⟨(R u96 Z1605 96),(R Z5976 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R (R Z6905 u74 74) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3613,(R Z7271 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5001,Z7736,(R (R Z985 u67 67) u115 115)⟩,⟨Z1845,(R Z6252 u89 89),Z1845,Z1845⟩,⟨Z2776,(R Z7012 u119 119),Z2776,Z2776⟩,⟨Z3863,Z7355,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z287,Z4206,Z7469,Z287⟩,⟨Z1312,Z5362,Z1312,Z1312⟩,⟨(R u48 Z2045 48),Z6600,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3147,(R Z7127 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z472,Z4450,(R Z7571 u85 85),Z472⟩,⟨Z1490,Z5724,Z1490,Z1490⟩,⟨(R Z2237 u111 111),(R Z6803 u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3394,(R (R Z7214 u74 74) u82 82),Z3394,Z3394⟩⟩,⟨⟨Z694,Z4690,(R Z7668 u85 85),Z694⟩,⟨(R u96 Z1647 96),Z6064,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z6941,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3660,(R Z7296 u89 89),Z3660,Z3660⟩⟩,⟨⟨Z1044,(R Z5070 u124 124),Z7760,Z1044⟩,⟨Z1871,(R Z6350 u82 82),Z1871,Z1871⟩,⟨(R Z2866 u52 52),(R (R Z7049 u74 74) u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3883,Z7381,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4042,(R Z7410 u82 82),(R u65 Z62 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5163,(R Z7791 u119 119),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1931,(R Z6408 u89 89),Z1931,Z1931⟩,⟨(R u50 Z2964 50),Z7075,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z329,Z4274,(R (R Z7505 u82 82) u85 85),Z329⟩,⟨Z1380,Z5508,Z1380,Z1380⟩,⟨Z2121,(R Z6692 u119 119),Z2121,Z2121⟩,⟨(R Z3207 u110 110),Z7156,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z567,Z4522,Z7603,Z567⟩,⟨(R u96 Z1546 96),Z5810,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z6836 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3498,(R (R Z7238 u74 74) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z761,Z4769,(R Z7697 u89 89),Z761⟩,⟨(R u50 Z1729 50),Z6140,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6969,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3758,(R Z7319 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z184,Z4094,(R (R Z7430 u85 85) u119 119),Z184⟩,⟨(R (R Z1198 u85 85) u119 119),Z5227,Z7824,(R (R Z1198 u85 85) u119 119)⟩,⟨Z1966,(R Z6494 u89 89),Z1966,Z1966⟩,⟨Z3037,(R Z7094 u82 82),Z3037,Z3037⟩⟩,⟨⟨Z378,Z4342,(R Z7526 u82 82),Z378⟩,⟨(R u32 Z1414 32),Z5565,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2183 u110 110),Z6735,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7183 u74 74),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨(R u9 Z619 9),(R Z4578 u124 124),Z7632,(R u9 Z619 9)⟩,⟨(R u32 Z1577 32),Z5864,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z6888,Z2338,Z2338⟩,⟨Z3533,(R Z7256 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4868,(R Z7716 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6198 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2746 50),(R Z6990 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3829,(R Z7342 u85 85),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z261,Z4154,(R Z7449 u119 119),Z261⟩,⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2024 u111 111) u119 119),Z6552,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3121,(R (R Z7114 u85 85) u119 119),Z3121,Z3121⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4402,(R Z7549 u82 82),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1463 u124 124),Z5671,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2214,Z6766,Z2214,Z2214⟩,⟨Z3339,(R Z7201 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z666 u73 73),Z4642,(R Z7650 u85 85),(R Z666 u73 73)⟩,⟨Z1624,Z6004,Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R Z6910 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3617,(R Z7276 u74 74),Z3617,Z3617⟩⟩,⟨⟨Z990,(R Z5055 u124 124),Z7741,Z990⟩,⟨(R u116 Z1850 116),Z6285,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2783 u114 114),Z7028,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3870,Z7360,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z291,Z4218,Z7473,Z291⟩,⟨Z1327,Z5427,Z1327,Z1327⟩,⟨(R u112 Z2058 112),(R Z6613 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3153,Z7132,Z3153,Z3153⟩⟩,⟨⟨Z518,Z4466,(R Z7580 u89 89),Z518⟩,⟨(R (R Z1514 u85 85) u89 89),Z5731,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2242,Z6809,Z2242,Z2242⟩,⟨Z3432,(R Z7218 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4706,(R Z7672 u85 85),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1651 96),Z6076,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3666,Z7300,Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5092,Z7766,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6358 u82 82) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2885 116),Z7055,(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3978,(R Z7392 u119 119),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4058,Z7416,Z141⟩,⟨Z1151,Z5183,(R Z7799 u119 119),Z1151⟩,⟨Z1943,Z6432,Z1943,Z1943⟩,⟨(R (R Z2993 u114 114) u124 124),Z7080,(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩⟩,⟨⟨Z341,Z4290,(R (R Z7511 u82 82) u85 85),Z341⟩,⟨Z1395,(R Z5518 u124 124),Z1395,Z1395⟩,⟨(R Z2135 u73 73),(R Z6714 u74 74),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3222,(R Z7167 u119 119),Z3222,Z3222⟩⟩,⟨⟨Z588,Z4536,Z7611,Z588⟩,⟨(R u96 Z1556 96),(R Z5825 u124 124),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2304,Z6845,Z2304,Z2304⟩,⟨Z3505,(R (R Z7243 u74 74) u89 89),Z3505,Z3505⟩⟩,⟨⟨(R Z772 u111 111),Z4779,(R Z7702 u89 89),(R Z772 u111 111)⟩,⟨Z1753,Z6159,Z1753,Z1753⟩,⟨(R u116 Z2673 116),(R Z6974 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3762,Z7325,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z4110 u124 124),(R Z7434 u89 89),(R Z188 u67 67)⟩,⟨(R u32 Z1203 32),Z5241,Z7832,(R u32 Z1203 32)⟩,⟨(R Z1974 u110 110),(R Z6508 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3047 u115 115) u124 124),Z7099,(R (R Z3047 u115 115) u124 124),(R (R Z3047 u115 115) u124 124)⟩⟩,⟨⟨Z383,(R Z4358 u124 124),(R Z7530 u82 82),Z383⟩,⟨(R u32 Z1424 32),Z5592,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6749 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7188 u74 74) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u9 Z630 9),Z4594,(R (R Z7636 u85 85) u89 89),(R u9 Z630 9)⟩,⟨(R u32 Z1581 32),Z5871,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6896,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3575,(R (R Z7261 u74 74) u119 119),Z3575,Z3575⟩⟩,⟨⟨(R u50 Z898 50),Z4904,(R Z7726 u89 89),(R u50 Z898 50)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6206 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2750,Z6996,Z2750,Z2750⟩,⟨Z3852,(R Z7346 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4170,Z7453,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5288,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6564,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3133,(R Z7118 u89 89),Z3133,Z3133⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4418,(R Z7560 u82 82),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1475,Z5686,Z1475,Z1475⟩,⟨Z2223,(R Z6781 u85 85),Z2223,Z2223⟩,⟨Z3372,(R (R Z7205 u74 74) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z671,Z4658,(R Z7657 u85 85),Z671⟩,⟨(R u32 Z1633 32),(R Z6036 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),(R Z6918 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3639,(R (R Z7288 u74 74) u119 119),Z3639,Z3639⟩⟩,⟨⟨Z1021,Z5060,Z7746,Z1021⟩,⟨(R u116 Z1854 116),(R Z6306 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2796,(R Z7038 u74 74),Z2796,Z2796⟩,⟨Z3874,Z7369,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z295,Z4230,(R Z7484 u119 119),Z295⟩,⟨(R (R Z1356 u74 74) u89 89),Z5441,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2067 112),Z6620,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3157,Z7137,Z3157,Z3157⟩⟩,⟨⟨(R u9 Z525 9),Z4482,(R Z7586 u89 89),(R u9 Z525 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5745,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3439,(R Z7224 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z724,Z4720,(R (R Z7683 u85 85) u119 119),Z724⟩,⟨(R u96 Z1655 96),Z6098,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),(R Z6952 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,Z7306,Z3672,Z3672⟩⟩,⟨⟨Z1101,Z5107,Z7771,Z1101⟩,⟨Z1905,(R Z6368 u82 82),Z1905,Z1905⟩,⟨(R u113 Z2927 113),Z7059,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3994,Z7396,Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4068,Z7421,Z161⟩,⟨Z1164,Z5189,Z7809,Z1164⟩,⟨Z1951,(R (R Z6452 u85 85) u89 89),Z1951,Z1951⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R Z7084 u82 82) u89 89),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R Z349 u67 67),Z4310,(R (R Z7515 u82 82) u89 89),(R Z349 u67 67)⟩,⟨Z1405,Z5540,Z1405,Z1405⟩,⟨Z2146,(R Z6720 u89 89),Z2146,Z2146⟩,⟨Z3233,(R (R Z7174 u74 74) u82 82),Z3233,Z3233⟩⟩,⟨⟨Z600,Z4550,Z7617,Z600⟩,⟨(R u96 Z1560 96),Z5833,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,Z6864,Z2310,Z2310⟩,⟨Z3515,(R (R Z7247 u74 74) u89 89),Z3515,Z3515⟩⟩,⟨⟨Z777,Z4808,(R Z7707 u89 89),Z777⟩,⟨(R Z1761 u114 114),(R Z6176 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R Z6980 u85 85),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124)⟩,⟨Z3821,Z7331,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4124,(R Z7439 u89 89),(R Z192 u67 67)⟩,⟨(R u32 Z1212 32),Z5258,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1989,(R Z6522 u89 89),Z1989,Z1989⟩,⟨(R Z3073 u52 52),Z7104,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z392,Z4374,(R (R Z7535 u82 82) u119 119),Z392⟩,⟨(R u32 Z1431 32),Z5607,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,(R Z6754 u74 74),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7192 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z647,(R Z4610 u124 124),(R (R Z7641 u85 85) u89 89),Z647⟩,⟨(R u96 Z1601 96),Z5955,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2346 u110 110),(R Z6901 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3591,(R Z7265 u74 74),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4926,(R Z7731 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R Z6224 u74 74),Z1819,Z1819⟩,⟨Z2754,Z7002,Z2754,Z2754⟩,⟨Z3859,(R Z7351 u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z282,Z4190,Z7460,Z282⟩,⟨Z1255,Z5305,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z6584,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3139,(R Z7123 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4434,(R Z7566 u82 82),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1484,(R Z5706 u124 124),Z1484,Z1484⟩,⟨Z2230,Z6792,Z2230,Z2230⟩,⟨Z3385,(R (R Z7210 u74 74) u82 82),Z3385,Z3385⟩⟩,⟨⟨Z680,Z4674,(R (R Z7663 u85 85) u119 119),Z680⟩,⟨(R u96 Z1643 96),(R Z6048 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R Z6932 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3649,(R Z7292 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R u116 Z1025 116),Z5066,Z7751,(R u116 Z1025 116)⟩,⟨(R u116 Z1860 116),Z6324,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7043 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3878,Z7376,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z299,Z4246,(R Z7492 u82 82),Z299⟩,⟨Z1360,Z5462,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6641,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3181,Z7142,Z3181,Z3181⟩⟩,⟨⟨Z545,Z4494,(R Z7593 u119 119),Z545⟩,⟨(R u32 Z1522 32),(R Z5750 u124 124),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6827 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3455,(R (R Z7228 u74 74) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z738,Z4732,(R Z7688 u89 89),Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6114 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6957 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R Z7310 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z1119,Z5139,Z7777,Z1119⟩,⟨Z1919,(R (R Z6386 u82 82) u119 119),Z1919,Z1919⟩,⟨(R Z2942 u89 89),Z7066,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z4010,(R (R Z7400 u82 82) u89 89),Z4010,Z4010⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R (R Z7407 u82 82) u119 119),(R u65 Z29 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5147,Z7788,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1927,(R Z6400 u82 82),Z1927,Z1927⟩,⟨(R u50 Z2960 50),Z7072,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z320,Z4262,(R (R (R Z7501 u82 82) u85 85) u89 89),Z320⟩,⟨Z1375,Z5487,Z1375,Z1375⟩,⟨(R (R Z2104 u33 33) u57 57),Z6680,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3193,Z7151,Z3193,Z3193⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4512,Z7598,(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z5788,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z6832 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3464,(R (R (R Z7234 u74 74) u85 85) u119 119),Z3464,Z3464⟩⟩,⟨⟨Z747,Z4760,(R Z7694 u89 89),Z747⟩,⟨Z1723,(R Z6127 u89 89),Z1723,Z1723⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6962,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3735,(R (R Z7316 u82 82) u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z181,Z4082,(R Z7426 u85 85),Z181⟩,⟨(R Z1195 u85 85),Z5214,Z7816,(R Z1195 u85 85)⟩,⟨Z1960,(R Z6484 u85 85),Z1960,Z1960⟩,⟨Z3018,(R Z7090 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z359,Z4330,(R (R Z7521 u82 82) u89 89),Z359⟩,⟨(R Z1410 u89 89),Z5562,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2165,(R Z6727 u119 119),Z2165,Z2165⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7179 u74 74),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z616,Z4566,(R Z7629 u119 119),Z616⟩,⟨(R u32 Z1574 32),Z5852,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,Z6883,Z2315,Z2315⟩,⟨Z3525,(R (R Z7253 u74 74) u119 119),Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4848,(R Z7713 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6193 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z6985 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3826,(R (R Z7339 u85 85) u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4142,Z7444,(R u65 Z233 65)⟩,⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6536,Z2007,Z2007⟩,⟨Z3108,(R Z7109 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z403,Z4392,(R Z7543 u82 82),Z403⟩,⟨(R u96 Z1450 96),Z5652,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2211,(R (R Z6760 u74 74) u119 119),Z2211,Z2211⟩,⟨Z3333,(R (R Z7198 u74 74) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z660,Z4630,(R Z7647 u85 85),Z660⟩,⟨(R u96 Z1606 96),(R Z5986 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3614,(R Z7273 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5007,(R Z7737 u119 119),(R (R Z986 u67 67) u115 115)⟩,⟨Z1846,Z6256,Z1846,Z1846⟩,⟨Z2780,Z7013,Z2780,Z2780⟩,⟨Z3864,Z7357,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z288,Z4210,(R Z7470 u119 119),Z288⟩,⟨Z1315,Z5414,Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z6602,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3150,Z7128,Z3150,Z3150⟩⟩,⟨⟨Z475,Z4454,(R Z7573 u85 85),Z475⟩,⟨Z1502,Z5727,Z1502,Z1502⟩,⟨(R Z2238 u111 111),(R Z6804 u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3395,(R (R Z7215 u74 74) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z695,Z4694,(R (R Z7669 u85 85) u119 119),Z695⟩,⟨(R u96 Z1648 96),Z6066,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z6944,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3661,Z7297,Z3661,Z3661⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5071,Z7762,(R (R Z1064 u17 17) u53 53)⟩,⟨Z1873,(R Z6352 u82 82),Z1873,Z1873⟩,⟨(R u116 Z2878 116),(R Z7050 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3885,Z7382,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4046,(R Z7412 u89 89),(R u65 Z65 65)⟩,⟨(R Z1147 u82 82),Z5164,(R Z7792 u119 119),(R Z1147 u82 82)⟩,⟨Z1932,Z6412,Z1932,Z1932⟩,⟨Z2965,Z7077,Z2965,Z2965⟩⟩,⟨⟨Z334,Z4278,(R (R (R Z7508 u82 82) u85 85) u119 119),Z334⟩,⟨Z1383,Z5510,Z1383,Z1383⟩,⟨(R Z2131 u73 73),(R Z6700 u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3208 u110 110),Z7157,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z579,Z4526,Z7604,Z579⟩,⟨(R u96 Z1547 96),Z5813,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2292 u124 124),(R Z6837 u89 89),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3500,(R (R Z7239 u74 74) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z762,Z4773,(R Z7698 u89 89),Z762⟩,⟨(R (R Z1734 u2 2) u33 33),Z6150,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z6971 u85 85) u89 89),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3759,(R Z7321 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z185,Z4098,(R Z7431 u85 85),Z185⟩,⟨(R Z1199 u119 119),Z5230,Z7826,(R Z1199 u119 119)⟩,⟨Z1969,(R Z6496 u89 89),Z1969,Z1969⟩,⟨Z3041,(R Z7096 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z379,Z4346,(R (R Z7527 u82 82) u119 119),Z379⟩,⟨(R u32 Z1418 32),(R Z5569 u124 124),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6736 u85 85),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3264,(R (R Z7184 u74 74) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z621,Z4582,(R (R Z7633 u85 85) u89 89),Z621⟩,⟨(R u32 Z1578 32),Z5865,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R Z6889 u85 85),Z2339,Z2339⟩,⟨Z3540,(R Z7257 u74 74),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4875,(R Z7717 u89 89),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6200 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2747 50),(R Z6991 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3830,(R Z7343 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z262,Z4158,Z7450,Z262⟩,⟨(R u96 Z1236 96),Z5269,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2025 u111 111),(R Z6556 u119 119),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7115 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4406,(R Z7550 u82 82),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1466,Z5679,Z1466,Z1466⟩,⟨Z2217,(R Z6768 u89 89),Z2217,Z2217⟩,⟨Z3341,(R (R Z7202 u74 74) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R Z667 u73 73),Z4646,(R Z7651 u85 85),(R Z667 u73 73)⟩,⟨(R u32 Z1627 32),Z6012,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),(R Z6912 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3618,(R Z7277 u74 74),Z3618,Z3618⟩⟩,⟨⟨Z992,Z5056,Z7743,Z992⟩,⟨Z1851,Z6287,Z1851,Z1851⟩,⟨(R Z2785 u114 114),Z7029,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3871,Z7363,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z292,Z4222,(R Z7479 u119 119),Z292⟩,⟨Z1333,Z5430,Z1333,Z1333⟩,⟨(R u112 Z2061 112),(R Z6614 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3154,(R Z7133 u119 119),Z3154,Z3154⟩⟩,⟨⟨Z519,Z4470,(R Z7581 u89 89),Z519⟩,⟨(R Z1515 u89 89),Z5733,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2243 48),(R Z6814 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3433,(R Z7219 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4710 u124 124),(R (R Z7678 u85 85) u119 119),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1652 96),Z6084,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R Z6949 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3668,Z7302,Z3668,Z3668⟩⟩,⟨⟨Z1095,Z5097,Z7767,Z1095⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6362 u82 82),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2890 u119 119),(R Z7056 u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3982,(R Z7393 u119 119),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4062,Z7418,Z158⟩,⟨Z1154,(R Z5184 u124 124),Z7800,Z1154⟩,⟨Z1946,(R Z6436 u119 119),Z1946,Z1946⟩,⟨(R (R Z2994 u114 114) u124 124),Z7081,(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩⟩,⟨⟨Z346,Z4294,(R (R Z7512 u82 82) u89 89),Z346⟩,⟨Z1396,Z5534,Z1396,Z1396⟩,⟨Z2136,(R Z6717 u82 82),Z2136,Z2136⟩,⟨Z3223,(R Z7168 u119 119),Z3223,Z3223⟩⟩,⟨⟨Z590,Z4538,(R Z7614 u119 119),Z590⟩,⟨(R u96 Z1557 96),Z5827,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,Z6851,Z2305,Z2305⟩,⟨Z3506,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3506,Z3506⟩⟩,⟨⟨(R Z773 u111 111),Z4799,(R Z7703 u89 89),(R Z773 u111 111)⟩,⟨Z1756,Z6168,Z1756,Z1756⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R Z6975 u85 85),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124)⟩,⟨Z3763,(R Z7328 u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4114,(R Z7435 u89 89),(R Z189 u67 67)⟩,⟨(R u32 Z1206 32),Z5242,(R Z7850 u119 119),(R u32 Z1206 32)⟩,⟨(R Z1976 u110 110),(R Z6514 u89 89),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3049 u115 115) u124 124),Z7100,(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩⟩,⟨⟨Z385,Z4362,(R Z7531 u82 82),Z385⟩,⟨(R u32 Z1425 32),Z5597,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,(R (R Z6750 u74 74) u82 82),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7189 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u9 Z631 9),Z4598,(R (R Z7638 u85 85) u89 89),(R u9 Z631 9)⟩,⟨(R u32 Z1582 32),(R Z5872 u124 124),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6897 u119 119),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3578,(R Z7262 u74 74),Z3578,Z3578⟩⟩,⟨⟨(R u50 Z901 50),Z4910,(R (R Z7727 u89 89) u119 119),(R u50 Z901 50)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6216 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u50 Z2751 50),Z6998,(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3854,(R Z7348 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z4178 u124 124),Z7454,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5291,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,Z6568,Z2030,Z2030⟩,⟨Z3134,(R Z7119 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4422,(R (R Z7561 u82 82) u119 119),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1476,Z5692,Z1476,Z1476⟩,⟨Z2224,(R Z6782 u89 89),Z2224,Z2224⟩,⟨Z3378,(R (R Z7206 u74 74) u82 82),Z3378,Z3378⟩⟩,⟨⟨Z676,(R Z4662 u124 124),(R Z7659 u85 85),Z676⟩,⟨(R u32 Z1634 32),Z6039,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2404 48),(R Z6921 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3644,(R (R Z7289 u74 74) u119 119),Z3644,Z3644⟩⟩,⟨⟨(R u116 Z1022 116),Z5062,Z7747,(R u116 Z1022 116)⟩,⟨(R u116 Z1856 116),(R Z6308 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2797,(R (R Z7039 u74 74) u82 82),Z2797,Z2797⟩,⟨Z3875,Z7370,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z296,Z4234,(R Z7485 u119 119),Z296⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5453,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2070 112),Z6628,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3163,Z7138,Z3163,Z3163⟩⟩,⟨⟨(R u9 Z528 9),Z4484,Z7589,(R u9 Z528 9)⟩,⟨Z1519,Z5746,Z1519,Z1519⟩,⟨(R u48 Z2253 48),(R Z6819 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3451,(R Z7225 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z735,(R Z4722 u124 124),(R (R Z7684 u85 85) u119 119),Z735⟩,⟨(R u96 Z1656 96),(R Z6102 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),(R Z6954 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3675,(R Z7307 u82 82),Z3675,Z3675⟩⟩,⟨⟨Z1102,Z5116,Z7773,Z1102⟩,⟨Z1911,(R Z6370 u82 82),Z1911,Z1911⟩,⟨(R u113 Z2930 113),Z7060,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3998,Z7397,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4070,Z7422,(R (R Z164 u2 2) u3 3)⟩,⟨Z1167,Z5192,Z7811,Z1167⟩,⟨Z1953,(R Z6460 u85 85),Z1953,Z1953⟩,⟨Z2999,(R Z7085 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u67 67),Z4314,(R (R Z7517 u82 82) u89 89),(R Z352 u67 67)⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨Z2156,Z6721,Z2156,Z2156⟩,⟨Z3234,(R Z7175 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z601,Z4554,(R Z7623 u119 119),Z601⟩,⟨(R u96 Z1561 96),Z5834,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,Z6867,Z2311,Z2311⟩,⟨Z3519,(R Z7248 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4812,(R (R Z7708 u89 89) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u114 114),(R (R Z6178 u74 74) u82 82),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R u116 (R Z2680 u114 114) 116) u124 124),(R Z6981 u85 85),(R (R u116 (R Z2680 u114 114) 116) u124 124),(R (R u116 (R Z2680 u114 114) 116) u124 124)⟩,⟨Z3822,(R (R Z7332 u85 85) u89 89),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4126,(R (R Z7440 u89 89) u119 119),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z5259,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,(R Z6524 u89 89),Z1990,Z1990⟩,⟨Z3075,Z7105,Z3075,Z3075⟩⟩,⟨⟨Z395,Z4378,(R Z7536 u82 82),Z395⟩,⟨(R u32 Z1432 32),Z5624,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R Z6755 u74 74),Z2204,Z2204⟩,⟨Z3320,(R Z7193 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z648,Z4614,(R (R Z7642 u85 85) u89 89),Z648⟩,⟨(R u96 Z1602 96),Z5956,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R Z6902 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3594,(R Z7267 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4932,(R Z7732 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,(R Z6240 u82 82),Z1822,Z1822⟩,⟨Z2768,Z7004,Z2768,Z2768⟩,⟨Z3860,(R Z7352 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z283,Z4194,(R Z7464 u119 119),Z283⟩,⟨(R u9 Z1257 9),Z5306,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2039 48),(R Z6586 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3140,(R (R Z7124 u89 89) u119 119),Z3140,Z3140⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4438,(R (R Z7567 u85 85) u89 89),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1485,Z5707,Z1485,Z1485⟩,⟨Z2231,(R Z6793 u82 82),Z2231,Z2231⟩,⟨Z3388,(R (R (R Z7211 u74 74) u82 82) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z681,Z4678,(R Z7664 u85 85),Z681⟩,⟨(R u96 Z1644 96),(R Z6056 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R Z6934 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3651,(R Z7293 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u116 Z1034 116),Z5067,Z7752,(R u116 Z1034 116)⟩,⟨(R u116 Z1863 116),Z6332,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2840,(R Z7044 u74 74),Z2840,Z2840⟩,⟨Z3879,Z7378,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z300,Z4250,(R (R Z7497 u82 82) u119 119),Z300⟩,⟨Z1362,Z5463,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6644,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3182,Z7143,Z3182,Z3182⟩⟩,⟨⟨Z548,Z4498,Z7594,Z548⟩,⟨(R u32 Z1523 32),(R Z5751 u124 124),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R Z6828 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3456,(R (R Z7229 u74 74) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z739,Z4751,(R Z7689 u89 89),Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6115 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6958 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,(R Z7311 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z1121,Z5143,(R Z7778 u119 119),Z1121⟩,⟨Z1920,(R (R Z6388 u82 82) u119 119),Z1920,Z1920⟩,⟨Z2946,(R Z7068 u82 82),Z2946,Z2946⟩,⟨Z4014,(R Z7401 u82 82),Z4014,Z4014⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41665 ok41665)
