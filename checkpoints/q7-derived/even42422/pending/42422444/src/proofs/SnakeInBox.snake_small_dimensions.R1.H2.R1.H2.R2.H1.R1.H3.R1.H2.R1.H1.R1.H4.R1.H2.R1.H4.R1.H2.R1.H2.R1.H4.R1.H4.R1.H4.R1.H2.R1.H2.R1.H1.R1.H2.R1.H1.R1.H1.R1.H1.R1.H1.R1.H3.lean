import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29623 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 900827138461597726) (lf 1335435) (lf 1335435)) (node (lf 16174686377) (lf 9371864819434403758126) (lf 16174686377) (lf 16174686377)) (node (lf 135254360342726) (lf 91269397528596) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056893) (lf 137454523727976) (lf 1056893) (lf 1056893))) (node (node (lf 44531361898509) (lf 954870335063883822) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094124077) (lf 5682263782215928414216) (lf 4094124077) (lf 4094124077)) (node (lf 860263) (lf 945863679390810134) (lf 860263) (lf 860263)) (lf 3375413)) (node (node (lf 102815008792731) (lf 1135017070347386952) (lf 102815008792731) (lf 102815008792731)) (node (lf 112163609419970) (lf 9224011624975863758860) (lf 112163609419970) (lf 112163609419970)) (node (lf 7584145455) (lf 9224470999834437779482) (lf 7584145455) (lf 7584145455)) (lf 3260771)) (node (node (lf 128104984289447) (lf 7527028270378879615000) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302214671) (lf 1044913185855143950) (lf 5302214671) (lf 5302214671)) (node (lf 66528440393833) (lf 9076689888258703278118) (lf 66528440393833) (lf 66528440393833)) (lf 954870333050617872))) (node (node (node (lf 109962438246537) (lf 819747502097350696) (lf 109962438246537) (lf 109962438246537)) (node (lf 134153036538004) (lf 8043708259921224646714) (lf 134153036538004) (lf 134153036538004)) (node (lf 50033349713947) (lf 129752305074196) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 9224434995226674561094) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 963869287243235380) (lf 221207) (lf 221207)) (node (lf 12684992669) (lf 1125974681820774408) (lf 12684992669) (lf 12684992669)) (node (lf 66527500509225) (lf 10335059994) (lf 66527500509225) (lf 66527500509225)) (lf 3473729)) (node (node (lf 103914386186389) (lf 954876383787122766) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166964805) (lf 945832893064970252) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175136944) (lf 13153894436) (lf 16175136944) (lf 16175136944)) (lf 3441009)) (node (node (lf 59926672416811) (lf 9371729701549977747484) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 107761669537806) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 16375513130) (lf 69827377979483) (lf 69827377979483)) (lf 819744752580083736))) (node (node (node (lf 1207006484530167821) (lf 1134999476013858856) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825655849) (lf 891797397272313882) (lf 3825655849) (lf 3825655849)) (node (lf 6241869909) (lf 91262015537174) (lf 6241869909) (lf 6241869909)) (lf 3522841)) (node (node (lf 98966516727957) (lf 927848737836482614) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819325087) (lf 7748380183268449107976) (lf 12819325087) (lf 12819325087)) (node (lf 7315742795) (lf 945840589646413850) (lf 7315742795) (lf 7315742795)) (lf 3539273)) (node (node (lf 270367) (lf 1135023667417153620) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 111060070252556) (lf 50033081294923) (lf 50033081294923)) (node (lf 13724936103172250681396) (lf 1126008766681628708) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3219847)) (node (node (lf 34637770743847) (lf 6641602578033813061672) (lf 34637770743847) (lf 34637770743847)) (node (lf 51132995625029) (lf 9224281842053018107918) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578660539) (lf 1098993765584617514) (lf 140204578660539) (lf 140204578660539)) (lf 1144003925751349272))) (node (node (node (lf 1215997190170869775) (lf 963877534184423468) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622825) (lf 5460866824533992112136) (lf 16711622825) (lf 16711622825)) (node (lf 1761439) (lf 107756703268886) (lf 1761439) (lf 1761439)) (lf 3309861)) (node (node (lf 84628054252200188107194376) (lf 981886984287633466) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548473) (lf 9224263824355973709832) (lf 1548473) (lf 1548473)) (node (lf 68726792233005) (lf 7748515301152875118618) (lf 68726792233005) (lf 68726792233005)) (lf 3539287)) (node (node (lf 819750800968704162) (lf 1144046257687216240) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 59929625469003) (lf 81373390077966) (lf 59929625469003) (lf 59929625469003)) (node (lf 69826975260759) (lf 108862791794726) (lf 69826975260759) (lf 69826975260759)) (lf 734172510832263184)) (node (node (lf 3288719377) (lf 7600869300864496861228) (lf 3288719377) (lf 3288719377)) (node (lf 134154714497172) (lf 945837291111366676) (lf 134154714497172) (lf 134154714497172)) (node (lf 139104664527037) (lf 135253218738246) (lf 139104664527037) (lf 139104664527037)) (lf 954870333855924252)))) (node (node (node (node (lf 22541666230281) (lf 954870333990141982) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661720085) (lf 7896026217641687826484) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401625) (lf 9002758786880050085908) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 135256305746036) (lf 3219847) (lf 3219847))) (node (node (lf 82209907429036952849055752) (lf 1116988376039227438) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 7231790284410349322248) (lf 4094074909) (lf 4094074909)) (node (lf 974951) (lf 1126007667169984534) (lf 974951) (lf 974951)) (lf 3359031)) (node (node (lf 837756402579759242) (lf 927853686511222860) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 47834058006599) (lf 9395421196) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523472943) (lf 882796790993436708) (lf 8523472943) (lf 8523472943)) (lf 3211625)) (node (node (lf 128105521160329) (lf 9371702677753190219800) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197967) (lf 7305658328797149446158) (lf 13893197967) (lf 13893197967)) (node (lf 113643749955258445145505848) (lf 9224281855247157641254) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1134996725959720976))) (node (node (node (lf 10403029131) (lf 900827139132686376) (lf 10403029131) (lf 10403029131)) (node (lf 65424633159703) (lf 9395511308) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191309338) (lf 7305793440084505690132) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211535) (lf 9076743951245441122378) (lf 3211535) (lf 3211535))) (node (node (lf 3556974613) (lf 1116991674574110772) (lf 3556974613) (lf 3556974613)) (node (lf 4228341815) (lf 8559982879317617229832) (lf 4228341815) (lf 4228341815)) (node (lf 13282196222757367775272) (lf 1062934181702828058) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3178821)) (node (node (lf 103364630364300) (lf 1117005968225271886) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729259970569) (lf 91268860657676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 15570108452) (lf 7852679251) (lf 7852679251)) (lf 3539313)) (node (node (lf 59927477723179) (lf 7822338307344378200092) (lf 59927477723179) (lf 59927477723179)) (node (lf 6107603027) (lf 127552879132686) (lf 6107603027) (lf 6107603027)) (node (lf 69827243696219) (lf 1062957271447273514) (lf 69827243696219) (lf 69827243696219)) (lf 900827138058944536))) (node (node (node (lf 112711552868493) (lf 878300894926897196) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639449) (lf 91268122460196) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 115454224138262) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 30238650343447) (lf 963877534855512118) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 107761266884616) (lf 17114325175) (lf 17114325175)) (node (lf 876587) (lf 1107970178647670810) (lf 876587) (lf 876587)) (lf 3293515)) (node (node (lf 1368227) (lf 1080981569252753494) (lf 1368227) (lf 1368227)) (node (lf 1486246157188972619) (lf 134149814779916) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104933028021) (lf 1108000964973576228) (lf 139104933028021) (lf 139104933028021)) (lf 3391869)) (node (node (lf 3154468879) (lf 7600842277067709333544) (lf 3154468879) (lf 3154468879)) (node (lf 64327403610181) (lf 9076743918260092289038) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144052860663316666) (lf 111063828348996) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 783715955829489692))) (node (node (node (lf 113809185431691) (lf 1135001675037114412) (lf 113809185431691) (lf 113809185431691)) (node (lf 33539064422427) (lf 7748263089678137262088) (lf 33539064422427) (lf 33539064422427)) (node (lf 761945) (lf 137447141097494) (lf 761945) (lf 761945)) (lf 3227943)) (node (node (lf 12349284488) (lf 1135009371618508858) (lf 12349284488) (lf 12349284488)) (node (lf 1614019) (lf 9002956938666584981512) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845393964) (lf 7748524308352129875994) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539291)) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 891790796242731022) (lf 130305886871749) (lf 130305886871749)) (node (lf 113038991888536552793096246) (lf 129753513033766) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 774708755769425936)) (node (node (lf 7583703085) (lf 8855247897879028072492) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254295) (lf 693635708891643924) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105000063164) (lf 129755928952906) (lf 139105000063164) (lf 139105000063164)) (lf 1080971123422527516)))) (node (node (node (node (lf 1188989886728896521) (lf 1134996726899245086) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11363716799950966136868) (lf 9371873829932193398836) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120901705) (lf 1062930883167993876) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 9224281871739832057924) (lf 3416479) (lf 3416479))) (node (node (lf 792713258540826760) (lf 837768497676632116) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8389107741) (lf 693629111150755848) (lf 8389107741) (lf 8389107741)) (node (lf 7986798631) (lf 1126008766681628694) (lf 7986798631) (lf 7986798631)) (lf 3440955)) (node (node (lf 981886983952621706) (lf 963882483530252364) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1468229559387750471) (lf 1044912086343401484) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1974385) (lf 1107976775717404708) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 1044936279962468488) (lf 8855211858086892765208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465225) (lf 9076545759876487626766) (lf 5436465225) (lf 5436465225)) (node (lf 136905775456441) (lf 9076743931454231822374) (lf 136905775456441) (lf 136905775456441)) (lf 734173610880778264))) (node (node (node (lf 13624369291) (lf 927848736896958504) (lf 13624369291) (lf 13624369291)) (node (lf 135802505322663) (lf 81366276644884) (lf 135802505322663) (lf 135802505322663)) (node (lf 16846119115) (lf 84664811470870) (lf 16846119115) (lf 16846119115)) (node (lf 3457297) (lf 9003056058540317540434) (lf 3457297) (lf 3457297))) (node (node (lf 29139004497941) (lf 1144013272338382900) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309039) (lf 882780298319003656) (lf 4228309039) (lf 4228309039)) (node (lf 136904835670185) (lf 91269800181786) (lf 136904835670185) (lf 136904835670185)) (lf 3342661)) (node (node (lf 86440483642843358226989070) (lf 963886879429279828) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 110514274869385) (lf 882782497342308364) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 16778215460) (lf 2007157) (lf 2007157)) (lf 3252619)) (node (node (lf 130304812884109) (lf 7895963155152276619294) (lf 130304812884109) (lf 130304812884109)) (node (lf 7718264915) (lf 137448483930126) (lf 7718264915) (lf 7718264915)) (node (lf 114248139091603013227069530) (lf 1107994367903711274) (lf 114248139091603013227069530) (lf 114248139091603013227069530)) (lf 954870333587488792))) (node (node (node (lf 918828891648401546) (lf 900827139401121836) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639157) (lf 13288128545) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 11140382742) (lf 6241755165) (lf 6241755165)) (lf 3408159)) (node (node (lf 5838725143) (lf 1135007172595253302) (lf 5838725143) (lf 5838725143)) (node (lf 9371806279240076607646) (lf 127552476479496) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846266603) (lf 111061009776666) (lf 16846266603) (lf 16846266603)) (lf 3277139)) (node (node (lf 160532187676709) (lf 1144031964036055126) (lf 160532187676709) (lf 160532187676709)) (node (lf 8634058123378647646346) (lf 8707754992490189996044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 138555110105268) (lf 11140415526) (lf 138555110105268) (lf 138555110105268)) (lf 3506557)) (node (node (lf 855780697969049742) (lf 9371765736944066543656) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974726246480931749908) (lf 693635708220522516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727732084845) (lf 134153572876356) (lf 68727732084845) (lf 68727732084845)) (lf 837759151358033948))) (node (node (node (lf 113811198828687) (lf 837765199141748782) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 639585916293333000) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084339227268874272) (lf 14093533206) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3457321)) (node (node (lf 32437673631771) (lf 927851487487967304) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 639588115719241740) (lf 1613893) (lf 1613893)) (node (lf 139104396091565) (lf 9224281848650087874586) (lf 139104396091565) (lf 139104396091565)) (lf 3440993)) (node (node (lf 57727112241189) (lf 6641602564839673528336) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756131049668) (lf 1107963581577740302) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905775308983) (lf 7305793449980110340134) (lf 136905775308983) (lf 136905775308983)) (lf 837759150552727568)) (node (node (lf 11879702701) (lf 8855256905078282829868) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 747678904554389524) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800639) (lf 127557442535506) (lf 8523800639) (lf 8523800639)) (lf 774708756708950046)))) (node (node (node (node (lf 110512261177481) (lf 878296496611885096) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702859460757) (lf 9371864823832450269238) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278219) (lf 108861583835156) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 9076707920249398837318) (lf 3547567) (lf 3547567))) (node (node (lf 96766755176584) (lf 918841538447507508) (lf 96766755176584) (lf 96766755176584)) (node (lf 16980091067) (lf 9126985736) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243881) (lf 1062964968028782614) (lf 62129454243881) (lf 62129454243881)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 1135019267223158860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117661167575234) (lf 8707556834106585333772) (lf 117661167575234) (lf 117661167575234)) (node (lf 111225898279994892218925104) (lf 127550328487972) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3244399)) (node (node (lf 1342130966965354539) (lf 7896134288639582126104) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7583965261) (lf 945833992576647182) (lf 7583965261) (lf 7583965261)) (node (lf 136905708339384) (lf 13556596778) (lf 136905708339384) (lf 136905708339384)) (lf 878296495538143256))) (node (node (node (lf 42334217707533) (lf 981877088682983464) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287311014) (lf 270358) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410684874907) (lf 1044919782924828694) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 9076861061328427384936) (lf 3408153) (lf 3408153))) (node (node (lf 99516339658901) (lf 900827140072210486) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341871) (lf 747672307753074696) (lf 8523341871) (lf 8523341871)) (node (lf 136355079848104) (lf 9076545766473557393434) (lf 136355079848104) (lf 136355079848104)) (lf 3293511)) (node (node (lf 105014032031887) (lf 1080980469741125716) (lf 105014032031887) (lf 105014032031887)) (node (lf 110514207752328) (lf 1107962482066276364) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727597867093) (lf 1044943972181000228) (lf 68727597867093) (lf 68727597867093)) (lf 3449251)) (node (node (lf 129754989961356) (lf 7896017198347805163550) (lf 129754989961356) (lf 129754989961356)) (node (lf 119860996235458) (lf 8560199055398266290190) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204713140443) (lf 1062960569982205994) (lf 140204713140443) (lf 140204713140443)) (lf 981891931351760920))) (node (node (node (lf 25840603766799) (lf 927848737165393964) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 14093918290) (lf 12416622761) (lf 12416622761)) (node (lf 2089179) (lf 1098969576328445974) (lf 2089179) (lf 2089179)) (lf 3522847)) (node (node (lf 13745439023113) (lf 918836589504331834) (lf 13745439023113) (lf 13745439023113)) (node (lf 96718788214909369626001440) (lf 137448081276936) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1941613) (lf 134150754304026) (lf 1941613) (lf 1941613)) (lf 3490133)) (node (node (lf 56628003282983) (lf 1144034163059310682) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162635) (lf 9076707888363561631756) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023543) (lf 1044926379994726438) (lf 2023543) (lf 2023543)) (lf 3506559)) (node (node (lf 104465350049934) (lf 6715425585324827770924) (lf 104465350049934) (lf 104465350049934)) (node (lf 134704470319253) (lf 9932292116) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792886373586534460) (lf 115462009143366) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 918841536836894748))) (node (node (node (lf 927837191354318991) (lf 918841538044854318) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451571470490) (lf 7453124191697502322696) (lf 137451571470490) (lf 137451571470490)) (node (lf 194621209395302) (lf 16509747222) (lf 194621209395302) (lf 194621209395302)) (lf 3244331)) (node (node (lf 3959676955) (lf 963880284506996808) (lf 3959676955) (lf 3959676955)) (node (lf 178126521434181) (lf 7748272099076415275020) (lf 178126521434181) (lf 178126521434181)) (node (lf 1135039063399415980) (lf 9224317877447106904090) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539297)) (node (node (lf 89462576903014139050622984) (lf 6198817661073102192664) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1695823) (lf 747675606019506190) (lf 1695823) (lf 1695823)) (node (lf 1144050661371592886) (lf 9002893904764476096550) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 918841536031588368)) (node (node (lf 11879686313) (lf 8855401020266358947884) (lf 11879686313) (lf 11879686313)) (node (lf 14430134471) (lf 945837291111481364) (lf 14430134471) (lf 14430134471)) (node (lf 17114816703) (lf 137453047332946) (lf 17114816703) (lf 17114816703)) (lf 819744752982736926))))) (node (node (node (node (node (lf 1597579) (lf 918841536971112478) (lf 1597579) (lf 1597579)) (node (lf 16174686353) (lf 7822347324439237607470) (lf 16174686353) (lf 16174686353)) (node (lf 5973401685) (lf 7231871355800711905300) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 134156257230956) (lf 1056889) (lf 1056889))) (node (node (lf 82208726765350394861289480) (lf 963865988708352046) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124061) (lf 666607514057605128) (lf 4094124061) (lf 4094124061)) (node (lf 7986815079) (lf 1062957271447273494) (lf 7986815079) (lf 7986815079)) (lf 3391797)) (node (node (lf 120407194837147) (lf 1144024267454660680) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561655931074) (lf 666609713080860684) (lf 116561655931074) (lf 116561655931074)) (node (lf 8523751503) (lf 9224480007033692536858) (lf 8523751503) (lf 8523751503)) (lf 3309923)) (node (node (lf 128105521160359) (lf 7600815246673852039192) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302181903) (lf 1062927584633061390) (lf 5302181903) (lf 5302181903)) (node (lf 66528440295513) (lf 7748542329347709157414) (lf 66528440295513) (lf 66528440295513)) (lf 963859940119330832))) (node (node (node (lf 109962438312073) (lf 878301994170105896) (lf 109962438312073) (lf 109962438312073)) (node (lf 1499191) (lf 8043735291414593568844) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 134150351650836) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244301) (lf 9224471024023693590598) (lf 3244301) (lf 3244301))) (node (node (lf 679959) (lf 981883685752750132) (lf 679959) (lf 679959)) (node (lf 16980091053) (lf 693629112224530440) (lf 16980091053) (lf 16980091053)) (node (lf 13282196226605860044872) (lf 891797393312612378) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3506497)) (node (node (lf 103914386186381) (lf 963883580894396494) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 1062926485121433612) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506990739632) (lf 13288128548) (lf 132506990739632) (lf 132506990739632)) (lf 3457393)) (node (node (lf 33538124898341) (lf 6862999529118679597084) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 108861181181966) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 16509747242) (lf 69827377979451) (lf 69827377979451)) (lf 837759151089598488))) (node (node (node (lf 112709673787531) (lf 1144006675268616232) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825655833) (lf 909811795781828634) (lf 3825655833) (lf 3825655833)) (node (lf 6241869901) (lf 294934) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 116558702772373) (lf 954863187500105782) (lf 116558702772373) (lf 116558702772373)) (node (lf 17114325179) (lf 9127149576) (lf 17114325179) (lf 17114325179)) (node (lf 7315742763) (lf 1044919782924959770) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 270365) (lf 1144030864524427348) (lf 270365) (lf 270365)) (node (lf 12175328519692063703115) (lf 115458116829196) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13724918087124272185396) (lf 945866977925742628) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3244411)) (node (node (lf 25841409253391) (lf 7822194198753371848744) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 8560235084195285319694) (lf 64327135158341) (lf 64327135158341)) (node (lf 138004481663163) (lf 1126015363751493674) (lf 138004481663163) (lf 138004481663163)) (lf 756694358065217564))) (node (node (node (lf 1216014783430656015) (lf 981879287706239020) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622809) (lf 630578716099051528) (lf 16711622809) (lf 16711622809)) (node (lf 2089167) (lf 127550328487958) (lf 2089167) (lf 2089167)) (lf 3326245)) (node (node (lf 101715094446217) (lf 981891933633462330) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548465) (lf 7748542312855034740744) (lf 1548465) (lf 1548465)) (node (lf 13429788193594314408012) (lf 9076680874462378754074) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359067)) (node (node (lf 95668787273890) (lf 1135043456478969976) (lf 95668787273890) (lf 95668787273890)) (node (lf 59928551710733) (lf 747675606019391502) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826975260727) (lf 111061815083046) (lf 69826975260727) (lf 69826975260727)) (lf 734173610343907344)) (node (node (lf 7583703087) (lf 7822230229749414133804) (lf 7583703087) (lf 7583703087)) (node (lf 134154714382484) (lf 1098959680723664916) (lf 134154714382484) (lf 134154714382484)) (node (lf 139105000128748) (lf 137452242026566) (lf 139105000128748) (lf 139105000128748)) (lf 963859940924637212)))) (node (node (node (node (lf 40133852274697) (lf 963859941058854942) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299813) (lf 9371765743541136310324) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385289) (lf 9932455956) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 137455329034356) (lf 3252619) (lf 3252619))) (node (node (lf 79724190736521) (lf 1135002774548742190) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 7305577260705321746440) (lf 8389107765) (lf 8389107765)) (node (lf 843847) (lf 1044943972181000214) (lf 843847) (lf 843847)) (lf 3424567)) (node (node (lf 981871590655615114) (lf 954875282128011340) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 56630687948871) (lf 882782497342144524) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503584177088205996078) (lf 891803990382395428) (lf 13503584177088205996078) (lf 13503584177088205996078)) (lf 3228009)) (node (node (lf 828759099802173576) (lf 6641602569237720039448) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893165199) (lf 7453232281387094294542) (lf 13893165199) (lf 13893165199)) (node (lf 113643749955257345633878072) (lf 8560235097389424853030) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1135014318145765392))) (node (node (node (lf 13624254603) (lf 918826693899681832) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570728470) (lf 9396297740) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14698569931) (lf 7748542319452104507412) (lf 14698569931) (lf 14698569931)) (node (lf 3244303) (lf 9224317903835385970762) (lf 3244303) (lf 3244303))) (node (node (lf 3557007381) (lf 1116999922052169780) (lf 3557007381) (lf 3557007381)) (node (lf 4228341807) (lf 747672307484622856) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803273) (lf 1107970178647621658) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)) (node (node (lf 103364630315148) (lf 1135020366734786638) (lf 103364630315148) (lf 103364630315148)) (node (lf 99135164195684672269221896) (lf 7453232280287582666764) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8255365235) (lf 15838576676) (lf 8255365235) (lf 8255365235)) (lf 3178869)) (node (node (lf 59926403964941) (lf 8043699236229295472668) (lf 59926403964941) (lf 59926403964941)) (node (lf 7718215763) (lf 129751902421006) (lf 7718215763) (lf 7718215763)) (node (lf 69827243696187) (lf 1098986069003108394) (lf 69827243696187) (lf 69827243696187)) (lf 918823944382414872))) (node (node (node (lf 112711552966797) (lf 819749701120606252) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 294945) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 127550328438806) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 47830836387863) (lf 981884785264377910) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 108860778528776) (lf 12819226783) (lf 12819226783)) (node (lf 8255266891) (lf 1125984577425588250) (lf 8255266891) (lf 8255266891)) (lf 3342667)) (node (node (lf 29140078370853) (lf 1117010366271782998) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456770) (lf 135249326424076) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905641074869) (lf 1126015363751493668) (lf 136905641074869) (lf 136905641074869)) (lf 3416479)) (node (node (lf 3154436111) (lf 9371729708147047514152) (lf 3154436111) (lf 3154436111)) (node (lf 64327672045637) (lf 9224317870850037137422) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135045110511911098) (lf 115461874925636) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 878297595318222876))) (node (node (node (lf 96217938927759) (lf 1144008874291871788) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638576050203) (lf 9076428662987640897544) (lf 34638576050203) (lf 34638576050203)) (node (lf 1056861) (lf 13153894422) (lf 1056861) (lf 1056861)) (lf 3309863)) (node (node (lf 101165338624136) (lf 1144016570873266234) (lf 101165338624136) (lf 101165338624136)) (node (lf 1630403) (lf 9224317867551502254088) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 8560181047596826542106) (lf 139104396091627) (lf 139104396091627)) (lf 3318163)) (node (node (lf 26940786663461) (lf 7895891089861657165840) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 909805195020648462) (lf 112713566560397) (lf 112713566560397)) (node (lf 113039213249465437307715638) (lf 134151559610406) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 783715955024183312)) (node (node (lf 3288670225) (lf 9150395803058917769260) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 84672327663636) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104597409980) (lf 134153975529546) (lf 139104597409980) (lf 139104597409980)) (lf 1134996726765027356)))) (node (node (node (node (lf 1188989886728962057) (lf 1135014319085289502) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11363716799950966136852) (lf 9371927873127721943092) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5973286937) (lf 1098959680723828756) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 9224317900536851087428) (lf 3449251) (lf 3449251))) (node (node (lf 79724123619464) (lf 900818892459933748) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685107381) (lf 74769206788104) (lf 12685107381) (lf 12685107381)) (node (lf 6912794663) (lf 945866977925742614) (lf 6912794663) (lf 6912794663)) (lf 3473723)) (node (node (lf 1286173) (lf 981896879892283468) (lf 1286173) (lf 1286173)) (node (lf 1468229559387799623) (lf 1062926485121318924) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7584194665) (lf 344100) (lf 7584194665) (lf 7584194665)) (lf 3309933)) (node (node (lf 1044936280432255112) (lf 6715425574329711493144) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7583965263) (lf 9529802766) (lf 7583965263) (lf 7583965263)) (node (lf 136905641238713) (lf 9224317884044176670758) (lf 136905641238713) (lf 136905641238713)) (lf 756694357796782104))) (node (node (node (lf 1155085) (lf 954855490918711336) (lf 1155085) (lf 1155085)) (node (lf 104465954168998) (lf 747678910661312532) (lf 104465954168998) (lf 104465954168998)) (node (lf 14698504347) (lf 84665214124054) (lf 14698504347) (lf 14698504347)) (node (lf 3490065) (lf 9224416987425234813010) (lf 3490065) (lf 3490065))) (node (node (lf 46731190542357) (lf 1144021519816441908) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309023) (lf 891787497707962376) (lf 4228309023) (lf 4228309023)) (node (lf 136355549880520) (lf 7305658335394219212826) (lf 136355549880520) (lf 136355549880520)) (lf 3162439)) (node (node (lf 10551816850933027127318) (lf 963886881576763476) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 128106595147913) (lf 891789696731267084) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528306159669) (lf 891820483057057828) (lf 66528306159669) (lf 66528306159669)) (lf 3277175)) (node (node (lf 103365905588364) (lf 6641602572536254922782) (lf 103365905588364) (lf 103365905588364)) (node (lf 12470512453668972429395) (lf 7453367389375915655182) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 114248139091603013227069498) (lf 1126008766681628714) (lf 114248139091603013227069498) (lf 114248139091603013227069498)) (lf 963859940656201752))) (node (node (node (lf 918828892453707914) (lf 918828892922937388) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639145) (lf 13288611910) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 891803990382395414) (lf 8389369885) (lf 8389369885)) (lf 3440927)) (node (node (lf 5838921751) (lf 1144014371850010678) (lf 5838921751) (lf 5838921751)) (node (lf 499769) (lf 129751499767816) (lf 499769) (lf 499769)) (node (lf 15906726091) (lf 115459056353306) (lf 15906726091) (lf 15906726091)) (lf 3293523)) (node (node (lf 1315079681447624741) (lf 1080983770423492698) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8634058124478159274122) (lf 9076689873965052117004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982617780) (lf 882796790993469478) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3539325)) (node (node (lf 104465417232550) (lf 9371783751342576058408) (lf 104465417232550) (lf 104465417232550)) (node (lf 102762974726248130400518164) (lf 81366276554772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366077) (lf 135253084520516) (lf 68727329366077) (lf 68727329366077)) (lf 900809546141335580))) (node (node (node (lf 783713206245908618) (lf 900815593925050414) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001528610971) (lf 6124958618387998687240) (lf 138001528610971) (lf 138001528610971)) (node (lf 876647) (lf 15570108438) (lf 876647) (lf 876647)) (lf 3522857)) (node (node (lf 50029859676187) (lf 954873083104755784) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 78074720927756) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057627309) (lf 8560235090792355086362) (lf 132507057627309) (lf 132507057627309)) (lf 3473761)) (node (node (lf 57727112241161) (lf 8855211853688846254096) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713499443340) (lf 6125012664882062114830) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204310192311) (lf 7453367402570055188518) (lf 140204310192311) (lf 140204310192311)) (lf 900809545336029200)) (node (node (lf 11879702697) (lf 9371765739143089799212) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788998) (lf 9932406804) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14093889002893577470014) (lf 129756465823826) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 878296495940796446)))) (node (node (node (node (lf 110512261243017) (lf 783718705078321192) (lf 110512261243017) (lf 110512261243017)) (node (lf 103366442524820) (lf 9371873831031705026614) (lf 103366442524820) (lf 103366442524820)) (node (lf 67626206978123) (lf 111060607123476) (lf 67626206978123) (lf 67626206978123)) (node (lf 3211529) (lf 9224281872839343685702) (lf 3211529) (lf 3211529))) (node (node (lf 188437) (lf 927840490224205876) (lf 188437) (lf 188437)) (node (lf 12685058221) (lf 891787497707847688) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642313) (lf 1098993765584617494) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 1135019269370642508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661570228418) (lf 9395535884) (lf 117661570228418) (lf 117661570228418)) (node (lf 132507057856689) (lf 129749620178980) (lf 132507057856689) (lf 132507057856689)) (lf 3285391)) (node (node (lf 1342130966965370923) (lf 6641539521041959993372) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7583965257) (lf 1044913185855193102) (lf 7583965257) (lf 7583965257)) (node (lf 136905574121656) (lf 14093533226) (lf 136905574121656) (lf 136905574121656)) (lf 783715955561054232))) (node (node (node (lf 42334217805837) (lf 981891932425502760) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682399910) (lf 84664811528218) (lf 135252682399910) (lf 135252682399910)) (node (lf 138003407855771) (lf 1062934181702746134) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 9224471044914414518380) (lf 3424537) (lf 3424537))) (node (node (lf 117108525703317) (lf 918834390481076278) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341855) (lf 91268592222216) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 9224119719063502241818) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 10671579279) (lf 1080980471888609364) (lf 10671579279) (lf 10671579279)) (node (lf 127556839325832) (lf 1125976880844193804) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727597867061) (lf 1062958370958917668) (lf 68727597867061) (lf 68727597867061)) (lf 3506553)) (node (node (lf 1433647) (lf 8043591150937750011934) (lf 1433647) (lf 1433647)) (node (lf 119861130453186) (lf 8707773007988211138574) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204713140411) (lf 1107996566926999594) (lf 140204713140411) (lf 140204713140411)) (lf 1080953530968047640))) (node (node (node (lf 43432789811215) (lf 954857689941966892) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 15570108449) (lf 12416622745) (lf 12416622745)) (node (lf 1794207) (lf 1107976775717404694) (lf 1794207) (lf 1794207)) (lf 3178789)) (node (node (lf 84626873552489231146975240) (lf 927843788759089210) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564861) (lf 8560172030501967134728) (lf 1564861) (lf 1564861)) (node (lf 68727060930637) (lf 135250265948186) (lf 68727060930637) (lf 68727060930637)) (lf 3539285)) (node (node (lf 1324114368627277863) (lf 1117024659922944112) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 51132458688581) (lf 8707809035685718540300) (lf 51132458688581) (lf 51132458688581)) (node (lf 69827109511255) (lf 1062940778772643878) (lf 69827109511255) (lf 69827109511255)) (lf 3539327)) (node (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 882786895388655636) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245805) (lf 127556637229126) (lf 139105067245805) (lf 139105067245805)) (lf 927831143905607708))) (node (node (node (lf 927837191354310794) (lf 927837191689322542) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451705688218) (lf 8559928836122088685576) (lf 137451705688218) (lf 137451705688218)) (node (lf 1925315) (lf 16778215446) (lf 1925315) (lf 1925315)) (lf 3260715)) (node (node (lf 6107160603) (lf 1080973872671359048) (lf 6107160603) (lf 6107160603)) (node (lf 178126521466949) (lf 8559928838321111941132) (lf 178126521466949) (lf 178126521466949)) (node (lf 1080994218401956012) (lf 9224416956638909235226) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3162467)) (node (node (lf 89464347826477860678582280) (lf 6641539518842936737816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523139655) (lf 78068144439310) (lf 44535523139655) (lf 44535523139655)) (node (lf 136356019486902) (lf 7453376409769309945894) (lf 136356019486902) (lf 136356019486902)) (lf 927831143100301328)) (node (node (lf 11879686289) (lf 7600869301964008489006) (lf 11879686289) (lf 11879686289)) (node (lf 16577650899) (lf 1044916484390027284) (lf 16577650899) (lf 16577650899)) (node (lf 17114783935) (lf 129757942218856) (lf 17114783935) (lf 17114783935)) (lf 837759151492251678))))) (node (node (node (node (node (lf 13020446858) (lf 927831144039825438) (lf 13020446858) (lf 13020446858)) (node (lf 8855234388183685070992) (lf 9150512897748741242926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401673) (lf 7748380189865518874644) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 135255768875116) (lf 1056881) (lf 1056881))) (node (node (lf 82209907429036952849072140) (lf 981880387217866798) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 6124985639985762959368) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 1098986069003108374) (lf 7047274567) (lf 7047274567)) (lf 3424565)) (node (node (lf 120409073885339) (lf 1144024269602144328) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561924366530) (lf 666609713483513868) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523751471) (lf 91262283989028) (lf 8523751471) (lf 8523751471)) (lf 3342691)) (node (node (lf 128104447402121) (lf 7822176175558769311768) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893198023) (lf 91268994875406) (lf 13893198023) (lf 13893198023)) (node (lf 66528440295481) (lf 8707773021182350671910) (lf 66528440295481) (lf 66528440295481)) (lf 981891930814890000))) (node (node (node (lf 900812294652559497) (lf 837761900606865448) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424767508519) (lf 666609719321985036) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072629275) (lf 135249863294996) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293453) (lf 8560235117180634153034) (lf 3293453) (lf 3293453))) (node (node (lf 679963) (lf 981891933230809140) (lf 679963) (lf 679963)) (node (lf 16980091037) (lf 84671522357256) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044840) (lf 909811792090529818) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522881)) (node (node (lf 103914386137229) (lf 981897979403911246) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 1125976880844144652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986913395) (lf 13556596772) (lf 7986913395) (lf 7986913395)) (lf 3482023)) (node (node (lf 24741897609229) (lf 8043591149838238384156) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 111060204470286) (lf 5839167571) (lf 5839167571)) (node (lf 68727732068411) (lf 16778215466) (lf 68727732068411) (lf 68727732068411)) (lf 878304192119652376))) (node (node (node (lf 95118293082253) (lf 783720904101576748) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 1107970178647597082) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 107756703219734) (lf 8389369947) (lf 8389369947)) (lf 3391773)) (node (node (lf 116560313385109) (lf 954870335600754742) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819292335) (lf 1044909887320309768) (lf 12819292335) (lf 12819292335)) (node (lf 1007723) (lf 1062934181702877210) (lf 1007723) (lf 1007723)) (lf 3195211)) (node (node (lf 270361) (lf 981902377450422358) (lf 270361) (lf 270361)) (node (lf 1486246156383649867) (lf 127552744914956) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13724936101522781667380) (lf 1126010965704917028) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3277179)) (node (node (lf 3154468903) (lf 9371720700947792756776) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 8707809036785230168078) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144052860663447770) (lf 1126029657402867754) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 878294296783290396))) (node (node (node (lf 1216014783430770703) (lf 981891932693938220) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9150418326558640242840) (lf 76974940848136) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1695903) (lf 134148203560982) (lf 1695903) (lf 1695903)) (lf 3162407)) (node (node (lf 10268868744) (lf 1080966176089964602) (lf 10268868744) (lf 10268868744)) (node (lf 1515697) (lf 8560235080896750436360) (lf 1515697) (lf 1515697)) (node (lf 13429788193594314407980) (lf 9224254827052323602458) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391835)) (node (node (lf 100066833784994) (lf 1144050655733727352) (lf 100066833784994) (lf 100066833784994)) (node (lf 59928551661581) (lf 78068144324622) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826975031351) (lf 115459861659686) (lf 69826975031351) (lf 69826975031351)) (lf 756694357259911184)) (node (node (lf 3288703017) (lf 7896017206044386557996) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 1107966880112623636) (lf 1761367) (lf 1761367)) (node (lf 1139548161054703804) (lf 115462277578826) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 981874339434151964)))) (node (node (node (node (lf 40134926016521) (lf 963877533244899358) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 8043618184630142189620) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901717) (lf 882786895388819476) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 137455463252086) (lf 3318163) (lf 3318163))) (node (node (lf 97316511015049) (lf 1144009973803499566) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094009373) (lf 7748299118475156291592) (lf 4094009373) (lf 4094009373)) (node (lf 843815) (lf 1062958370958917654) (lf 843815) (lf 843815)) (lf 3359035)) (node (node (lf 981886983952629915) (lf 954875284275494988) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468220762757857351) (lf 891789696731103244) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13503521123394619293742) (lf 909818389160312868) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 3309929)) (node (node (lf 1044936280432255142) (lf 7822194189957278826520) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 113813011087502) (lf 7748380186566983991310) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905775554793) (lf 8707809049979369701414) (lf 136905775554793) (lf 136905775554793)) (lf 1144003925214478352))) (node (node (node (lf 10403045515) (lf 918841537642201128) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 9529729038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119123) (lf 9224434967738883866644) (lf 16846119123) (lf 16846119123)) (node (lf 3293455) (lf 9076861044835752968266) (lf 3293455) (lf 3293455))) (node (node (lf 5704491029) (lf 1135006073083625524) (lf 5704491029) (lf 5704491029)) (node (lf 4228341791) (lf 74769609555976) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803241) (lf 1125984577425539098) (lf 136905372803241) (lf 136905372803241)) (lf 3227973)) (node (node (lf 1302559) (lf 1135020368882270286) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 9076545758776975998988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986896979) (lf 16375513124) (lf 7986896979) (lf 7986896979)) (lf 3277173)) (node (node (lf 59926403915789) (lf 8043735265026314502172) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 134149948997646) (lf 6107619411) (lf 6107619411)) (node (lf 69827243499579) (lf 1126007667169984554) (lf 69827243499579) (lf 69827243499579)) (lf 927831143637172248))) (node (node (node (lf 774704907479523466) (lf 837764099630121004) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825541145) (lf 1056804) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 135247849357334) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 47832447000599) (lf 1080963977066709046) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 111059801817096) (lf 17114325167) (lf 17114325167)) (node (lf 8255266859) (lf 107762474844186) (lf 8255266859) (lf 8255266859)) (lf 3391821)) (node (node (lf 160531650773029) (lf 1135024764781297750) (lf 160531650773029) (lf 160531650773029)) (node (lf 8043708269824413548682) (lf 137448349712396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104664330421) (lf 1126029657402867748) (lf 139104664330421) (lf 139104664330421)) (lf 3441021)) (node (node (lf 97318524477583) (lf 9371756729744811786280) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 9224416950041839468558) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144052309766652090) (lf 127556503011396) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 810737553593761820))) (node (node (node (lf 113810124972175) (lf 810743601377476654) (lf 113810124972175) (lf 113810124972175)) (node (lf 67623924883483) (lf 9224002615577585745928) (lf 67623924883483) (lf 67623924883483)) (node (lf 729169) (lf 13288128534) (lf 729169) (lf 729169)) (lf 3326247)) (node (node (lf 1269787) (lf 918844286085726280) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 639588115316588556) (lf 1663171) (lf 1663171)) (node (lf 139104127639757) (lf 8707755000186771390490) (lf 139104127639757) (lf 139104127639757)) (lf 3375457)) (node (node (lf 31338833174565) (lf 9371648630159615164432) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 945833992576483342) (lf 130305886871693) (lf 130305886871693)) (node (lf 140204444672215) (lf 135251071254566) (lf 140204444672215) (lf 140204444672215)) (lf 810737552788455440)) (node (node (lf 7583703081) (lf 9297969755648862617644) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 9002704743684521541652) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 135253487173706) (lf 2089087) (lf 2089087)) (lf 1144003926019784732)))) (node (node (node (node (lf 92919001391241) (lf 1144003926154002462) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593222676) (lf 9371783759039157452854) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901657) (lf 1125981278890704916) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 7748542346939895201862) (lf 3482023) (lf 3482023))) (node (node (lf 96766755192972) (lf 900827139937992756) (lf 96766755192972) (lf 96766755192972)) (node (lf 12685107373) (lf 747672307484508168) (lf 12685107373) (lf 12685107373)) (node (lf 1908841) (lf 1062960569982205974) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 15944730714125) (lf 981896882039767116) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583378350274) (lf 693631311247785996) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 7584194641) (lf 108856349114404) (lf 7584194641) (lf 7584194641)) (lf 3342701)) (node (node (lf 32438747504683) (lf 7896017195049270280216) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465169) (lf 882783596853936142) (lf 5436465169) (lf 5436465169)) (node (lf 136905708437736) (lf 13153894442) (lf 136905708437736) (lf 136905708437736)) (lf 878294296514854936))) (node (node (node (lf 24740957921293) (lf 954870334661230632) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287311014) (lf 9932382228) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846119067) (lf 10334978070) (lf 16846119067) (lf 16846119067)) (node (lf 3522833) (lf 9003074072938827055186) (lf 3522833) (lf 3522833))) (node (node (lf 46732801155093) (lf 837769597188259894) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341879) (lf 945830694041714696) (lf 8523341879) (lf 8523341879)) (node (lf 136355549880488) (lf 7453232287984164061210) (lf 136355549880488) (lf 136355549880488)) (lf 3211591)) (node (node (lf 10551816850933027127310) (lf 981901277938794580) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 128106595131529) (lf 909804095509184524) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727329415253) (lf 1044942872669356068) (lf 68727329415253) (lf 68727329415253)) (lf 3408249)) (node (node (lf 129754989985965) (lf 6715425577628246376478) (lf 129754989985965) (lf 129754989985965)) (node (lf 120410953392339) (lf 8707745986390446866446) (lf 120410953392339) (lf 120410953392339)) (node (lf 114248065300118170422165562) (lf 945866977925742634) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 963877532842246168))) (node (node (node (lf 918828892453732493) (lf 918841537910636588) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 13557047370) (lf 12416639129) (lf 12416639129)) (node (lf 1794263) (lf 945847186716147734) (lf 1794263) (lf 1794263)) (lf 3473695)) (node (node (lf 47832447049751) (lf 900822190994817082) (lf 47832447049751) (lf 47832447049751)) (node (lf 401441) (lf 134149546344456) (lf 401441) (lf 401441)) (node (lf 16846250187) (lf 127553684439066) (lf 16846250187) (lf 16846250187)) (lf 3391829)) (node (node (lf 1368103) (lf 1117012567442522202) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9224263826554996965388) (lf 1679437) (lf 1679437)) (node (lf 136355885252788) (lf 909818389160345638) (lf 136355885252788) (lf 136355885252788)) (lf 3359103)) (node (node (lf 96768768655502) (lf 9371864816135868874792) (lf 96768768655502) (lf 96768768655502)) (node (lf 134704470319301) (lf 747678904554274836) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658419804) (lf 137452107808836) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 900827138327379996))) (node (node (node (lf 927828394321764490) (lf 900827139535339566) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 104466222637210) (lf 78074452492296) (lf 104466222637210) (lf 104466222637210)) (node (lf 942183) (lf 15838576662) (lf 942183) (lf 942183)) (lf 3162411)) (node (node (lf 3959660571) (lf 954873085252239432) (lf 3959660571) (lf 3959660571)) (node (lf 1459212463857270853) (lf 7305550241306580729868) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104127393965) (lf 8707809043382299934746) (lf 139104127393965) (lf 139104127393965)) (lf 3490145)) (node (node (lf 57727112224777) (lf 9371720687753653223440) (lf 57727112224777) (lf 57727112224777)) (node (lf 129756131049612) (lf 84671925010446) (lf 129756131049612) (lf 129756131049612)) (node (lf 139654621749462) (lf 7748515307749944885286) (lf 139654621749462) (lf 139654621749462)) (lf 900827137522073616)) (node (node (lf 11879702673) (lf 9371864818334892130348) (lf 11879702673) (lf 11879702673)) (node (lf 12617969311018801217558) (lf 882786895388770324) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17114816759) (lf 134154512400466) (lf 17114816759) (lf 17114816759)) (lf 783715955963707422)))) (node (node (node (node (lf 92369178460297) (lf 810740302842593320) (lf 92369178460297) (lf 92369178460297)) (node (lf 134153036562613) (lf 9371927874227233570870) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133398212635) (lf 115458653700116) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 8707809067571555745862) (lf 3293449) (lf 3293449))) (node (node (lf 221205) (lf 954862087988478004) (lf 221205) (lf 221205)) (node (lf 12685058205) (lf 909801896485765128) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642281) (lf 1126029657402867734) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 85837127663781805736230924) (lf 1144026466477916236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646665) (lf 891789696731217932) (lf 1646665) (lf 1646665)) (node (lf 16175169768) (lf 134148203560996) (lf 16175169768) (lf 16175169768)) (lf 3309935)) (node (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 1062927584633110542) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 15570108458) (lf 2056315) (lf 2056315)) (lf 878297595049787416))) (node (node (node (lf 1206988891270283277) (lf 1080956280485314600) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1515577) (lf 10335035418) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 1098962979258581014) (lf 138003407790235) (lf 138003407790235)) (lf 3473689)) (node (node (lf 117110136316053) (lf 918841538581725238) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325111) (lf 7231871349203642138632) (lf 12819325111) (lf 12819325111)) (node (lf 893035) (lf 10335109146) (lf 893035) (lf 893035)) (lf 3408201)) (node (node (lf 12819095707) (lf 1117009268907638868) (lf 12819095707) (lf 12819095707)) (node (lf 127556839309448) (lf 107761535320076) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528305913909) (lf 1098987168514752548) (lf 66528305913909) (lf 66528305913909)) (lf 3539321)) (node (node (lf 26941189349391) (lf 7379517371482252951582) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 9002920913168100835342) (lf 1744981) (lf 1744981)) (node (lf 139105067163867) (lf 1126010965704917034) (lf 139105067163867) (lf 139105067163867)) (lf 1116982327987077144))) (node (node (node (lf 43433863553039) (lf 954870334929666092) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 891820483057057825) (lf 16711622837) (lf 16711622837)) (node (lf 1761487) (lf 1125991174495322134) (lf 1761487) (lf 1761487)) (lf 3195173)) (node (node (lf 84628054252200188107210772) (lf 954865386523361338) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 8560181037701221892104) (lf 1564857) (lf 1564857)) (node (lf 68727060930605) (lf 137449289236506) (lf 68727060930605) (lf 68727060930605)) (lf 3359063)) (node (node (lf 1324114369164148775) (lf 1135039058432458864) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 59928551710789) (lf 8707908114877520871436) (lf 59928551710789) (lf 59928551710789)) (node (lf 69827109511223) (lf 1107976775717437478) (lf 69827109511223) (lf 69827109511223)) (lf 734170311808974864)) (node (node (lf 3288719405) (lf 7379508371979579588652) (lf 3288719405) (lf 3288719405)) (node (lf 134154714497220) (lf 891794094777614356) (lf 134154714497220) (lf 134154714497220)) (node (lf 139105067245757) (lf 129755660517446) (lf 139105067245757) (lf 139105067245757)) (lf 927848736091652124))) (node (node (node (lf 1187857) (lf 927848737299611694) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 9224011622776840503304) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 891820483057057814) (lf 1925283) (lf 1925283)) (lf 3309867)) (node (node (lf 50031738740763) (lf 1117002669690388552) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 8707502790911056789516) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135037413930401964) (lf 9076861018447473901594) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3195235)) (node (node (lf 89464347826477860678565896) (lf 7895918115857467949080) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5302214727) (lf 9529753614) (lf 5302214727) (lf 5302214727)) (node (lf 139654554370230) (lf 7748524314949199642662) (lf 139654554370230) (lf 139654554370230)) (lf 927848735286345744)) (node (node (lf 16174686381) (lf 9371756733043346669614) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164807) (lf 1107966880112738324) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204511772862) (lf 134155988795496) (lf 140204511772862) (lf 140204511772862)) (lf 878304192522305566))))) (node (node (node (node (node (lf 1122313) (lf 954852741804097566) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9371900848231422787630) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 8560036929110215540756) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 137454792163436) (lf 3187075) (lf 3187075))) (node (node (lf 82209907429036952849072136) (lf 1080959579020197934) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 81372987424776) (lf 4094074925) (lf 4094074925)) (node (lf 7047274535) (lf 1107993268392067094) (lf 7047274535) (lf 7047274535)) (lf 3506485)) (node (node (lf 120409073901723) (lf 927853684363739212) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 81373255860236) (lf 1630279) (lf 1630279)) (node (lf 7583948847) (lf 11140382756) (lf 7583948847) (lf 7583948847)) (lf 3178857)) (node (node (lf 128104984289417) (lf 7895963151853741735960) (lf 128104984289417) (lf 128104984289417)) (node (lf 113813078204559) (lf 7231871352502177021966) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950812216) (lf 9076707902657212792870) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080953530431176720))) (node (node (node (lf 9597722763) (lf 900812295390167080) (lf 9597722763) (lf 9597722763)) (node (lf 65425170161703) (lf 76968230133772) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388745191374874) (lf 137448886583316) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326221) (lf 8707809069770579001418) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 1080962877555081268) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7748326140072920563720) (lf 1564735) (lf 1564735)) (node (lf 13282160193960348811304) (lf 945840589646364698) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3547567)) (node (node (lf 103364630364308) (lf 1080977171206242382) (lf 103364630364308) (lf 103364630364308)) (node (lf 57729259986953) (lf 747674506776330252) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255348851) (lf 14093533220) (lf 8255348851) (lf 8255348851)) (lf 3506545)) (node (node (lf 59926403964965) (lf 7822320292945868685340) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026200147) (lf 115458251046926) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727731871803) (lf 945863679390810154) (lf 68727731871803) (lf 68727731871803)) (lf 900809545872900120))) (node (node (node (lf 112710479126669) (lf 810742501865848876) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639465) (lf 1107970179386490906) (lf 3825639465) (lf 3825639465)) (node (lf 6241869853) (lf 108856349065238) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 116560313417877) (lf 963870386754863158) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819292319) (lf 1125974681820938248) (lf 12819292319) (lf 12819292319)) (node (lf 876619) (lf 1098962979258712090) (lf 876619) (lf 876619)) (lf 3244363)) (node (node (lf 270353) (lf 981902379597906006) (lf 270353) (lf 270353)) (node (lf 1486246157188956235) (lf 129751768203276) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139104933028053) (lf 1062964968028782628) (lf 139104933028053) (lf 139104933028053)) (lf 3375485)) (node (node (lf 4228243499) (lf 6715398561528040243240) (lf 4228243499) (lf 4228243499)) (node (lf 64327135158293) (lf 9002956941965119864846) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052860663447738) (lf 108864805060676) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 774708756574732316))) (node (node (node (lf 96216999387275) (lf 1080958479508570156) (lf 96216999387275) (lf 96216999387275)) (node (lf 1531963) (lf 7453115184498247565320) (lf 1531963) (lf 1531963)) (node (lf 2089119) (lf 135247849406486) (lf 2089119) (lf 2089119)) (lf 3211559)) (node (node (lf 12349284500) (lf 1116994973108994106) (lf 12349284500) (lf 12349284500)) (node (lf 104466222612656) (lf 8707809033486695284744) (lf 104466222612656) (lf 104466222612656)) (node (lf 13429734148749316948012) (lf 7453376403172240179226) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3490139)) (node (node (lf 100067236438178) (lf 1144052854756982908) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939109294114897932) (lf 9529638926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 113039213253971786519593014) (lf 127554489745446) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 878294295977984016)) (node (node (lf 3288702993) (lf 8043591158634331406380) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254355) (lf 1125981278890541076) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105000128700) (lf 127556905664586) (lf 139105000128700) (lf 139105000128700)) (lf 1080953531236483100)))) (node (node (node (node (lf 40134926082057) (lf 1080953531370700830) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363464596172608667668) (lf 9371864822732938641460) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973385241) (lf 945837291111530516) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 7748542345840383574084) (lf 3350935) (lf 3350935))) (node (node (lf 97316510998665) (lf 819754099167117364) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107757) (lf 8559955857719852957704) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 1098987168514752534) (lf 7986798663) (lf 7986798663)) (lf 3391803)) (node (node (lf 981886983818403978) (lf 963882481382768716) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1468229558850879559) (lf 909804095509020684) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 13503584173789402480686) (lf 945847186716147748) (lf 13503584173789402480686) (lf 13503584173789402480686)) (lf 3178861)) (node (node (lf 1044931881915957384) (lf 7895981166252251250712) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465229) (lf 8560036925811680657422) (lf 5436465229) (lf 5436465229)) (node (lf 136905775554745) (lf 9002956955159259398182) (lf 136905775554745) (lf 136905775554745)) (lf 734172511369134104))) (node (node (node (lf 13624270987) (lf 927833893154439208) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 9530515470) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569883) (lf 9076897043945958047764) (lf 14698569883) (lf 14698569883)) (node (lf 3440913) (lf 9224434997425697816650) (lf 3440913) (lf 3440913))) (node (node (lf 5704687637) (lf 1135014320561684532) (lf 5704687637) (lf 5704687637)) (node (lf 8523341883) (lf 9127100424) (lf 8523341883) (lf 8523341883)) (node (lf 132506789159081) (lf 747682203357724698) (lf 132506789159081) (lf 132506789159081)) (lf 3293509)) (node (node (lf 17044242358287) (lf 1144027565989544014) (lf 17044242358287) (lf 17044242358287)) (node (lf 128106595147973) (lf 9395585036) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255332435) (lf 16509747236) (lf 8255332435) (lf 8255332435)) (lf 3211639)) (node (node (lf 130304007577741) (lf 6715371534432717832222) (lf 130304007577741) (lf 130304007577741)) (node (lf 7718232147) (lf 135249460641806) (lf 7718232147) (lf 7718232147)) (node (lf 67627683373115) (lf 1062958370958917674) (lf 67627683373115) (lf 67627683373115)) (lf 954852741401444376))) (node (node (node (lf 918820095555379338) (lf 900814494413422636) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639513) (lf 127550328438817) (lf 8120639513) (lf 8120639513)) (node (lf 8389369933) (lf 91262283989014) (lf 8389369933) (lf 8389369933)) (lf 3359007)) (node (node (lf 3691241495) (lf 1116992774085738550) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 115457848393736) (lf 17114325151) (lf 17114325151)) (node (lf 7181262891) (lf 108861986488346) (lf 7181262891) (lf 7181262891)) (lf 3457357)) (node (node (lf 160532187643941) (lf 1135024766928781398) (lf 160532187643941) (lf 160532187643941)) (node (lf 8634004080183119200394) (lf 7453376395475658784780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 138555110105300) (lf 1126035154961088548) (lf 138555110105300) (lf 138555110105300)) (lf 3473789)) (node (node (lf 105015105872015) (lf 7896026211044618059816) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 9224434964440348983310) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 129755526299716) (lf 2072701) (lf 2072701)) (lf 819744752848519196))) (node (node (node (lf 113811198713999) (lf 819750800632234030) (lf 113811198713999) (lf 113811198713999)) (node (lf 11585104751533025091610) (lf 639585915353808904) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 729121) (lf 13556596758) (lf 729121) (lf 729121)) (lf 3424553)) (node (node (lf 2080612379) (lf 918844288233209928) (lf 2080612379) (lf 2080612379)) (node (lf 1728707) (lf 6124958620587021942796) (lf 1728707) (lf 1728707)) (node (lf 139104396091597) (lf 9224263834251578359834) (lf 139104396091597) (lf 139104396091597)) (lf 3408225)) (node (node (lf 22542605918217) (lf 6198817656675055681552) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1062927584632946702) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204444672183) (lf 137450094542886) (lf 140204444672183) (lf 140204444672183)) (lf 819744752043212816)) (node (node (lf 7583703057) (lf 9371756731943835041836) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 9224065672569438814228) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523833463) (lf 137452510462026) (lf 8523833463) (lf 8523833463)) (lf 756694358199435294)))) (node (node (node (node (lf 110511187435657) (lf 774711505823563816) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702591025301) (lf 7896107283534492270646) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 107762072190996) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 8560199086184591867974) (lf 3514795) (lf 3514795))) (node (node (lf 96766755192968) (lf 918833290969448500) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685107357) (lf 74769609441288) (lf 12685107357) (lf 12685107357)) (node (lf 62129454243913) (lf 1107996566926999574) (lf 62129454243913) (lf 62129454243913)) (lf 3522875)) (node (node (lf 85835946946058649289785356) (lf 1080976071694614604) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 113263121064130) (lf 84671790792716) (lf 113263121064130) (lf 113263121064130)) (node (lf 7584194609) (lf 111055640805412) (lf 7584194609) (lf 7584194609)) (lf 3211631)) (node (node (lf 1342130966160048171) (lf 7822320290746845429784) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436448841) (lf 909805195020812302) (lf 5436448841) (lf 5436448841)) (node (lf 136905708437688) (lf 13288128554) (lf 136905708437688) (lf 136905708437688)) (lf 774708756306296856))) (node (node (node (lf 42333143965709) (lf 963862690173468712) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252279746726) (lf 9933168660) (lf 135252279746726) (lf 135252279746726)) (node (lf 138003407855819) (lf 945840589646282774) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 9224435001823744327762) (lf 3375385) (lf 3375385))) (node (node (lf 46732801187861) (lf 900819991971561526) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243487) (lf 1044909887320260616) (lf 4228243487) (lf 4228243487)) (node (lf 131957033337000) (lf 7748380193164053757978) (lf 131957033337000) (lf 131957033337000)) (lf 3227975)) (node (node (lf 10551816850933027094542) (lf 981901280086278228) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 127556839325892) (lf 945832893065019404) (lf 127556839325892) (lf 127556839325892)) (node (lf 64329148440629) (lf 909835981346619428) (lf 64329148440629) (lf 64329148440629)) (lf 3424633)) (node (node (lf 129754184654988) (lf 6862999530218191224862) (lf 129754184654988) (lf 129754184654988)) (node (lf 117661972979906) (lf 7748524301755060109326) (lf 117661972979906) (lf 117661972979906)) (node (lf 114248139087094465260372026) (lf 1044946171204288554) (lf 114248139087094465260372026) (lf 114248139087094465260372026)) (lf 981874339165716504))) (node (node (node (lf 1171471) (lf 927836092177694764) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 14093533217) (lf 16711622839) (lf 16711622839)) (node (lf 1794255) (lf 1044926379994693654) (lf 1794255) (lf 1794255)) (lf 3490079)) (node (node (lf 1253401) (lf 900827140340645946) (lf 1253401) (lf 1253401)) (node (lf 1056817) (lf 135249057988616) (lf 1056817) (lf 1056817)) (node (lf 137454793089226) (lf 129752707727386) (lf 137454793089226) (lf 137454793089226)) (lf 3424597)) (node (node (lf 30239724216359) (lf 1135026963804553306) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 8707773006888699510796) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554908508340) (lf 945847186716180518) (lf 138554908508340) (lf 138554908508340)) (lf 3383707)) (node (node (lf 104465417232526) (lf 9371729710346070769708) (lf 104465417232526) (lf 104465417232526)) (node (lf 117112149942421) (lf 81366679207956) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658288700) (lf 111063962566726) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 918823944650850332))) (node (node (node (lf 927837190414786698) (lf 918829992434565166) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 7305550239107557474312) (lf 137451705696443) (lf 137451705696443)) (node (lf 942187) (lf 16375513110) (lf 942187) (lf 942187)) (lf 3195179)) (node (node (lf 50031738724379) (lf 963880282359513160) (lf 50031738724379) (lf 50031738724379)) (node (lf 178125984563269) (lf 7453124193896525578252) (lf 178125984563269) (lf 178125984563269)) (node (lf 1135039063399416012) (lf 9076743924857162055706) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3514795)) (node (node (lf 57728185999369) (lf 7379400274593406222360) (lf 57728185999369) (lf 57728185999369)) (node (lf 129756131000460) (lf 9224065669270903930894) (lf 129756131000460) (lf 129756131000460)) (node (lf 139654621749430) (lf 8560172046994641551398) (lf 139654621749430) (lf 139654621749430)) (lf 918823943845543952)) (node (node (lf 16174686383) (lf 8855364991469339918380) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788950) (lf 891794094777729044) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140204578889919) (lf 135254024044626) (lf 140204578889919) (lf 140204578889919)) (lf 810737553727979550)))) (node (node (node (node (lf 109961364504713) (lf 878300894658461736) (lf 109961364504713) (lf 109961364504713)) (node (lf 134152768102548) (lf 9371864826031473524794) (lf 134152768102548) (lf 134152768102548)) (node (lf 67626072694859) (lf 127553281785876) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326217) (lf 9224317901636362715206) (lf 3326217) (lf 3326217))) (node (node (lf 679957) (lf 954870335466537012) (lf 679957) (lf 679957)) (node (lf 16980091061) (lf 1062924286098063368) (lf 16980091061) (lf 16980091061)) (node (lf 62129453998121) (lf 84665214205978) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 86322065875085) (lf 954876381639639118) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 909804095509135372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175169712) (lf 137447141097508) (lf 16175169712) (lf 16175169712)) (lf 3342703)) (node (node (lf 26941055131685) (lf 9371720694350722990108) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 1125977980355821582) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979507) (lf 15838576682) (lf 69827377979507) (lf 69827377979507)) (lf 810737553325326360))) (node (node (node (lf 1207006484530069517) (lf 1116985077504344104) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825655861) (lf 10335821850) (lf 3825655861) (lf 3825655861)) (node (lf 1126020317460381850) (lf 1125984577425457174) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490073)) (node (node (lf 117110136348821) (lf 927841589735833654) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325103) (lf 7305658325498614562824) (lf 12819325103) (lf 12819325103)) (node (lf 8255283307) (lf 891797393312661530) (lf 8255283307) (lf 8255283307)) (lf 3457353)) (node (node (lf 104464276209806) (lf 1135023665269669972) (lf 104464276209806) (lf 104464276209806)) (node (lf 1663051) (lf 108861046964236) (lf 1663051) (lf 1663051)) (node (lf 68727329169461) (lf 1107994367903711268) (lf 68727329169461) (lf 68727329169461)) (lf 3187075)) (node (node (lf 3288719403) (lf 7896107270340352737310) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 9076707889463073259534) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067032763) (lf 1062964968028782634) (lf 139105067032763) (lf 139105067032763)) (lf 1134996726496591896))) (node (node (node (lf 43433863667727) (lf 963864889196724268) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 5239505895649074839560) (lf 12416524441) (lf 12416524441)) (node (lf 2089175) (lf 344086) (lf 2089175) (lf 2089175)) (lf 3227941)) (node (node (lf 84628054252200188107210760) (lf 963872585778118714) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 9002902895471056437256) (lf 1564849) (lf 1564849)) (node (lf 62129722466349) (lf 7453367395972985421850) (lf 62129722466349) (lf 62129722466349)) (lf 3424599)) (node (node (lf 1324114369164197927) (lf 1135039060579942512) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 42336231399437) (lf 666610812995141646) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440148023) (lf 107763280150566) (lf 66528440148023) (lf 66528440148023)) (lf 878285499884830736)) (node (node (lf 3288719401) (lf 7527082324569524437036) (lf 3288719401) (lf 3288719401)) (node (lf 117112082825364) (lf 909808493555531796) (lf 117112082825364) (lf 117112082825364)) (node (lf 139105067180221) (lf 134153707094086) (lf 139105067180221) (lf 139105067180221)) (lf 954852741669879836))) (node (node (node (lf 9346855575561) (lf 954858789453594670) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124085) (lf 666607513118081032) (lf 4094124085) (lf 4094124085)) (node (lf 15705063586) (lf 909834881834975254) (lf 15705063586) (lf 15705063586)) (lf 3326251)) (node (node (lf 6107389979) (lf 1135017068199903304) (lf 6107389979) (lf 6107389979)) (node (lf 954875284611965122) (lf 9076437672385918910476) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7584178223) (lf 9076897047244492931098) (lf 7584178223) (lf 7584178223)) (lf 3228003)) (node (node (lf 97318121824393) (lf 6715371531134182948888) (lf 97318121824393) (lf 97318121824393)) (node (lf 43435743043599) (lf 891790796242845710) (lf 43435743043599) (lf 43435743043599)) (node (lf 2039929) (lf 8560181054193896308774) (lf 2039929) (lf 2039929)) (lf 954852740864573456)) (node (node (lf 11879653521) (lf 9371765740242601426990) (lf 11879653521) (lf 11879653521)) (node (lf 16577650887) (lf 747678904822841364) (lf 16577650887) (lf 16577650887)) (node (lf 1056895) (lf 135255500439656) (lf 1056895) (lf 1056895)) (lf 900809546275553310))))))
set_option maxRecDepth 524288 in
private def p29623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb41a6435185da0d420b2c14902c9059e0a4816682c305240b04e81891a3a02784c2e91e11352e1508d4a9d9305ec34fc2d90d3e19be39c866e8d4b0b642388ec90d493e060d3865a8d370b64137868d0d353dfe0518c429efb1a6c16c4f7b85b21a9c3524f79804e022c0284f7782e205727bac4cb099a12fc6dc4f73811601ca734c4c9097a37125cdcb9b1c1a14bc6fb4e498996123c1f5841f1cd12e6e296852b1bf11c6623c8e490e3107665cd81c5171d07560ea82df03b13dc626383449edf3dbc1dd4e518d6a197232dc65b02991bee37d84788c1b18341a484171ca20eee17783ba9edf105c7394f5189163d42728c3e51ca13db673283489ed70c8c77dcefb061d3da677c82f69ecf0f0c17c4f65825a019217ac32305e918b6375862c9e87124c7a14f6387e20c4a7b0c43906a53d7e26383488e671c6c39947458e361d127aec3131eb71ad433b4e7986ba39e2774c1510cb711e4774865a9eb30c4c2868f579ea61ada7aac5130a193d4e39887188e871cfc32d814c8b6f131429585ef0b6d182e35482fa8b6f16dc30587429ea31314728415382e2054a7a7c7310e32143a7a6c4c91c953d2e35c83128e031c0423c4f499d0605727a3c5ef0a1d3d16362850f0e2f1d0438b4f439d26057a382c70508f11bf637e84789d5b133c7564f418392065a79fc1c903353cf619182f69c9f11e4727830e9e7707ec04a4f39898e14341a28f378d921c7279ac203012d3cce15285e89e6309742a485969e5f193c31b4f2d895612b40104f2b85e60e5c1b3463188e218c409b4f2981fa169c66e468588160bcc19546598266109c34286589e4f102406580dc9e4b083460c4f2385de0f641dc4f2180560d3278fc32f09653c36059844d1e191c9e39386338dee18ca78ec1ef073e021278dc4531e1e3c5c2ec4f1985d60cc41804f178ea2192e37b864a9e2b0cc4011499f85fa0dda30cc6190cb11a86350851892eb09b40cc496d933e25b401d8974933f00dc01c899e8c8b050c0708645023119c639286709e1b05147864f1385b2037c34f863b8e7218ea76ec69f05b11b6676e82d88113051407080890c761ce431746178c2e1b62344c7570d1118fe37b863e9e2300bc0024f0f8522047277ac53b1de918c632786ec8c2b185431846858c321ba2327c7570c9d188634286d68c0f1b0c303862100810c1617483049e1b0384322811c8e5f1d043974eeb9dd60be2785c0bf0a9d3c2619a83009e0f0bec775814e8c6b186431a4f059c9e11e275ec1431d7939d623c8e7506893c0e17b8eeb02991916322874b0c711c8e30a87228d7f1c9435f46738c3219ca780c02b00093bfe01880049dfb0c4477dc2f91df3396c3594ef783de0e7c28c4ef585161762779c7350e931d2c3a44e4d9c9a0662778ceed05f53bbe303865b02a13bb6358866302a13bae33086af8dd61aba342c7390e99190630c86408c271d34309868504251aa623c86a91dd31cfc37d4ee7805a0442748c029000939be1af8e6e8cdb19b474883109dcb00b40024ee3841a0542770c4ad0b353b7e16c85891dbb1cdc34f431b85d60c6a4e8c9d102393b6e01480509a9311c46a483d29db30a5c76bc2bd05cd38f617282dd1c793b5617e83728d3b1a7416c4ed38a261204286430385d20c0a768c14903153b3e325826f0c2e1a52766c2eb000911ae11f846a9d9700a40264ec98c321be239bc6130e6d274623886450e961bba4e3c9d10572271a762c2a91d89352e02581289a931bbc36ac74b0da91bd630b86f508e134fe69f83ed1a911d563ab87549a8b352c2108d449d8b09fc11f82d91d8a083a341c74b0d053b1e16c8ec58d061d2c34e4ec389a213f2760c4d109f53afe0fc829b036511ae144846a9d7b047410a86471d771ce43424eb985360872235c2a908d6083a75bc29b03f20b9a75ac4d108fd3ace15e82749d6303a40604ea585d23a92757c25f01d13ab61a28e6b9cd60662314c6290e821b12333c4790cce056a755c0650d6e18ae398862a8d1b1d5c346431585d60c52754c74b0c891a8616c87230e4a1a82753c6010c0a1392752c3d707713a8e39887429d4311c437187570dd91b763ab86dc9d3f19d4387c73f0e1d1846735834688d71a0c34286110c261a7432382d908d6047235cc6eb0d713a760e1819a8cff39f4332460f8c1e19fa74dc67f05ee183c3584e99899e0d24735819a9d2f39941874e958c1e19b2749c66d06263a4630786ba9d1f1d043144e8d8d721bac3354e739ce611e2363c7310d8d198e30786629d170bb41b583049d13069c0a88e879cfa19d2369c6eb0da51b4638d86d09d0b07140cb4e8388f2199e33387410df93a060e5815e9cff0c8c1874e7d8e7e196a73dc73f0c4139e62608e778c1a0d1a73ace490d8d39ce3818e718d920d22737c3471cdb397417b4e6b8cfa1b2637586c88c1b1b2423c860d0e0539a61a48e678626399635a86c49cc70d74730c3471cbf0bec72ec6c31cb71cfc3544e59804e022c03b46098cee1824333815a9caf08a40ae4115835a0d8c08a80409cab009c0024e5386ba0bea728c4790626393e37e86b58e821ad2725c4791c96066a33cc7310cf1182e30586ff8dfe11e2720ce411c9b11e4725c6791c931cc437f4e478cee39163a086669c870714264819a9c8307140cd4e3f838a057a71ec14903a1) (q (ReplayFast.packedGroup 6 0x9cc7cd45c9863a0c5a2c1c1ab163505de0bb8a4f1fb915a623c837f1e95138e52781771fbd06861be8e7482ef293c0bb84e30912068452781771e1e138e244832f062e0de477a4177949e05dc7878489034311e435c8feb1a4505de0bb81a10912293c37f86c7068a0de418b831d1f4e1bf4381851309c63e2c2534177988a0684183848905e20ba4527814906c61bfc37e85c90d8e1c0c39780a50146312c2b486030b0605dc51d8e91144d172624486ff0dfa19e436387070e5e065c0cc81bb04ce059c111856b0bda142428285c9069131161f2831b06f2122437f86c71f65293e0d08a31834e122437d8e7d029a05a424481a70dfe19e47bb81968b93105c2e485cf09c91afe28984a68be3028c63544a38302058a195c2671d79089e316867c844b1bfc7d486fa841f3e4c7c141c7866a0c0a0d4c0a318d906860e3832b0be2128c2ce8491038a1afc05286fd08f21bfc38b872f0d9219e43838347068a065c0cd8417034206ac0d48267041e1814281856b044e0894137868d1efa027c51d8a271d7a28c235fc3ef09223f8423c41c78be2167419584a306ba071c1ae83ef1889128e0d385f10922128a2f8cd070656069c24484790dfe1b2433c8707032e3f9c1ae8d5e8a2b09fc352450b85ee00fc252c6270d610cae2ce832b094a145428585f1038a124437e84791c8a1b241a2837d0d233f6462345f185e2071a285c5151e1d138e28986fd08f21bfc38b86c90cf21c1c28583470336138c2f6841704ce173c2e441778dfa1bfc38187170cf21c1c0bb45858c1e065a28ac515038a1244178859d0dfa11e437f87170e5e1b2433c87070336099c0e38345068e0de420b820f0a26140c2b58229189611be1978316841f138c28585cf0bda17220e3c1c509221bfc33c8197035206840cd84790da6029437d86f90dfa1c5c722836109be138428681c70a160d042ff83b3013e199c0af826f0482157434a86910d1a185c75d8f7d041e11bc2a083d28a2b0f940e284910dfa11e437f8e450e2e1b2433c8197034206a47e483e70922161430285130a2a137c5278fcd068d1616248850b0aca057a252c491034e128e37f86791d090d660b7814c8657315c68341778912144c19581c7034206a41b08176838f12240e385f10a150cae28984890332065c27284e7055606fc227828502ef0d6435286f10b0a1afc25184a502ee0caa77acef508f1315e7f18c57034e122437f8679032e1c1c23c86c91fce12241aa8fc51fd13fae1be83129fd311e436986fd0d6a0ecc1a083131ac1315e244847918ae0cbc18b83791de93f9e1a2850709cd315e37d8e7d0146315c7d78a951fcb0cc418c845d062d3f8e1f58d6107de0f947e483190662122437d8e7d18ae3ebc54a4fcd88323f340af4fe18d9231141ae83ad068d3f7e1ae8fdd814631127edc1c31fb308a40af4fd7814631427eac49102bd3f4e32b82d89fa3391c0cb4fcf8386057a7e6c227044a1a927e5c09f160d3f2619783189f8f3c141884fc5877a0c127e1c35d1ce93bd63648ef506893f0674381969cbb39741a24fbf8dfe070c7dec679032d3eee0b7866687530bec1d483469f73070c0cb45818b02150a733c37f1cce0d127dbc27104e60b9a7dac2a5025530e60518c388e6b1cd43a485d69f670eb41a44fb186c601fc01f4faf834e3eaa787c3eb07de311a2b4c569044605940b484a9094a0c7426f8f0f062d3eb604f8bf29f5705d40a64fa98cf239f47c74fa78146312a7d2c6250cf93e860b38165037605a47d04fa3863a0de418b4fa1832e3e7e743814c9f3b198433e8f8e9f37096c1734f9986ba3e5e73683449f2b1ab438384e89f271b0c3658e7d1f23183c7c7c14d1f1b065c7c5c1691eef06ec0b14f6180523d6617480049e570ba423f4f278b021bf439785689e3706ac1b184e89e1f0de41a24f0d868a0c7477ac35506013af6014811f021d3ade1b1834493a30dfc1894757823e031a3a5c7230de11d061ed83048cb3050432c473f8286274239cc4871eed1cc62458f588e5b050c78d472b85123af2235c14308d51c962078f0c8e3700c47b04685872e1a12388c1451e4d1bde2248f2a8dd7180c77a46e782863c3a353c2591d6d162e301858a8b13180c2c4411b8286046a08cc1430231045e0a18116823b050c08e45f38bfe17ca041c1470105161e3018586810b051c04245198c0a1462070c14501c103760a280dc81b7051406d40df828a037a2ebc6010bad176630085d88bab18042ea46978d4e1a5a326c6a70c991a6637b86e68caf1bdc32b46278d32189a30fc6990c3d189637586248c3b1bac30e46cf8e4a1b3a36fc7390dbd1b5e39c86d68d171ce434546e58e961b92366c74b0d991a3e3a5868e8dc71d5c37147098e361cb2383c7310e21188e39886228e071d04384461b8e82186a37cc73f0e551bce39f870688f31c0c23c44718df211c2378c6f308e11bbe37884708ddb1bbc23846a38dda11c216cc6a305b13e262f784c50912143a7c3c2e91ca904ce0a08132826b050409a4131828204c2043c147010d04de0a081369cd313147344f858926057a790c2ed1e413c760a38f1c9def181477b430185d20c021a7c2ed069d0ede17783b69f07133c1a342ff85d20bfa18cc2eb06310c5e175831687730bbc1dc434b85da0d2a1a9c2ed06a5058e0a48162869b) (ReplayFast.packedGroup 6 0x8c04b510f83f60262886c29b0435442e15181f10365442626885db0b95441e1eb8304a20b0cc418c5103836e214a880c4c908f143fe21c83baa1fb0dac1a650fb890243e625e86faa05f40bc87bc45706a13d5624086ff1ea63d5287ac32f096d43ce0d6814ca1e3131433350ef8d720c7418750ed8cfe0532875c58d0aa143a62e88527205340a42744e6b9f06133c73550e7823204cc3278642a1cb18ec76e50e3857604d2870c2910bad437e2c684b883730ccc18b41b7836e0b8c0dc450b86be142a73fc481070639fa80dc4c72035437617482eb066d436e1ab835b0ddd436617482ed0bb60dc22c3c24f0b0d435e1fc831aa1ab00bc1c3834ea1a71adc18750cba19643461c083831bad433e29d8c76a19b17a42ab50cb97460df45d250c983ea01bc04a50c78a26139a862c35f05ed39761af8e5d05f5430e6ed83251b99430619282f6a17f036400950bd88ae42ee22e83ba8d3f10dc1dd41798d3e05e285cc18502c542de1c08348a16b0dcc27d462987020d243148064a1670f3417c50b1891e0c42857d0ab0a420e3410190ad88ca01ca855c1f70a4142a62428323094e0c3c853c6b90e1942961eb90a3876e428622a83b8a13f0d741a24ff98ae23fe284ec2a9047e1a7284dc4c3032d40be1b4902ea1330a8c27a85e8824b04940604fa5835616147d28196a12f10dc1dc509586de0c02849c053009e07ec04b5091818e030c847c25b01d109ee0c1822f02c909e61368bea844309e416d827a843f0884170821ea11b3d6c187508b86aa0de41a7471989121c62844c50f210f3d4c83345b7891216da842c379061d420e1b58f08a1030aec352470389021c0c37e507f8116007a324c6150c9141f6136819aa0f712340ad50798926056a7b1c48f1ec541de2958478a0eb121c37f5073884a09b474c50718e1e1b0a837c1ab044941b61af8e748e6f1cdc37747199f1214ac38c506b8052047c0295069890a0c3a818c3232061419e24686fe9d071c1c2734e819d063a02832c12f20c7066c1138064a0c3002c04447038e061afa813c4c1204d3a5e1bf8e96a0bf0d5474b505d87ae0eda82dc7170a19416605c821aa0af04cc30c8470a0ab1be437d505382e2056a828c20d029d3b8e0d28ee2a09f009c766504d805a412e0a48004844b133c1125049898e39da112c2250689411e26481969ddb3bb417b50458d720c3a33dc7450cf5410e0e5815aa08314a41e183b29f3f223428188869e3b3e7c0cc47279dee1c9c78e503f8d520be2738ce710cf940f62678e749d2f3a5c1a2503b85d23ad281cc679033540de269802b06da0d3a32dc1a50cb53f467e8815aa06b0c8c7b450339df20c3a7b4cf69061d40c62428e4ea05f134c1a7502d84ae1662815c1f70a3d40a638386fea04f0e040e4900ca04b0c7425b500d8dfe19e43638f532019408e03d807503ea0262810c3eb0625407e1be8dc6a03b0294658501b86fa0d1280cc139039e01ea80bc6270d9540560528ba6a0272c5c0528b42a0231d2434e500f9ea61b1c33c8381039240366858196a0170b0413a500987ca401e1de83b6a00b0ef42a2500388760eea7f8c35d1fe140061778e909fff0bbc7724fe9853607c41734fe786c60d7459e4c0987863022750c6ff08f21b1c35c823a9a672e841928a7498af0ca42534c4b9d42109a5bfc37f06890cae20b832a949f0fac1884691813e30022c2c1ab007d08962c286ca82ef1a4424484790d5e1bfc3638a4f02ee08945bf83451f060df420b8fe91a652dfe348848908f21ae437f86c7149e05dc112835d189634ca348c4890dfe3d4c3638679149e0894348814918ae065c0d58b7f1a170d1426f850c96ff0df41c08b7e98af1a440a484890dfe1c1c3638a4f044a072462b83451fce0df40d58b7e98af0d8c0e486910292122423c86b90dfe1b1c5278177044a315a5bfcb7f1f0e2c7262bcc571f0e312c58e4c5798962dfa348c4890dfa391437f8f530d8e19e45278177044a3ffc0cb819b0356099c34883451f060df41c0841716fe2c747c3847d18ad1a4624484df0a1a0df43488d0a9fff122423c86b90dfe1b1c5278177044a07146258d0a9fab08a47ea4a4f9fc205da38fc60f0e3d28c60a48f8682ef08940bb8d26844b28c452784890dfe1b1c23c86b9034e19e40cb8225038a3584625c37d0692105c1dd83e51fd5293e7f08a3189121bfc36381a70e0e19e40cb8fe706ba07140bb8a31044a35d2518c4890dfe069c33c8197038a11e435c8177149e28c42448d7d06fa3d8c62a4a4f89121bfc36381a70e0e19e40cb8fe706ba0d540e286fb1cfa05dc1128c4b1e32293a7fec5cb1ff711642e34ff984ae165a7facff5009d3c361a4841707713c0e18e81691e0508ee1bf8f0c846f08ec16e82369e1b3c341874fe986ba3fa27fbc41706aa3e0a7fac2a103693fce37f84790d8e1abc7f8c3471fdf105c7f44fed87ca0c427f4c3b9077a0bea7f1c3d506053f8621683f907753f7e21d83b89fbb026c5f84fcd885a0ee27e2c67d1f671abc36482f71f460d127d4c22916cd3e9e1f283ba9f370f941d44f77896e12cc77ac2610b2d315e2e6845f0775312e6ba8c45865e0c02527cd8b1f5e2b02271c3d5076d0ea620b83ba82ef05dc244847909c61abc37f86c7075128ee37f84790d8e1abc1d44a27823e3af406180c704e2))) (q (q (ReplayFast.packedGroup 6 0x828dad1b50b9949160b49024a48712244db473389921cca920c023003e07fc0c6456b891213142b5523f8a22143291ec19d09f548ee2ed85569b7313246dc52398cde05ea6dad2391b6a132c6e15239899a133c7155237898a36f291ac4c7098a38ba919c4cd099e38ba678c4c7098a33c2918c35f034a39aa6c4c4211b1148be1af8b129a07340c2969214937326e40a6522d84da39aa6c3c48d1b0d357624684891ab948ae1ef9220a2a3454418d49bb840e26ea914c58d2242489e25c92258402147a399c6fd1c8a1cca7ecc70f09c91cce0e28fd88ad71c04399856aa44712c42cc52218b1a15528a8c38722a1487e2c68574a43b368c2958da4a4372ec42938bac9b0f12246c35219859208ca90bc4d508fd485667b852b19f1484e697852b1a6148466fb85251be9483e6b7852b1ad948362958cdc9cc713047314f8f89863e3a905ce8f00c948262628e36a40f3a7c2735205897a3b4a8fec4cf23fa3e72901c1a7032d44ce25e848d22653e360d2835f1f66198433e8f8c981f0f34607520186ba13047d951ff85c2039a8fec35d1f6547ee51982d88db7193436d51f987fe47de1c5831aa3eb05d435f51f39f6619828f8c1c320a547be263848108f147b621e83508e33131438c4f8f834e3e3a8f5c48119d547a62978de2a3cf12042468d66a3cb3a0c17d51e38a5a05da8f0c3811e71477e045804ea1db05c40e290eca3bb0e141a94d59891a356280bc2030402008208ac363022a405c1a351db84ae166a8ecc37f1eda2742899c5132265475e0518c94a3ab1b2c80d51bb890a46ea842d0851cb1474e35c9190a32712148c951d1835646fa8e7c17114ad47360b890eda1da414a8e5c20d1c0546ee8dd86faa39307fc04a51c7812a00728e1c3c523853e367c68a56a38b0c748db472982f619cc39451c38786304a8e0ceab061d46fe2618198a37b0ef48cc51bb9cb63cf28adc3cd041a149c8ad50658706072483251b9887a0d4a819c325206526ee2e789baa36f01f40104f9d834e3e728dac5ed0a1d46ce045801ca363022c02651af85061c928d6c4bd0992367a819d033218146ae1918ab68327058c0b38253032546a669481731a0d469e2968dd2a34b0c941874f039e0600724dcc9b909cd468e2978bb0a34314a4696519f864a42ca8ced13f004142fe073801ca10305d485f908120a13a0e74186aca33712f42648dbea3330c9477d51338a1a44cc829519783ea0b9a85fc32702ea42fa8cac3ed0625464e1e2832305f23be48c844a7864639f472d86f3029a3cf426f84a6a3230fb4188518f824e01328c6c3550c15462e0b8816f14f5462608f80c2a30f07f41018050a30b025c0265183853606d2858c21d053a030a840c61d0cc13dae149821c941b12147b54a09828242022dac5d10b6926ee0a884e913731c1c32f4541829615024dbc4c90e0926961b8805293470c948584995857a26524cdc9a3134a266c07b89ba934b03f44d249a39346283407989b6834312f41ae81a0936b11741a94995857e059a4c9ca09136a032c4c9497b92f626e40648994a2b712fc8ad497b81aa03344bd5181897a11e28bbd177175945fe1f183b6a2fb1ac417d517b96ce02845ba5179836206bc1735177841a2d828bac09f16c145ce2108346a2e30714829516f898e2e927b7c3e51edd390e1368e42a2db0c9417c4b99838a2e625b6d16d22a62db28b6c0a3174d45ae2bf854286870d741a1516981c6008a8b3c4cf069145961919144a2c710ec75e5161886e42ee85d8352a2bf028c5b7515d86660c627f8c4c11fe1456e38087050c161c24331854509c205421d2c4790d5e0e9417c4fc787da3f1a8acc4c106ba182a8abc485064640fa8aac0a516e9454e0518b66a2a311541a9514f83ee07428a6c0a316c5342e2608d0aa10317fc8404fd3828a3f4a7aac4bd1ea93e4e2398f928dab103c36a474b8c0a1d2a789c1451e251a860a386a09dbf051476f4fc7890a3f1a381c4bd0e054036260900c9f8713047e1422d848208b22c4c1450b11452e1c89112a13b09fc84e45818a4a1602807c4c1201d1afe24086be82ef13040bb4f1b89823c6a396c2910e5944d62479134a05f0da4817509f8982427a829c48720a5293e2478a4e9fd7122c7f550e188a643820c8c3db0605063e0c882e5031d161e20a8586a1fb00ac87e51498356426a821c48d2085451e2678344a28b124c188471b85de1c6a373c4530dcd3b861308ee0a287098c2cd514184c6039a89fc25f01cd44f6175913b829211fa89cc38303963d0a89bc2df05ca08ca2b5c52b0ad544d61f88310a2673d4c334513183e20742897c14504921a72344c2e505c6086a116c2b9081203342b2815701be08b434486368dab02cc07083d30daa18e2789c415049e3c4a896c4530bb11a860f7839f0d4144ae22285d48e970e7c3a58ef6a2531a0c10949a581e22692833c1a51dd13ef626481c51f7a419a893c3fd0775449638f850e8ad712242f7856a86db134c015836d06a1448e1ea83b8a2431634259511f8b1a12d288ec41f1ced43a625f90e8a2370e040e482249dbf093c20a8edea233029c08c47378e76162a39ac7350b151626301824f082a1cdc2c451179d2a3e127e9c0c904863f4c09b4a57834a053251cca57014628e27e3c3231f8d44560e484c90a19444e2028470a223) (ReplayFast.packedGroup 6 0xe1493b845506354c1e000813b021601ec0848435057e0a6413b4ef39de6344a981c00126054c160528ca09f5b3eb4693530398124a4c0874ef39de634c278bcf1702314c061e18df8a5ff083458352fd89b206b41b19102981f109413688e0981b303c6d383c71819470e8e18daaa5f707e497cc29503651bae27e819d1f79185e60f820d1bf9092e12586eb0a76185a97bc2a309e207f40da51cba3963082949c00125254bd60d28b46a5e708341368890a5e305240f881d2a5c7000414992929a9b080c28f4d1f9b9e0d7c6f4468586121a12592cb4d04da2c5a46cc8d9123a168c6a68b25035a06ac68f4d4d968e4b8c6a6473582e21cd2977c64b02312c9659281a716752c663ef82f30fad2c5658a81ad034a331258acb19034e2c52976c01b1da14bae01a803710a54ba6445895d0a0e24aa973c47d036e13dc0fe81b2a5cb0e3c6c752e3834a3712970c1ef010d4b7e085829704ed3a06262848d1d014b761528126a5b72abc96ccad5041a2a1a96bc457077548d61ea90a2a4670bbc75a521586660082681cd030a5e48527bad2331eea48d42608dbc9d2713541c348ef89263a4c83c48ed91da23bc23f51818916460296ac29305cd443e024910ea47b3d4c33c83830392132488a81970a2248f2969c02f205d408e016813b20454b461f58e669cbb11dc72e52cf88ae0c6a966c4d122754b2e1fe90029b7312f46dc52c99e0a4652963c36909a613da1a3c41f068d16d629385b4a58b1dbc0ab876aa5871b2480d52c1882a02222a2c5a30a894afe1af8f82a57b0ef473045018cfa1c4c8a4819909d2139c28085a522014aee3659146932f02c44cb4ed3897a3b4a75bc4c11d6d4ae673e9050a56f0a1c50452b582de053a336cf85092619b21a4c4c706914ace0d39028a0df06941ac4f2786d20c0250bc1491e55170e2e1847e8907120c79349bf86c6070c83749bd937e285c06589bc937f033406489bea563072438c4f47870207247a352af899e065a7a0c4c91e8139c67388196a55b070c8e652ab87060c4a783c0c3040e0ef47834f69864a124c7b45207821609d287cc4c9033143960e190789f8307147e08358a15307141be8224a0f70d7c7304f3b89a23ff20bfc17f039a058a77fc305066d090e5c5837d1711036e0a080c90486439406d4ef384da328276bc2dd05b6086a70dc25b0172039a70ac23f0425384e18083de9c2302ec0734ce79c22339c70d8e149c23384470f842519d13846210841f19dd364e1768efe9b1f0d0422186ed0dca10a23cec2c704651e663d187990f3a00126c4c06b09fd1e960a482328f3b1e5c0ca879a8f331e640ca879c8f471e8c3d280049af30b148cb4d4583f606ca403c7470d1a09ba11cc2bd04710a8615081fb008a06ca3fec809100e00123fdc7ff100200123f9c7fb0ffa00123f8c7f10fe600126a1c0451e751a1e02381288c2f3bcc2c544ff82c608ca0aec14b1811056e0b88487064640d4854830f1df61acc35d86b5089239f43798e95029e12a40ae815b050e0914206853d015e084c3438617079e13fc1d586fc99cb0adc09a4ce184a23b5a66fc1c520f532ee90381968c3b1874357801305f2035c1de80c4996f0f648514cad88aa0eda4c9c48921f125ee4bd89928cff19fc83c40bd817a039a652cca5195a10842118e10995b384c2128e0e994b3394670841f19bd30266048cad194e107c6524c099a8a10942118d42980b30146c98cb7084a360a602cc050846107c65a4c059b1232ea349c7230d25300e6028d751af20f1c6014c059b1e30246024d8f879a0f146c752a980e6119403b52a784fe091c7be52a58172049a951c20301294a8616281f705cd4a7e27d84f70546179a94ec54f053e086a94dc9192206137448b529986be0d1a2d8c41f099616c294bc46306a54a5612882570aa14a4e110929184ee0b04085528f80024a3608f810aa517117c2e65289890a0c42943c89311360c244505285858a08ca941c10908b6043a940c1491aa149fe1b58300a4fb072c6a9527b910e211426e888a981f0f0c6075279823e4612797cf2f02691cce24687329fa70acc7e9527780564772832c4c920c940d624290348dab113436a474b828e1d2a350c6050d413e962618fa49ab305546ac4fdb89223f6a6dcc4c71b7133c619f8cf0a42f0bb490b516189aa4582396c6010e5925d62668974a467130c91952758292400283ec4cd20f940be269902ea37300c48dc5173806245ca939c08b004149c608f8108a4df096c10e526d80ca105c133812d022149ae2198352a27b134489e5269852a09d2933c5db0b8926de24089b6a4cb000423f4d59890e3562931c3330971498610380d70189497e0dc845d22b949761768149242d496e0c28164a47f0ccc914515188ba15f21c3c02f070e4542864c1b90666061486451ed82923c461768f109eaf48fc8f64ec38bb63b0a769ced31eae0c3a833c4c920cd49161918d9ca3db124c35a8e45061e491483c51b989aa47b28b9c4d52371399673291729c33122470c52599bda381481b8b4aa4af15fc25c525589a6367a0e7c231039e059a929c4d308fd49462c6854e8b6b12fc2da524f89a6147a6d9c4c5099236ca926c48d1af5386e2118e1aa497131469852498bb613da923d24709a2134c6f752479c0e13546f4434988420d22864c1632192)) (q (ReplayFast.packedGroup 6 0x6d44c8485b806606cc095879700761e3a31cc2e105ca248c487844f071e18e42ec874f0d9e0d9c01981b30256217c01d87e28c730b8417284d909b6138429181b513f111ae0a28007029208f417082e5019a10240bc80df0c7218ec3a4846b089e114c41587d702ae04ac43b808b1c7911ae30086ef0bb21364291846b120e0e4c48b446b871e0e64493415d8f4222ec46888c7117e0514227838f0c020a2c20486ed0e92176426c84db09c2148c0da89f0824f000423e82e105ba115c23284630b8a0d4413b8111024e1f9423587a110de22ec3e788d1118e232c3fc844f052202c415b80cb02b911ae000811110b611aa3f2c06f1c7911ae3cd87c91116220c44287f50522114c05880cd0566057607990e681b7007400382e105ca0b749898f15051a0f7c05380c10226057440d886f0f36222c300828b0fca0c6c232838b012a1fd423582b303ca036a3f2c88b000211f422e845508c2117c2e2888500f61fd444685210b4202546a180c924f6011c27e8c9c82bb044c989800108fa237422e845508c2117c2e2835300f609dc04a8d430222057448581570fc9242e0a49281180a218c0ca88e091bb044c989847d0636115c2328463071602541c285c51a86011c835827710b6057641087d102ba232a42dc47d0b8a191c3f2c84110721fbc79488248c8f05240ab8c0512b21edc116894483c7008c003823d111e1e7c40e88ad03c60cdc146886d0c8e0c6c4508463045a22c2323c86d08ba117c44d83878a1222c2146c149042b0b9416e81d283c718043cf8145111e001c0a482fd06620f5444b8401089e2284066840901be18ec0bc86ef02ae0e6443690ab114d05e66298c5b07d6315208ec26304c20074003858f0b2614c40a4825d04ae08f417082e505ba155c85180c503c60c14146808b1c7a05e408e8387042a223c436881d02ae357a10ac01d000e191c3d082151041191e3238725016a305a392c79302ae1e6a323c1491abd047601985310002044c2268053036a176c13b87e5016e0a2408e87250c8e1e8475d8e148fcb1e7c8d78890870f00742988387111e21b440e87cd02ae01149408847032a224413b8ec30b76148c4588505114d0e1e00e8007070e1e4c3e1840f016a011407088170c720a1c8944387829208543d0878f0f36055c022879702962fc41e28d0e842b05240a2840f016a038431c863f0d060854143846b0fa2055c6004215829208540a5846b03be0e1c3e8c84b008a1f3a235c845008a1f221c3c157056247ea0bcc033018a007400381491186227441987af121621fc0a281df02ae0ac41c387df008a216c0a58287149205e21c3c2890162114408e8a331d5244ba146c59304c60984011801d04ae09742c781e3060a0cdc06290a30aae001c298847d047a0b8417282dd012a06cc09590d50716499418d930700d6115422f82750b9a0e1c285828d113a216c419846b1269142e3e387cd0f861f94235c14b26050a36003844d051a11ac3cf899b081e02cc322446b851a008c18e801d00fa001c000930b0fa24c8c235850b10961fc43cb80c917bd1f462268793104a1fbc41c840f01fa1912235d30b02962fd21c3c305263e329446588631146244c47089350fca07940a5803b261611aa0f1c0c50046007485180070a6208f417082e503c602540d9812b070e0bc4198931f08021f4449888c3113a216c3d787df019a02c40a58bd28fa31f4436a87cf0f8e1f343f1814b261603345e947d18f3e1e5c3d9930b02962ff47878bf8870f11f419b838706e5078e2ab8023003a001c298823d05c20b740198049008e022c71e932524ee13bc2ed827703c620cc3c9881d102e1f0c143872483c7237499187c90f9e1f1c3e687e70f1e1f440f1814b26163b12991c44d051a1c94991428d85060a3414489da91bb21fc461889d10b624e43d787df11ba078c058814b1d8b18140a28ec4a64b03148518023000e05241788331263e1004992887f118622743d789310fbe055c0589326a64b052499287c90f9e1f343f1878f02ae4c2c993c0cd17a94c9622686d526471e7c3cb930b02961caa98fc8330f261b543e1531b85c2098412b826305ca0b742ca85eb0bce17d42be83ff08ba118419b833b03a60dbc00e807b01294996175831b08c2499403d5039a07231e28cac1a70449418e0a48236a0734c6c22e846508c6115c1bc8da3098e052411b9039038a2ebc98f826703aa418c44180d510dd40e698d845d08ae0eec232846306f2368c263848d26464c7c6fb8267232a071481c86b6a6474c6c1c58de0a6374c646d18001038a4c8c133931b00ea01ec0fa8c79264a028c0508df7085e336a992c149263e0b340e9531b88fa116c233813b0b9a4c6a991d323063637846d184c7033619dc7228f8518f200040518df7077610bc216845b0442237c06a87f2a6474c640a4800108aa118422f807500f607d498f9321857e074a98fc00108fa1734088931aa63b000411082bf25bd4c660a481d526314c6e6d18e0d181e336a98ccbaf1b46070c1c0887aa62f231c18488b6a62b07cc0e8531387f24c4696b831aa61f12c40c74eeb9dd60542986c8a30682375a985c0b7016a1e3a94ec21f04b64a7293bc33724ee0dc25facbd301462fe241fc14917e22fd45418bfb065205cc413449b907a20fc24d8826a61307e4768527788fa) (ReplayFast.packedGroup 6 0x119440a814905ca0b741c581d3012e22343c6815700b2002453945d988c6210a1b3c59301b6242c19ec14902bb46a40b781751acd02a606d859304c2098c17082e502ba02a43c9875d0f5a0e541b387ab0bb21e5c0da81b306de0cf4485877f801a1e9a2ecc26104c602a43c9825d0f3e036c2c9890b029605248d4451597e205cc5fd436784c61d74130879304ba1e7c12b87a101b6164c2988001047a0b8417282dd06aa0d9c2a380c50f5e216c28a879700a2052c095930b160514560a48001036a4bdc26c85db0f7609dc3d182a904fe242c350817523510d9e3ae81eb028e08f417082e50f7e1804145844f06ce1e5c0da81b309b200cc2ec874f0ea618547bd80850562015c71e879a86cf0d54000847d033a052c01c84e100a213f459140a982ba036c2c9853104c20974131823d05c20b9442b80a9103a20bc3b283950a2a06cc40b828703ce1dfc4158039107e151c420836709c22d1a41fc81d018a20cc095840f016a11243e18a250e7d1dfe19e833b05fa0c6c419845508c2117c20788390fde210c2208a088a2b0984054882f02ba1d941ca825d103a095c410885701b6164c17082e505ba1454415833d06760dbc18d8523036a20fc230883d102e38f43f7860503d20a1c4c8881a8a2b00cc130876504ba207412b8821028a036c2c98531000208f417082e505ba0d5402881b506ce151c2ed92f7106609dc41e840f0892209430281ef0a290d9e26c8367108102a6054885702ba036c2c985310002097412b823d05c20b9416e80090ede1db43bd891300662a343bb8051071e06d426c877f0a8e1e241b3c28b089e176419e874f05e21b3c1b3477f8eda05142ab877f0bb64bdc207844904ee1e1c3b8860503da14561548514951b1dec3b782e105ca0b7419e833b06de0c6c29181b5107e11843c387691c7a1d8c30281ed050e1dac4c8c05f1fa5244e3b681490366244c3b440a990ae036c2c9825d04c602a406283db0679236642988d9123102a606d859304c20974485881d01522a1a42bc15d01b6164c130885706060f6c7f189911466003c005876494672a1c04f8ace937b052455d4857862e057406d859304c228cc42b8765001626f2542cac906462b2a540c171157a0c8c55f4a7f82e22a12524cab323562ac2519c0db0b2609844c8c8271216213e004800f0ee5191e5508a9d152e303c548415d81b6164c130825d04c60b940ae80c501820f6c19e83170c8e0cf404c8045109d191e3c9831710ae1e9a0aec0db0b260984131815d0c8e0c5c7f18a330f4e215c3c9492388be171242bc9231322215a519c59302ba0b841728a33036a06cc0248a490a8e428a524c47d0a4213da519c25d04c2164c06d815d0c8e0c5c7f1884f909e207444989f9801e242a42bc14910ad213e427882713e326444decac915960c8c5684991a18625ee19383291b8d248e5578d23064e34a2427c1491216003c4278913829646a2485c14910ef2abc42bcabb02e22b42323d3130675142e0788c3483c7206c0a5884482bb036c2c9800108fa098412e825704c60b8417282dd02ba443c04c8097008e078c41f831b0676215c22d846700d604ec1a982750b9a142c32380b110ee220c43d8873110a0c246734877921621dc46e8157120e2f6246ec821001e22da43bca81014a2a32323c88f103a224c436800f0c8d215e06d82dd05ca025c0a48001023920fe0a48001024d078e000847d0f3e1e4c3cb814b03c6118422f845506a6042c3db82750b9a4c0a0f1c7ad06361ecc19d87a70612348a0aec0db0b1e164c298826104ba095c131823d05c20b740ae8301062e384c2ab81e308c220fc3d387ab0f5e1ecc3d682f30612371a41fc317060220fc42b88dd1125215e4c88907001e2b2a41fc31706024a1c46e88770fa604ac022891310ae20fc483c821019a20da41fc00f02962ad441f8ab123262ada42bc8570612217a46ec149116e209c47b88f3019a05e405a8907107d078e18b83010802078c095804508d618e446e92871226209c479884f016a052c41f491392460c24417891310ad248e41b885f1227003c0a58a9291bb100431c8991124518e64de88c70192202a235c31706021e843d387ab0f5e1ecc3d6879105e60c2406a8c7c83c70c5c200863908d6078c2df827688d70c5c20083011226248c4c8897b137a237423549bd819603343fc499198fa322c1948a9a924710040a489bd104e23dc0bc8c4702de2a6a489c31708020c040a492870fa61e3c43b883f137a209c47b8179120f05bc53f46398002042c13a81e30c724a1c3c787d310ee26f45ec487791ba0c24417890710ee247a46ec8371262243c43bc00f05e61b523e9c7d30fc60c243ed478f816a02c43ef4639862e11f4000834f183218e444d930d112d18e6058846b86021f4c58c87df261630a20f1c0010f421e7c3d587af0f661e443d1878f08924c2c15980d5050603c4873415d81b6164c0a4800105ca0b7404b833b0636049e230811d83a601ea06dc58f0b2614c40a4826104ba095c131823d05c20b94003801d004604742a381e301b60cdc17882fd07aa0f6c200812702ba11ac4a687bf10820334204817901be055c31b888b0c9e38f4035805710220acc09b446b803a0b84172828b0c7211ac3d587ad089e0e3c42d88770bb20d9c367874e90ef136426d84e10a46)))) (q (q (q (ReplayFast.packedGroup 6 0x234c46680090ede1f943d541278152095c035846308ba15f42ca84570776098c23280db04c20974093801d00460cd43f284ab02fa07ae40b88d282fb15f40f581570e4a2234441863910b5049e0a48127023b047455d41278f4218e454c40e1909e1dfc3ae406b81b60a34035890b024e01ac06d80a904c2097412b826305ca00742ca852102920b8417282dd01c2074c04a817d11362094453417d8292074c0be822d02ae4a040e48b84845b11f444381e310f6140c0da8049111a13dc2fa85e682fb0524683800108fa055c4c888870a0622342fa845f08b2119c13b8353110a0eec0888c08824f095c45f806b02920b9416e807710fd038617282dd0292074c000812700f6119c2be407785ca1482035c28d01b602a4130825d04ae098c11e82e5092a164403b822d00d612ac0118099023a1e8444788b725b6104c05380c101c2044c31e87d10ce2052c0f2817c80d708b412b80770b220a3406d80a904c20974337806b023b20e454c406b85ca01dc12b825d04c202a406d828d0b2208b43378097117e244c035811c8cdf3ddc24a823d05c20b9416e83330292074c4c8891302ae221c0f68393123e05f433787210a3213642f581b524f5247e0ab886d03c606d40d990370116432a489c913119908b6146814904c2095c13182e505ba08b445f8abb004612ac43fc8cd0a0e074c437422d80ee0a3406d80a9000211f4130825d04ae098c17082e505ba26f40118335066612ac116845f08aa049c1a98e3d21961ff643d89270a0a24ba3ccc47d00020d4c8658924845b05240e9822d25020524000807b012a1ff422c81eb085a45fc13b80c1008a1e6431c8c508f3300043cc41eb829207aa3fec00100f6052423e835307760f740628c03123e21fc3fe805f048508b60a4846108ce116c1dd81d303d70f740628c030f5e250c43f822d126101de146814904c2098c00e8abb00ee07aa41cc22915ad07ae06d82571c7a4b1412b80db1c7a264413182610e4a007424a828d0152097411e82e105ca0e5441c84ab03d61bbe437805d14e907ae0f586ef02ae4b6c43980a708260384044863d006619c40d981e302f920e64c88839110e055c4664991917e055c43d48399072244e283886e9073055c281888d08be119c31c8a6f0fe91c9639287a0851b036c0548263000e0a3448987ad0eba00343d3883909561eec4c880778292000417282dd03a601da4c8ce3d0a0e18da489c28d000e036c054825704c60024427877b1072164425587871226117c281878c922700243b7814900020c6c3c180cd18f215943c6845908ce0eec03a81791c7a055c31b48398b2a1ffe19d87b787fe0c6a146c2e5000e025c146812701b60524000847d05c20b7408e84670276116c035827506a60eec2e6876d124a141c442476d980a05bc604411d8292000417282dd02390a361728007012e036c0548263051a1db43db800f0a4223ea3dbc2e50a421eea146c2e5000e025c0a4800104c2095c13182e105ba0a343d08913023a0524000847d08c204ec22d806b04ea0d4c1dd87b70e4a1734602428d8b220b94003809701b6098412b800f107212ac46e828d019a032447b84610ffd0a3618b814900020a3403d887308c2116c0ab88f7077605e2489c14900020b9416e8467023920e60a488cd024e0c6c4a480cd18f215944b08459077605e40b78c42904b141c43641278292000417282dd024d1db62ca91f906751bbe3b6889b02920004436807702ae017453946378f3600243b5441d82ae2aea06dc26101b620bc41280a90b2a244c1318793028a097440e82571042000423e823d05ca2894255883d0c0a0e4c4c88837120e102463c80df0aca18dc31d88430c9e1bbc22c846706a620e43f78c6f083a0acc0994991907a20bc22f8990944b1e4c4108023104e4b6c5128413014e117c23080e110861fbc5468637056a0324888864f00ae04da06dc26104ae098c06d482584c2098c12b80db04c202a400082e105ba2a442fa845908ce179c13b88390fde210441281111e512a4613182611522008c417859104ba20743c98257104202a40a4800108fa210c2be83ff08c2115419b87ef06a620e40648c6f068220ac98d82fd1082171406288330b4202d45f34a9195221644489825d04c22074054825704c60b9496d8a25018a030404c83ff07f6011c19d830107b92a46130891304ae098c00e8a2508c22a363b2801d105e1e4c41080010fde01d40648a6f80b629ba512c793120e2a62504c83d105e2646281884292270984131879304ae208406d891313220c6c41b890718f215944218459077627e663683eb18e1264605489130b2a0984131825701b620bc3c982e505ba118422f88431322209c255850310792646003814900020c7400584b70eca047479a491384c6095c13080db000e1e4c0a4800105c20b9416e859106ce0ffc230833b104e002c3b2811d012d0d9e417800108fa0c6c2be8837067617d422c8467104e09dc1a9883907760c240888ce681b7118c8a887931042118c232845d1226210a054c26104ae098c2c780a901b60d9c410879308ca1174489c639106e216e2b28c7890af1d9441fc00b104d205e46687ab8a0a21ba2ecc1490bb10cf60a4833d0bb32b4454981711529036e05480db0b26098412b82630bb2118c3e088d30f560cec4fc89028f57) (ReplayFast.packedGroup 6 0x1d6c07b811708e20e6c2c44117853e0a8c14c89db054a26744bc89dd0bfe27bc231845908be278408689e506120c5452040f785460a6414f89db05c2102c208840513c627ac4f2897f08aa117c2ac89e713de16b42f940eb84fa0b8c3268619023626ac01980570129037e4bc814301ed020614f82a30532276c152899d12f200644ee814305c209f41ce808101be262c20980eb136603de22d846708ca11844f389ef13c227942d685ff055e12bc8a540eb855a03ac02d89e108c611744f789e50bfe032c82b40eb826a195432786150d460b5c04340df84fa0a94151829f133a0a644ed8979003227744c6839d13b626744bc81430c86193406f86e301ee26cc02d89e108c611744f789e50bfe444a040c007001603a44c54019854a0a8c14f899d0532276c170827d003225c44bc838f0232046c0538033006e277c040800701d6242c17e83e30bc20dda040c27d053e0a8c14c89db054a26740a1801912e225e41c7811b006e277c04082e3022e27bc23389b3055a04d432a861507d1045e13e829f05460a644ed82a5133a050c00c897112f20e3c08d803713be02042ff83e708b6115c22a89b313c227948718117072a195432789eb0d4618542018409104a278c4c589e90a8e12ac8a143e784fa0a7c151829913b60a944ce8143003225c44bc838f0232046c01b89df010200cc4f385ad0c6a109c21483e7067e27941ba8ed508c217842ef89e3021a0f1c680463585460a7c17186e90c6a0fa64128588810300cc04083e91366116c233846113ce27bc4f282af0b5a0f9c37484af8d2e09ba1f4c2ad00b6278422e846308ae27944f789e70bfe16b41f386e90dc61a6430c86a30eb204cc1f485f287cf109c21483a3067e3b544f1438f93b626744bc86430eaa193c37180df01ee26cc156805b0266278422e846308ae27944f789e70b5a17cc1f7842681ef116c233846513ce27bc4cf89e081bf190c371864f0eaa19344ed899d12f2050c4cd89e5135626cc22d846708ca279c4f789e10bfe0abc2d685f3072a109c1f3847080d312bc2904019853e0a8c48f898b054a267414c827d05c6212404a809900ae001c00c89c1049a037c05380691215037e4ed899d12f2191408c84090c862794327899a80d30a8c14f82e31092026400c89c1000e025448f898b05320a9417082db0e6e1bd41f182fd1e120cc44ef859b13d6180c20a80f725a6037c1c7839913c227a403490ae81bf27041268057133a050c35184710c9e19044cd80df13ca033406589d91b1226ca07bc3a1054a0a8c14f899d02860a644ed82e30bc6148c2ce842d13d2279c1cc80f718951bd614f824d054a0a8c4ce814305c614c42f0854707aa27ac1bb8603082a277c4d484950b161cec37a83990a3e27a24d4c33710730e2c86b4737849a0a8c14f82e307be0f8417e8f090a6217842a389df0a4627ac4f48603093a10541cc88390e6d212614f82a31092211c48f898b006626bc0458e9105460a7c13e82a5133a0a644ed82db12f2046c321864f0dc626a409f89b293530a8c14c829f13b60ab409981350196279422e89a913c126be14f82a305c6025c0138847109200124d6d1f70671266e4ed846108aa26cc4cd89ab855a04d248fc2e1065b005c074411785460a6414f89db055a0a944ce80f1022e2794196891f0c86193c371813513530a8c14c829f13b60a944ce80f108aa279c22f89ef133f16b41c08428923f0a7c151829913b60a944ce80f104fa0464053829f0546045c4f2860305c211544f3845f13de247c20a80e71315247e1518299053e276c2d682a5133a03c40a182e325ca277c35ec5030b1327a4277851e822f0a8c14c829f13b60ab4152899d01e2180c0a182e104fa0b8c20381170ca2193c30c8ea9065a046c8a586a3006627741ca8393071e25c44f489df0132247c277899e865b0a8c14f82a5133a111c2c489e6822f101c09a813300ae016c06589711316025404b80150066001c00b89c113ba12841c88309065a1af47548117014e039a2c4c2a3053e115422c89e513de101c2ad82a305320a7c4ed82a5133a03c4301814304fa0b8c28189e90a3e1484277849513be11441c786ed0b123aa44c5898da23247fa4bfc5470b2d25e607880f71366116c4f3491f89de148c0e3837692270e5c3768ea9023600cc01b809512e1242e485898b0166278a485c0b701622632466c8cd121626a422089aa9217110c22489ac919b113422884471445229e13180e890ff098c2cb485b90b621fc4c380d512fd21fe06480cb139d216e4d88979019a26ba41cc145082a1bd2412c39f25c1205e41288171b5e06b459948259a762c740d58d14902f069c0d28b508fa302d43e847e58196037a3e8c39d049241823d5c5970eff0fec1dd475d971a07246ab4721839607145cf470b85260afc17346718a5e4472337c52f083e39ca31ec4c7035a0d8c28989b88b2b131c65a44e7814a3342146c513097a1afc27387070e1508b60d58f1b02fb169c0cc415f86fa071474c4127891e14b47828a4e81b7057c72392ae815302745f9406b84c2095c13180a901b601ac232846308ba15f42ca8127045a1e8446e84ab02f908b62be822d0c721e4406a87b2845b08b414680090f82216c3d9428d8f1a216c3c1422d8fca08b40b78157189a22342b28882845b0524628417d8f42)) (q (ReplayFast.packedGroup 6 0x107215ac05505d60ba419b80b3112a235c12b902d0b360ad4414852103fa07dc101885102c621d4010814b032a11c4682817315590d9e1018520856b095c100898904620ad201bc0230fc223d43d8890d113e20d43c0800f006d035e5ec820d18ed015602a80b3853e152202ac4eb00d6052402a85990102031c05980d708c21e742be40d780d6166404080d70b350ac62778370849317fc07b42098bfe050407b40d7818e02cc15281490002148428e82df09de176c8c382770252044422a82330af902ce15280010bea116423385fb1e6609dc29084ef0222461c094405589d60154059806b0b320204231856d0ade119c18d851d09de450477f846a8167052403589a7000211f406b85990102118c2b6856f076e17d422c84670bf60c6c29092970c720b8c0fb820304ee01ec00e81110f320d9c3b6864680ab13ac4cb88f3130e035c479814900d6269c000847d0ae2166c040853108ba0ffc2308455214614744da8b5109de17841828eff1156015429040b1816202cc44e414581ae215c546405589de051497b814900020b7c0ed81f70406461c13b807b1f6a1e64088805519ce4c0c60285ff109e207415888331056209c1248208909f213c4c8838314e9265e8a084eb11e6052403589a725ee1e7c3cb8793029614840fb8203138e15c44cb49c7803a1e4c0a4857d0e4a2aac07083ff0675269e100818c932f23cc4c3c9870af9262629185e105cd261e0a491370a4123ce03585989127052411b890311e6224c45b87a711ee02d4066856517c92616850840093070e442ff86ce92ef1f445248329064a34e23e8cab11a6a05cc68446f7a26a1ae459940b782962a0c05b89a7016a25da05bc0b7132d11265478a7f150503de1cb844901ed0ae62ff82b91db91b3601c8449072e1f4437b89890d9a17fc3764981828a260c4c28981130e0bcc1848a5c938b080429046f184c6166215ac26103190ac64e382b50562272a104c3970816112407b82090d491b3e224840b0de21b3c37b49a182de05c4562496d838a072c5b248cd981a470c6e0472b8bb614720b0cb3516ae069c58f405582c209dc4e680550e56285450c8a1d13e6286c4ff819512da0d0459a472b80aa1cac4ea89c513a6272c4b68195165d1cae02a88cd0e56287c4fa8a01032a052c689472b847e25b4395815716511cae4eb89a1140e052c05b872a939b01544e68a0f1426282c4fe8a1112da055c1a08b2a89d711fc275851c89db13b42f4454984ba152410e45f3857617ca5fcc45f16a12fd624792d080cf49fc0338e8a97e30c8c4134be788ae116c03d4bd38b1a448425c820103152f4629786fa96a31344933471b806210ac38d834d09a60dda599c48f20ed2c8e1919134963b15ec22f85769633047c0604b03805e45822c0c52520aa160255fc4751df92ade16e82e104ed2ace8c0848b07063d2a557c2291e912a4e1be8f6d1fd51ca63949164952310e485d44a5894a0bea537c42f0efd19be265866e9487429c8344a4186ba446a512c2bd058e0422511c70b05960422371c4c10dc527be24283831da527ae6d380a318c127a6051809f17a1279e052809d01422f824f2c4c71e8a278a021c1850085278e26390b68c53131c31449e183e206d481b81b293bf0ff4988468f84fe4274347826e8dbb175c31083ce8d470a4c67043f58d461b741fa49dd865e0ff44edd2d706292766175847e87cf00ac8b0406789aa0bf421883508087058c17483351e120084825806700860f9a4e7c2db05c607424e0c365035613a24dec37f061d26e67e4845d08dd26ce21c836b00620f5c4d789b188c243fa4d7c11102160a5c09549a989163d041c1908c933f0d94860499d83e6062c16e81d093370694957498d838a411a4bcc381098e0d7c1a2497184a208d416d821c812307fc048493d86be0df481a491f8c123a72489c35f1f2d242e1b2860a91570cdc0114849886e3a92412d0b101891d6e1dd83b7082e0ef4731475986ba48ba39bc73708f11cee1bf860c8e6f1ae435783110e530f9480382f88deb0edc20b92bc8dd30b8c172821c8dc70d7474b46bd86fa0d7481a469986fa47bc35c90688d2f12f4904464d86aa46e2322c6b90d5e0c3c84582f68c870ef48b5464187ae3f7a31ac35520d5162619185891e7918661ec8fde8b133be4944453f88c60c6a257c36321d111c60ca8d1888a3080412982e6884f0804256852088231ca477b43e985b60b8c0eb43e783ea02521f1c4f7221613ea1cdc29905cd0e3e2978cdc85af0e74209800b049202c40444037806e02c453042a388ee11d4733411b8236227c29d893c823714fc29c88aa822f0f641db410d852244b2034c20100d103de20582f31a9103ae255859881bf0a9434340818a8e166a00cc29f05460a944ce82e30032114422389df13ce02044f784570d7a2782040c2a3053e0a944ce8019088e11644f3401985460a7c00c89dd054a267414c89db04fa0b8c4bc808113be03ac06f86050bfe27a44f7846708c611644f089e7021a0d04521924f069503ae151829f05c2102c20884050826278c4f589e51316151c4bf859b07f603a478483dc81bf0e5c4bc8143122611c402b8619135626cc22d846708ca279c4f789e10b5a363a040c29f05460a644ed82a5133a25e400c89dd028609f4171808112e2037c4d982ad01d6) (ReplayFast.packedGroup 6 0x204c401880108160bcc1e94025804a21d44148905117215940ab80d518b500960a080a7004a25044b48249123500962028141014e00cc396839710f21f6441688bd01720114238815701aa009454a43978c020e5c227856d8dda1d242ea40f7901a24444a7893311f2050407b43d18bb63cea07bc60101ed00de2ed84d109ee153c17482ed030248ec12e86dd0bb6153c26884f7247609740c0856d006e0ad41678d4b092a0a6c26c853105be06cc0198049003a0f442fc84570b8e0afc8a0870b014e1cb44a0895f129e1e2c201874a806f0b3c0c085db09a213dc6a5854f092a48ec12e84d90a6212c435381f91d7e00cc024801f07a217e422b91410b8e029c15f80370e161cb44a0895f0f16102c3a5c44d0e951c2e3f487cb0a0e1f722b6c4d10e1612dc35381f9031626542b6470b85d20bac19c42cf8bb6153c91d825d03020a6c268859509ee1c2c17482ed0dba000c16f82c3059e06cc02581088e170ba417684d10bb6171c13986dda2f20dca325c021114d165626885db03fa3edc173856d8bf2171a0c0c1810c96114622d8b508303176c2a784d109f248ec12e81811ffa0a4c15e92a108a213fa15ac45517f1060691d85db0a9e09740c085950ada0ad22cac4d10bb6165422c85c708ae000c03d807503ea1c2a2cac00316a244242318293058601ec8cb80748adb0bbc175840108aa15b45a8451b8e56086a15ac4d10bb613e42a7923b04ba0ad428d83d1086a165215ac2b50c4315f42cc459583020bac1768ec306aa13442ed84f90a9e48ec12e85310b3a494425684ab0a360e340b283d108b2171c149870b0436029c36e859522aa11642e3870b05da0bac1c690cb039621f21e8cb51221217e496a41819d8613442ed84f906aa153c91d825d07a2192c2e38b5104ce105c31092510956146c75a845703021c2c7db800102920c5c22d8455086201ec4118855109e1f8242ac851263237b2428c3ef0452231a427cc6f091a131c81c92d118d9208e0a48595a29a029465a8cb3197216545fa481f8c7205140708a988fc32dac5b18b6902be2d92373cbd717aa2f740af8bde8c43192c5a884d10bb613e491d84350b8e0a4c40c43d388960f4c31085d48daf029461a4689813a2f62325c5db0a9e48ec22c84d10bb613e412e864a87a313442ed84f90a9e48ec12e83d116a2192e88482c30526207a1e8c4d108fe00041e883e5076e176c91d84590b8e0a4c21a827508ae3acc15f82c1063601ec2be843108d231c4236c3f11bb111a60a48d91263238a21e8c4d10bb6153c91d825d07a211a422c85c70526086a234c25d16a2442416182930d120b9a1e8c4d10bb613e42a7923b04ba086441187e1247608640538ec309a2176c26c845507a224c423f43d18862115422d843508ae11b423485310b3a103c42785d50e9a1d3c3a886d70c2a192c1e882f106e600cc3738851254a1a1c4c7897d133225ac02d81e7010921463f1847e909f253423f47e1a476086405384d10bb613e42a7923b04ba1f84411cb510bf2207e15a851b05cd1f8626885db0a62167422a87e108fd206629082df04e91f86498894d0fc2217a36ec00300f6206447c8861129e24cc147844b08161b7240cc819080a432c49689210fc2216240cc8f51202214420187e1851e112c36e418189a2176c0c0843508b2171c1498eb2830309745a89109059217d4351902d046a146c0c084b68fab1f4456d817115791f161c192b08f630e0c7a8431587fa0c523d4c4bd218d08c6118822f05cd1e7657681ab17051e6625e84c5185902f612d80bc8f2b07244f747818c1e3d023bcc4911cad1dd6013876d81164aa23b3c3230d7d18260e186091f711d7e21990fc8e57047c765471f99be391c4c646d58bb60dd2366c3830916134c7938369063a48f486946478bb613e22f0cb430b1f028c5844549813a2c5a278cb0701362c22275c1c91e821c7c90243c7835a3ec2108c1a7255d02de0b78175180d01de03b8be3190a0f1464d407780ee2f841e68c8080ef0f1c1e18bda80ab059c0c640378faa1cb4480400984220a6402a82ed05d20ac405984f105de0bac0018337138a152403b85e70a620d9c0108051016e229c0628fb5006e0024275858f205913ae0b284eb103e1d9c41187950f8a08fc00586d48b1f084414c80770bce163c02a80b305d20bbc2a4836705d60cdc00184f10bd2271401088a7018a0bb415880511f6a00dc004840b016e13642b7857125420af40b1898903b642bc275881f105a20644c086cd0ecd13ae17482eb12ee11c45408ada88e30034007875e816f008417482ef0a92229c001805100420ba417580c51f6a00dc004847109d60bcc524800d0ef100260628021112a21444148775016e00243d440778e5601dc2cd4211938a08422a4c54707b913c60fe84f10a4513ae23884eb0296227c179889889d72174179885488e320d4179882c883b000c94142b58bea01dc2cc421180aa084417582e9066e0ad41b38020877f028466a42b585d20bac4f8421180aa0bac1748337056a08448a18ee1115620a40b2815d10ed084602a82eb05d20cdc059889511ae0ad413f854711ea271429882eb05d20cdc44a88b9047e0bbc23d82ed105205940ae841d0a4613bc27888ed10a2052c6908a4b0422349c6928a4d077e3aec86d441d905207dc10188750042))) (q (q (ReplayFast.packedGroup 6 0x167411b9137046615bc35181d3047a252c4508551110614ec14582b718b218040a485d70ea607147bd888303b6074a15ac2e7139e220a0c0c88d0ab6222209bc8eb0ab6239a097c3ef08d9032e09780cb026e0ad40c042ff82de2a9215ac3eb07e2052411b8c710806400c1e08c3500d6165c08b8688830304dc09782b50196052423e823705fe0c6c20183c100d64b3c2cb81810b8a0eec2ed838507a631d46378c5f23c631c2201c55b0abe234a1e0c9650aca233a17fc149046e31b417f83ef07a6234c6ec855b119e21fc65b9140826f04bc065813712a2052411b88c70aba0bfc4a58319063601ac075838b129207541cbc50511050bfe0a48c6d0452358209bc2b5025e032c09b8951057617fc0a0814908fa167411b88c70aba252c035859705fe1ecc07480e707260e5c4508f31086217121cbc025014e14c4103823f0aae031c2ee839704261a0c34e81db036a217c0f381e50f06005441b4397800211f413f828711be217c2df81b700960d421c9c0a70a62151c2a580bb129a22843f1823f0516184c87042ff92a215744a585630d3e0aec2ff847d019231c417f85470b8a10f436b42ff8292314434f8c7118be310c2478141126200942078c75034e130c42f86fd0e0a049c0db86b50c1e0c7493f83131f7231ac1c883c10c6108e60a48fa9170904de09782b5019625440a48237118e158c2ae80cf129631bc62f806b099e05dc2cb8c7516a2105c549412f856a032c63c80cf019604dc63c88c7025e336c8018df707da08e46f0412f81960ad409b8c7905fe231c1e980ed025e2ebc1c987cf01e6232c9678de107da10b46fb439380020a5c094827505ba0afc7b980e885ff231c1e9847d0b8e173445a92cf1bc20fb46fb9003076e336c07887cf01764b7216ad039192d0b3e21683ba856b032c40a880b029208dc3fc856501a631e211cc1491ada0c6c81c83851bd907b60a4823883031bc48ae88a6826f032c83140df85b61e92065c0cb0aea01ac2be814908fa08cc15e84570b99032e2ba806b0afa11f406581470b99032e2ba81810afa1564000859d0b7e0b3c15382db05be0b1403d80cb102a201428487f4819701ac0a480cb031a12b408640cb828202cc0f6895111d624bc4588843111a09fc12381df00be28bc9538f7b05b2193c3608633135604dc07680f101961fb43e092dd0252229c05d8033000e250c041878d002e037c4818685123907b60a085ff0be61d5416a850910da206c15a81ed03ca221c97b884485ab236c44d882f10f6077c95342cf8aea01ac3d2857c856b21c4953881a8493052498741818aea01ac2be847d0b8e051e15e87a48287137c270895c821b1ff403ccf9f0a12141c4b04049881610144984037800211f487b838c804b176c91d854f04ba060414d803703fa0b9c1e882c316a2115c01b923b030207f42ed854f04ba009414d82e707a21a8c160810d00920b0c268807909e61364298847f043606cc0538033008a0e5c0a1872d127e23fc49589191306259a086c1810bb6153c01b81fd09561482024c5db09a248ec0c0829b0a9e097401b81fd05ce01e40248249004a0f4416184f309b244ec0c6814708fe04340d94249a476060414d85db0a9e097401b81fd05ce00941e882c316a213cc26c84ad0b8606cc0a3810d905620bc4198827108600cc4c14079859a0afc2e3404980f205a42ed854f247609740c0829b006e13cc024800125ce0c5c010804f20b203840868985029200040c0803709e60bfc91d829b0bb6153c12e81fd05ce165426892510bee17642e38267080609243fd88b701921e9a124ca81149104360b48021103e11aa024c0251d6900de268802508fe176c26884f70a9e092401284712476060428a82d5092a0a6c12e84d90a620ad410d80a71ffa1144024803725d101260248d44806f1674086874f0e4600dc3bd8ef7124d00de2ce810d0e9e1c8c3a6863b072600dc0f682ce806f1f9c4a487871272050c1ca803687270a6c6a590591f6e04040ed82cf0f762524407824d0e210b3e1c98518821b44ac167810d126a11243ef4515892a176c26884f70536097426c85310d4e11fc10d8ebf014e00cc024804b0bf2171c228856d0e5a1f243b087db0a2a1f9a2b6c92b12ba1e24445851580ba1c9a238c45708c62d4216ac2b50492125401285db09a21364298859d08fe20bc41b8841106620f41c98037059e0b543a787230a31051e0a0814712dd114615f8fe88493176c91d854f04ba09242cc444f889e02844f48cd2889f279c61a4449820a352a124d23b0bb6153c12e818109a2112414d82e70bee171c5a88455049111260c082df0bb613442fa85c716a210d4934440395ba2b14554906514f502de22480b70a2900de201803687a704b41f2863901aa1e821cbc7ed0f9214243ed42cf8896175201bc601089615b2012d23b03020a6c2ed854f05d60ba41678025066e3cec01b83e504920b7c934424984ba0b9c35182c30c4103de0fe8520806f00dc2338450806f176c91d854f030200dc12e910c806f00942ed923b0a9e0604167829b0a6209d475982c316a200dc6a580c3056a15f43784037814e03da012c5db2476153c12e818105361364298859d24a200dc27981fd095a12ac17381b307a20b0c16086a3132a0afc5a8910d014e009407bc45501ed009605380251012) (ReplayFast.packedGroup 6 0xb740a481d105c206cc04a91c7007229ac59c8b2d038a18da24fc265043e032c28580c284cb033403580cb093e099229ec0cb08ce14f22b1c5db0aa114f603580cd08e20b9416e80cb029210b42ba84290bb608dc13283c1043e04ec0e8911108ca043497b84ef0e56145601c8b4a819b400c238806b0196094c12c8515085a10a41e085db01820f8405ac57b0ac602d43de879f0f5e14f42568c22816b0334467888f118614f405a8c2e8ac7252c49888a10a7a4c2c611453f863605240bc80dd019b033463c451988ce10b228ac4670195142e233842885031e4c41b8907050113ce3dd879709ba1efa270d00b09bf11f422d84670b9912b6985878f0f5d127e0a48467093b15d411b44718196119417082e501960b740a4847d08b6119c2e6827502760744236c51f0219114e0a488a1111e114606e8178886310c41a9444996924bfc58d4445834e0d74854442d85c20b7423e85c70b8a041c13a42b7856e1eb201dc2e303a500e601c803b10a510a623e81030202173220ac1710817069438f44039ca205321e0c4030782252a201c40312a2157446343d387a6256c24f88fc87a7127425088fa856f1ecc3d382b70f2d00ee01c803b0f8d0b4e5dd8bb506be2bf201cc039006a0b4a01cc76100721f5a169c03b0eed050e0a182d280774bac01d876887271da40058796867b05240ff801503150b663e387d3102d0b4e43384db10d10b3e3c187690ef61dcc15bc309102d0ad6154868e837b06f46f042ada1c2114c78b405d90de03543fa405b80b61fd402e876280b7017c02d876a828b05143c9428b80d6052425689a684fb208406a87ee848705246338c5b03862dc20dec3ed1bed05e60bc81bd1b020fb46c841bd87de0fc46be40dd845227e2065c1bd01ba032c0a4800108fa0b3c29f84630bea11642fc929704b601ec14587f9117e21bc02f824304fa0ab442883f1176d0ab681c8bbe85170a0406a90cb100909f6231827c850327e463c427d800217e412d886f00f625b212dc1490002074c0ea81f500e909160a4924084570f4c31c8790837b032c0a485f5046d05ce0a481bd02e605d45bc41bd82922e040b78b8e826707240a481c5170904c6099928081e7052402b81c903aa220a06ec80b0196037409885f70f4a231c06780f28267072c5c940f381ba032c09885f70f4a231c40580f311be0ab40a48c5f188631440e2888303a64bc40f981f503ee217c41b87831292069c0d1824102e21a82098c59d01e604cc4a580cb045616e40de88df129a0a149678149101631e462f8c5118da124407c8417055a167461a826f087a1a546378657099e476409841bd91be25341428149046e231c40580c90f6621fc8a08531014e0e4c49885570896386c2eb87e30ea203c49774133829208dc46380dd01e6032c12281bd0b7204ca0dec57f029208dc463894d04b622842a8853b0379096e4a6880b029208dc46380c90f6615fc46f8001017a096c498854f02121f8c29c80f119b109162bf80dd01e6237c40580cb000208ac2dc824504b6042428587e2848b25342bf82451141096e14e821b1e160872115c149046e04cc46340dd901603cc46f82ad02820b7417282e1047a01ac4a5822b0f66096c450825104b218e441b827d01ba0a0c14082850fc6217c4a681b3008a4bdc00e84b5067909f60a481df03a6220a06ec4150c060b647bd8f130c7e1cf400380dd067a029c24a821f0a62162a12dc22b0f6601ac4a5860305ca0b7440580f311be0ab40a4827f04b608dc1298559106e074c44181df1dbe125424e85211291096e103822b0f6601ac4a580f30196231c31c857b026616e44a682458aa2433a115c06b129603cc065814904aa096c463857b114204cc2dc894d0aa214ec63b81bd9ad608a4704413391be202c0a48001128a044407e8cdb186a08a465840f3819616ec4a6813301e60b4c31c87b3037a01ac12d822a837b04cc06585bb129a03cc16986390f6614c47b588a10a76252c2fa887e81e7102c099880b01960b0c2e0894501e616ec4a684450b3a09144a5806b0f4a231c31c82b30f6609f4450828b047e06f213ec001052641649034245881604cc40580cb058617044a280f30b762534222859d056e231c31c82b3048a1ecc21481bd04fa0a2c14888a120b21f8a0dec601028205242eb87470ea6193c7bd813503b6015c0de82b4885318040a0814904b6097c45088370516175c3a387530c9e3dec09a81df03ca015c441913110bd0ade2dd894d0c020b0c0a08149046e44dc11982530ab21a8c0e9823d04aa20dc45088830f660a2c15b81df0db2161a205c1331016032c16185c1128a03cc2dd894d088a05242ce9281081610a44a5842d118e44dc11982530d4608f412a8837114215443d9828b1a3a105439a442da502088c114857b1b4510a6000806b0f4a18e43d98cbd1b424504085840f9c3602ec2ab440ba50204cc06585bb129a0b4c46382290bea368a169c149046e44dc2b786a30457252c29d88a08267317c40580cb058617044a280f30b762534222859d0816103c4638531056604cc32c40f381da03cc13a82970fc504ce15984450b3a04cc32886530e921b9434585d70baa10a416991e30455103e0658c770b820eec638852902923144133853f18da13242498e40881717044a285bb129a111416181410292)) (q (ReplayFast.packedGroup 6 0x126a033c02b00cd129e2638a92893f0e044f24471899619c2218c97b150910b624284a6855b0a4415644298986480a20cc4c313810d0e2608342881310243f243958a5e16c21c3c4c91e7d0b4e2618f9c859f122c76942bb8a5615aa158c58d0a9e0a7c910429d836e07e47fa420b8f0226da0efc1a70cc219f40a681510332426c12381df04160aac34d41fb86ba069c7308e5308321ab435886790e0e198c0cc909b09d205340a882ab03be0a142eb82472021078e24592aa83bb11842be41d9814231d206fc0a118a1021691384b280bf02845b34035806a07ec02f8ec301be0a740428057059e10a40658d4d00b5032e0a481d880bf037c14e808500ae017c01a82cf01960524000847d08aa26d422f842d08522d44158851d026a3cd40ec805a826b071c19a85470971037e14e808500ae127c06540858196117416780cb0002021422f842904ca01ec066c2bf04b50216066803503f60b3c065800108fa115422f842d0852037c4da8b512056147c42287f500f621ec44682df03b6080c15d82750ed603b41ca81350caa185404280330daa04cc0ee41d9857e453a099c79d034a069c57e40cd80020b3c0dd829d00f6033402f80cb08fa115422f842d0852037c4da81d9021a032c22f803508aa2d4406f81fb0002147c16f918703c604cc3a0812a83b300d45a88001059e06ec03d81fb0daa0dc40ec82fd021a147c28e82df05ca080c25582750a3615520ecc3030a8e12e428e83d303b10a7622e80ca83bb2dec5cb8b9d25fa2bc2099c13303ba0a3c42982d306c60d945d9428f834a06b45ce405f80be00d4065845d08aa117c5a892250219017e0a481f300be074a11ec149057e4c520f2c84b0296223a0f1c2cf019600040f140df885a0a642144035885a037c172814905ba074c17080cb03f60b3c000847d0bd600d40f284fb0a42117403d834f095a025a0f2c14903a60b3c065800108ba01ec04a804703c711549038428806b0b3c06f82e502920b740e9800100e600d412980cb03c607ec22e805b0861037e01a8149226e00d406f82e7057a10a206fc0df0069078e065814908fa1ba412889710d4608742b9829f0b8d00d6065845d006907760a480cd15de07145784129834e3ef201ac2cf006a096c02fc2bf085100d60fd82cf000201ec09480ed00be07740f288450fea21ec437876b02820acc1ca81e7026a19543278615010a00d43e4823d03c621b4143823f145e3df211ec86f0fea1e6c5be80c9034a2d920f2c2cf051d078e14e926e83bb10a400082cf00f604a402f80ed04e211c411e806b03c60774937813103c90a3e000807b0261079600082cf00f62df40fd88450fea21bc0f288890f36180c0648fd303462d920f1c001059e01ec02f8b7d08e201ac02f812900020b3c03d81fb026221143fa886f03ca22240f182870c06097c7e9879a83bb0b3c0fd886d11361fdc44788471152050415981dd0c0633943278f7d051e22b42dd838688e3017c0948001059e01ec0fd8f6b1f6e07fc2184133829204ca218cb7d0262078c436405f825245cc00082cf00f6032c02d805f0262126c43d845f085a10a43db82990bd613642188fb7040601e2218c001059e01ec09880cb00b6117c446887b05ca01ac04a888900660e042ae925883cb07ec42281db03ca07a47db881b110e3cd40c48520825304a4214c0cb08fa11549454129886210a416781fb0196117c2168299021a000440c807b08e204a40288f35000201ec256c1b9093511c6000807b00a64a8c02d803915e510c6065845f085a043414c84ef0bd510a6000847d086107f615f810c80bf1fe445f805f10dd07ee0fe842903f6022c065847108ba127e22f82648937432c098887a88e34bdc21641fb83f6032c23e92f1057e0b3422a85cc83f710a40fd8097059e032c000845d00f511a65c381c517290f4e1e9849a82672dec0e28b78826304cc0984453898e39c2214c42d25ee032c22e82cf0292000403a81d5021a117c06541d9829207620b9c149000201d40ea805b02e610a4538817114e507f60db81fd09ea10b6065847d08aa248a0fec47d085a4bdc0fe92f91ff910b60db80cb08fa0f8c22e845f0219016e02d80cd10f510a60b98a7a85b3000497b84ef00a102c625680b10f990b5e233810c859f118406542c19bbe3c9469142b7813a3092079c8bf10de142446940cd8396072494040b1895a02c43cf40b58aaa02d2065c0cd01960524000847d08ca116c23384df06360d4c1dd85c505820a6413a810105ce04ec0ed82330afa03cc1e085970166151c2ed8453018e450413280eb04064bdc1818893009a0dc416c82cf056e00e416b426582920742079c14901e607460ea810c81e7000410192f7009a03cc01c84ef06e903ce0a48b2d26322d62066c0cb0292000416e82e500d6033412a857b04ca400c238846508ce04ec18d9173085a10a41e081d118f211a4086851f25ee13bc24f9185012e00e45a98aff16720fb4079449f8002005c026851488e3099406680cb00d6097c25c82e505ba0524232846702760744140c521021903860708765107e1e4a066c0cd04cb0b8427080ca819b11c406580cd0bb61462066c53d019a400c03582e505ba032c0a4826504a2087c2bd849f017e0f74232846702760bf418d842d07820744140850b20d64bdc086450b85ca) (ReplayFast.packedGroup 6 0x23843b1838b0262075444242578282375c989825686833344185c0a118dd050605490bd0f7a00d4110843f04ae1f3401a843f0f7a095c3e083f3092602a41bc835b19a60e3c73940a98f7a0d6c01a82210dba02a421f825707e61f040a08493124a0dec3e68a3f147a334c1c7870108f239e473b86d10d720d7c18583a522890c2e18486cf0765095e01a843f04423344185858b11c105063de8035044205241f987c111c21d8c18d83ff207208dc46582290dad02a63de8035044202a40a08257068223842129313199d0fce3de8035044205246588c0f25010d0601a93130ec5095e01a82210292358c6eb830b224e31bc11b8ded045222d20a0c0a90dba0eec1f283b9077a095c0a0892506fa0c2e3de8cd104da36620a0c7bd06b616bc0a0849308f2182c35c8313068203fc668425781520ee41de86dd0f7a0d6c01a822111b6238412b830a86b713342658d988617050424987bd0dfe182c33c834119a2390c6cc4257806a088447083bb0f7a16a422f88ea82831ef40a48d63084a32c2054c3a10dba02a43de80350442052420b845908b6115498990a3077a05046688d631b32375c24984cd04da236c46f8309207e2354293852b066e37ac90f8dec82830ef436e87bd006a08840a484cb0282254446f85ab0ec6168c8ab894d04ae0d6c90f85470f7e08dc1e042578f7a36741368cd482831ef426583bd0dba02a401a82210002095c2ac857500d60c2c040833707ea167c300855b0fe623540a08309080a0fcc36f90db1cc1167e01a822111d223fc184876286171ef426586dd006a088490f835b07ea167c47489670ec616ac185459f806a08843de83f50dba132c0a4847d0ab623ac2cf830b1b2e35846ef85d11cc237741aa86ea8ab71ef401a87630b4a0c2a1fac8db125e168c495435b806a052400085e705b60b8c0e9835780f6126a12bc3bd0f7a00d411087bf06ae236c49785a30aca156c49588bf1252095c4bf43578f7a14ac26586dd02920c2c5288ccf1ac2294c2488e77207e02841ab835b07e90c2e1858309207d1efe0a490391ad91b7605487bd006a088436e8ccd1b92365446d8c0f087e4c4c80f46d78dae31c22a2d01d1ac9035e01a8ef281531ef401a82210152035c2a287bf0f961f3660780a51b351f2e3e38cd28f930fb461a47c7814630d23e0c41f084a334a3dfc7bd214a448c1dd87bf043e1f043e388a30b5a117c45847c78f7e1ef401a8221041a36846078cd88f831ef401a822111c22244212820d19b115163de8035044233446cc826d11c2162c85291231836087c3e08dea81af02a43de8035044210fc22c845b08aa4294851931309c60ef410f854501ae33446cc8c1b25e637aa3e0c20d1121151610f803504421d8c160889081af035c65e809d1815035e3de84cb043e00d4110814901ae09b413c8cb119b2124c293820d0df622c437c854481af087c00087f311be224406880d6815300d465087c1087e429405447c18f7a00d41108ca11a26303c69247bf8f7a00d41108beb181e302a3dec0350f7733740508c7a8f5f367c703826d19ad1eb60d286088f4f15d48ed857c8f3f10a47438fae8f3b134c27e479795822b940b88ab48f2310ac1dc478f88720eec22e90fc8f1b134c94f478b8f16072c0e48d548f172e2c0e28b968f131d740e58b988f0f00ac817477b88560d2c1dd477387f2276a14fc29f0b320b8412e90cc853f155414f854e8ed32f2c2e88bc68ecb2f2c2f78bc88ec7365c667826d1bc50a7e14f85e88ec31d845ad81a51a8d1d860d586e916411d6673e90f28eab05240c74753834e18223a8c4d300620e141a7474f806a48ca1a5c45508ba0d2a3a6c31d21291b6e36d81188e970d54238474987aa00922ecc6cb0bb11bd61fe86f5224d1d1e24591810706411239ed1150a223b0239ac46703b90cc619881908e4f2b6425f8ad28e47028c63146a78faa1f4435381751aed1c460518c3e8e17028463846d586ca1b52376c3650dc91ba60d681a7166d1b9674182f68dbb36541368ccc8db3027c61046d59d364522360cc710142334a353c16f0fa11a8e567869b81462a62347cc51014232c2099c13315e20a3c5bd468b9b9602946664689834a198c7c84685a44226ec92846718cfa19d431286af1cfa00fc17b800d0299195e24684c721110d0e1ae8e6d068519560b88f488ca7130c0d38f1c8ca32c2c3ac8b0e8c9f14ac26587048c7f05c424381c30ccd18ee26486668c6f2c240508b168c630f9434f46218a4e133437d461589023d32309c4c11ca60d747ca46038a7a0eea2ffc3831eba0e1a2fcc03122c117de27191230beb0f9420b91d88be70c947b345eb9f16266a2f2c35f23e6295a2eec493234917663588ff087370afc1cd43f5861210141fa45d5805a01ea2e3cbcf1c420dfc71745c58a56490a2e1c02924e117061768f008b7f0e040e48e988b7706ac25645b986fa3d8a2d8c46708b204422cac4d51e55006600c85e4844f089c031458b8b1637e42128de48b1710842118dee8b0f14a42978e0a8ae705a4939456f834e13aa2b6c38109d515ae0e58f5488d311a40e4927c8a7b116490f451b8396478228ccb25165d145625580088a1707c40fa918e8a130bf44d644e187ae0c0a17ac32305ea402494444df82ea053a259c2df144512b62618cba89071494241449b871a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c13e425f8782159411f88428413052463381c518b5079e22e81e708c625420f3c03708ba00d42f6857d08ae079c1e0806b01d611941538949263a0e5a0f3c03708ba079c41b84570bda15f446380350292000412f8209054e11941d2931d10160cb4441878300e6055c02c8b9084bf251403c80350002043c971929311420a5414c885f129a052c2d08d4e83cf115c01b845d0bda15f40f3823f07820824121c01b1d5d08fe0359222841325142f6857d006a082446f85ad1c1908262f6857d00f200d40a48101069e4c746338c5b038a220a0f3c07900020126232810a806f082415383d325f6118c22e85230afa00dc12f833d02d20c6403c80350002039c22b8465217a042c98e8e1b017601cc02481e7047e1dbc46587f910de230c02c83a30ec908fe0a481790aca2d2c0de8c67081631320f3c14902f2234c40a888d01ba0354121404991ee1e0c4638951126222844a2885f10160e74024823f0882079c95b43d3806e082412f807901ce115c232928e84f3230c70887ce8413148c1e9820904f10f4e01b80351c36115c97182a68413118c22e857d006e0c6403c81490002229c8a086f110fe008405384b70a62045c0c8901708ae1194153928f0216025497c80bb07120dcc1e9840902f2037445b88d3118622ec10487f8881323dc4a889311016082448743d382920b540c0839325022cb40d28d10872740e46f6427988c611742be8037078209e4126c24d01d109e625c803700f200d4000847d0042115c23282a702160e9414b80e704ee02ec08f82df0606155404a92f90bce0e241b9852109ba13ec1e98e38828f37cc036c0a318e900de23182a7028e0524036824d04f207fc0c590bd08ba0c641bc8079006a000423e857d08ae1194085834f052e00dc83f838925f604ac16a83c10516165c0c8837309f63ccc26e8c8d193a32647248c9485ab052416a403788ba119422b800100f2042c13c806d06324724023803685ab0b5462d4279849a01b401a801f0a063b42005c01f000207ac08e800b04f2007c08e8409072606549408d9b1b46214462f44099206141447d424d874a0a9a037c34f18f101b6291845d0a321564036834f00de015c01183190292156c1268423217a003c0bc80dd18f1003e41b87b3001e23da126c34f02922a543928149152a2a5c03c80ed023a208443788c70ff209340e08f2f0811156628c802308ba03842ac813b00f1156e231857c8a33008c28c80e108ba148c2328559869e2a62291c147054d146601a80970a070b7c1718277054f01e4000845708ca0442143c25f067a00d423e84fb1e66155c8a18495030e0b9c15384dd168e347c45d88972206245c3bb823f050e1a8226ec47d09f6050c94d400b90e61e6c005876a884723743d0411d82920472202c14918a22aec06c8c00828f0e940a343f386be2d1a1d2c035156d0d6e12f92ec86a7000403d82c504b50d3e31c822b0f6509e63d188d500161dc212bc1490f110606000885f109603543f84141829202dc5478a8b17e22a2206bd317117d01e603c813100f206ec06b800117cd03c665e80c78142317a03cc0d708aa01e2054ccdb014231e203cc0d708ae00d4110807904ae23ac06b80c7259e02a4000847d069e236c0788141066e12ac28188e482830dac1b481b7109a050468985831a55050609b8d9f035a2cba09bc1a725e903c603c80350442236c05488df01ae4b3c46a8309199e02942158dd8818f035c22c8035044201e446f80d701521ef42ba813719b6368c83e86770cfa39143578457029235b469788df000211f41a7831b11b60d546f0830920f2414c46a82f702de37fc6e98ad705fa071a03cc7bd0292095c1a983a500f2031c2ba823707820d6a063c001015211f41a7831b0f7a00d407881f70302050400484ef0bc63ccc2c680c682830c6c01a822102820fd20c0c4ab066e0da42914141806a1d8c0a085a30b3e25320a0c9510612240a078c0d7000202a423e834f08b610ac18d87bd006a05240ea825b00ea0b6c162868713c215f406384f90f5e03c42d1896109ba21aa078c149129a23443f5881102f203740788cda818f01ac3de80b312fe031c8a080b104f2302a03cc03506a60e9418d876304ae1ef443d888d028206042d1888b0a2a01e21d2c45701ad06061a9888304ae1ef42ba818106b7336c1368da286a7115406b425788b2035a0a0c87b11060c2443940d78f7a00d4110835311c2035c13680a906b60e9412b89450282366c1a8c3ed18bd035e01a822106a6238406b80a908fa00041a887bd197a1014431909912ae168c94b895886a700d411087bd01520d6c1d28257028211f4000835106aa0d4c0a483f30a32133446f85590376118c47585a90b4223a484c884d0846334c6508cb1074606940d384930c162c5c66b836f1999108e2668149084641f46b2867909261bfa2acc519015205041f987bd006a08840a488710ab2108c0e28d648ab3146401a822106b6237c0548141074a095c3e48cd28a3302a40a083f308fa00041a887bd01ae16b42d38405252e00d44b3909910d5101601a81a5034e14641b687ae87e71ef465e84231b350e9623e800123b90d6e23e8001136a02a212bc0a902821ef401a8221199e1d8c6ec842311c10506000847d217502a6054845704ae05043de80350442052422e83bb0f82) (ReplayFast.packedGroup 6 0x24e0498099029208dc05ac46108ce15d204cc09308b60262059c8a10a76382204cc093013201e409e8467163a017405c4099812602dc004855108ce118458e83bb078202e41f080b4812701e401a80010126042c088931d052e09dc16182bd0aee026401b800100f602ca05bc079017602dc081809388aa116404940b781e601e405b800108ce0442079c079016e000408880f308c215d2079c0b70173052411b80790002044423080b8816f01e405d811f024200dc01a80010202041413b931d05be0b0c15e807b0aee025402d80b704722eba05dc079006a030400a805d25c60b0c09e84550125005603c80012505002e63c80a31bed0026004800b08ce116400a400981e6002405d8461078215dc04c4113813e3092079c0bb00120524230849c8177002c00a800908aa15d483180b98782026200ac079006a00040858111054a09da005c0090016005405d80b8812705242ba8237012502ee03c800108b20b0c08840b985be0b7403c8149000202e415e811108aa127205cc03700f2000458e809308aa04441cd807b013202ce09880b2816f00dc07940b3911a22242ae886e813305040a483931ad9024e58e8141069e0f0416a4015827a01e2005c079027a0b7400480e7002a050416f82dd006e01e400080bb260e0424085839b001500560a0803505b6179c16e803700f200042aa929d017212cc983810b0017115418d849a801302cc0f58547002a002445380c480130054004803503ce17a40f58547006e01e4000800b08b6118409e831b04ee0ce4087830506de04aa005c0b303d6151c0f380350bd20024005851500d600dc03c8001013209dc17381090256096c8bc8093040902660048515006e052416f822b013207fc0e84099802a002428a803503ce17a401b8079012e02640499306802b002403580150b3202cc0f5854703ce00d42f4800b0282145403c8001066604d405b80c5003a07940c082df0366024c0588112830301e401a800104ee0b9c0c0810883cb01e401a800108b604f413b82e7021e0606047812a816f050401b803508fa06041b981b307c60b7c00dc5fd0219005605981eb0a8e079c01a85e90012002c28a806b006e05243db858d06763bfc19b84f506de005400b81ff03aa081417385fb0219005601b8079006a0004062801d02564c1c04a82df04ee4a0a005c06b006e01e401a8149000208fc12484b1031a1edc00d833705be3bfc062836f04ee04ac9414009806a079c2f481eb0a8e02cc0358079029211f4181800b028200542c6800903ca06340fc84fb016e0dca0f2c141060611f40c0837309f63514325418180f202de3ab9140802b002c0f58547214600dc18b803503ce17a429880b300d601e40a486f1016e005401084b704064bdc27782e7027a08ac11a92a3260e0d4c09580a7080210240bc818101ba035c46981e50bde35020c0c14902f210040a082d52072060469f8dbb034a2d620f2c1e5104108d60a08037062e052493981d5093508ae03c800104550056378806b006e01e40a48001002a0a2c0c381ff05ce0754086822b858616c20d9c47d036642d20a0c03700f2000423e926a816f229c005403986fa41b2005c037062e00d40f385e903d6151c059806b00f2031401c812b016e0504851800b008e024c145820300460b9c04b813d06a610041a7846b0412003c29f8422841300dc18b811d01ae2a6a005c037062e00d42f48149003e0b640ff84b7133a3b4498482df04ee08d42fe84010015050647980b7816607ac2a380c503ce00e40958037006a17a403580790b1a09143aa8009012607fc0a080b722f107fe01b8079000204ec03a4141806e1d5403c814903aa081417380b7827a17ec0b98a08812711f4023804509f500e605981eb0a8e03141818037062e01ac03c8149016200e42c682450eaa002405b9307028220bc3c987c310662074413883d01c20e44209844d0512181404980330e7d00e605981eb0a8e02c40628037062e00d40f385e900d601e40008599260e00e4011801f030e02541739037027a044e084810b04ce105c22a8149046e0d3c373403980f200dc05981eb0a8e02c4983806b0b320314181803503ce17a4000847d00723b440ff828b26120b7c76584fb04ee0dcc219810e8073000425b8f3525ee13bc02780390225079e03c800103cd07ae03c80350002179c0f3c2a505324a0a089c0e114c1041e96f811080df0b7c171827680bb00d402cc29304ed00de291845d0ab601640f3803708ba00d400084630782115c23290bd054e01ac98e806f07de08ac02e80e9002e01cc12b406f806e118c22e8059078201ac07582a708ca00d422b931d0486079c0f582a708ca00d422b931d217a05242b2888d12b2055c0bc8c5d18aa0e141c5841f0f15016622e846500de0a9c01a800108ca01e422b810b052e09dc16f83a5263a01640f380e71c364a3c97c810700ba31e2083c24303ce11740a4820902ae03540c08d1102961fda02cc1e7006e01e401a8001020e115c23290bd054e097c465810b263a1fe41d28017022621bc039876f04f201641d18bc8820f093412f40b580f200d4083810125c6030c05a425f88ba00d422b8465054e0d3c98e820910dd090e01b845d0486208411f8463078231e423282a7069e0e9400d80e8848711940f3803708ba118c12f8c79069e)) (q (ReplayFast.packedGroup 6 0x40c7ea4105820a32c43e38ccd19a2328409881408287130466b4141997a333c2228cd6826300049198cd2820b1f1c66d8ccd020a04346508cb119a233546698cd7186a08a408187388257124466a8cd7186a05c42608aae821f2dd472a8b16820b3344082810f025632e4671813119fd04d626081de826300041e1852905d612348ac8eb519f904ae087810519a23334086812b07863362095c4c70a5a122437d8e5b1ca6335a087ccdb020a33440878ccc82431ccc61d410f821a335c087811d8a4a3362087c4c70912264c23c8e5b0d923fc4669410d80020bac75a410580020bac2ce8cd10a6211fc00d84bb020a04345228a471956332465c8ce319fa069c0fd835d1f7a3a141d38610821b14b465e817719ad0416668925f020904260b78f48820b3334175801b19ae32c46508cd3197a2a940b78cdf02073a542ec4101995e08a461940f38916474c8c040eb8e0a40fc33183bd01cb053c103922081c30fac4d140dd8b1a2f4c25c82531639035e1c181cb11dd03361708eb0819700044ec40bd800211fa05dc6a9233d02ce24585fe8163490c0e29116813314cc254409580023b32049c00105da494a046c1632056447a03dc1cb13dd01e624283230dc501ae1c08fc280bb00042e0405b839643c201bc4c106ba1bd201ac4c31f7d006e0008eb4802f0f94271401597d2026c618400fa33a007a004c3b507bd00160028001802a05240ea8141006e000418d80150935000600780790002118422a8111074a03a4004805b0606005c03c800f08c2000422a8111074a042c14b905900363b640a081490042063401a8b1d227e3cb494792f906e60a1a02dc00f08aa118403c80010222042c1d28e10806b00dc00483171309005e007801508aa118403c800102220e9400d8095251e039a004c009001e01e4230800108aa044400d835b074a042c01b845f006a4c7470880e9065a0ee420092150501002603c800f08c2000422a8111074a042c14b9059006e117c01a931d00363b640048b1d1c22155c0819142802b00dc03c80350002005423084550baa4c740884015801e00dc03c8015027607fc00b902300f203a407283a50b850056007800900f20004066805b00d6005409d811108b2017443f840f2281017601b80790baa0524942857c80b7003c0a4805b0af615d412a921880b7033402e90630782016a02ec079000216c202dc00900b6003c02e894b00f602f42a789310a72382203dc94b0aa202ca02ec079019a00dc18d8001028204ec16a8111085e06f202dc037063624ac4a688ff11a2258c184855f1bc1003e03d80cd00b600dc049800f051601ec11e80b080b701ec049800f006e0a2c11e803504ee0a5c16b803700f2000408584590219006e01a806e801f006c011803700f6024c035805b03da166425b800f01963cd4070811d117e1bbc3b7400f80f6024c035805b03da050400d8023006e0c5c03c8035029204ec2ea931d08aa10bc1a7820905aa003c228842280b701ec066809300d602ec00d802300f600dc02e80cb1e6a038402d8a7480bb024c03580bb01e6050400d802300f6002401a800108fa12dc2cd808d04ee01741718297052a155c04b80c1009a13e41ba8e12811b006c011807b006e0b7c15e809702e6051200dc07b012600dc01a8149011a035c25580cd003616340ea8099052e09dc058c2c302190266049806b00f63dac08080c11846026405840cd806e01e409d80cd0ba9006e049807b011a035c2558037006a052406e8277139e006a06ec07b006e037206bc06b006e1ffc2cc408d812601ec0358009006e007406b85990b361edc19b808d01d60b7c16182bf050103ae01a800104ee01741718297052a155c04a82fd00a50236049806b01ae166405d807b006e01e40a4808c81af01ec01b807902920cd406b813b011b1754046932081af024c255814100f600dc01a80d704ee037616181fc81af0024000847d05c60a5c14a809509f2269203dc09300d601e4000807b0222035c09d846701761664075802309560372075c09300f6035c03580790002044405d8599027604f408784b1030e007c17381230129035e03d809300d6035c1458ed103e600dc000807905ae044206bc079000201ec0888037012601ac01a813d0276119c23080bb0f4a0c6c06e80eb1e6a038408e88d3119622d406b85ad15c1037601b826480f7116c01b800101ba096c03d84550636050424d41038956043206ec079012611540008109006e0c6c035800908fa0b6c16f810300ea175415082c5059a15f41a78141085e165c2cc82d5024204141ed812b008e022c27e851f18ea13cc0a1890f117603742024105801201e401a847d07be170c08241218282024c0358009006e01e401a847d0aae086c8c49023038e04161b984fd11b2147c0a18651192a0d7c641410388b2115401b831b0292075416f800100f20424004803708fa040c02d8d43012a011c27e846c820701e421982df006e024c0048035021a0a2c29084ab004644440708a7d14ee29e41be83f48203024c03585310b2e02ec03c80370f6e050401a80010202044498e83568203024c298806b0b2e02ec01b87b702820524000845508b215f411982c506ad02ee05d807881e729bc03c40bb827a1e9439a40b988aa02de22c857c813301ac04c87ab07c1026603c842f07c1) (ReplayFast.packedGroup 6 0x337409a8b7503670dfc2458f6f0f6104d602b82ef09160df4836810e8027059c6668013026a05140ca8cd519a2335c1ae903506fa33420cac2ef259905164ef8cce826b328466882ef0036167466b8cbd028a28fc51e813519b1059e6698cdb199a059c1259313241a06546688cf108f21ae40d98cd48497092c66d409982ea1984386809909bd092e3a78167002633446508ccd0542335c1ae8cd5186a333c1f885888367333c5918c34832b123c8f5416799a20a9416a816719ee340c67c84cb19d2123c0d94167999a0b541528ca10026336c6688cf102ce33740ca8ccf091e193c331860f1f1e335a0f5c6630c1e3e3a0cac52b197e123c59986fd0d721c5c16c416782ce33420c0c3250ded059e0c084d919e207ac2958495091217bc2e286fd0e02198c397874505f206ec0b38163044605a415d8567029e053420381950b6e16cc20d824a85f31c641be8cce83d732fc59986b903d50b66247837d1f1246940dd90b9154506066788cef091e30fc1f885b90d6a129c04d86fd082e2fbc791818085ab334c16a8cda85af061493142d5854a33449068cf109121bf438b8cbd1072122466e8f4716e90a961528ca119a63334668874f002632f466b8ccf06ba0b361be9147054f1b2416942a599423334009913d19a20a8665e91fd19ad0a6611182ba852f46fc33d85b48517122c1be866e850f122c0fdc37d0c19004e0098cb0806f0f5c0fd8ea4802b1adc1de86c71e19004e3e38cd3002a004c1439235006d0a1e1fd877f08b21e9a0a4c4c702910a061be8a430d7d00563e3801484cb183c8df41d185d202f43a083db056213b4928412186fa4b22082c529204d005624680370026005466940dda4be0cbc06e4015802a041466890a519e248d4090815b0df639f437c8beb041a41440b4816f154a0cd40e386430971005600a8ca6820b33440f381d104ca041413ed0a504f32fac0a1c09b186904160a18cc119ea041467442658286497c4ee8aa7198233d40b781a7038a3f420e8c1e70286329c64f8ca913ba071465181d106fa19dc3628f711d0a0d54685830121de1c7201bc7c7006d097e20f84790d5e1b4c7b38e730612410201bc037199905f666c815b8a4e3372098c17102b500de01b8013194204c412f8cd104ca09e40be8cce84f305c465f815b86460df4834815b0805099667d8cc302be33aa12fc9df19a504c600980370262334465e8ccf02be3372098c26508ea334c1fe912704be4b5c1db8279062a0ef422c831d05f215f43558223026109966688cf104ca334a13ccccb0a4e331a132c3fd076e4b5c1de8315063a123481f425f87fa14f4893425b87560be201bc7c7006d0006000859484af00047ac424d80023b92124c0011b250916000904e84870004788423f8002485a11ec0011ca908e60009000846b00047ff422b80023d82104c0011e5508160008e9083ff00047c34145834e05120e8c1c506fa02c20bec37d038a056c8e64149834e45c47238e84806f00dc669413586ba04d435786c91ca60bdc84f8f8307920f2c1c88c4a806f00049198ca1006e335c6688ccd06ba32f40d390a9199d00de0098149199a00dc6684149800248cc66b414586ba130434283bd0c263bc42e7820721d5042600082ef08fe0f6479185bd24a104160e2837d042219dc058c4930e2e3d5a009ccb119b602c40828cd11942004c0be8cf10212124429686fd1c8a30e40b887791869042666884910e2205145528149021105f6668871113d212441ed874b060905163a58f08802732840588105002605f46688cf103020512084c18109223374265810882fb334c91a8104802707446698cd1002605f419a8aa482fb33742658491241a1c04384864f0cc613840be81c7077a33645f5820d20a2150c0b4925680271244003816f02fa13841eb831d19ba193c30f8663002649840a741d199a600041ea8f2b038e12ec552920d03a105f666e8aa5092205bc66c864f0cc641445f5412b899611e4364817d1f0504761978772820343d477a8f1e802b429400a40b199b602c46508cd1020214b409581e7020904060588ca1020a334408081e7023a04aa080c0b1194204141748cd10036335c91a8cf302e20402058ccdb020a32843e380b119a5040666081c519be391c10840b199a20404058811d0002334491984c707aa071c66b81ff034e3f0455241ff87aa32fc0fec3b903f70edc0f6c41707ca129a058c0012466131c24886fd0d6a02c40bb8cbf03d716e461940b18922131c37e86b519da33147f5837d038a02c42b2865682030004852923324be04042928fcd07aa04865f6809b187904062638491024205dc08081091545079e000903a82fb069c0be902883cb132c24783eb16661b4c09383b305e611c20efc37d1c910746248816f0cce071465e4105820a336a0afc493099607141be81bd02be16ac2d7850f1e6e459a0afc37d038a124c265815f033616a489241bd838a132c7258e730b5a195a0a2c149028a33520d9c6fd0d6a16e461b410f8002043a0b9c2070c390416082817319610606292852b1a0105ce6688173199e32f466e81c506fa1c620b9c14900024834175847f0976124437e8e451c7e32f20a4c22918690516248865482830d7c7f941319c8a38fa058c49119da0df405881c51f0a3d0c33485611e9d04860908cc48207))) (q (q (ReplayFast.packedGroup 6 0x10ec5c9916f07ca05c487681c5033e036c1fe8ba3219623ba06dc3e5090e28bc516859d175e2fe45d685250906160415a8338819f1344761864706aa144479c408181b601ac11f8423002603ac067848702e213440aa81d5098e072c82991cd0cce19ac3328669033a1b2473e86791ea6053c08282af0336099c159811d0a6e4144299846b0b96020496583191d7a3072040d0cb071a27245018a0504c20202159d1091fee3b0a157cd9b259611b46cb41058396414c3348f530cf2199473e8487098e05c433384d1020a0c040cd826707a2047429290511bee2d2c8b18c24823b37d421d8381236904367fd9108820b366c6d1843b200614945fc8da0819f37c46ce81c320060f9421d8381020a4b2c6ed8c7322723fac0678eaa820b37fc5fc8dfd0a4a1ccc63940eb81b6040c2438171098e072c333905301d619aa081c06b0203028c63940db80d608fc2118013174a379c2058d9901b619ac1808de50d722d0480183e507f2375c8b292890e9a372206ec09b1835036e6f38171081636643358665255a0c043578e7d033a2d0404f814f1836081c835875706aa0dbc1de82fb1b9102c61bf84930b3a37cc6cf90030386133c1f289d123b2399c7a186b7088618ac03280cf056501ae08684df047e108c009806b060e432c05840d3a2ea2e9a058c0b117262eac0e281a7232a0e9c1aa835d14ea3c245d040b1892612542ce81cb016203740808357034e465433b80db08a60d8435a8e8f13a2019406982b2820316746f9900307ca0abc4e840dd898e124c6cf8d9b200611b41f2816f1cce2b0c1aa835d1e123652058c1cb098e124c05886c50dfa0ec44f1406b821a137c0358ba317262eac0e281a7042219d473e835924be29d2035c4df098e043411f84230026072c03580dd02024b2c0828d9a820337748658d97232a0c5c1aa835d1e12371a06ec1cb098e03740808103023a041692f848d0609040e0818357034e19d43078e7d06b2041456785d9159104161ab867d05d606e41028379240226fc59e41039be6381463a87330136149461086191c0504066cd8d9f1b4604746ca810318bd03766ee8d971bc2128c636406b847e01ac08080dd0a2204146cf848d0a360d541ae8c451b29037606e8105891a01b41ab80350cfa03ae1d8846e81bb123406e8da10a52101c92f8ac281bb367c1c0848d098e0554890911f01ba0c740b48d9506860ec40754101839637748658d97034e123481383b108a501ae0e584c709f20cbc03585110a1a497c0808e051c1212340824101892214b48f18fbb15a501ae197806b0202106a197c5050a22143420d832f0322140c089450d8396131c0aa8d5d1b460e04286852d210d1416263806b08360cbc87a819102d2140c702848d0ea5140e8f186d88837106c7028dd3034e290220dd1e300d901ae0aa8d5d1b3e368c296841b00d605a487a8d9489f337746cb91e31bc1043626f823f021913b672f9146821b13b4086838d2196134405e815503aa2e4c0e2887c89db13440aa84ed060e0dfc1c680bd0396075443e44ed89a2055427681c303aa02f4065838d219621f2279c19d06aa3d4c39e44ef8a224452276c4d10196365a271ce89042113861c0887c89bf08fc211801309ba10ec80183e51b322e942ce81c309be375c24984e11bd20d5c33b86b521a20c4a270cdd7174a125426c90cb055e0c4a26fc74f224e37a46378ded0947128c7ed44dd847e130624e8de4855f1adc31586791ea60e0c26483871e824454031850f055e068c77b869304dd128e7238356893b028c637449b813e306a1a4c37d069111fe1f2900722d90056192837d098e0052211c42300bd11f674685dc88df1b244f1445189821142236d04301ae19ac1f286c9077611ae20b89e288a30d74222ce6707ca1d6a220c35f22f9108e11f830b018e0e0407f441b8396131c33344138d6e19e47a0440f8a5a14a470440ff838603fc747806501f203ec74c40ff899e19dc36280ff1d39102e6f391f11b3110261c181cb01610e960e1866b0cfa0e9207fc0ff22cd101e0e584c71f7510160aa816f0f2d100e1ee80c487eb028462143179bba2b2c0d3831687df130c38243e3813e028c5ec43e185da00121e9c0a318bd0f260b7833d891a0cf21e0c1c50992123472543b3864a19121d3c16f0cfe0d621d2d053085237ea1d1c2ed04790e761c1856a873702745b04397814231aa1c9c49307063d744c64035834e00d21c8c0a115310e2e5e191cf15f10e16052870a86e70ef41dc435b870a11ba1abc1c308510d4e2438171069f130c3a9434b897a1c1219ec1c50c750ce60e28614865b05c418dc4c31f010c666f88b43174e0c046cd431782de1c7a18ac09d01422f62184c437077613541b4834a860b37cc567816f0ea50c0e0508c6c8603069495642fd87b60092090c4c702410be61b18f8285b3133c0fd41fd86fa07f20f6c4e303da448a16acf2303da045a15dc35f034a42a2159c2b30cb107f672e83bd03f90a960d28fbc85430c9400a427d864e47d213cc38f19a5092e1ed8191060a0c7482f40138f8e334c13e8012839b122c1be900c8367122c88041a18d964a620b3c1cd094501ae244806a80271f1c66980131999056e29381b2802b3bec00a830e826b122c0d040138026059c09a815b19b209e40a2c3fb022d04d6668814519e2) (ReplayFast.packedGroup 6 0x5c690832300f602f42698d2a882b0de4790433388720ee401889b306650fe604d8c48802f34a411f80171a560fd626983690ef5005e0e583830a260e7439880170b010f161fa8ca0870f19e4721433387120d32096c12d00c108462ff8210862f278c1c081c924da0e1a105c511204906e624383f882b3069434482d306ca1ac438a862509d2010417d83c50559041600d93130981006e7f285d50026082c1758205020a13cc00d81590b1e3dfc0dc837906be451c3618e7b0666069418b803f02d246da0acc1b906f2348459e806b034a375420f81c508a5006e267810505d6081427c853f06be0564694848708e234c420a801b1a560ec41d58e62882b0d7c51d415986be133c03584151c0211c47e281588a7f133c175820516362d140358b4d0a5e18fc3068af289f337346908b3d090e473c0358e7d17a23752279c20b0baa004c1e9810585d608149898dcb1a4e2d0c6cd84151be206e41bc810484173f942ea80130c1a082a16bc35f099e13e2105c5e505d6175400982050a8e082c6af8b851a0e16c4594420b84160b5c2f884f30aa217245be91a323fa14fa2e4cf7f0b630d7c3094551899e3e342e484811a5113ce1758b1b15e617bc1c091fd0cde2d1c9668b4c8417497c2ee85e30416172429685fd0b61082e2ee84cf16362bcc5a58b45070247f4296866f0aa2082c81e86ff09e62d322f1c4cf2626348459e85e30bd517be2408b448aa3131c2a88b468bcb0f4c2a3d3131aca372c2ea931319a60bac2a382051685151e989835f0c2a2e9c2f78df10902131c2a391f90bc918561af93131a4e366c309c1a5223505664cd8159062d184610280128b930d7c2678479207a1abc1bc85c9218915c60d2820a833306940cc42d7a2ba496c2b882d68c1b00b404a45eb8e0a196c30785ea8c0b346c0358dc48bff1b2475b45bb8a2616ea2fed31305d6006c5cd45b18b6234ba2f7c333030a49cc86445e5a62617945cd45ed838641f22f2d3131a4e4c4c0358d65262644f46f991fd1b35103e20792108bc7469c6e545dd891212046ff45d5814a4c4c38545c19fba31022dec09d002516de6b58b2918023b8c68345b5882e4a622d9c4c70b4916c68fe8e048b5b14946d045a9897a242a2d3c52b1bdd169626492368b470c54009459f8a4a37aa2cdc26d070d032e26980ca8b3308145a042b5856a306a2cbc06b18851656114852b1d01162670085271bf9160e6d085271b49160669685271a6115ee0e4879e8adb069c2b6456b839218a22b3c0a118ed07660ec8cd68acb2fcc04d8c428abf308404d8c748abb44f45a3455b862a2faa2accc6b014233322abcc770136308a1f9c3f3182d15461af85478df6396c73a8fa305ed150e85284de8a7f44f45d5414182822bca24cc4990a4e149470644999c1214ac70544979c0e149c7014011892e12640084211834e198433e814d1f1608420f2c52d03c906f624681bc882307bc20841218916048229dc3690f1914e601492788a170b8c28544b385ba12ca299c59d2439123e2479020828702740a14523814a1f1a28dc3690f3914662688646845b132c1164501897e140228acc4f01362ffa212c42504da16da286cb6701362d82282cc7901363092281cc7b0136309a27cc3171f8a17aa26fcc5101363002167c323059d13767369146894708d4009449b847a2cc2241c23f08fb08d4236c0a1002511ae11e8b0888471abc394441b847a2cfa205c09d183d101e1098a37146a3b1a12dc6ab04b61bf21fcc1710cb50ace0c4916881d706a46ec406b80d60acc11a80ea87e7026c63543d19832026c63640dd81ba31ba159c2b301d601ac1d6c02d04ad0c660aa849324990c5e26785e485670e5c18c806b047e0c5c1d68acf1b3637940b782b2875b2b3c0b78de51b36133c6ec82450bca2d0a18bc69b02de0eb418b82b307a50c5e03583d3099e028c1e883f906b2198418b824524020fcc7d943d189a20f421fec35509d90fe60d38137048a37721e8c0cb18d90eb611f849c874f028c54e431986320e5e2f88dca86330d8426e806b01d60d0418c839716860d0e08f8342872f01ac075802d012a0aec6ec431989ba0d84267834101d601ac051839709260c641aa835f16120e96016811f23bd0e5e075806b005a0254636436187a6366a182c3051c1d0d0e01684350276042a1a0c3e30673307404d8c70865f1bf473986b5075a0c4a18cca3b07560ec473041038936040a182c0a318fd040e649809b185503ae081823f002603ac0a4d0a50629040e081823f072e004a081c0eb029208fc0098103018e0284177806b047a0aec58442b596823b8c6f542b386fa11f466f42af81163c0c83f414982923f84075c0eb047e066e3858012829308fc1818012820b2d0c0e2835f034a0892081c23f068103ae11f80db814a004a058c23d168102068c5865b14bd01ae0588b93047e01ac04080b1174a2eac0a48ba8816301ac040823f0846004c06d80eb020a040c1a98df30162400c1fc8ddc823b302c04d8c5e820b121c0b881030386133c95683a506a6199c0ce81370d92027c1d88c210c6a3e0a081cd9f03960e0489940eb9bd20d4c6cc40db80d6020411f84230026379c0818df11fbe36741de8dfb03860e9427186af1ca637341ea83d70c2d0206035823f0846004c0408ba922a62e9c7ef83bd2006)) (q (ReplayFast.packedGroup 6 0x34946cc8def1bda17143078299168206944ba823519a10a66177823c816300b405891ed0a624c4c2b985df1bda167c6cc8de9097a1bfc33c802d05de069c11e8b41032e3e2c32d41658912122c6f040b1816237ac01693131bbe00b45818499262612b42458e0b1c0638246d0831b02d231dc0b283f1053112b600b8d3c816313a42b185a71bd237b432385ff1b92366423b802d2626375c17784ad1bce0c8c0d385130dda02c2256c1a7005a0bbc2f58acd047a42e40c28b4103760d94105c6d5041612b22f5d3131bae195c00982d3013a1ae42f58c1a8caf0c948018fdf0cab0f941de8abe8c8f13a42b18de9005a0bbc9898dd70916366426183ef047a1a245a045ff805a42941ea8c1b1fbe16f22efc48b1c31169e2748563005a4c4c2b9c0171a6d158e581802c8a6f169c6f644ed805e1792274d1ed005a137617784d701790ff698981b1802e348a04cd1fd1bc900b601680991d260bac0d88c710142413400940d981b206dc4c541b1805a026474982eb209a036a0b3c2170ac5053e0528c38821b069c27440998c8e47b401684f3021a366c6ec8de50bbe131c245837d03ce372c1188b43036219541fe8df5029e0d540b38f791be22b3c21885ff0131053e1be901b09da13743618537063a0c9473e814f0ae62b3a1fec0251d860ef41fe465586fa122c880903d0d720d548d28f79159d08c6344835f257506c60ce81af036208c47d044418d121102328c7a920e2406a325c6890c9516e61b192c2821b191c27991ed005a19446cd8dd91bca131c1be85b9081e00942ed83bd0caa372c72e84ed16860d54761819d0362195c0868fa11d663cea32bc025077a0df45068df08cab00b42688a168b73379424584c71bee11e435c85b918e1194632384f323da177e6cd8dd91bca37cc1be8211168628c41538dca89fb0df475b4167839e13440b3827b05ce45e42ef84fc8c8f06a4323864d898e129c2fe4647a3da1272153c2a7213d129e1d783b1094d060e09a8dd2821b176c26881670c8e05940c18fb70219191e2ed92951f6e3cea31ac1a516b9146e11e8b4281ef146c07b92c68c3f028c31a43e189923652132c36f0e81066e0d3826507dd00b601683e10486066a1f0c02d0a450abe0528710853709b478e41df98fe077c643417f89923932070c2d7168500b6016809501c20d04016825707c236d4323800502fe366c6ec8de51b96349c30f808b023e0e943958355033a0abc071829b0eae0ef417d84ed0d5e0de4169901922f237ca30fcdcb1686187c325c35f23a9191e07083e11b6a0d0401682571bb237e46f28acf1b96349c1928c710dee37dc0e786470c3b372c5a1861f0d6243121f0c02d07c1083e0498df281c300b404a8341005a095c070800505da1874045872b033a0e941aa82ed1efe028c107429b85360b9c4ca841c841f16cc62f8c7b18de107c107461d8be23dfc0d0c0a318f62c24637861d0c52107c0d0462998be1a2458440e1868203840e786290c8f081408f86468c5306a400b86290916193c382858f87a61a242c740e18682038432584570c9903865cd802d04ae06a4327848b01c2005a0c0c0a30c6a317a01cc48b007103862f880e1169a2d2c584818114c9193e26284c91b49038638286fd0d121ad456180e11b451936102811f005a4064323464b823e3af44ca80cc8c8f1074066c2770526033231aca99161231cc24086348c8b08348334643811642fa31dc52f1b4918e6245905b0df918d60ba865a8013002429e46298a5e18860518c7a8c3f2d0c3448d9a8c3b13142648c688c3337e42938df4811b061404646179be246ec6e5461581363072306cbf70136311a2ffc6b923490fae1f587b08bfb0df42f7c48b065d17ae08b83e51345005e00b8d12878b0c9439b4017878a17ac1be833f0992122c27982ef002e2df40e48d2118860284009820516360d7c4bc8e670d8a034490545bf81f603e42df43c589e608d41e24015891600522f5cd2509e617ac1e2848b006210e45be838303920eec1f280b30626099c35b81110c563d922f5c02f09e6179617780048bc710e41dd845d0e35079620f81e48bbb00c482545d589a602f22e4c031087a26ba2c0c64d05ed159619287468aa33c148d24017802e13cc01b8564802f005c692453f8cf21b1c18b40f380520c5a00bc01705d203cc689858120950dae2158ea481e7005c6898d2b0aca14fc58d836b24fe3a2c3a0831d07ae349c8d080f3188514fe24581ab0aa214fc8d090a51a4d14fe26487050c1e3d0429f455183220c744d4853fa3da2df21fcc6210ba23f6200bcd070a7e005c1b492350e823eb200bc0171a2614fc0e2823f1a560fe43a081d1032242941b58d2f063a349c58d8a4f1eb645221fccbf30aa2151c1fc453f9a0e344c29f902f0b0300bc3668b7c8a7f344c11f85810a7e34aa2a8c09d194114fe11f8d31038a122c26487050c1e390c8a48ca1163649fc18e87470a7e2df200bc307067e005a2a3c439224514fe1c4875e87f3027c1fc44f98b1a2c721cec3832229005e692839d002d13ce7bf8d26873b08fc92542f588f21ae435782f4802f34941ce9305002d0e76683823f002e348c6948d310a5e0e746908fc718850e7611f8d310a5e00c41218b7d205e0e74695407b86aa43a200bcd251a0e349c691801704862df200bcd2905de) (ReplayFast.packedGroup 6 0x16c404840cb802201fc177904b0062060204cc01107a1024620b8ea51b8d01fe00880ea80c3375c86881c908a500f64d8810a8023095c98982eb007a0044236803d0122004601e82d92626026400881a101c23792008c0112626032c4dc8dca807b004416c93130132497c0808acf00ba4c4c0e4864f168626e40d2807f032e372c33b867d0ce23a3c312835506ca018401e8df301de1d44669410185b2004492f80cb00ba1a6c0518b090a460f541aa83650ea231d2065c9b90be1004698982eb00220174236801100ba0246175830a80230b640ac84cd2626026400882f1012204140d08df11bca18741948ace8123026416c815900224c4c0488df11686079c107409185b2056429784cd01222d142c789b6812314bc2414011899a4c4c0658105012237c46f28b43159e05d40d2807f14ae3c7400886610b5e11ba048c0a31612133429783ff0146041403f8c73002306940ba8fab0cb6197432f861b0cf200440cb81bb02c6064c048820103f225ca065d313088237c45a18dcb019607242b88df317361e7c0808ace8883133429784411b9a15c459e44419fca187a1ffc1050d350c2e052861082b3026498986211bf104061ff9104813302641f88d22813302641858ba302b2371c0808dd7035237642d88b3f060749d40c04101813204046ec85f903030c0c667415981322e8c185925d02b237743a780ea82b3375c0d381a91bb2429486881c908a6138c20b9123058104060d4809984ae060489e853126260c2c080925d02b237cc04c8dca82b31324175859d091237a46e480a509ce05642cc42d780ba2d0a0f3c365088104064dc931306163f9489e8101159e37cc2bd8df082030c2c7f2913d0002079c036856d0201079e6f48acd03921e7c4dc8de68303095c23e833f06164c4c175818103ce372c16b8b4308db31c4102846c83cf4c4c0f389b91be1079e98981e70ada37ca0c0c47d06160604244c2eb0146148c635820523fa0b5c2ae4181937211f419f81050616133c051852318ee08ac294818088fb4c4c23e8de518e2028466980310129120e2b8810088fb497424e446b9b9e069c7a040cf89a20e040e480cf033a3d0488d867706aa1c5c2779248888307242dd443d88ca17221f8d31309e50f560d286711e810c2e6cb82d9a6260d8212bd31316d908c66f38de91b922b34289817518ad086629186c0809310f40249172824b08640924211899e08c20c1c02d03062c0c2748211005a120c0c14211805a0b640c1801705de11ac1be80330422095c0f38c7485b300b40c18b0305a711f4637426b9682134c5a34183830600b413582ef047a2cba135c2d304d6060c016811d098e36946ca82d50072149c6d042d3830600b417781eb83d60012135c183005a09a6852811c83f747b45a041eb805e36620c1c01703d6060c01682ef04d608f413481fb046a18da118c4410d120ef436585b5077107ee267848b06fa0b5411881fb1ba109ae01682ef047a09aa00ac09b07e6005454342b798d6005454c426b89e2133c1be823107e509a6267837d0959095e2678c6b0c962c220f5c183005a00dc0168183002e28c40f58225891607b404d8503184607ee29382d883d731ec584848b214a2f640f581ed18ed060e112830b002e00b412b80a103060bbc63a8c6b05a61abc0fd83bd0f21095e0178256844b00b48f684a283f70bec1b2846a83d7149c32241bf834a069c5894183805e02c20bbc3bb0caa0ee208ac4390efd02c6269842b217502a6054802d262637846cb8d2303f602c40bb85251bbe04540c193131b8e07ac2ec4115816200b498980a91b2e133c69181fb067e28c459f83d522461d248528fdf082e377460c8115002505de058802d262602a46cb8de103f605dc0c1c74f1bb902a601682ef047a02a459780b10306368c2d692351b2a0d7c6898477067e08d4009901b0d96028431440a9805a0adc0c181fb01620cfc00b8235002611dc177823d015206fc112874f168d089623b80a905de08f40df837d0e9e08c46e741bf9fce069c003815506fa406c75682250d8609ac13481bb037e39f438790b9029a05443d48ea7048e296c76440a9846a48d405482cd8a4a42942ab42b7856e2b0c01680b1091200546ca42b7816200b40fd8017056e0b343a78562859b00b417780b1047a0b34532801516790ade00b80b1030607ec19f802d0ae614941f88013006e0ada2b9ca310ae60b340f6874f1c050b361b182cc8ae707b45a44183816200b40c1833f09d308d40638012891302c401680370239060e05881fb091213a40bb818289d300b41778489016207ec11e84e88ac72b4c00a8dce89d3133c3a78b470072373a244c02d2626059405884cf03f6005c518848902ee11e42dc8b4a891307b43a78b4720ce00dc8e541fb805a4c4c0fd84891bc614ac6f0448983f602c424c802d05de122411e923509d214ac6ff8dd3127a2d2a274ce01169a24f46ea4425884a1262244c1fb24264874058833f0b6600b41778489047a010c1be84ad0a562d2c1188dd2895b2d341188dd4891300b40fd84990162109691a84250a562b5c00a8dd2884b2b6400a8dd483f702c4016931303f6365c6f18de12626109411a8cce83f702c4016833f0b664c4c0b281fa850f131c143431b85de02f2058c0b106361d3c01643f1846a00b218dc02d23da)))) (q (q (q (ReplayFast.packedGroup 6 0x5419f8011000229d418390cb0916131c006801905422e8200cc0ef001a00540008011003207b490d828680331904286401580022e940778011000229d4245800d087200546998ba102021aac35a8fed077500562fc8547214a1e3c5d6921b16c22bcc3228b92801b2db4000c01100320dfc0068001002a021404f84c709160a8204fc74f0133044c6ea84c709163744293873a810b00440778001001a006400a837f010a0c9426389130916131c192837f234a3bec2a886b7075618ac33c86c7168600a418b8d9a810b0dfc0424015898e19345678a99002a0b543a78ad502b62b6200cc0ef003200340008011060e026404f83250062434424580cb1df61adc35c83bd1ea63f7c2d28def08f20edc6cc83e5039202cc2d5850e813f00c46e4409981de2b34018c03103250066006800101de00443518099072e0c9400c809f0126096c107409f8916027a00cc01905fa083a00cc48b00310266008847309760f841928099013e1694176913a813f0c1c012811d077a3bea04cc32508e600642398383098a3bec9808e0a80330c94183811d234a1acc72d858103f1003600880ef000200642638099001a158c04f820102270b541f9409f959201e41ae813515a20a8c1f29003077614f4212400d8132131c04f8563040200346ca409f95922b54569835d026a0a8c29383e520062b6204cc4c706fe060404c809f1be502661bf8201010b027c6e540198002004407783070032021404c811302c611d41128dc921a214dc19282571df61c341de82b10461089621c83bb07ca4aac35986b71cb619e4080822482c70c54089cacd15a610e4245838307762b0c1f281a708260c4a04cc09904d217e432b8dc8810b0064000801105b202140b182270706044a12dcde50a5e37ba089c32508ea469435a811308ea11dc12d42279baa14bc6e541638706089c042c307159a2b4c0b181b323021d1c24583830d7210c40428ad085b3026416c801084d30264183811d044d026692e8acc80330004077801100320264186826906290ce66f585271bdd0c561c182278916089a186cad5159a2b4c56c84390a4e3e9c559409981320bf62c3861881330bf404c8dcb0aca37ca04cc38305fa0264245847925921ae48d28c6a813311cc25d8f75006213146ea80991c0d0bf656787270366122c1c192c91531006600c85f9159a37246f483250cae1d1a00cc307023a0064089848b044e14a4701800d1b41089e8d684790dfe1ae433c91a5044b11ac6ca401995922b545678acd15a60f0c29491b9091612f48c640018022000400c81ed002200041bf8019098e0c342458c71049618520c0cacf013f129c1944001803248d400080930981019e17e8066800300640088001060e027c0c0819103a20cea0d9cacf0a5e2b620c0ca3307c6044e6f9800d1b35027e18381651736027c0c8831d02260e0c72741138d2e028c63a84bf18f5027e04f8383060e05945cd84790d720ce42478112813f1a5c04f879882c72e6c5678ad907d62b5a000c001002104761bc917321a100062ce8a170002491c566800d1b31019e0818067087a45ca00cc163214a00440b18019023a06042c185030a4e089463b4181803200441438162823b00640b180ef00221d3c80183e50c820a1c23a89d10d6e0474807855e803303bc0b18011030200641818deb1bde149c6cc830721a21ec40d981c90c5a01940688c6e803303bc0b18011030200640c0822704d3125c0068582844f0604134820909ae10e411383ba803303bc56a8acd15b242943c78303043e4b640db8a6515a606b400c41818bf22b346cc874f001a37a20b1c16303020c546fc84cb0c3200442458ea083030ba496681808653131c2f74181862a2b3c6f981811b350c560088163061b129c263837f0bdd058e077816306061302185c1a516810c0e018902e82c7058c0088303061600346f98e07092e0c32185c30b1b350c363d883ed18e90c2e0b18587002236941a887b086072b545678ad30a522acc1f68a9882c700440b182d985b2003492e8de885b349746cc416395aa2b3c5668ad30a5203c4561860f02c63d0215bc1170bea3c8a158c58d0a9e0ac42f44257864a1ae4357847f0619033e24580ce821b130c08640858b1a024c187831d0109089e1f2848b07063d2c0d9420f89163c14065419389a62a42080c43906e645b200cc0190ba227b2078c48b069503be00880f101de2dd45528013001a024c66b40ef80be03bc0788011070a02840a48a99013a122c1c181a107ca045c1db91bd182d03be02f80ef0022064c080838484030dfc1928f9883f337ac6f285f31b91064e07780f100220e1404e81a107ca0edc1dd83d7082e306c2df856a8303003400840ef80be0044078838503020e440c982ed03420f9434f85d50916373c24b80ee834307241c1848b01660c4c07c8eaa83270044078800d072106061c2836b062900360d38f411352056433a800d0e85058e0d281a714ca1e1c5694159870607241138f408203028415b8c6e81df0c941c180cb1df61ad41de86fd212e193a075c4bb0789038629387ba8197122c1c191a481330ecc8c04061864e05d4381401180c20044691407f80ba0412030d31309e60046008807f06060182048c4cd078e0d8c2e886250e260432030c0111b2e2cfc0d2809900fe2e8c0658dd700c2) (ReplayFast.packedGroup 6 0x3dd437d8e7d020a069c01a8359048a29d20c9c1bd03ae05c4304819283af38c42938e32837b1bec7df8e7d071506861748081032b093406d4081810206548c5865b15f906567df863f0c69020637d8e7d034e00d41ac808083272f1c2938bca830b14a42978e3a83070d6c26b82088303107c7c1417d9be2334c1c3907482f7390c6674175937206a20b2c0a516ed058624884931b6103c626580f08073131c01c415ba62637e20acd3131b35016e246805a826f134492441338c76366a090c0170c190406051861481f7060c00040a98152000200dc33f003500b6016800081f306ac28040f18a5e097a077c3fd09e503461c081bc818f0bac10240bda2923a7c20c40b386fe39ca046c1df1911019e2938ea0806f0c9c0ba828080230dfc19740018022000400b4015891604dc37f4001802a000401b8ba100ce2e940468b9281330e6c5ba408d842203ba01bcb6d000302640088001011a00dc0598249032a49d426c83070b66432c05e818524b642e416281d703ee12d425b831d018e0c6c88f816501a102f62d9927505de136424580bd01a20c8c6f38b4504223672068c30f1df61aec1de83b707720f9420b91d904d61a246cc4099802200540468037016609240ca80991b9102ce01b808d0002004418380b301a2432c1c680130e9e0884078818524b642e416281bb03ae07dc25b831d09163bec8e083bd01f603e46568a2081e3032c05083072196122c0788d9d1bce38040e4907281e30c8c77d83bd076e0ee41f2841702010346049808c819f102c66a40b3802a156201bc08d09b2004400a8001000e0c1c0aa80b301e2432c1c6803708ea04cc0908de501a2366c0148205039221f41f480cf026e1adc73f830f1be20c740c2925b04f635e401041378c5614fa067cb9b019e103a01bc011060e03c48658015000200dc09b8de50916131c23c90310d7237c4187818521720c740dd84b70a2218e209bc3072196028c1948c6e806f004418390cb006e372a099cdc9094e372a078c249016704d404684d900220054000800702aa017434580d1014a32f40598b1681a3366c0598b42818f3fe421783ba81670694063408d802a000400880b3011a373c6cf80d11bd216c45a39275002606842df83e5075215aa068cd9f000e055402e8137018f122c7a08159135219dc33a83230e2e39f41ce8151029a091c208408d811a36e400a80b3074200040038011060e0554865813302b6034405980c724ea023407840c7802200040598015011a36e418390cb0266056c1d0800702aa0344063415b9b320d742458444826736540d38132811b00540598011000201741d0800702aa46b40ad80c7011a03460d38475070607242b78f41135219dc33a83210d6a3a3c38b8e7d062601941ce850f02a2053406885170ac2091c1fb817b0ce61b82046c05d165e0e0c1b290351b3a49742c1808d2439031e0b081a7018d0586597848b15664024485415b9b2a069c1c181338ade26a40ac8dcd063a01f40c2802081e3004400980a11b72122c39d8c6e818f1e0407840b3802a000400880b3018e04cc6e58df31b3637941bf82a68267004400080150166031c090c47508ee028c1d883af0203476463740c78202372c6f98d9b034e01745a18365018e061485c81bb0415040629780a324ba31ea059c0150002004408080b31b9637cc6cd8de5034e0dfc7e18f93213d02ce0808db9014602ca080c1011b9637cc8cd8d9b00ba2d0c1b28617030a42e40dd86d5238a3e92080c2ed0bba148a059c5fd18dd00de1948dc8802b0ba401b8015016604045d39235259a486a080d2cd234502ce000803722a62e9c0598bab00862ea400883070a3a432c1c6851322f649d409981b713ed02ce01b8067849245ea00ac0370002010c0598ba700ce00441838015174a2ea424290cb098e47bc364805f002649d491a8af31726419c1a2917706aa441a059c03722a5019e01b8067174e2eac008800100862ea42428307230203c425e851321f61b24307870f01662e948658eb701df2bcc93a917a816709245ba8b93034e066c4ba84e504ce2ec42e784d5086e172a033c0370022019c1248ba502422d9a033d155006f0044059803701de019c8529235085e1dfc08040678606019c174816108ea11dc18390cb02b5058e7e58b4280cf0ba40b0806704b5058696682fc82b7092c1a040ef806e02cc0008011060e092486580ef05d2056c26b913a82b7429491a900307f60406166850481df0ba410282490086031c2538100806f00dc0778013070a0526852811281df0ba42ea4037829203bc00880130142044c01b8c6e829303bc09ac385002503860be80e10acd03be00880b301de48d408983d710920edc0be8583023b0f940d041138286156a077c0110002010c02e8523018f37c46f98d9b001a0e0c27540b3818e000405983030022010c24580cb04563a846f38d990ae22d02059c0010086004407780b31b720c1c24590cb0e760402059c043060e432c05981019bce37a42b78d9881df0924063c219018e052400940c7843200040218011002a122c8d686ff0cf201740638b151e8232f2063c0c7026e3d02065c4c709923662059c37f0916131c37f832f1be6403c6cd409f89ce3792042d17702a100660d28160802b0c2491a80f70bce14ec1718520801b1ba43b08dbe8003)) (q (ReplayFast.packedGroup 6 0x36b42938daa82cb2d3457985ed162d0576269831a81d703ac1d9415b8bf60b420a9c4cf06be181c94c414f823e00a49488ebc828f070c48f412b8d5e1b240684129877a3f7c65e412786c6194207bd3131b2d03461af8fef257d031e1248104801b0034048c06b01dd020603584f2801b429400640198842004a006c019001a366a00cc3d3001b003400c83690e821e3407b8019001a0da43a082fd060603bc7848081067a029417f401981de003400c8db5018e03440948265024e2e6c8fc8df90122096a094c0d105fa04a484a836f063a04ac0be83a5010104ae0ad8e2b1c3e1a6471940d1891a03446f8817116861eb45d3412985fa049e5a181b91be1034613282fd174e18fc6f840c7803226e46f28df90123057c6ec408187922b3a00cc01905d20652036c4870926385a00cc01901de0034036874104ca0d542d98081234614bc6f786131699020624680d1024d01b600c80ef05fa16cc063815523ce04a200cc0ef003216cc0ff8081012205d200cc0ef0b6602040638019012201b200cd25f003103de07b852105c6179a094c7051d2a45c406882a515f5049e09381b915ee11c45804127977211c45e640d18c7e3efc05181a51621024605180911e120d5424986ff0d8e0a9480d8b0e81230f241528a67051629b2036c2a516aa2d3c0688af4803331141aa848d0df61c1473e8e95003211c40518a9d20de2c3a00cc019054a29b200cc16f19bd00361b0848d001a0064033c1b71be500660778019001a39a43828e9522e237ea006c019001a03bc0d3806d01220bf46f8819100ce1d02048c03504862e9a036c0ef001a00640d3809105fa14bc0c887411c02019e18e835502e20a3200cc06d001a420c00c808101de37cc734824300cd01b600c808101de01b41e48ae68033020400680ef09861bec3878019066a3c240c883550122090c0c74091806a028c1218b668033069c04083ef0cc60d6400c8ace81030bf40e88b9a8033069c1f786630031019e0518b6f037e3efa006c00d1b360f4c006c48d01de02047ba800d028e0ba40d3806701220f6c0c88741063a0d540938df102e20d3c6fc8de5174e093413c87c12459049e0d386fb0e0a4acc73e86f30c1e173c0938e3302563892048c2fd006a37c40dc851b174d019e174809103221d0418e835500ce47a4297825b1d2e468c63d824d232239941c740678e820d540c8831d07b6069c37d92b31cfa1bcc2e78067024f05c40a984a9040e15fc2a9409185fa0cb4033c03505d22ea4126814e80330d6434d400d86c2020400680190926376478480c706e9006603380191be5019e006833503220bf478483551eea03bc17481a707de1bec307870f0032063c126801312ea37e200cc2e9032a03bc7ba800d066a064417e808100ce0062006cf75010203bc00684910926377404881d11bc102460d38acb06b2197c33c8fb91746375c6ec81a702ba066a006c0ef01023dd400681d103220c743a08355024e37cc07780811eea00340e88191063a1d041aa8091024e2e6c0ff8192824f2e6c382860f0df639f40d38359024e2bac0958ae2824f2e6c37d8e7d034e0d64565812715ad02465cd80911bba37cc37e86b50302293c716409197361bec73e81a7006a0d6453a400d9eea020407782fd0122059400686fb1cfa0d640c28ae6812307fc17e8183012237748eb84790d921bf435a823b22bd0066784835502523dd438281810c1e2eec00c8fb883370d6432f80a30e0e323c5868c910ba23c6a0c2ca6915d22bac2578ae282cb3dd40b281850327028c54f86fb1cfa06fc1ac41658b0e069c1f7866306b20e9c1f7860f01462a84095836314c505760d3815d15be2b8420f829704ce09b40b2415d82de0574329416582b2004a033cf0906aa1bec3878165031e389c71b8e351c3a019c5e2418f806a1da408641659e120d540b291d7030311e436481810b8e39d20b2c6fb0e1e00d40868165177a17445e0416588f21b240c08e7703360cac0b241838122389c5e28ea11c39057613380db02b304ec2e140918df639f40d3803506b2071453b81cd14f1020607781830122090c04081331ab205741ed83311d1605620aecd590266090c02e81591e3209241aa8d9f0a461ba46e190e91b8105664d08158810302447348243030603bc02e848d031e0cc4040800d080a18245d34081810205540d981b7234605741a7418f81de060c0488e6900ba090c1248523001a064a0acce690df6199c73e815921e60534147805b1b8905660e58af08123060c0778f75020a02440ac8133031e06844d086fb1cfa2cbc8798d9e831f02440c741a1890e1c8a0c7c159018f08ac06d4091820a060c07780c70122056c00684051be60534330865f0d9219e43838de5168608b417c4091818e060c077818f090e37ec243809106ea1d02048c10505d206547008de71bfa2d1456880911751063e063818301de063c0d081b78a5e381a0d0c1050341063e06381b702aa060c082818f01de069c0d082fd03660f6c0ae83ab138506867ba81a0818f3dd40c180ef037a37cc0d38105080a056c063829b002506f60c181bd090e08ac0a741bd830603bc0de83db018e075c29782ae83af04147ba86fb1cfa077c0d3803506b229d48fc829e837b3dd40c180ef05d20bf40de81d7049a077e3d783c083af37ec31f915e837b) (ReplayFast.packedGroup 6 0x22c3958340810b124c37d8e7d08f21b24035834120d604841aa8acf159a03f456c406789261bec73e86ff0cf20d640a6819702ae06f4351406380ae018c22780a700ce0694809406780ce004a031c49300c606942f0406381da1bec73e86ff1d4619e423c8625029a05440cb8e4d02da05ac0e0827f00c6029c1098a390d021a0c75d868d0d3a0ae4137860114b20e5452a40638206058c0558406807b124c067801700be018c04280bb013200f4089409988f21ae421c83b907760ef41f2860b01320c4a042c24300c7124c067801700be01ac0318085015e1cec6f780f101b902be1438ba4810b124c0428fbf0e760c2a042c1411749018e17780cf002e017c11e805700d608d4009809d00c6019e24986ff0cf201ac7268975164a00fc6f74063834a060a02fc01700d6018c02f80af074602c404281a70126019a042c06b1f724ab404240af802e01ac02f81cd04b5017e031805d00bd02661aa841480bf02bc008849301ea004c050809900be0adc6374099813a026407f8c1a81eb0bbc1028062815f0a64031c011002e01ac06780af030a069403180b106023ee4042c67708120212058d1a3174d018e1218062815f033c00b801100c602bc7918439048618dc0d28f230872045c1f280f5014202c207ac1a507262dd2058c39316cd02be058801700d6309c2958c25019e004405781a500c6156c0188439030230841dc831d06ca06841de91210a224792058c017019e0044031814305e2178a057cb0700d62d342958b4b00c615240188181063a0c8c9148b4480c714c40578063014e045c79183e5082e04b405881a501ea0e4c5d2412d815e018c7918417014e14c405882d301eb06941d08e6f02a648c483d8321089a0a0c07a80d18db60f3a031c063015d02c60358182815f01ac12d82bb030902166f8852f1c01018e031806b1836057c613406389e2018c33086af0d92026c0688c6e80c7069403591cf02a2018c1af80ab015e1292031c5371bce0fec3014011802e0044031812d00560214121803d16da01f410c403d8056124c01e917b006a02c40ec403d8056047c21c803c810b005c2498063002205cc04281a7025a157c81b845706d905ce1d1812d848602ea070c5e1034a3efc5b640bb854a124c37e8af30c7e10245a240858df639f47df808480c7004400b806b09320bf408a80e08023033c00b806b025a018c05d80111bde03c45d280270bca1302078c4930dfe19e42f68cd1005201f2008c063019e005c09680bb0066124c035817301e2029411e810f002203fc669410fa02a043a052c43f0442004c052858b1bf209b447140f1892601ac37d8e7d08f204840ca8029023e01f40cd8ba7176203c45d6419b89261bec73e86ff0cf206f40cd819d029a055c9574195959e2b640788ad482e7005c0358195002603fc0b94195819e005c031812d017601ac014807d02e705cc0af8bb082e70bbc067801700c604b411e80bb89261bfc33c806b017637bc5a081a51f7e25d45d28cd1046a130205dc0a700d602cc01f819480c7033c00b8493025a1bec73e84790d5e055410f817300c6306c6f59051216602ec1068169063a2b3493990cb071a07540e289fa80c70d04067812d002e05cc24986fd1c8a1bfc33c82990a1a070c7df8e9d1f9e0674031417389261bec73e82b502e602ce24986fd1c8a1bfc33c84790d921ae40e18fbf016626f45bf8e9d1f9e43944cd81a3033e110c190831f055209045158a290d4905ce24986fb1cfa11e43128173033302ac01f417380d60652096c01700d6038403582fd14de126207fc37f01fd01f608f84930dfe19e423c862d03863efc74e819d04ce01342e1807d025904860b7832502e64ad201fc4930df639f437f867908f21b2431281a50cb641b41af803f00824a640cc835902a205ac1bd808701ea111c1448649023102ae0d2835f008202ac0a840cf824203bc0678ba11b8e06dc0dc80931b9d06e6249834f06ae05c433b84091b9906de06780ef00d606e2067c0cf001a0f42067c00d019e48d41a040cf83da03bc24981d103ae00d40fb8303001a07b4077849303a2075c01a81f70f0e0da431f80cf1e1206da0fbc00d0abd07b607781d703a2003403581ed246a040c1bf849302be0cbc6fc41ed8242075c0e880ef0926077c0e1800d02aa087c0ea838d219627ea0efc1c31f7e052c33341d183ae00340e8834107ea03bc91a806b092e0d5c1a98677081216220e8c00d03be0d020e6c1d10399077e24981d7001a04840ef81c301de01ac0aa821f06720dfc0af81d5071a309c705820d13f5077e2fb80dc83af0484006850c824304840df839683a3129c12d41cd82be37e20dfc00d068106f624986fd1e921ad472281691f0a49cc0dd831d210906de3828663036e06941ac92d902a106de53284492569048627681b700d63484035800d024106de0db81b99b92371c0af8dd4836f08d400685a283672d441619108834330845838c19183e0d941918513097a1b9207ec4cb068d006e6ec801b159d03561c4842b21f9019698983d080c7133c37f86c70dfa3a3c059856906fe2dfc031806506aa01f407e80d51db630d20cdc027236106560af8b4c8327026c632419183fa0a1a0c7c835118a055c4404185969a14bc5a14183969a057c5a04181887205da075c0eb08f105f6354899e82eb))) (q (q (ReplayFast.packedGroup 6 0xb4174800308f60bb401980070962019c0278051007a047c8bc84f707ba176c21f806280cf007400f8187003201a4025831d00160bbc01682e900060bb41aa83dd024a0b9c0098b19023e1cac09e8207096610740ce807304ce02ac03383811709004e177802d05da037c009406385de0bb40d98c0512a625543dc878503de0e7c12792c08097007400f80a700160bbc01682e905d60bb401980072312030c41283370962153c040804b21b210fc602895312aa1ee449b88650f0a07a41cf806281030bbc00182ed006600f409b843f180a24544a989550f7224dc3c2839903de018e127840d01110066177802d042a01e4031801880f3000c3b6406385de0ba412e808108050066077800b05de00b417482eb08f60bb404a8023003e0acc12c825306ce00fc58c80c11a86011c27d8079163a018c00c4095812a062486e409580160bbc01680ef05ca0ba417582ed003a22ac25a851f016a025406080c51a86011c1ee8ec3087e301405d409585ba002c177802d05d6094458e840102f21ed4628813f012a232205acb19231202ce10b83dc810b3bac6b889a91aa5020617482eb04c2098c2c988aa80ef0bbc17482eb0aaa021202ac179128d00d644f883502962172010c2e905d6023c19b80208017002c16e803500ee02d402a857508b20244177800305da02e202ac00b006a015405980c704aa094c011831d003a01dc128822301220b841f2808112da19b2063c077163902ce005803500ee02cc58e40b9820e04d2059c00b04aa094417680b31632031a059c2ef0201020617482eb066e03bc17782ed08be11540408b190182339c6a180ba81030bbc17482eb07be48ac2f382c1115e2294459811b0b42388a03bc2e905d6098413185911155015602a80b3163901561308263236500d6177802d05d6100411b803500ee00d41778c7105d606a42cb80b8806b31e405182ef1bed002e177803500160bbc01a8055005a08dc175840100ee02040d480b985d20bb46378c6b03ca31ea040c2ef18e101de17782eb045204bc464405585de020201ac0ef019200d4177802d000601540458e5900e604e4119846303b9015603e806b01920bbc016800300aa088c89b8233144a0b2416d82bd058e047c088821b08aa039c2ba800f008e350c03b8169031a163417e848d1e9101de17782e907be01ac175847b004622ac2c684ab0bce13ec065810100ed015603580c900061cd402a80b9020d015603e82ef05d61cd403580c9006a0ba400182db05be056c16185770afa11540a7810b22820f7c00780471a860154455818f0b1a033a02ac07d043601ac17782e908f60154213858d09f6179c06580cf80222332065c89f121a250449d84db2395003e17482eb001e42fc258833681930bb4063c2ef026900d617782ed09e601ac09a82ef005a0ba400180c7011600d2063c2ef005a075201ac0350076031c09c807508ae3b9a063c08b03a645e4395801a80770afc01d82768177229441d814b10c902ce12a8253236502c600182c5058e01ca057c2ef05d60bb41c6875d10f9019e0558ead1aa63bb403340ab9a1a3bb46b940a580fa1bf204fc07d0a2606ac1b291e4804b0ef40128c0281332c0c000409581922032042c401180605e4499407d898e01f4327823f00d6132468b407d819601f40168001160601f4016931301f636ca03ec4c91aa1019e0168d0480c714b46b640199b7211e4364801917122e2c1a48b72803336e4382860f00ce006403140799b0635f46c68d751b1601e45c640679b7211e436487050c1e278c031cd851aaa1e2c214405f87b20424158403f8902122c6bf403d853a014201ac3a30069009e0458027007e006c01e403fa15a396201ac775007a07c401a403d83a60b6c0da803586e23de200dc2e503e6190a00ac1ad024d00462468015007a0f2401a801b00ba00fc00a803d0e0a183c035801102ca031c532403f8022006c0178094806b005401e82a48037005401e87050cc6006c008803501460ffc95a81df16cd00d600a8035007a006c03580110792041456c8acd08e20d7c1228a64807b006c297801500d6188200dc01500224c4c01e801b1bca0a9416b401b802a00f40089313060e0f2400d403d802a01ac008931305fa2e6c01e8ba7007e37940498df3069e0d4c0b78df1247e2b3a01fc0112626005401e8ba7038601ac6fc8307003605bc0a385ab0b5e127a01ec06b262647e45cd403580224c4c1cb8011262606fa00ac3f10023005400881a8802b12340088dd900be0bb400a806b1bc600f4382860f007e2cfc0bd843906da377401a841b1745017e00881a90022375c01f848d00222cfc00a806b007a11e4382862d0d92183c02f8ba31d3a03cc3b1405f80223764177841a807f0054152803d802200f4691806b23d2376201ec011002a01ac6f1852b1bc2149c6ef8011028a0f4200acd230023033c00b806b002214c402f803d002a00fc031802b0682019c0518b6700fa148a033c4930dfe19e46fc8ba70bda01f466940638926038201fc531048600560318015013e005401f803300d6029408780ff0025005601f8029002a01f45b64015807e00a4081801501a500fe2498067014e00fc7df80b3061500fe5d2803f15e5019e24986fb1cfa11e4312810302c602cc0cc406380d6018c03380a50479019e033819d010a) (ReplayFast.packedGroup 6 0x1cc00f860f0e9e35bc05380511ac600c4658859b12ea2e140d280a280a303ec053803900a201a4594407381f61d3c01f809300e6358a029c0fb1aa1008e05585430022008c249800d07ea48d43a785830106302c0298b93075a16f2057c00d092600446d28c0b158636840b7806481574c4c07d90a507a1029e55d800f0015028e0018b28807f160c008803f1add025e21c8dbc812b01945af408f9ac62c0c6b7406d801a01b2046d3130016084459f400ba626002c6cb408b81420172044c0090561020602f83d080ff05c4191842d0ece1acc211870c80fb4c4c5d1407986fe1aec36589d11f363d7a032c52700c901de0b791a523321acc1de8e7d01c901d63bf83fb016d00665948007003101ce16a84de80c72ca46b48d6100c62aea038c0910e4101be00885b680530f5c1db8029077101b691a8c1280b301646a94065a572007202ecc510022317a02cd2351ad50126638931318d900fe2938d6a80530f9420b8026804742940324019980203ec60c400b80223582003c0190e56001c0118b190092002c2e1806f012e00a416e80888053008c005811f0092001c06685c28047001c00c872b00ba116c2e18ab700b20b7c011800b0112025a011c029023e001c02e801920d6116c2e18059144a0b7c55b8293043a1164219845504720d540169189077a0f6c2a58579173601b412280030a12062c25c803f0046371c353885b011a3202036c0070032017422d85c300b20b7c005853880bb001c75e8293029d001e21a8029023e042c024822b000d012600c872b1632002c09d809705ca03a2003c0810052047c08580190e5608e401683430092289c0fa820508ca001a024cebd04e609c4014811f02160064835872b00920b9c10e82030a320dc42329172809308e4059401980920b6c00c8ebd04e6053a00cc05d00920b6c16f81b50052047c51282dd033a08e4016841708b6116421a84550b86099c038835506de13d403a80ef00ee01e4103807d003246240368e6b026601ca036c25b00d901f603c8207023e08e4016819d00ba105c22d85c304ce01c41aa804900ee03bc16d82df036a0dbc03f9091077a3bc400889ea80f308e4016819d00ba105c22d85c304ce01c41aa804900ee0b6c16f81b506de10d416e875716320ef403c807f01d101e603c825b0632008c18240799cd604cc246802313d501de03c8d6280e3012422d85c304ce115421a84590052047c51282dd047201dc0388019163201f4044c00301d100660ce82071d72152c2bc8b9b011200440b080191a2502260168d5121f219d477784f2810b358c041c0111b3101c6005807080db3664016806d24a2361c0bf4077848a01fc849406d82fe01b403f908e80eb0b7416d8239043a01d2024c11f00524a0c14a8277009208ac08f8029047200b40ce928304ce0a5413b809100ee0d546b18079082e042c2338371035e2d441ee8a2680ef01dc08f802900fb002c84940799cd63542003c007170901de08f813b0006170c0668267047200b403c8207033a01f4035815100ee197a040c06b00fb08e427940798006047c58c80791d62229c17282e1036a059c13b815880f308ac3ab823907b900fe246803e80ef19e487c8d5080eb0f743ab407382a239f4246801c80e3047c848400b8052002a034c0031709019e192817700ad004603e801080c701f40be405780fa03aa02ac07d0541014e03e8ea080a301f439d404f80fa0fe2026c07d05e9012e03e8736808f01f4204404580fa39ba01ec07d0d1100ee03e8b32806b01f48f2402780fa4762012c07d2051008e03e860a804301f47d0401f80fa1c1200ec07d0df5006e03e86fe803301f4774401380fa1392007c07d0789000e001823c8017000c002400785d60bb46a88d631ac20dfc0e4887c8007002c177802d05d20bac00182ed000e004c1c6808b0032085400d850b03a6118c0588ed708ba15f41ef800f00ed006e17582ed00260e34003801900e20ba4177802d004e0854045800b0b82000c00d804d0246086c22b83df022200ec7db802503e600d200dc2eb05da004c1c682e905de00b40038019004e01c410a800322f20afc22b811080330bac176838d0116000c856401380160bbc016800705d60bb40098b8503aa00f434880ae80270bbc01680030116396403a82cb0036074a003c00b05de00b4175800308f60bb400980e318a200640458079000e0de403a82cb03a608cc17181f10e56119c230827508b617342be8c0500a9001e00e800b00260bbc0168c51003201e4045805701c6000c019800700ea1df416581d30466076c0f980211182020c4188495048248e4317401d88ae002c177802d08ca1514001928c80330bac1768b8503aa00f405180ae8027002c177802d05d60bb400c801d011e022c5c28013004605a400f803d87060e046bd401f81de007c0ea82eb05da0e3405788f1008a0d541798921007a2c6406d403d814e000c01980bf00a63ae48c185310a9a136401e40459212011c78380c0803f075417582ed071a2e141748d7308d21382009c2eb05da0074045838d00160bbc0168b8501de029c1748033063a007c00980470182030c1b883dd09b214c42a690d1007b1f74396892c803f067402280c10186081c1de80848027002c8358012803b0ba4175801f066e006400f801d00d2012c053800b05de)) (q (ReplayFast.packedGroup 6 0x7c031802b00ad00660068001000e008400380010032000407d800b000e00046b7801d1cfa00946b687c5170a0354852806e804b001403a400d800a00340128075093100960038001004348d400cc0fb1abd003600082f1064a05dc00f80070026003c6b7920f0a4e35ac02f80888017001c0298000800f0554008800d00160064003808b197900660098001002200340058d95262606c40078d9f0042020c015806b1b4a124c605915b1b420064561805700ce0224299401980260044006800b262606c40358da502aa00140018b9300ba165427c8da2801b4c4c00980010362003c0088d9f00d63694249800c800b004c000800f002e001400c8493002201ac6cf8d951b4a003691a800d1b42160c0578c0b0ba200740e3820d0df24012011d0a51cfa01ba00cc005003e357c11b8a6f029100160008005003e003c6b480091aa24c4c02e80a10062026c00c400585e20bbc008800b0042020c015800480430bc400080110016003c6cf849306ba11441be8b931ed2014200fc0fb0001002e000800f1b3e36540178b2e80030084005801301ee008c989800104f6007c6e34023a626003c0404001a626377c1778d23000208f400793131bba2cfc046803d06ca375c38a810d013217446f1401f874201240079313246a010c852801f01d22b2c10f82c11832205c06c40218152002a009d3130026365c007801326263774009800b2626004c0118ddb262648d46ef85130902003c69180010152007c40b81cf167e013c6f18021160608bc6eb83630c7a16ec0b481bb09fd008e009931305de0094011803308360002011c013004e01f4011800f262637746e38b3f03ce376a013c0230026003c9898ddd1b8e2cfc6ed81ab06ca027c3d483bd0e261c541dc812b0c1e375c8e88b0308721d8a012c0130015008e07b801381f6004c01180158a86357a009c011002e3674245802301f6004c02c8d95246a064c0364013801e00540128d53170a356c2898027005235bc29385d1003a1d1c38786f909421504009402980521452013c0271ade00a45ff90510cba198c35a807903c618c46b14029909200a46b140278a4e1ec403283e520ba2ffa012c171004e149c02d8025001a2e52013c091173e01c4013838322650096293805b01290056298800f05de00546d48d5302e201ac0ba801d1cfa43cc24d4015801e009401a80371ab600541218d62806f05c4006806b006e009c60a863d1b7a02741998cca806f003c2938065003a1d646084035964e05c4006806b160a019459d40258006009400e8527006a00340358c1518d242045634035801e356c55c8037011d00962988e7d0de60094293803502e200340359051182900d60078d5b04fa2ae2012c00f004a356c0308ab8804b01ac0574023804a008c639809b183e001c1df4025804a2d14011c0350046009401d804100222ca2020c045164d00ee01a8025165e00d41918023004a1e5435e81fb15e500d601d8023008203ec01a83e7090a00445c28003014e483c08a868e808b01fc00b4041804603ec00b807f1aa100ee07d80850d7a008a01ac383006900e60008b84806b07241674023801e03ec0118d68804b03ec004800f1ad20024011c00f0022367a004c48b005e06ac0048365004643a4012803905f600d435686230cf21c1c2c280412292474420c81e1073e0a44155826f0d2a18cc7a080870a0e40ca01cc1ab06ca14d41e583cd017a106438987150c4a183c02091d1050600e2012c02f03560d9400490e900460fbc0bf85a9004a189c30783cb079a174c0209149007304641558ece80630044658402f801214c4011802f082e122c01883652092398c0948582806300bc0118046805f00bc0118cbc805f0ee41b283bd05f61ab436384fd00120d941de82fb0a621abc6cc85f90b064602004c0311b420d9485183bd05f61ab436384fd0072428c1ec8365077a0bec357803100460bc401783b5008a10dc21c8009199600ec664404599a2011401d853d1b7500be8518365077a0bec35586b5006200cc1788d9907760f9400781e317260e240178377069900e6018924506ca428c1de82fb0d5a1b1c27e836521460ef417d86ab0d6a00c4011804b00720eec1f2848b0621012e1b28031090a01340118177008f32f421c8d98808b10ec04b40399b6e10e4661403186ca008c0d580310072010431287130832112c33e914923a20aac14280f9100e175a01cc03106ca008c1d0803908321c4c38a86af0c1e0bdc8e883210506011201cc039015a0ab201cc29106ca00e417b8321008b02b422680d080730d9435780f8806306ac1b2802305f61ab435786230cf21c1c020914923a2106415580f90522201c8704027801e1812011c0a101f6017200fca310001003e007800b00020bbc11e800f2626365c69180231b8e02340498dd6801f0ff4011874f09b2007c24980111b2a00c46ce80270b0602940238b930636003c92a8ac30106000c01c8b2e804f007c00880311b3a1d3c6d28027063a01145c981cb07061c646d1860321be0f940b480d6808b007c00880231b2a009c1928ac305de000c597819103d5009e00f8011006236740118d9509261d3c025921d02ee180c049841707ca020c022802706fa2cbc5c9807700a3000c5614031803e00440118d95026205746cc401f8916008c07d80531abe) (ReplayFast.packedGroup 3 0x100220012000c003000200b2002c00106c1000e7eb8d6500030004003800b000a167407d80031ac6023c2fc869f00720474658400387fa002c0038001001e03ec6b481a7001a2e1400980031652002427e8d5f0d8648d401140138002001c07d837d09162aec02a8014801b122c3c08078800b000400b80010026001c002800d24b6122c6b7800f1ad2002c0d380191abe00245948003170a1f147a08d6d0cf2006c26f805f007d006691a8f0900f635aa006c00f0032003426e4019800e000407d8aba801b0004245800d000e000400793130032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29623 : (runProg 6 (evenMask 217) (s29623,get4 s29623 0) p29623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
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
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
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
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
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
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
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
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h67 h75 h82 h85 h89 h111 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s29623 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4216,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z5558,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z7216 u25 25) u89 89),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7722 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z357,Z4396,Z357,Z357⟩,⟨(R u32 Z1521 32),Z6749,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u55 (R u49 Z2576 49) 55),(R Z7355 u75 75),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,Z3563⟩,⟨⟨Z647,Z4584,Z647,Z647⟩,⟨(R (R Z1761 u66 66) u114 114),Z6900,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u55 Z2794 55),Z7487,(R u55 Z2794 55),(R u55 Z2794 55)⟩,Z3771⟩,⟨⟨Z1022,Z4943,Z1022,Z1022⟩,⟨(R u55 Z1993 55),(R Z7089 u82 82),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3054,Z7603,Z3054,Z3054⟩,Z4024⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4266,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5727,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2313,(R (R Z7243 u25 25) u89 89),Z2313,Z2313⟩,⟨Z3372,Z7790,Z3372,Z3372⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4446,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1559 96),(R Z6778 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2648,(R (R (R Z7400 u25 25) u82 82) u89 89),Z2648,Z2648⟩,Z3617⟩,⟨⟨Z703,Z4624,Z703,Z703⟩,⟨Z1820,(R Z6952 u82 82),Z1820,Z1820⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z7512 u25 25) u82 82) u89 89),(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,Z3828⟩,⟨⟨Z1099,Z5114,Z1099,Z1099⟩,⟨Z2083,(R (R Z7118 u25 25) u89 89),Z2083,Z2083⟩,⟨Z3108,(R (R (R Z7640 u25 25) u85 85) u89 89),Z3108,Z3108⟩,Z4074⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4306,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1418 32),Z6315,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2349 48),(R (R Z7307 u75 75) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3439⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4484,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1601 96),Z6811,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2687 49),(R Z7427 u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4668,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,(R (R Z6984 u25 25) u89 89),Z1873,Z1873⟩,⟨(R Z2968 u50 50),(R Z7538 u82 82),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3868⟩,⟨⟨Z1159,Z5314,Z1159,Z1159⟩,⟨Z2141,Z7151,Z2141,Z2141⟩,⟨Z3147,(R Z7670 u85 85),Z3147,Z3147⟩,Z4118⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4348,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z6714,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7333 u75 75) u85 85),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3495⟩,⟨⟨Z591,Z4534,Z591,Z591⟩,⟨(R u96 Z1648 96),Z6855,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2754,Z7446,Z2754,Z2754⟩,Z3724⟩,⟨⟨(R Z984 u115 115),Z4718,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1932,(R (R Z7042 u25 25) u89 89),Z1932,Z1932⟩,⟨Z3011,(R (R Z7579 u25 25) u89 89),Z3011,Z3011⟩,Z3978⟩,⟨⟨(R u32 Z1209 32),Z5435,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7181 u75 75),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3202,(R (R Z7703 u25 25) u89 89),Z3202,Z3202⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨Z158,Z4228,Z158,Z158⟩,⟨Z1324,Z5592,Z1324,Z1324⟩,⟨(R u48 Z2249 48),Z7224,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,(R (R Z7730 u25 25) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z379,Z4410,Z379,Z379⟩,⟨(R u32 Z1531 32),Z6754,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u55 (R u49 Z2586 49) 55),(R Z7361 u75 75),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,Z3572⟩,⟨⟨(R Z665 u73 73),Z4592,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1770,(R (R (R Z6921 u25 25) u75 75) u89 89),Z1770,Z1770⟩,⟨(R u55 Z2807 55),(R Z7491 u82 82),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3794⟩,⟨⟨Z1035,Z4951,Z1035,Z1035⟩,⟨(R u111 Z2018 111),Z7098,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3077,Z7611,Z3077,Z3077⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4276,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1380,(R (R Z6057 u25 25) u89 89),Z1380,Z1380⟩,⟨(R Z2319 u47 47),Z7248,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3384,Z7801,Z3384,Z3384⟩⟩,⟨⟨(R u9 Z462 9),Z4458,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1573 32),Z6787,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2652 u50 50),(R Z7406 u82 82),(R Z2652 u50 50),(R Z2652 u50 50)⟩,Z3632⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4638,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1834,(R (R Z6960 u25 25) u89 89),Z1834,Z1834⟩,⟨(R u49 Z2901 49),(R (R (R Z7516 u25 25) u82 82) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3832⟩,⟨⟨Z1104,Z5158,Z1104,Z1104⟩,⟨(R u9 Z2090 9),(R (R Z7122 u25 25) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3117,(R Z7647 u85 85),Z3117,Z3117⟩,Z4084⟩⟩,⟨⟨⟨Z289,Z4320,Z289,Z289⟩,⟨(R u32 Z1425 32),(R Z6351 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2359 48),(R (R Z7313 u75 75) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3455⟩,⟨⟨Z518,Z4492,Z518,Z518⟩,⟨(R u96 Z1605 96),(R (R Z6829 u25 25) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u55 (R u49 Z2694 49) 55),(R Z7432 u85 85),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4678,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6989 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2985,(R Z7550 u82 82),Z2985,Z2985⟩,Z3874⟩,⟨⟨(R u55 Z1164 55),Z5332,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2150,Z7156,Z2150,Z2150⟩,⟨(R Z3154 u121 121),(R (R Z7689 u25 25) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4134⟩⟩,⟨⟨⟨Z330,Z4362,Z330,Z330⟩,⟨Z1474,Z6724,Z1474,Z1474⟩,⟨(R u48 Z2461 48),(R (R Z7342 u75 75) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3501⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z4546,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6866,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2759 u50 50),Z7454,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3741⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨Z1956,(R Z7059 u75 75),Z1956,Z1956⟩,⟨Z3023,(R (R Z7583 u25 25) u89 89),Z3023,Z3023⟩,Z3990⟩,⟨⟨(R u32 Z1216 32),Z5439,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2199,(R Z7188 u82 82),Z2199,Z2199⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7707 u25 25) u89 89),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4246,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1329 u25 25),Z5631,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2259 48),(R Z7233 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,Z7747,Z3331,Z3331⟩⟩,⟨⟨(R Z400 u80 80),Z4426,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1535 32),(R Z6764 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u49 Z2590 49),(R Z7369 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3593⟩,⟨⟨(R Z670 u73 73),Z4600,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z6926 u75 75),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨Z2840,(R Z7499 u82 82),Z2840,Z2840⟩,Z3813⟩,⟨⟨(R Z1039 u82 82),Z4962,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u48 Z2035 48),Z7105,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3087,Z7616,Z3087,Z3087⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4284,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1404,(R Z6177 u82 82),Z1404,Z1404⟩,⟨(R u111 Z2335 111),(R (R Z7293 u75 75) u82 82),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3395,Z7820,Z3395,Z3395⟩⟩,⟨⟨Z471,Z4466,Z471,Z471⟩,⟨(R u32 Z1577 32),(R Z6796 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2674,(R (R Z7412 u25 25) u89 89),Z2674,Z2674⟩,Z3641⟩,⟨⟨Z745,Z4650,Z745,Z745⟩,⟨Z1848,(R Z6972 u85 85),Z1848,Z1848⟩,⟨Z2946,(R (R (R Z7521 u25 25) u82 82) u89 89),Z2946,Z2946⟩,Z3854⟩,⟨⟨Z1141,Z5202,Z1141,Z1141⟩,⟨(R u9 Z2102 9),(R (R Z7127 u25 25) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3126,(R Z7658 u85 85),Z3126,Z3126⟩,Z4096⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4332,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1440 96),(R (R Z6497 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3462⟩,⟨⟨(R u9 Z525 9),Z4506,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1624,(R (R Z6833 u25 25) u89 89),Z1624,Z1624⟩,⟨(R u113 Z2712 113),(R (R Z7436 u25 25) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3703⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4690,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1922,Z7004,Z1922,Z1922⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z7567 u25 25) u85 85) u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3878⟩,⟨⟨(R Z1195 u85 85),Z5362,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2161,(R Z7173 u75 75),Z2161,Z2161⟩,⟨Z3163,(R (R Z7694 u25 25) u89 89),Z3163,Z3163⟩,Z4146⟩⟩,⟨⟨⟨Z346,Z4378,Z346,Z346⟩,⟨Z1502,(R Z6734 u82 82),Z1502,Z1502⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R (R Z7346 u25 25) u75 75) u89 89),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3512⟩,⟨⟨Z621,Z4560,Z621,Z621⟩,⟨Z1712,(R Z6889 u85 85),Z1712,Z1712⟩,⟨Z2775,Z7467,Z2775,Z2775⟩,Z3760⟩,⟨⟨Z993,Z4800,Z993,Z993⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7066 u75 75),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3035,Z7588,Z3035,Z3035⟩,Z4006⟩,⟨⟨(R u96 Z1229 96),Z5450,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2209,(R Z7202 u82 82),Z2209,Z2209⟩,⟨(R u55 Z3229 55),(R (R Z7712 u25 25) u89 89),(R u55 Z3229 55),(R u55 Z3229 55)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨Z186,Z4256,Z186,Z186⟩,⟨Z1352,Z5679,Z1352,Z1352⟩,⟨Z2300,(R (R Z7239 u25 25) u89 89),Z2300,Z2300⟩,⟨Z3339,Z7774,Z3339,Z3339⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4436,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1549 96),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2635,(R Z7378 u75 75),Z2635,Z2635⟩,Z3613⟩,⟨⟨Z694,Z4614,Z694,Z694⟩,⟨(R (R Z1815 u67 67) u115 115),Z6941,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2866,(R (R Z7506 u82 82) u85 85),Z2866,Z2866⟩,Z3821⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5030,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2044 48),(R Z7111 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R (R Z7635 u25 25) u85 85) u89 89),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4064⟩⟩,⟨⟨⟨Z263,Z4294,Z263,Z263⟩,⟨(R Z1411 u75 75),(R (R (R Z6249 u25 25) u75 75) u89 89),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2339,(R Z7301 u75 75),Z2339,Z2339⟩,⟨Z3433,Z7835,Z3433,Z3433⟩⟩,⟨⟨Z497,Z4476,Z497,Z497⟩,⟨(R u32 Z1581 32),(R Z6806 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7421,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3649⟩,⟨⟨Z764,Z4658,Z764,Z764⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6980 u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2958,(R Z7533 u82 82),Z2958,Z2958⟩,Z3861⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5241,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7146,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3134,(R Z7662 u85 85),Z3134,Z3134⟩,Z4104⟩⟩,⟨⟨⟨Z308,Z4340,Z308,Z308⟩,⟨(R u96 Z1450 96),(R (R Z6507 u25 25) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7329 u75 75),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3467⟩,⟨⟨Z567,Z4518,Z567,Z567⟩,⟨(R u32 Z1642 32),(R (R Z6838 u25 25) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2734,(R (R Z7441 u25 25) u89 89),Z2734,Z2734⟩,Z3713⟩,⟨⟨Z943,Z4706,Z943,Z943⟩,⟨Z1927,Z7014,Z1927,Z1927⟩,⟨Z2999,(R Z7572 u85 85),Z2999,Z2999⟩,Z3885⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5431,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2172,(R (R (R Z7177 u25 25) u75 75) u89 89),Z2172,Z2172⟩,⟨Z3184,(R (R Z7698 u25 25) u89 89),Z3184,Z3184⟩,Z4156⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4388,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6740,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R (R Z7351 u25 25) u75 75) u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3521⟩,⟨⟨(R u9 Z630 9),Z4568,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6894,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2782 u114 114),Z7473,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3764⟩,⟨⟨Z1010,Z4921,Z1010,Z1010⟩,⟨Z1977,(R Z7082 u82 82),Z1977,Z1977⟩,⟨(R Z3048 u121 121),Z7594,(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4016⟩,⟨⟨(R u96 Z1238 96),Z5495,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2226 111),(R Z7208 u82 82),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u111 Z3253 111),(R (R Z7717 u25 25) u89 89),(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4220,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1247 96),Z5559,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2243 48),Z7217,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7724 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z374,Z4398,Z374,Z374⟩,⟨(R u32 Z1522 32),(R Z6750 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2577 49),(R Z7357 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3564⟩,⟨⟨Z648,Z4586,Z648,Z648⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6903 u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u55 Z2795 55),Z7488,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3773⟩,⟨⟨Z1024,Z4944,Z1024,Z1024⟩,⟨(R u55 Z1996 55),(R Z7090 u82 82),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3060,Z7605,Z3060,Z3060⟩,Z4026⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4268,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1360,Z5797,Z1360,Z1360⟩,⟨Z2314,(R (R Z7245 u25 25) u89 89),Z2314,Z2314⟩,⟨Z3375,Z7795,Z3375,Z3375⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4450,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1560 96),(R Z6781 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2649 u50 50),(R Z7402 u82 82),(R Z2649 u50 50),(R Z2649 u50 50)⟩,Z3618⟩,⟨⟨Z705,Z4626,Z705,Z705⟩,⟨Z1821,(R Z6954 u82 82),Z1821,Z1821⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z7513 u25 25) u82 82) u89 89),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z3829⟩,⟨⟨Z1100,Z5116,Z1100,Z1100⟩,⟨Z2084,(R (R Z7119 u25 25) u89 89),Z2084,Z2084⟩,⟨Z3109,(R (R (R Z7641 u25 25) u85 85) u89 89),Z3109,Z3109⟩,Z4078⟩⟩,⟨⟨⟨Z277,Z4310,Z277,Z277⟩,⟨(R u32 Z1419 32),Z6319,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2350 48),(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3451⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4486,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1602 96),(R (R (R Z6818 u25 25) u85 85) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2688 49),(R Z7428 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4670,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1892 u33 33),(R (R Z6985 u25 25) u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2970 u50 50),(R Z7539 u82 82),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3869⟩,⟨⟨Z1160,Z5320,Z1160,Z1160⟩,⟨Z2144,Z7152,Z2144,Z2144⟩,⟨Z3151,(R Z7672 u85 85),Z3151,Z3151⟩,Z4126⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4350,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),(R Z6715 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7337 u75 75) u85 85),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3496⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u96 Z1649 96),Z6856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2755 u50 50),Z7451,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3733⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4722,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1934,(R Z7055 u75 75),Z1934,Z1934⟩,⟨Z3012,(R (R Z7580 u25 25) u89 89),Z3012,Z3012⟩,Z3982⟩,⟨⟨(R u32 Z1210 32),Z5436,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7185 u75 75),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7704 u25 25) u89 89),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨Z159,Z4230,Z159,Z159⟩,⟨Z1325,Z5597,Z1325,Z1325⟩,⟨(R u48 Z2253 48),(R (R (R Z7227 u25 25) u85 85) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3322,(R (R Z7731 u25 25) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z380,Z4414,Z380,Z380⟩,⟨(R u32 Z1532 32),Z6755,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u55 (R u49 Z2587 49) 55),(R Z7364 u75 75),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,Z3575⟩,⟨⟨(R Z666 u73 73),Z4594,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1782,(R Z6922 u75 75),Z1782,Z1782⟩,⟨(R u55 Z2809 55),(R Z7492 u82 82),(R u55 Z2809 55),(R u55 Z2809 55)⟩,Z3795⟩,⟨⟨(R Z1036 u82 82),Z4953,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u111 Z2021 111),Z7099,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3078,Z7612,Z3078,Z3078⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4278,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1383 u25 25),(R (R Z6059 u25 25) u89 89),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u111 Z2332 111),Z7265,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3385,Z7802,Z3385,Z3385⟩⟩,⟨⟨(R u9 Z465 9),Z4460,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1574 32),(R Z6793 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2671,(R Z7409 u82 82),Z2671,Z2671⟩,Z3633⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4642,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1840,Z6963,Z1840,Z1840⟩,⟨(R u49 Z2904 49),(R (R (R Z7517 u25 25) u82 82) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3842⟩,⟨⟨Z1105,Z5160,Z1105,Z1105⟩,⟨(R u9 Z2093 9),(R (R Z7123 u25 25) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3118,(R Z7649 u85 85),Z3118,Z3118⟩,Z4086⟩⟩,⟨⟨⟨Z293,Z4322,Z293,Z293⟩,⟨(R u32 Z1426 32),(R (R (R Z6357 u25 25) u82 82) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2360 48),(R (R Z7314 u75 75) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456⟩,⟨⟨Z519,Z4494,Z519,Z519⟩,⟨(R u96 Z1606 96),(R (R Z6830 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2698 49),(R Z7433 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3670⟩,⟨⟨Z894,Z4682,Z894,Z894⟩,⟨Z1918,(R (R Z6990 u25 25) u89 89),Z1918,Z1918⟩,⟨Z2988,(R Z7551 u82 82),Z2988,Z2988⟩,Z3875⟩,⟨⟨(R u55 Z1167 55),Z5339,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2153,Z7157,Z2153,Z2153⟩,⟨(R Z3156 u121 121),(R (R Z7690 u25 25) u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4136⟩⟩,⟨⟨⟨Z334,Z4366,Z334,Z334⟩,⟨Z1480,Z6729,Z1480,Z1480⟩,⟨(R u48 Z2463 48),(R (R (R Z7343 u25 25) u75 75) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3505⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4550,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6868,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2762,Z7455,Z2762,Z2762⟩,Z3756⟩,⟨⟨Z990,Z4745,Z990,Z990⟩,⟨Z1957,(R Z7060 u75 75),Z1957,Z1957⟩,⟨Z3025,(R (R Z7585 u25 25) u89 89),Z3025,Z3025⟩,Z3994⟩,⟨⟨(R u32 Z1218 32),Z5440,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,(R (R Z7191 u25 25) u89 89),Z2203,Z2203⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7709 u25 25) u89 89),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4248,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1330 u25 25),Z5646,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2260 48),(R Z7235 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,Z7753,Z3333,Z3333⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4430,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1546 96),(R (R Z6765 u75 75) u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u49 Z2591 49),(R Z7370 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3594⟩,⟨⟨Z671,Z4602,Z671,Z671⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z6927 u75 75),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u55 Z2841 55),(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3816⟩,⟨⟨(R Z1041 u82 82),Z4979,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u48 Z2038 48),(R (R (R Z7107 u25 25) u85 85) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3093,Z7617,Z3093,Z3093⟩,Z4058⟩⟩,⟨⟨⟨Z247,Z4286,Z247,Z247⟩,⟨(R (R Z1407 u75 75) u89 89),Z6183,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u111 Z2336 111),(R (R Z7295 u75 75) u85 85),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3397,Z7822,Z3397,Z3397⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨(R u32 Z1578 32),(R Z6797 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7414,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3642⟩,⟨⟨(R Z747 u47 47),Z4652,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1854,(R Z6973 u85 85),Z1854,Z1854⟩,⟨Z2950,(R Z7522 u82 82),Z2950,Z2950⟩,Z3855⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5209,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2104 u33 33),Z7129,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3127,(R Z7659 u85 85),Z3127,Z3127⟩,Z4098⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4334,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1444 96),(R (R Z6499 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2364 48),(R Z7323 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3463⟩,⟨⟨(R u9 Z528 9),Z4510,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1632 32),(R (R Z6834 u25 25) u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2713 113),(R (R Z7437 u25 25) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3704⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4696,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1923,Z7007,Z1923,Z1923⟩,⟨(R Z2995 u121 121),(R Z7568 u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3879⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5372,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2162,(R (R Z7174 u75 75) u82 82),Z2162,Z2162⟩,⟨Z3176,(R (R Z7695 u25 25) u89 89),Z3176,Z3176⟩,Z4150⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4382,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1508,Z6735,Z1508,Z1508⟩,⟨(R u49 Z2495 49),(R (R (R Z7347 u25 25) u75 75) u89 89),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3515⟩,⟨⟨Z622,Z4562,Z622,Z622⟩,⟨Z1723,(R (R Z6890 u25 25) u89 89),Z1723,Z1723⟩,⟨Z2776,Z7468,Z2776,Z2776⟩,Z3761⟩,⟨⟨Z999,Z4809,Z999,Z999⟩,⟨(R (R Z1972 u104 104) u110 110),Z7069,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3044,Z7589,Z3044,Z3044⟩,Z4010⟩,⟨⟨(R u96 Z1232 96),Z5453,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2210 u47 47),(R (R (R Z7204 u25 25) u82 82) u89 89),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3234 u47 47),(R (R Z7713 u25 25) u89 89),(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨Z187,Z4258,Z187,Z187⟩,⟨(R (R Z1354 u82 82) u89 89),Z5686,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2303,(R (R Z7240 u25 25) u89 89),Z2303,Z2303⟩,⟨Z3352,Z7775,Z3352,Z3352⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4438,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1556 96),(R Z6770 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2645,(R Z7380 u75 75),Z2645,Z2645⟩,Z3614⟩,⟨⟨Z695,Z4616,Z695,Z695⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6948 u25 25) u82 82) u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2879,(R (R Z7507 u82 82) u85 85),Z2879,Z2879⟩,Z3823⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5060,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2047 48),(R Z7112 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R (R Z7636 u25 25) u85 85) u89 89),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4066⟩⟩,⟨⟨⟨Z267,Z4296,Z267,Z267⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z6293 u82 82),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2340,(R Z7302 u75 75),Z2340,Z2340⟩,⟨Z3434,Z7847,Z3434,Z3434⟩⟩,⟨⟨Z498,Z4478,Z498,Z498⟩,⟨(R u32 Z1582 32),(R (R Z6807 u25 25) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2681,Z7422,Z2681,Z2681⟩,Z3651⟩,⟨⟨(R u111 Z765 111),Z4660,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6981 u85 85),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2959,(R Z7534 u82 82),Z2959,Z2959⟩,Z3863⟩,⟨⟨Z1148,Z5242,Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u121 121),Z7147,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3135,(R Z7665 u85 85),Z3135,Z3135⟩,Z4106⟩⟩,⟨⟨⟨Z309,Z4342,Z309,Z309⟩,⟨(R u96 Z1451 96),(R (R Z6509 u25 25) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7330 u75 75),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3488⟩,⟨⟨Z586,Z4522,Z586,Z586⟩,⟨(R u96 Z1643 96),Z6842,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2748,(R (R Z7442 u25 25) u89 89),Z2748,Z2748⟩,Z3715⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4710,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1929,Z7017,Z1929,Z1929⟩,⟨Z3005,(R Z7573 u85 85),Z3005,Z3005⟩,Z3886⟩,⟨⟨Z1201,Z5432,Z1201,Z1201⟩,⟨Z2182,(R Z7178 u75 75),Z2182,Z2182⟩,⟨Z3189,(R (R Z7699 u25 25) u89 89),Z3189,Z3189⟩,Z4158⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4390,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6742,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2516 113),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3522⟩,⟨⟨(R u9 Z631 9),Z4574,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6895,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2783 u114 114),Z7478,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3765⟩,⟨⟨Z1014,Z4924,Z1014,Z1014⟩,⟨Z1978,(R (R Z7083 u82 82) u85 85),Z1978,Z1978⟩,⟨(R (R Z3049 u115 115) u121 121),Z7597,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4018⟩,⟨⟨(R u96 Z1241 96),Z5513,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u111 Z2227 111),(R Z7209 u82 82),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨(R u111 Z3256 111),(R (R Z7718 u25 25) u89 89),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4222,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1250,Z5563,Z1250,Z1250⟩,⟨(R u48 Z2247 48),Z7220,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7725 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z377,Z4402,Z377,Z377⟩,⟨(R u32 Z1523 32),Z6751,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2578 49),(R Z7359 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3566⟩,⟨⟨Z654,Z4588,Z654,Z654⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6905 u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u55 Z2796 55),(R (R Z7489 u82 82) u85 85),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3774⟩,⟨⟨Z1025,Z4945,Z1025,Z1025⟩,⟨(R u111 Z2014 111),(R (R Z7096 u25 25) u89 89),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3061,Z7607,Z3061,Z3061⟩,Z4032⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4270,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1369,Z6035,Z1369,Z1369⟩,⟨Z2315,(R (R Z7246 u25 25) u89 89),Z2315,Z2315⟩,⟨Z3378,Z7797,Z3378,Z3378⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4452,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1561 96),(R (R Z6782 u25 25) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2650 u50 50),(R Z7403 u82 82),(R Z2650 u50 50),(R Z2650 u50 50)⟩,Z3619⟩,⟨⟨Z714,Z4630,Z714,Z714⟩,⟨Z1822,(R Z6958 u82 82),Z1822,Z1822⟩,⟨(R u49 Z2895 49),(R (R (R Z7514 u25 25) u82 82) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3830⟩,⟨⟨Z1101,Z5122,Z1101,Z1101⟩,⟨(R u9 Z2087 9),(R (R Z7120 u25 25) u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3112,(R (R (R Z7642 u25 25) u85 85) u89 89),Z3112,Z3112⟩,Z4080⟩⟩,⟨⟨⟨Z287,Z4314,Z287,Z287⟩,⟨(R u32 Z1420 32),Z6341,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2351 48),(R (R Z7310 u75 75) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3452⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4488,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1603 96),(R Z6823 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7429 u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3663⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4674,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6986 u25 25) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2971 u50 50),(R Z7545 u82 82),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3870⟩,⟨⟨(R u55 Z1161 55),Z5326,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2145,Z7153,Z2145,Z2145⟩,⟨(R Z3152 u121 121),(R Z7681 u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4128⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4352,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1463,(R (R Z6720 u25 25) u89 89),Z1463,Z1463⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7340 u75 75) u85 85),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3498⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),Z4538,(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1652 96),Z6863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2756 u50 50),Z7452,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3735⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4726,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1943,(R (R Z7056 u75 75) u85 85),Z1943,Z1943⟩,⟨Z3018,(R (R Z7581 u25 25) u89 89),Z3018,Z3018⟩,Z3986⟩,⟨⟨(R u32 Z1212 32),Z5437,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2189,(R Z7186 u75 75),Z2189,Z2189⟩,⟨(R Z3206 u128 128),(R (R Z7705 u25 25) u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨Z160,Z4232,Z160,Z160⟩,⟨Z1327,Z5603,Z1327,Z1327⟩,⟨(R u48 Z2254 48),(R Z7228 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3326,(R (R Z7732 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z385,Z4418,Z385,Z385⟩,⟨(R u32 Z1533 32),Z6757,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u55 (R u49 Z2588 49) 55),(R Z7365 u75 75),(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,Z3589⟩,⟨⟨(R Z667 u73 73),Z4596,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6923 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u55 Z2810 55),(R Z7493 u82 82),(R u55 Z2810 55),(R u55 Z2810 55)⟩,Z3799⟩,⟨⟨(R Z1037 u82 82),Z4959,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z2026 u104 104) u119 119),Z7100,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z3080,Z7613,Z3080,Z3080⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4280,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,(R (R Z6125 u25 25) u89 89),Z1385,Z1385⟩,⟨(R u111 Z2333 111),Z7286,(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3388,Z7810,Z3388,Z3388⟩⟩,⟨⟨(R u9 Z466 9),Z4462,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1575 32),(R (R Z6794 u82 82) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2672,(R Z7410 u82 82),Z2672,Z2672⟩,Z3635⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1843,Z6969,Z1843,Z1843⟩,⟨(R u49 Z2907 49),(R (R (R Z7519 u25 25) u82 82) u89 89),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3847⟩,⟨⟨Z1114,Z5173,Z1114,Z1114⟩,⟨(R u9 Z2096 9),(R (R Z7125 u25 25) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3121,(R Z7651 u85 85),Z3121,Z3121⟩,Z4090⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4326,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1430 32),(R (R (R Z6359 u25 25) u82 82) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2361 48),(R (R Z7318 u75 75) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3458⟩,⟨⟨Z522,Z4498,Z522,Z522⟩,⟨(R u96 Z1607 96),(R (R Z6831 u25 25) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2699 49),(R (R Z7434 u25 25) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3672⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4686,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1919,(R (R Z6991 u25 25) u89 89),Z1919,Z1919⟩,⟨Z2991,(R Z7560 u82 82),Z2991,Z2991⟩,Z3876⟩,⟨⟨Z1180,Z5351,Z1180,Z1180⟩,⟨Z2156,Z7162,Z2156,Z2156⟩,⟨(R Z3157 u121 121),(R (R Z7691 u25 25) u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4138⟩⟩,⟨⟨⟨Z335,Z4370,Z335,Z335⟩,⟨Z1486,Z6730,Z1486,Z1486⟩,⟨(R u48 Z2465 48),(R (R (R Z7344 u25 25) u75 75) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3506⟩,⟨⟨Z618,Z4554,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6887 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,Z7456,Z2768,Z2768⟩,Z3758⟩,⟨⟨Z991,Z4767,Z991,Z991⟩,⟨Z1960,(R Z7061 u75 75),Z1960,Z1960⟩,⟨Z3031,(R (R Z7586 u25 25) u89 89),Z3031,Z3031⟩,Z3998⟩,⟨⟨(R u32 Z1219 32),Z5441,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2204,Z7199,Z2204,Z2204⟩,⟨Z3211,(R (R Z7710 u25 25) u89 89),Z3211,Z3211⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨Z184,Z4250,Z184,Z184⟩,⟨Z1333,Z5662,Z1333,Z1333⟩,⟨(R u48 Z2261 48),(R Z7237 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,Z7769,Z3335,Z3335⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4432,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1547 96),(R Z6766 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2628,(R Z7372 u75 75),Z2628,Z2628⟩,Z3595⟩,⟨⟨Z676,Z4604,Z676,Z676⟩,⟨(R Z1812 u115 115),(R Z6934 u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u55 Z2843 55),(R (R Z7503 u82 82) u85 85),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3817⟩,⟨⟨Z1044,Z4985,Z1044,Z1044⟩,⟨(R u48 Z2039 48),(R Z7108 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z7633 u25 25) u85 85) u89 89),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4060⟩⟩,⟨⟨⟨Z261,Z4288,Z261,Z261⟩,⟨(R Z1408 u89 89),(R (R Z6189 u25 25) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u111 Z2337 111),(R (R (R Z7296 u25 25) u75 75) u89 89),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3399,Z7824,Z3399,Z3399⟩⟩,⟨⟨Z475,Z4470,Z475,Z475⟩,⟨(R u32 Z1579 32),(R Z6799 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7415,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3644⟩,⟨⟨(R Z748 u47 47),Z4654,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1860,(R Z6974 u85 85),Z1860,Z1860⟩,⟨Z2952,(R Z7525 u82 82),Z2952,Z2952⟩,Z3859⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5235,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2110,Z7132,Z2110,Z2110⟩,⟨Z3130,(R Z7660 u85 85),Z3130,Z3130⟩,Z4100⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4336,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z6503 u25 25) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7325 u75 75),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3464⟩,⟨⟨Z531,Z4514,Z531,Z531⟩,⟨(R u32 Z1639 32),(R (R Z6836 u25 25) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2724 113),(R (R Z7438 u25 25) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3708⟩,⟨⟨Z936,Z4700,Z936,Z936⟩,⟨Z1924,Z7008,Z1924,Z1924⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7570 u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3880⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5389,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2170,(R Z7175 u75 75),Z2170,Z2170⟩,⟨Z3179,(R (R Z7696 u25 25) u89 89),Z3179,Z3179⟩,Z4152⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4384,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6737 u25 25) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u49 Z2496 49),(R (R (R Z7348 u25 25) u75 75) u89 89),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3517⟩,⟨⟨(R u9 Z624 9),Z4564,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6892,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2780,Z7469,Z2780,Z2780⟩,Z3762⟩,⟨⟨Z1005,Z4812,Z1005,Z1005⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7071 u25 25) u89 89),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7590,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4012⟩,⟨⟨(R u96 Z1235 96),Z5480,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2211 u47 47),(R Z7205 u82 82),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u111 Z3249 111),(R (R Z7715 u25 25) u89 89),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4262,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5701,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2304,(R (R Z7241 u25 25) u89 89),Z2304,Z2304⟩,⟨Z3357,Z7777,Z3357,Z3357⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4442,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1557 96),(R Z6771 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2646,(R Z7391 u75 75),Z2646,Z2646⟩,Z3615⟩,⟨⟨Z697,Z4618,Z697,Z697⟩,⟨Z1818,(R Z6950 u82 82),Z1818,Z1818⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R Z7509 u82 82) u85 85),(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,Z3824⟩,⟨⟨Z1095,Z5089,Z1095,Z1095⟩,⟨(R u48 Z2048 48),(R Z7113 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,(R (R (R Z7637 u25 25) u85 85) u89 89),Z3105,Z3105⟩,Z4068⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4298,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1413,(R (R Z6305 u25 25) u89 89),Z1413,Z1413⟩,⟨Z2341,(R Z7304 u75 75),Z2341,Z2341⟩,Z3436⟩,⟨⟨Z501,Z4480,Z501,Z501⟩,⟨(R u96 Z1599 96),Z6808,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R (R Z7423 u25 25) u85 85) u89 89),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3653⟩,⟨⟨(R u111 Z766 111),Z4664,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6982 u25 25) u89 89),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2962,(R Z7536 u82 82),Z2962,Z2962⟩,Z3864⟩,⟨⟨Z1151,Z5248,Z1151,Z1151⟩,⟨Z2136,Z7149,Z2136,Z2136⟩,⟨Z3139,(R Z7666 u85 85),Z3139,Z3139⟩,Z4110⟩⟩,⟨⟨⟨Z310,Z4344,Z310,Z310⟩,⟨(R u96 Z1452 96),Z6533,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7331 u75 75),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3489⟩,⟨⟨Z588,Z4526,Z588,Z588⟩,⟨(R u96 Z1644 96),Z6850,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2749,(R (R Z7443 u25 25) u89 89),Z2749,Z2749⟩,Z3716⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4714,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1930,Z7022,Z1930,Z1930⟩,⟨Z3006,(R Z7576 u85 85),Z3006,Z3006⟩,Z3974⟩,⟨⟨(R u32 Z1203 32),Z5433,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7179 u75 75),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3191,(R (R Z7700 u25 25) u89 89),Z3191,Z3191⟩,Z4160⟩⟩,⟨⟨⟨Z353,Z4392,Z353,Z353⟩,⟨Z1519,Z6747,Z1519,Z1519⟩,⟨(R u113 Z2517 113),(R Z7353 u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3524⟩,⟨⟨Z634,Z4578,Z634,Z634⟩,⟨Z1749,Z6896,Z1749,Z1749⟩,⟨(R Z2785 u114 114),Z7481,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3767⟩,⟨⟨Z1015,Z4931,Z1015,Z1015⟩,⟨(R u55 Z1989 55),(R (R (R Z7084 u25 25) u82 82) u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7598,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4020⟩,⟨⟨(R u96 Z1242 96),Z5520,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2229,(R Z7213 u82 82),Z2229,Z2229⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7720 u25 25) u89 89),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4226,Z141,Z141⟩,⟨Z1307,Z5571,Z1307,Z1307⟩,⟨(R u48 Z2248 48),Z7221,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3318,(R (R Z7726 u25 25) u89 89),Z3318,Z3318⟩⟩,⟨⟨Z378,Z4406,Z378,Z378⟩,⟨(R u32 Z1530 32),(R (R Z6753 u25 25) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2579 49),(R Z7360 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3569⟩,⟨⟨Z660,Z4590,Z660,Z660⟩,⟨Z1765,(R (R Z6906 u25 25) u89 89),Z1765,Z1765⟩,⟨(R u55 Z2797 55),(R (R (R Z7490 u25 25) u82 82) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3793⟩,⟨⟨Z1034,Z4946,Z1034,Z1034⟩,⟨Z2016,Z7097,Z2016,Z2016⟩,⟨Z3075,Z7610,Z3075,Z3075⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4274,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1378,(R Z6045 u82 82),Z1378,Z1378⟩,⟨(R Z2318 u47 47),(R (R Z7247 u25 25) u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3380,Z7798,Z3380,Z3380⟩⟩,⟨⟨Z459,Z4454,Z459,Z459⟩,⟨Z1572,Z6786,Z1572,Z1572⟩,⟨(R Z2651 u50 50),(R Z7404 u82 82),(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z3620⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4634,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1828,(R Z6959 u85 85),Z1828,Z1828⟩,⟨(R u49 Z2898 49),(R (R (R Z7515 u25 25) u82 82) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3831⟩,⟨⟨Z1102,Z5150,Z1102,Z1102⟩,⟨Z2089,(R (R Z7121 u25 25) u89 89),Z2089,Z2089⟩,⟨Z3115,(R Z7645 u85 85),Z3115,Z3115⟩,Z4082⟩⟩,⟨⟨⟨Z288,Z4318,Z288,Z288⟩,⟨(R u32 Z1424 32),Z6343,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2352 48),(R (R Z7311 u75 75) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3454⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4490,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1604 96),(R Z6828 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7431 u85 85),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4676,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6987 u25 25) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2984,(R Z7547 u82 82),Z2984,Z2984⟩,Z3873⟩,⟨⟨(R u55 Z1163 55),Z5328,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2146,Z7155,Z2146,Z2146⟩,⟨(R Z3153 u121 121),(R (R Z7688 u25 25) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4130⟩⟩,⟨⟨⟨Z329,Z4354,Z329,Z329⟩,⟨Z1466,Z6723,Z1466,Z1466⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7341 u75 75) u85 85),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3500⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z4542,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6864,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2757 u50 50),Z7453,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3739⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4730,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1950,(R (R (R Z7057 u25 25) u75 75) u89 89),Z1950,Z1950⟩,⟨Z3021,(R (R Z7582 u25 25) u89 89),Z3021,Z3021⟩,Z3988⟩,⟨⟨(R u32 Z1215 32),Z5438,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2192,(R Z7187 u75 75),Z2192,Z2192⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7706 u25 25) u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨Z161,Z4238,Z161,Z161⟩,⟨(R Z1328 u25 25),Z5624,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2255 48),(R Z7231 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,Z7741,Z3328,Z3328⟩⟩,⟨⟨Z391,Z4422,Z391,Z391⟩,⟨(R u32 Z1534 32),Z6758,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2589 49),(R Z7367 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3591⟩,⟨⟨(R Z669 u73 73),Z4598,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z6924 u75 75),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u55 Z2813 55),(R Z7494 u82 82),(R u55 Z2813 55),(R u55 Z2813 55)⟩,Z3810⟩,⟨⟨(R Z1038 u82 82),Z4960,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u48 Z2032 48),Z7101,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3082,Z7615,Z3082,Z3082⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4282,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,(R (R Z6127 u25 25) u89 89),Z1395,Z1395⟩,⟨(R u111 Z2334 111),Z7290,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3394,Z7811,Z3394,Z3394⟩⟩,⟨⟨(R u9 Z469 9),Z4464,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1576 32),(R (R (R Z6795 u25 25) u82 82) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2673,(R Z7411 u85 85),Z2673,Z2673⟩,Z3639⟩,⟨⟨Z735,Z4646,Z735,Z735⟩,⟨Z1847,(R (R (R Z6971 u25 25) u85 85) u89 89),Z1847,Z1847⟩,⟨(R u49 Z2910 49),(R (R (R Z7520 u25 25) u82 82) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3852⟩,⟨⟨Z1137,Z5196,Z1137,Z1137⟩,⟨(R u9 Z2099 9),(R (R Z7126 u25 25) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3124,(R Z7655 u85 85),Z3124,Z3124⟩,Z4094⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4330,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1432 32),(R Z6377 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2362 48),(R (R Z7320 u75 75) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3460⟩,⟨⟨(R u9 Z524 9),Z4502,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1608 96),(R (R Z6832 u25 25) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2700 49),(R (R Z7435 u25 25) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3675⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4688,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1920,Z7001,Z1920,Z1920⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7566 u82 82),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3877⟩,⟨⟨Z1191,Z5357,Z1191,Z1191⟩,⟨Z2159,Z7166,Z2159,Z2159⟩,⟨Z3158,(R (R Z7692 u25 25) u89 89),Z3158,Z3158⟩,Z4142⟩⟩,⟨⟨⟨Z336,Z4374,Z336,Z336⟩,⟨(R Z1489 u25 25),(R Z6732 u75 75),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2467 48),(R (R (R Z7345 u25 25) u75 75) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3510⟩,⟨⟨(R u9 Z619 9),Z4556,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6888,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2774,Z7460,Z2774,Z2774⟩,Z3759⟩,⟨⟨Z992,Z4768,Z992,Z992⟩,⟨Z1969,(R Z7063 u75 75),Z1969,Z1969⟩,⟨Z3032,(R (R Z7587 u25 25) u89 89),Z3032,Z3032⟩,Z4002⟩,⟨⟨(R u32 Z1221 32),Z5442,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,Z7201,Z2205,Z2205⟩,⟨(R u55 Z3222 55),(R (R Z7711 u25 25) u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨Z185,Z4254,Z185,Z185⟩,⟨Z1349,Z5666,Z1349,Z1349⟩,⟨Z2295,(R (R Z7238 u25 25) u89 89),Z2295,Z2295⟩,⟨Z3337,Z7770,Z3337,Z3337⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4434,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1548 96),(R (R Z6767 u75 75) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2634,(R Z7375 u75 75),Z2634,Z2634⟩,Z3596⟩,⟨⟨Z692,Z4606,Z692,Z692⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6935 u25 25) u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u55 Z2844 55),(R (R Z7504 u82 82) u85 85),(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3820⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5014,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2041 48),(R Z7110 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7634 u25 25) u85 85) u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4062⟩⟩,⟨⟨⟨Z262,Z4290,Z262,Z262⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z6191 u25 25) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2338,(R Z7300 u75 75),Z2338,Z2338⟩,⟨Z3432,Z7826,Z3432,Z3432⟩⟩,⟨⟨Z478,Z4474,Z478,Z478⟩,⟨(R u32 Z1580 32),(R Z6800 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7416,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3645⟩,⟨⟨(R Z749 u47 47),Z4656,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6975 u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2956,(R Z7531 u82 82),Z2956,Z2956⟩,Z3860⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5236,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7138,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3131,(R Z7661 u85 85),Z3131,Z3131⟩,Z4102⟩⟩,⟨⟨⟨Z300,Z4338,Z300,Z300⟩,⟨(R u96 Z1446 96),(R (R Z6505 u25 25) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7326 u75 75),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3465⟩,⟨⟨Z565,Z4516,Z565,Z565⟩,⟨(R u32 Z1640 32),(R (R Z6837 u25 25) u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7439 u25 25) u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3710⟩,⟨⟨Z941,Z4702,Z941,Z941⟩,⟨Z1925,Z7011,Z1925,Z1925⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7571 u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3881⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5430,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2171,(R (R Z7176 u75 75) u85 85),Z2171,Z2171⟩,⟨Z3181,(R (R Z7697 u25 25) u89 89),Z3181,Z3181⟩,Z4154⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4386,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6739,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u49 Z2499 49),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3519⟩,⟨⟨Z628,Z4566,Z628,Z628⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6893,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2781 u114 114),Z7472,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3763⟩,⟨⟨Z1009,Z4911,Z1009,Z1009⟩,⟨(R (R Z1976 u104 104) u110 110),Z7081,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7591,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4014⟩,⟨⟨(R u96 Z1236 96),Z5484,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2212 u47 47),(R Z7206 u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3250,(R (R Z7716 u25 25) u89 89),Z3250,Z3250⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4264,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5724,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2312,(R (R Z7242 u25 25) u89 89),Z2312,Z2312⟩,⟨Z3359,Z7781,Z3359,Z3359⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4444,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1558 96),(R Z6774 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2647,(R (R Z7399 u82 82) u85 85),Z2647,Z2647⟩,Z3616⟩,⟨⟨Z702,Z4622,Z702,Z702⟩,⟨Z1819,(R Z6951 u82 82),Z1819,Z1819⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R Z7511 u82 82) u85 85),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z3825⟩,⟨⟨Z1096,Z5101,Z1096,Z1096⟩,⟨(R u48 Z2050 48),(R Z7117 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3106,(R (R (R Z7638 u25 25) u85 85) u89 89),Z3106,Z3106⟩,Z4070⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4302,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1414 32),(R (R Z6307 u25 25) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2346 u110 110),(R Z7306 u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3437⟩,⟨⟨Z504,Z4482,Z504,Z504⟩,⟨(R u96 Z1600 96),Z6809,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2686 49),(R Z7425 u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3656⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4666,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1871,(R (R Z6983 u25 25) u89 89),Z1871,Z1871⟩,⟨Z2965,(R Z7537 u82 82),Z2965,Z2965⟩,Z3866⟩,⟨⟨(R u55 Z1152 55),Z5271,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2138,Z7150,Z2138,Z2138⟩,⟨Z3141,(R Z7668 u85 85),Z3141,Z3141⟩,Z4114⟩⟩,⟨⟨⟨Z320,Z4346,Z320,Z320⟩,⟨(R u96 Z1456 96),Z6713,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3491⟩,⟨⟨Z590,Z4530,Z590,Z590⟩,⟨(R u96 Z1645 96),Z6853,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2750,Z7445,Z2750,Z2750⟩,Z3719⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4716,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1931,(R Z7041 u85 85),Z1931,Z1931⟩,⟨Z3009,(R (R Z7578 u25 25) u89 89),Z3009,Z3009⟩,Z3976⟩,⟨⟨(R u32 Z1206 32),Z5434,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z7180 u75 75),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3193,(R (R Z7702 u25 25) u89 89),Z3193,Z3193⟩,Z4162⟩⟩,⟨⟨⟨Z354,Z4394,Z354,Z354⟩,⟨(R u32 Z1520 32),(R Z6748 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R Z7354 u75 75),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3525⟩,⟨⟨(R u9 Z637 9),Z4582,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R Z1759 u114 114),Z6899,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u55 Z2791 55),Z7486,(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3769⟩,⟨⟨Z1021,Z4940,Z1021,Z1021⟩,⟨Z1990,(R Z7086 u82 82),Z1990,Z1990⟩,⟨Z3052,Z7599,Z3052,Z3052⟩,Z4022⟩,⟨⟨(R u96 Z1244 96),Z5531,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u111 Z2232 111),(R Z7215 u85 85),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7721 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4214⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29623 ok29623)
