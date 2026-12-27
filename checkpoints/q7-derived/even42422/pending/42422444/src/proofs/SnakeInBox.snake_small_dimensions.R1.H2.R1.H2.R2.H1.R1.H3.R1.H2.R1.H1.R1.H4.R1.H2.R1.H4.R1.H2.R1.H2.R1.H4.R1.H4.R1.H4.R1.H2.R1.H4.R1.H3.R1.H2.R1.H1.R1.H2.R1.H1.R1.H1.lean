import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s43398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 7315234853) (lf 837769597188259894) (lf 7315234853) (lf 7315234853)) (node (lf 1053962173398212802) (lf 130849265991713) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1777825) (lf 7748542316153569624078) (lf 1777825) (lf 1777825))) (node (node (lf 112160656195725) (lf 3441009) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416622757) (lf 1080981571400237142) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 7231754255613330292744) (lf 5436448785) (lf 5436448785)) (node (lf 16174948529) (lf 1107967979624955926) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238650327047) (lf 878296495538143256) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415303) (lf 9002902895471056437256) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 130849266090022) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14966579343) (lf 1134996726899245086) (lf 14966579343) (lf 14966579343)) (node (lf 2105505) (lf 141296640294924) (lf 2105505) (lf 2105505)) (node (lf 1810525) (lf 9076689873965052117004) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 891820485607211076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 7449468967) (lf 927843788759089210) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 135247849472033) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081609) (lf 9224470993237368012814) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198713999) (lf 3539321) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258023) (lf 1144052854756982908) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 9002650693891923230728) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1107975676205776932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028833030774806) (lf 1116982327987077144) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091053) (lf 9297996781644673400884) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 639588115450806284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672658288700) (lf 1107994367903711270) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 1080956280485314600) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1098956383061966862) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 675618012786769934) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 1098986069003436100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 1080973872671359048) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 1157560357318737988) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930605) (lf 82470620151830) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059469) (lf 3473791) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655833) (lf 7527046284777389129752) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 7305649318299359805448) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1684415537923154006) (lf 9002893903664964468772) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14698373277) (lf 918823944650850332) (lf 14698373277) (lf 14698373277)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 16711885015) (lf 738667308058443788) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889967) (lf 1108019656671526950) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1324087980348211239) (lf 1080958479508570156) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 141298250334244) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523603999) (lf 9076536752677232869390) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 1098987168515063878) (lf 3408159) (lf 3408159)))) (node (node (node (lf 15944059559947) (lf 3318163) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 981897979403911246) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 1157559258746617938) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735727) (lf 9076680872263355498518) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990681) (lf 927848735286345744) (lf 12147990681) (lf 12147990681)) (node (lf 16711622825) (lf 6715425577628246376478) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 882780298319118344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710125068344) (lf 9002956954059747770404) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12684861581) (lf 819744752982736926) (lf 12684861581) (lf 12684861581)) (node (lf 401441) (lf 9371927890719907987540) (lf 401441) (lf 401441)) (node (lf 138003542139091) (lf 1107962482066243596) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 945866977925742642) (lf 1056889) (lf 1056889))) (node (node (lf 11342749833) (lf 1116988376039227438) (lf 11342749833) (lf 11342749833)) (node (lf 119310502109321) (lf 141298250907684) (lf 119310502109321) (lf 119310502109321)) (node (lf 761889) (lf 1071934784022134798) (lf 761889) (lf 761889)) (node (lf 3195179) (lf 1098993765584830546) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 927848737836482614) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 141303753916454) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 945833994321805326) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 1144031966183538774) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448525) (lf 630578721870413832) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 9224443976037650251798) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 819744752580083736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107765) (lf 9297996778346138517550) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 8781559980984648679432) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067032763) (lf 891820483057057830) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122608365592727) (lf 878297596123529256) (lf 122608365592727) (lf 122608365592727)) (node (lf 1663171) (lf 738668412871671822) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 945832894810177548) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 9224263857341322543172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 981886984287633466) (lf 131403519221903) (lf 131403519221903)) (node (lf 990906280989769924) (lf 1157533969039278148) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16644964552) (lf 7231862349700968775702) (lf 16644964552) (lf 16644964552))) (node (node (lf 113261375783055) (lf 3277179) (lf 113261375783055) (lf 113261375783055)) (node (lf 65424633159703) (lf 7526956208386795044880) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157712302098) (lf 675614713446580232) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 136905641074869) (lf 909817289648783396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416393367) (lf 878288799225069596) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 9298077847537477845046) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 8781289767206029213708) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 1098989367538040870) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3557105701) (lf 783720904101576748) (lf 3557105701) (lf 3557105701)) (node (lf 116561924366530) (lf 882794047717539862) (lf 116561924366530) (lf 116561924366530)) (node (lf 16980353181) (lf 675618016679084046) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 9076870048736472842308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92369178460297) (lf 3277139) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703057) (lf 927853684363739212) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 141300532609094) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 1125982378402299926) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316510998665) (lf 734172510832263184) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 9372062965723380514840) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 8781388844198808289288) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 7748524313849688014884) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119859250970780) (lf 963859940924637212) (lf 119859250970780) (lf 119859250970780)) (node (lf 17114325175) (lf 9298113888429124780108) (lf 17114325175) (lf 17114325175)) (node (lf 14564368537) (lf 7748371178268217606156) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 945863679390810162) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 810743601377476654) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039078920) (lf 882795697723179044) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14967070879) (lf 891790796242862094) (lf 14967070879) (lf 14967070879)) (node (lf 3522847) (lf 9076870049835984470086) (lf 3522847) (lf 3522847)))) (node (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378133375436881971) (lf 1135020366734786638) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8191291231262545068174) (lf 134151224066156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374702) (lf 891795196839772182) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12080873624) (lf 981874338628845584) (lf 12080873624) (lf 12080873624)) (node (lf 4094124083) (lf 9297969755648862617644) (lf 4094124083) (lf 4094124083)) (node (lf 65426915254295) (lf 74774038855688) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130745) (lf 1098968476817391652) (lf 16712130745) (lf 16712130745))) (node (node (lf 14832345229) (lf 900827138461597726) (lf 14832345229) (lf 14832345229)) (node (lf 1564849) (lf 1157559253780561928) (lf 1564849) (lf 1564849)) (node (lf 16846135515) (lf 76973062111244) (lf 16846135515) (lf 16846135515)) (node (lf 2105593) (lf 115455969345586) (lf 2105593) (lf 2105593))) (node (node (lf 3959808045) (lf 837768497676632116) (lf 3959808045) (lf 3959808045)) (node (lf 7969930299079227113608) (lf 1107975676205760545) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 106390194915959185433296928) (lf 7453367389375915655182) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326251) (lf 9224480037820018114642) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 96768634421388) (lf 981884785264377910) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388872717) (lf 111061479538738) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990819) (lf 1071934784022609934) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750411) (lf 3309943) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 1144034163059310682) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 5534662808028219293704) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 90163309232164) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 918823944382414872) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 9298086850338686091310) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164759) (lf 1107960283043561480) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501002938) (lf 1071964470836232230) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270365) (lf 900812295390167080) (lf 270365) (lf 270365)) (node (lf 5167980613) (lf 882794047180668942) (lf 5167980613) (lf 5167980613)) (node (lf 8389369933) (lf 1098955282677858316) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 9076707919149887209540) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 130853696299150) (lf 1144016570873266234) (lf 130853696299150) (lf 130853696299150)) (node (lf 990904631520952460) (lf 1157540566109143108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136355549610152) (lf 738672809508896790) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322647) (lf 7526983229984559317008) (lf 135802505322647) (lf 135802505322647)) (node (lf 1089990970819895490) (lf 675614718144200712) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1117027414004367540) (lf 1098968476816916516) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 119309428007063) (lf 783715955829489692) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309039) (lf 9298140897932261146678) (lf 4228309039) (lf 4228309039)) (node (lf 5973385289) (lf 6051207673089068548108) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609204125884) (lf 1108000964973576230) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3557072901) (lf 900814494413422636) (lf 3557072901) (lf 3557072901)) (node (lf 1468216364308684806) (lf 88520753250326) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 6376087631) (lf 738668407570071566) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 7748542346939895201862) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3391829) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686383) (lf 1080976071694614604) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 141300801044554) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 945838390623223830) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6493974569610265067656) (lf 774708755769425936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639157) (lf 9297933718055750565916) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 891787497707978760) (lf 16443416787) (lf 16443416787)) (node (lf 1144050661371822294) (lf 9076689887159191650340) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1279055281669775372) (lf 1116982328255512604) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 9371806279240076607646) (lf 9372062994310682837068) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9150562459341049888920) (lf 9076536751577721241612) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204310257855) (lf 1107993268392067122) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10920724719606218145828) (lf 918829992434565166) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 110514274869385) (lf 891802896977936420) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587343) (lf 1071934784022036494) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 9224317903835385970762) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3211631) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 981901277938794580) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1157559260625666158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 9224263832052555104278) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 1237015) (lf 1237015)) (node (lf 8254873651) (lf 8043699245025388494892) (lf 8254873651) (lf 8254873651)) (node (lf 65426781003799) (lf 7305793433487435923464) (lf 65426781003799) (lf 65426781003799)) (node (lf 16711884985) (lf 9076870031144286797860) (lf 16711884985) (lf 16711884985))) (node (node (lf 10551960966121102950414) (lf 927848736225869854) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1548465) (lf 738678858970333196) (lf 1548465) (lf 1548465)) (node (lf 138003676356811) (lf 7748515293456293724172) (lf 138003676356811) (lf 138003676356811)) (node (lf 3219847) (lf 134148204101682) (lf 3219847) (lf 3219847))) (node (node (lf 163831125213194) (lf 954862087988478004) (lf 163831125213194) (lf 163831125213194)) (node (lf 1486237360156401674) (lf 107756703236129) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 2105567) (lf 9002893891570336563214) (lf 2105567) (lf 2105567)) (node (lf 3277107) (lf 1126034055449444460) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1144014371850010678) (lf 3288719399) (lf 3288719399)) (node (lf 100344237589254090412032012) (lf 17247862834) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 892965) (lf 9003083042754686468110) (lf 892965) (lf 892965))) (node (node (lf 81605370723237347941498886) (lf 3424633) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508519) (lf 1144046257687216240) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 7305550239107557474312) (lf 14027399313) (lf 14027399313)) (node (lf 8121131061) (lf 945846087204519972) (lf 8121131061) (lf 8121131061))) (node (node (lf 117659959230615) (lf 963859940656201752) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685058221) (lf 9298140893534214635566) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 9224443968341068857352) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 909835981346619430) (lf 2072701) (lf 2072701))) (node (node (lf 1319069) (lf 954855490918711336) (lf 1319069) (lf 1319069)) (node (lf 5704884293) (lf 945844441963970574) (lf 5704884293) (lf 5704884293)) (node (lf 14832853197) (lf 9076897039547911536652) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 9002956971651933814852) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 954873083104755784) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534087) (lf 1098986069003108385) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389533805) (lf 882787994900414486) (lf 8389533805) (lf 8389533805))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135252682399894) (lf 7526974227183351070744) (lf 135252682399894) (lf 135252682399894)) (node (lf 51132995625029) (lf 9224047651573859532808) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511255) (lf 7453367401470543560740) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119309428007049) (lf 878301993364799516) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 5973286937) (lf 9002686724887965515788) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634747966) (lf 137447141638182) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 94569275629730) (lf 954857689941966892) (lf 94569275629730) (lf 94569275629730)) (node (lf 113263121064130) (lf 1157560354231730198) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523604055) (lf 7748371179367729233934) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 945864780647383110) (lf 3473693) (lf 3473693)))) (node (node (node (lf 122891) (lf 3473751) (lf 122891) (lf 122891)) (node (lf 11879653521) (lf 1144026468625399884) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 115459526328402) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648379043718479918) (lf 1107967979624480790) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252833928) (lf 837759150552727568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9298113862040845713436) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 1071931485487153160) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 9002920925262728740900) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958028) (lf 774708756708950046) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056831) (lf 9298140911126400680014) (lf 1056831) (lf 1056831)) (node (lf 52232909905995) (lf 891789696731234316) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881518900173848766) (lf 108858899480626) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318121808009) (lf 963865988708352046) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 909817293339967524) (lf 13490512009) (lf 13490512009)) (node (lf 778333) (lf 882783596854001678) (lf 778333) (lf 778333)) (node (lf 3424553) (lf 1126010965705195594) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479126669) (lf 3309935) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 1144030864524427348) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 1157562559697469558) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323012656) (lf 8781596017478249103382) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47832447000599) (lf 734173610880778264) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705696443) (lf 9371864818334892130348) (lf 137451705696443) (lf 137451705696443)) (node (lf 103367511432038939215052822) (lf 8781532959386884407304) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 108856349179942) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10671546511) (lf 963877533244899358) (lf 10671546511) (lf 10671546511)) (node (lf 1515681) (lf 882782497342234636) (lf 1515681) (lf 1515681)) (node (lf 14698569931) (lf 9224254819355742208012) (lf 14698569931) (lf 14698569931)) (node (lf 3285391) (lf 1108019656671526962) (lf 3285391) (lf 3285391))) (node (node (lf 3288702989) (lf 1080962877555081268) (lf 3288702989) (lf 3288702989)) (node (lf 129207314784459) (lf 141300800765990) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105565) (lf 7748524301755060109326) (lf 2105565) (lf 2105565)) (lf 3391797))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 7315365933) (lf 900819991971561526) (lf 7315365933) (lf 7315365933)) (node (lf 1679437) (lf 141303216980006) (lf 1679437) (lf 1679437)) (node (lf 2105553) (lf 909805197302775822) (lf 2105553) (lf 2105553))) (node (node (lf 112161729937549) (lf 3457393) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702591025317) (lf 1117010366271782998) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 7305541231908302716936) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011731607728) (lf 1125982378402873366) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447049751) (lf 783715955561054232) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 7600896323561772761134) (lf 8389107771) (lf 8389107771)) (node (lf 119311441649815) (lf 9224263824355973709832) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936633724986) (lf 134148203626534) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14966841503) (lf 1144003926154002462) (lf 14966841503) (lf 14966841503)) (node (lf 9445588753034933305504) (lf 1157560353560641548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 7748542315054057996300) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 8781541999571487998020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 4764803079) (lf 4764803079)) (node (lf 7449468943) (lf 927848738104918074) (lf 7449468943) (lf 7449468943)) (node (lf 121509793849485) (lf 141303753916466) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712081577) (lf 9224480000436622770190) (lf 16712081577) (lf 16712081577))) (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258007) (lf 1144052856904466556) (lf 65424633258007) (lf 65424633258007)) (node (lf 50033618214931) (lf 9076437670186895654920) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852433461) (lf 1125990074983694372) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252200188107210760) (lf 1134996726496591896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 9371864822732938641460) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 7453124193896525578252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 1126008766681628710) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 1116985077504344104) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965122) (lf 88520752676886) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832803997) (lf 7305586271203111387150) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 1107993268392394820) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110511187435657) (lf 3539279) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 1117002669690388552) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 1157562556342026308) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 1071939182068547606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015049) (lf 3506559) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639543) (lf 7600842268271616311320) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 7453223270889304653832) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537923153974) (lf 9076680879959936892964) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14698373279) (lf 927831143905607708) (lf 14698373279) (lf 14698373279)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 14564384921) (lf 7231862344203410636812) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889951) (lf 1126035154961088550) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1324083581899038726) (lf 1116987276527599660) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 44535120453641) (lf 90170758414372) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967070935) (lf 9224110705267177717774) (lf 14967070935) (lf 14967070935)) (node (lf 3440927) (lf 1107994367904022598) (lf 3440927) (lf 3440927)))) (node (node (node (lf 24740152582155) (lf 3375457) (lf 24740152582155) (lf 24740152582155)) (node (lf 30240126951443) (lf 1080977171206242382) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405532684431) (lf 1157560358258262098) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 9224254824853300346902) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295474329) (lf 954852740864573456) (lf 14295474329) (lf 14295474329)) (node (lf 16711622809) (lf 7896017198347805163550) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 891787497708077064) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 9076743930354720194596) (lf 16712130805) (lf 16712130805))) (node (node (lf 14832345229) (lf 837759151492251678) (lf 14832345229) (lf 14832345229)) (node (lf 96718788214909369626001440) (lf 9298239996915272777818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853203) (lf 882782497342373900) (lf 14832853203) (lf 14832853203)) (node (lf 1056881) (lf 111057922768946) (lf 1056881) (lf 1056881))) (node (node (lf 11879653513) (lf 1135002774548742190) (lf 11879653513) (lf 11879653513)) (node (lf 13490495625) (lf 1157555957124677668) (lf 13490495625) (lf 13490495625)) (node (lf 1056857) (lf 1098956382189010958) (lf 1056857) (lf 1056857)) (node (lf 3244331) (lf 1126015363751706706) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 954863187500105782) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 141304022384678) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925315) (lf 8781596013080202592270) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3211639) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 1080983768276009050) (lf 16443220149) (lf 16443220149)) (node (lf 14027448521) (lf 8781280757807751200776) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 9076897045045469675542) (lf 16846348531) (lf 16846348531))) (node (node (lf 84023517546408279781031942) (lf 837759151089598488) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 9371783754641110941742) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631447) (lf 945830695786921992) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578660539) (lf 909834881834975270) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191210140627843072142) (lf 810740302842593320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 141296773939214) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 9076743917160580661260) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7748542345840383574084) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 131404458745999) (lf 1080966176089964602) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 909834887673495620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16644964520) (lf 7305649325995941199894) (lf 16644964520) (lf 16644964520))) (node (node (lf 927837191354318991) (lf 3375485) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93696104730989123407855638) (lf 7600743184681767469072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1522266157846519826) (lf 675614714251886600) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 139104664330421) (lf 945846087204618276) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14563877015) (lf 756694358065217564) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 7896134305132256542774) (lf 4228341807) (lf 4228341807)) (node (lf 5973401673) (lf 9002650696090946486284) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975708) (lf 115455969345574) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2751766533) (lf 810742501865848876) (lf 2751766533) (lf 2751766533)) (node (lf 1630279) (lf 891795198249058326) (lf 1630279) (lf 1630279)) (node (lf 9298154428528259072156) (lf 8781325797102559870990) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3424537) (lf 9076897070334237114436) (lf 3424537) (lf 3424537)))) (node (node (node (lf 109961364504713) (lf 3293523) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702701) (lf 954875282128011340) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967755) (lf 1157555959406379078) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792233005) (lf 882787994900512790) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697043081) (lf 734173610343907344) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 14832804051) (lf 9076536749378697986056) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672183) (lf 891802893421166628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14631256220) (lf 963877533110681628) (lf 14631256220) (lf 14631256220)) (node (lf 12819226783) (lf 9371900864724097204300) (lf 12819226783) (lf 12819226783)) (node (lf 16711885001) (lf 738667311950757900) (lf 16711885001) (lf 16711885001)) (node (lf 140204578693311) (lf 107759387836466) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 26940786663461) (lf 819750800632234030) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 882795695575695396) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038159) (lf 909805195020779534) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 9224471024023693590598) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42333143965709) (lf 3490145) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378131176279400466) (lf 1144027565989544014) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8781587041621250719886) (lf 141303619682412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1080995317913600174) (lf 8781541974282720559126) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14228357272) (lf 1080953530431176720) (lf 14228357272) (lf 14228357272)) (node (lf 67624059232307) (lf 7527109346167288709164) (lf 67624059232307) (lf 67624059232307)) (node (lf 52232641470535) (lf 1071931485487251464) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114393) (lf 1107975676206350372) (lf 16712114393) (lf 16712114393))) (node (node (lf 121508719730829) (lf 918823944785068062) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564833) (lf 1157562552315494408) (lf 1564833) (lf 1564833)) (node (lf 122610245066955) (lf 1107962482066341900) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 1071972167417741362) (lf 2105585) (lf 2105585))) (node (node (lf 3959808011) (lf 900818892459933748) (lf 3959808011) (lf 3959808011)) (node (lf 1663051) (lf 1125990077601628196) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 7748515294555805351950) (lf 1827037) (lf 1827037)) (node (lf 3359023) (lf 1099009158747635820) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 103365905588364) (lf 1080963977066709046) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132458639373) (lf 141300800766002) (lf 51132458639373) (lf 51132458639373)) (node (lf 133056612024482) (lf 1098956382189486094) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 25840603750407) (lf 3342711) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796967) (lf 1117024659922944112) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 6051171642093026263048) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 882795691481808932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 927831143637172248) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 9371873826633658515502) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 1125974681821478920) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034554964132026) (lf 1098986069003108390) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 270361) (lf 918826693899681832) (lf 270361) (lf 270361)) (node (lf 42336097181701) (lf 882783600947789838) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241755165) (lf 1107962482066817036) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 9224281871739832057924) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666164743) (lf 3342667) (lf 22541666164743) (lf 22541666164743)) (node (lf 130854635823246) (lf 918844286085726280) (lf 130854635823246) (lf 130854635823246)) (node (lf 990906280989720716) (lf 107762944933956) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16846282987) (lf 8781388851895389683734) (lf 16846282987) (lf 16846282987))) (node (node (lf 82208726765350394861289480) (lf 3473789) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 104465954168982) (lf 6420241635954756255760) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089990970954113218) (lf 8781325793804024987656) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135041812513849524) (lf 1107975676205875236) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12416393353) (lf 878297595318222876) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 8043699252721969889338) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 7231799293808627335180) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 130849266565158) (lf 2089087) (lf 2089087))) (node (node (lf 10773132750418941878276) (lf 918828892922937388) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1468220762355195910) (lf 1098966829831716886) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 8523604059) (lf 7231862345302922264590) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 909835983628353606) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006739467) (lf 3424597) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 1117004868713644108) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967695) (lf 1157555959674814538) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 82470620250134) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674566190327676371080) (lf 783715955024183312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 7822338307344378200092) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771141) (lf 909801896485896200) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371822262) (lf 9224263839749136498724) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1279072873855819788) (lf 1134996726765027356) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 516157) (lf 9372081008709192351820) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 9224110704167666089996) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 1126007667169984562) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920688686960707141640) (lf 927837191689322542) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14027399367) (lf 891802894830452772) (lf 14027399367) (lf 14027399367)) (node (lf 14966972575) (lf 1098956382188912654) (lf 14966972575) (lf 14966972575)) (node (lf 3309863) (lf 1071967769371443274) (lf 3309863) (lf 3309863)))) (node (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 1080980469741125716) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 1108019657409740916) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242064) (lf 909809595349286934) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 17044108140551) (lf 1144003925214478352) (lf 17044108140551) (lf 17044108140551)) (node (lf 11585104751533025091634) (lf 8855355984270085161004) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65427317907527) (lf 7453367386077380771848) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812229816) (lf 9076897052742051069988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960982613844549654) (lf 954852741804097566) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1548449) (lf 1157515273583230988) (lf 1548449) (lf 1548449)) (node (lf 14967070923) (lf 882782500026875916) (lf 14967070923) (lf 14967070923)) (node (lf 3227907) (lf 135247849947186) (lf 3227907) (lf 3227907))) (node (node (lf 163831125229578) (lf 963869287243235380) (lf 163831125229578) (lf 163831125229578)) (node (lf 1486237360290619402) (lf 107762944606246) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1826977) (lf 9076680867865308987406) (lf 1826977) (lf 1826977)) (node (lf 3309875) (lf 9224480056511715786868) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 3288719375) (lf 1144021519950659638) (lf 3288719375) (lf 3288719375)) (node (lf 100344827939109294114897932) (lf 141303216980018) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958533) (lf 9076870019049658892302) (lf 958533) (lf 958533))) (node (node (lf 81605370723245044522893318) (lf 3449251) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34638307680295) (lf 1144046259834699888) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 7453124191697502322696) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 90167201546276) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117659959279767) (lf 963877532842246168) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 9076897037348888281096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 945864778902454310) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319065) (lf 963862690173468712) (lf 1319065) (lf 1319065)) (node (lf 46734412128261) (lf 1071934784021995534) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353243) (lf 9224470992137856385036) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 9076743947946906239044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 963880282359513160) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556295) (lf 1098986072023400516) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194637) (lf 891795194289373206) (lf 7584194637) (lf 7584194637))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 6420178589958019465240) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 738665108229881864) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 7748515306650433257508) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7969822190145161576584) (lf 837759151358033948) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 8855364999165921312826) (lf 8523341855) (lf 8523341855)) (node (lf 8120901657) (lf 9076473701182937939980) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 1099009158747635750) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 98967322140834) (lf 963864889196724268) (lf 98967322140834) (lf 98967322140834)) (node (lf 117661167575234) (lf 90162503909409) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376054815) (lf 738668411462385678) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 9002956972751445442630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 16174686377) (lf 954876381639639118) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 141301337915474) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740299874350) (lf 7305793441184017317910) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 3422740499) (lf 900809545336029200) (lf 3422740499) (lf 3422740499)) (node (lf 12416622745) (lf 9298122869240100470812) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 1098953083654029320) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515480) (lf 9076707901557701165092) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1286285) (lf 878296495940796446) (lf 1286285) (lf 1286285)) (node (lf 499769) (lf 9371927887421373104206) (lf 499769) (lf 499769)) (node (lf 67626072694859) (lf 909804095509151756) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 1071965570347876402) (lf 2105473) (lf 2105473))) (node (node (lf 11879653541) (lf 963877534318641198) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 945846092506480676) (lf 14027399365) (lf 14027399365)) (node (lf 778321) (lf 891790796242960398) (lf 778321) (lf 778321)) (node (lf 3457321) (lf 9076870052035007725642) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 981902377450422358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465169) (lf 6051162634893771505672) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 9076743922658138800150) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 30238650327059) (lf 878288798956634136) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 7600878309163263246382) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 9224254817156718952456) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 111055640870950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12819095703) (lf 981874339568369694) (lf 12819095703) (lf 12819095703)) (node (lf 2105529) (lf 882794047046451212) (lf 2105529) (lf 2105529)) (node (lf 16846119123) (lf 891789699281633292) (lf 16846119123) (lf 16846119123)) (node (lf 3293443) (lf 1126035154961088562) (lf 3293443) (lf 3293443))) (node (node (lf 7315267629) (lf 1116991674574110772) (lf 7315267629) (lf 7315267629)) (node (lf 129207314800843) (lf 115459526115366) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810593) (lf 891790798793261070) (lf 1810593) (lf 1810593)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 918834390481076278) (lf 7315234829) (lf 7315234829)) (node (lf 44535388921925) (lf 141303619682342) (lf 44535388921925) (lf 44535388921925)) (node (lf 1712289) (lf 8781559984283183562766) (lf 1712289) (lf 1712289))) (node (node (lf 112161730035853) (lf 3482023) (lf 112161730035853) (lf 112161730035853)) (node (lf 16443187381) (lf 1135024764781297750) (lf 16443187381) (lf 16443187381)) (node (lf 5436416017) (lf 7453115184498247565320) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9003083047152732979222) (lf 16577896691) (lf 16577896691))) (node (node (lf 84022336846697872777953286) (lf 878297595049787416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415255) (lf 7748542312855034740744) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140443) (lf 135247849472038) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 105014031999119) (lf 774711505823563816) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 725162012908371982) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 909804097791148044) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 9002902928456405270596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3490121) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 954865386523361338) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 141304022384690) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174882985) (lf 738672804811276310) (lf 16174882985) (lf 16174882985))) (node (node (lf 95668115996815) (lf 3219847) (lf 95668115996815) (lf 95668115996815)) (node (lf 34638307581975) (lf 5829855753602429288464) (lf 34638307581975) (lf 34638307581975)) (node (lf 1522266157846528083) (lf 9224011622776840503304) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028053) (lf 882795691481907236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028833030774792) (lf 1144003925751349272) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9298010295745849426076) (lf 8043618185729653817398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798001593970114710) (lf 7748272099076415275020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 111057922768934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 24741763391493) (lf 1134999476013858856) (lf 24741763391493) (lf 24741763391493)) (node (lf 112163609419970) (lf 141297310810134) (lf 112163609419970) (lf 112163609419970)) (node (lf 16980353229) (lf 7453160223793056235534) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 1126007667170312260) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110512261177481) (lf 3195219) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 1135017068199903304) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 1157536168196784198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 1098960780235423766) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697059465) (lf 3539327) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639465) (lf 6715425574329711493144) (lf 3825639465) (lf 3825639465)) (node (lf 14564368595) (lf 7748371176069194350600) (lf 14564368595) (lf 14564368595)) (node (lf 1684412239320891446) (lf 9224254832549881741348) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12483543196) (lf 927848736091652124) (lf 12483543196) (lf 12483543196)) (node (lf 12819292335) (lf 9298140900131284402234) (lf 12819292335) (lf 12819292335)) (node (lf 14564368585) (lf 7305649320498383061004) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889919) (lf 891820483057057842) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1324087979945549830) (lf 1135001675037114412) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 99135164195684672269221896) (lf 141298250432548) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967070927) (lf 78068681326606) (lf 14967070927) (lf 14967070927)) (node (lf 3473695) (lf 1126008766681940038) (lf 3473695) (lf 3473695)))) (node (node (node (lf 42334217674763) (lf 3408225) (lf 42334217674763) (lf 42334217674763)) (node (lf 32439150206995) (lf 1117005968225271886) (lf 32439150206995) (lf 32439150206995)) (node (lf 131406606491791) (lf 1157562557281550418) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 7453376400973216923670) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295670937) (lf 963859940119330832) (lf 14295670937) (lf 14295670937)) (node (lf 9150418326558640242840) (lf 7527055302971760164908) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106587207) (lf 909801896485994504) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 9224317882944665042980) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14832607389) (lf 878304192522305566) (lf 14832607389) (lf 14832607389)) (node (lf 1564861) (lf 74775448141832) (lf 1564861) (lf 1564861)) (node (lf 138003542139083) (lf 891789696731332620) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105599) (lf 1071967769371164722) (lf 2105599) (lf 2105599))) (node (node (lf 12416524425) (lf 1144009973803499566) (lf 12416524425) (lf 12416524425)) (node (lf 14027399305) (lf 1098968479837356068) (lf 14027399305) (lf 14027399305)) (node (lf 729121) (lf 1107963581577969678) (lf 729121) (lf 729121)) (node (lf 3260715) (lf 9003083080138081812562) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1161938600137375748) (lf 3440961) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 846773498580074636) (lf 963870386754863158) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458688525) (lf 107762944606258) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925283) (lf 9076743918260092289038) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 1117012565295038554) (lf 16443154597) (lf 16443154597)) (node (lf 16174948559) (lf 9076428662987640897544) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 9224470997635414523926) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 878304192119652376) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 8855364992568851546158) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 8781596009781667708936) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134042) (lf 945863679390810150) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1318945) (lf 819747502097350696) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 78073983025166) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 9224317869750525509644) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 909834884116725828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 104465417232526) (lf 1116994973108994106) (lf 104465417232526) (lf 104465417232526)) (node (lf 936861435992506508) (lf 1157536168062566468) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16107765928) (lf 7453223278585886048278) (lf 16107765928) (lf 16107765928))) (node (node (lf 113261375897743) (lf 3391869) (lf 113261375897743) (lf 113261375897743)) (node (lf 93696104730989123407757334) (lf 5829873768000938803216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410953392339) (lf 7305586267904576503816) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 90167201644580) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 101715094462601) (lf 878294296783290396) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341791) (lf 9150512902146787754038) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 9076437672385918910476) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345000124) (lf 1071972167417741350) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3557138469) (lf 819749701120606252) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 909815645481811990) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 9076473702282449567758) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 9224471022924181962820) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438246537) (lf 3342675) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702697) (lf 963882481382768716) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 1157562556476244038) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 891795194289471510) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 878288798419763216) (lf 114910844559501) (lf 114910844559501)) (node (lf 8120639529) (lf 7526983236581629083676) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 74770146443272) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 8781541981979301953572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14631256222) (lf 981874339434151964) (lf 14631256222) (lf 14631256222)) (node (lf 17114325167) (lf 9298140910026889052236) (lf 17114325167) (lf 17114325167)) (node (lf 14564270233) (lf 8781388846397831544844) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388959) (lf 1071964470836232242) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 31338833174565) (lf 837765199141748782) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 1157532867380150308) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587351) (lf 945833992576614414) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 9224480031222948347974) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217707533) (lf 3514795) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378133375302656018) (lf 1144027568137027662) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8781650092566125297806) (lf 141303753916524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788145326) (lf 9002902903167637831702) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14228553880) (lf 1116982327450206224) (lf 14228553880) (lf 14228553880)) (node (lf 8254890043) (lf 8855274919476792344620) (lf 8254890043) (lf 8254890043)) (node (lf 65426781003847) (lf 1107960283043086344) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 1125990074984267812) (lf 16712114361) (lf 16712114361))) (node (node (lf 1302559) (lf 918841536971112478) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 725162012774154252) (lf 2105535) (lf 2105535)) (node (lf 138003676356819) (lf 7305793435686459179020) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162371) (lf 1108000964973576242) (lf 3162371) (lf 3162371))) (node (node (lf 163831125229612) (lf 918833290969448500) (lf 163831125229612) (lf 163831125229612)) (node (lf 50033081294923) (lf 1157562554194542628) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 882783599538503694) (lf 1827033) (lf 1827033)) (node (lf 3195187) (lf 1108016358136594540) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 103365704188044) (lf 1116992774085738550) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928551661581) (lf 141301337702450) (lf 59928551661581) (lf 59928551661581)) (node (lf 958573) (lf 1107963581578444814) (lf 958573) (lf 958573))) (node (node (lf 43433863667727) (lf 3375481) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508531) (lf 1135039058432458864) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432081) (lf 639585916427550728) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 891802890870767652) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100066162573463) (lf 927848735823216664) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107357) (lf 9150548926545760272430) (lf 12685107357) (lf 12685107357)) (node (lf 122609976533143) (lf 9003083039456151584776) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298289549712696230074) (lf 1107993268392067110) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270353) (lf 927833893154439208) (lf 270353) (lf 270353)) (node (lf 5704851525) (lf 1157533965415399438) (lf 5704851525) (lf 5704851525)) (node (lf 8389369885) (lf 1125976880844734476) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 945863681135755332) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293829) (lf 3391821) (lf 22541129293829) (lf 22541129293829)) (node (lf 1450033) (lf 918844288233209928) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 141300398391364) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 9076536757075279380502) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135252682408119) (lf 7527046280379342618640) (lf 135252682408119) (lf 135252682408119)) (node (lf 1744981) (lf 9002686722688942260232) (lf 1744981) (lf 1744981)) (node (lf 1135043461982617780) (lf 1125990074983792676) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14563877001) (lf 810737553593761820) (lf 14563877001) (lf 14563877001)) (node (lf 8523341879) (lf 8855355991966666555450) (lf 8523341879) (lf 8523341879)) (node (lf 5973385241) (lf 7453160222693544607756) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 134148204101670) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 918841537910636588) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849094) (lf 1107967979624341526) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 6376087583) (lf 7305649321597894688782) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 9002920943954426413126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 1135019267223158860) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 1157560357721391178) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826438094895) (lf 1071939182068645910) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850316) (lf 810737552788455440) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9298077833243826683932) (lf 12416639129) (lf 12416639129)) (node (lf 14564368581) (lf 945830694041731080) (lf 14564368581) (lf 14564368581)) (node (lf 1117028513516011702) (lf 7748542328248197529636) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1279072875734892573) (lf 1144003926019784732) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 516145) (lf 9150548944137946316878) (lf 516145) (lf 516145)) (node (lf 51133398278219) (lf 76969169698828) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445881521099733975230) (lf 909835981346619442) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10920724719606218145800) (lf 927848737299611694) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614601) (lf 1157533966891794468) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114587295) (lf 1107963581577871374) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 1098989367538319434) (lf 3326247) (lf 3326247)))) (node (node (node (lf 81000834017453136196747268) (lf 3260783) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661834789) (lf 1117009266760155220) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465229) (lf 1157560360539963508) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323242032) (lf 9076707893861119770646) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 30238650343447) (lf 734172511369134104) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 9150503889449974857772) (lf 16845873339) (lf 16845873339)) (node (lf 65426780905495) (lf 7748515291257270468616) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 9224480012531250675748) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613844549646) (lf 954870333990141982) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105533) (lf 88520081686540) (lf 2105533) (lf 2105533)) (node (lf 16846151899) (lf 9002893890470824935436) (lf 16846151899) (lf 16846151899)) (node (lf 3252619) (lf 137447141638194) (lf 3252619) (lf 3252619))) (node (node (lf 1417261) (lf 963877534721294388) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 107760797122598) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810649) (lf 9224254820455253835790) (lf 1810649) (lf 1810649)) (lf 3326259)))) (node (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 4228243495) (lf 900822190994817082) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 134151224066098) (lf 114912724082885) (lf 114912724082885)) (node (lf 958501) (lf 9224443971639603740686) (lf 958501) (lf 958501))) (node (node (lf 96217938927759) (lf 3473785) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161715) (lf 1135043456478969976) (lf 65425170161715) (lf 65425170161715)) (node (lf 8855378520966094717072) (lf 639585921125171208) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566549) (lf 1071946878649942052) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 981874339165716504) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 9372062977818008420398) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 9224479997138087886856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 108858899480614) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 963877533915988008) (lf 1319057) (lf 1319057)) (node (lf 5167947781) (lf 1071934785297694734) (lf 5167947781) (lf 5167947781)) (node (lf 14832853149) (lf 6051207674188580175886) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 9224317900536851087428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 963880284506996808) (lf 7583703087) (lf 7583703087)) (node (lf 43435743043599) (lf 1157559257807093828) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 909809593067290646) (lf 7584194605) (lf 7584194605))) (node (node (lf 79724190736521) (lf 3408255) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 6641539518842936737816) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230546) (lf 738665109035188232) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440148023) (lf 882795694166409252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12550660253) (lf 900809546141335580) (lf 12550660253) (lf 12550660253)) (node (lf 12819325111) (lf 9298086856935755857978) (lf 12819325111) (lf 12819325111)) (node (lf 14564384981) (lf 9224047653772882788364) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186097745982) (lf 1108016358136594470) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 98967590576290) (lf 963877534184423468) (lf 98967590576290) (lf 98967590576290)) (node (lf 117661570228418) (lf 90170758316068) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604047) (lf 8781388847497343172622) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 9076743949046417866822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 614411) (lf 3391835) (lf 614411) (lf 614411)) (node (lf 16174686353) (lf 963883580894396494) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 1071972170840522834) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 7748515298953851863062) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5570224147) (lf 918823943845543952) (lf 5570224147) (lf 5570224147)) (node (lf 16711622837) (lf 6420241643651337650206) (lf 16711622837) (lf 16711622837)) (node (lf 16443482325) (lf 1107960283042988040) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445950812216) (lf 945846088949710884) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1548445) (lf 783715955963707422) (lf 1548445) (lf 1548445)) (node (lf 499761) (lf 9372062995410194464846) (lf 499761) (lf 499761)) (node (lf 12765696389844770185298) (lf 76973062012940) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056895) (lf 1098987168514752562) (lf 1056895) (lf 1056895))) (node (node (lf 101716168319113) (lf 981880387217866798) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 1157540563961659428) (lf 114912455598217) (lf 114912455598217)) (node (lf 1056863) (lf 909805195020877838) (lf 1056863) (lf 1056863)) (node (lf 3506473) (lf 9076897073632771997770) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136882) (lf 981902379597906006) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436448841) (lf 630578717172793352) (lf 5436448841) (lf 5436448841)) (node (lf 16175194321) (lf 9224317875248083648534) (lf 16175194321) (lf 16175194321))) (node (node (lf 47830836371475) (lf 756694357796782104) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094124085) (lf 7896026214343152943150) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415315) (lf 891787500258377736) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 115454224252966) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14966579351) (lf 1080953531370700830) (lf 14966579351) (lf 14966579351)) (node (lf 1450145) (lf 1157532865769537548) (lf 1450145) (lf 1450145)) (node (lf 16846119115) (lf 8781541968785162420236) (lf 16846119115) (lf 16846119115)) (node (lf 3318163) (lf 7453376426261984362564) (lf 3318163) (lf 3318163))) (node (node (lf 4094009381) (lf 1135006073083625524) (lf 4094009381) (lf 4094009381)) (node (lf 1053955576194228418) (lf 141301337702438) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1777873) (lf 8781541969884674048014) (lf 1777873) (lf 1777873)) (lf 3359031))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 927841589735833654) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 135247849373729) (lf 59928551710789) (lf 59928551710789)) (node (lf 9445732885817342951584) (lf 9076707889463073259534) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453732493) (lf 3506545) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058213) (lf 1144031964036055126) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 7748263089678137262088) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 9076870023447705403414) (lf 16846332147) (lf 16846332147))) (node (node (lf 84023517438318590189256710) (lf 810737553325326360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074909) (lf 8855274920576303972398) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 909801898767892488) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140411) (lf 137447141163046) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 122606218043535) (lf 783718705078321192) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 738678859104550926) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 9076707888363561631756) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 9076689904751377694788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3539273) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 963872585778118714) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 891820489163980868) (lf 121509793800333) (lf 121509793800333)) (node (lf 16711753897) (lf 738672805616582678) (lf 16711753897) (lf 16711753897))) (node (node (lf 113260302041231) (lf 3244411) (lf 113260302041231) (lf 113260302041231)) (node (lf 65425170161703) (lf 6420151563962208682000) (lf 65425170161703) (lf 65425170161703)) (node (lf 1522263958689046546) (lf 6051207670890045292552) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 139104933028021) (lf 891802890870865956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268893321) (lf 734173611149213724) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 9297996782744185028662) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 639588120148426764) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 1071967769371164710) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3020234789) (lf 1144006675268616232) (lf 3020234789) (lf 3020234789)) (node (lf 116561655931074) (lf 141297310908438) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832738461) (lf 7748308128972945932302) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 9003083072441500418116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3227987) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 1144024267454660680) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 945864784204152902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389500973) (lf 1107967979624382486) (lf 8389500973) (lf 8389500973))) (node (node (lf 114910844559503) (lf 734170311808974864) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639449) (lf 7896017195049270280216) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 738665112927502344) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537855774774) (lf 7453376408669798318116) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14631026844) (lf 954852741669879836) (lf 14631026844) (lf 14631026844)) (node (lf 12819292319) (lf 9298239979323086733370) (lf 12819292319) (lf 12819292319)) (node (lf 16711885013) (lf 7453223273088327909388) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824415) (lf 909834881834975282) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1324087980348203014) (lf 1144008874291871788) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12101460473106039095304) (lf 882795691481792545) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587355) (lf 882783596853903374) (lf 17114587355) (lf 17114587355)) (node (lf 3490079) (lf 9003083073541012045894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740152582149) (lf 3440993) (lf 24740152582149) (lf 24740152582149)) (node (lf 32439284424723) (lf 1117005970372755534) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297862) (lf 141303216980076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374734) (lf 7748524306153106620438) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295670941) (lf 963877532305375248) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 6862999537914772619308) (lf 1531963) (lf 1531963)) (node (lf 65426915254343) (lf 945830694041829384) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130777) (lf 1071946878650515492) (lf 16712130777) (lf 16712130777))) (node (node (lf 12684861581) (lf 900809546275553310) (lf 12684861581) (lf 12684861581)) (node (lf 1564857) (lf 945844441561317384) (lf 1564857) (lf 1564857)) (node (lf 14832853195) (lf 909804095509250060) (lf 14832853195) (lf 14832853195)) (node (lf 2105597) (lf 1107996566926999602) (lf 2105597) (lf 2105597))) (node (node (lf 828759099802157192) (lf 819754099167117364) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14564270217) (lf 1157559255659610148) (lf 14564270217) (lf 14564270217)) (node (lf 663585) (lf 7305793436785970806798) (lf 663585) (lf 663585)) (node (lf 3309867) (lf 9076870056433054236754) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1589410) (lf 3473729) (lf 1589410) (lf 1589410)) (node (lf 103365905588388) (lf 963877534855512118) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928551710733) (lf 141300398063666) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990851) (lf 9224317870850037137422) (lf 1990851) (lf 1990851))) (node (node (lf 43433863553039) (lf 3277175) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 1135026963804553306) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448465) (lf 9224002615577585745928) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 9224480004834669281302) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171548823) (lf 900809545872900120) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 118211661586583) (lf 1071931485487726600) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034555501134010) (lf 107759387836454) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270367) (lf 837761900606865448) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 882783596853862414) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1071933684510982156) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 9002920942854914785348) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 130854635831471) (lf 1135009371618508858) (lf 130854635831471) (lf 130854635831471)) (node (lf 990906280989769868) (lf 945863684692525124) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16644636840) (lf 7748371183765775745046) (lf 16644636840) (lf 16644636840))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 6346391609265000529936) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089988771796639938) (lf 7453160220494521352200) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1135043461982863540) (lf 1071946878650040356) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 119307280507017) (lf 774708756574732316) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341883) (lf 9150566945342316298294) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 9224011624975863758860) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 1098993765584617510) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3020201989) (lf 837764099630121004) (lf 3020201989) (lf 3020201989)) (node (lf 1468220762757857351) (lf 1157536164975558678) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087639) (lf 738668406764765198) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 9224480030123436720196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109962438312073) (lf 3375445) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702673) (lf 981896879892283468) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 1157540566511796298) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 909809593067388950) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559497) (lf 756694357259911184) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639513) (lf 8855211860285916020764) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 882780298319020040) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 9002902910864219226148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 1080953531236483100) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 16711884953) (lf 9002749775282748817420) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388927) (lf 1098986069003108402) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 22542605918217) (lf 900815593925050414) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 891802890870751265) (lf 13490512069) (lf 13490512069)) (node (lf 14967038111) (lf 78072573640718) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 9076743951245441122378) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217674757) (lf 3539297) (lf 42334217674757) (lf 42334217674757)) (node (lf 1378133375436873746) (lf 963886879429279828) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8781650092566125265038) (lf 141304022384748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696787118) (lf 9076689879462610255894) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14228553884) (lf 1134996725959720976) (lf 14228553884) (lf 14228553884)) (node (lf 4228341811) (lf 9297996777246626889772) (lf 4228341811) (lf 4228341811)) (node (lf 47834326425623) (lf 1125974681821003784) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 9003083054849314373668) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551816850933027094542) (lf 927831144039825438) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1548473) (lf 675616918576742412) (lf 1548473) (lf 1548473)) (node (lf 14967070931) (lf 7453367388276404027404) (lf 14967070931) (lf 14967070931)) (node (lf 3195139) (lf 1126015363751493682) (lf 3195139) (lf 3195139))) (node (node (lf 163830319906826) (lf 927840490224205876) (lf 163830319906826) (lf 163830319906826)) (node (lf 1486230763086635018) (lf 17247387686) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1827025) (lf 8781532962685419290638) (lf 1827025) (lf 1827025)) (node (lf 3227955) (lf 1108019656671527020) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1135007172595253302) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 10805411890) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892997) (lf 1125977980356362254) (lf 892997) (lf 892997))) (node (node (lf 81605370651179753903570950) (lf 3408249) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339772698647) (lf 1135039060579942512) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 639585917232857096) (lf 16174948553) (lf 16174948553)) (node (lf 8121131093) (lf 909817289648685092) (lf 8121131093) (lf 8121131093))) (node (node (lf 117658348617879) (lf 954852741401444376) (lf 117658348617879) (lf 117658348617879)) (node (lf 16980091067) (lf 9371909855430677545006) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068439) (lf 9076870015751124008968) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372076526007534436538) (lf 1126007667169984550) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319071) (lf 927848736896958504) (lf 1319071) (lf 1319071)) (node (lf 4899512325) (lf 1157536164438687758) (lf 4899512325) (lf 4899512325)) (node (lf 14832853205) (lf 9076870017950147264524) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 8781596042767016542276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666164741) (lf 3440973) (lf 22541666164741) (lf 22541666164741)) (node (lf 3288719405) (lf 927851485340483656) (lf 3288719405) (lf 3288719405)) (node (lf 44535523139599) (lf 1157555959272161348) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250187) (lf 82466727837718) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135252279746710) (lf 9371864802941729341456) (lf 135252279746710) (lf 135252279746710)) (node (lf 48933972369477) (lf 9076473698983914684424) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 7305793448880598712356) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 819744752848519196) (lf 14564139161) (lf 14564139161)) (node (lf 4228243487) (lf 9298077849736501100602) (lf 4228243487) (lf 4228243487)) (node (lf 8120901705) (lf 675616917167456268) (lf 8120901705) (lf 8120901705)) (node (lf 69827243728991) (lf 135247849947174) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 810742502202319010) (lf 927836092177694764) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 118211393167559) (lf 1107967980363235350) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054863) (lf 7453223274187839537166) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 9076707920249398837318) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 5033271307) (lf 5033271307)) (node (lf 16174686381) (lf 1144026466477916236) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717255) (lf 1157562556744679498) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648386740367253550) (lf 1098960780235522070) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674638256168252850312) (lf 819744752043212816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9371864809538799108124) (lf 16711622839) (lf 16711622839)) (node (lf 16443449557) (lf 74774038757384) (lf 16443449557) (lf 16443449557)) (node (lf 1144050111280234678) (lf 909817291930681380) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10478164998020239958028) (lf 756694358199435294) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516129) (lf 9371909873022863589454) (lf 516129) (lf 516129)) (node (lf 67626206978123) (lf 882782497342275596) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445881521099197104318) (lf 945864778902454322) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10920724719606218129416) (lf 954858789453594670) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270279) (lf 909817289648668705) (lf 14564270279) (lf 14564270279)) (node (lf 9371950412022486253726) (lf 1125977980355788814) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375401) (lf 1107996566927278154) (lf 3375401) (lf 3375401)))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299827) (lf 1135023665269669972) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465225) (lf 1157562559563251828) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991998988336) (lf 945838392368316438) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47830836387863) (lf 878287699444989976) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 9298077842039919706156) (lf 16845889723) (lf 16845889723)) (node (lf 103367511432038939215151126) (lf 882780301003620360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 107756703334438) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550765582) (lf 963859941058854942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 76974471397388) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 9076680866765797359628) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 1108016358136594482) (lf 3260675) (lf 3260675))) (node (node (lf 3288703013) (lf 981883685752750132) (lf 3288703013) (lf 3288703013)) (node (lf 129206509478091) (lf 141300398063654) (lf 129206509478091) (lf 129206509478091)) (node (lf 1810641) (lf 7453376396575170412558) (lf 1810641) (lf 1810641)) (lf 3375413)))) (node (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 3154436111) (lf 918836589504331834) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082829) (lf 141303619682354) (lf 114912724082829) (lf 114912724082829)) (node (lf 565285) (lf 9076897040647423164430) (lf 565285) (lf 565285))) (node (node (lf 113810124972175) (lf 3506553) (lf 113810124972175) (lf 113810124972175)) (node (lf 30239992635415) (lf 1144050655733727352) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 8781289765007005958152) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1098968476816818212) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330573015638421454856) (lf 1080953530968047640) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 6051171644292049518604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 1071965570347876390) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351843) (lf 981877088682983464) (lf 1351843) (lf 1351843)) (node (lf 5704818693) (lf 1157555955648282638) (lf 5704818693) (lf 5704818693)) (node (lf 14832804045) (lf 675618011981463566) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 1071964470836559940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926082057) (lf 3440975) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 981894680869027912) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 1107993268392067105) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930637) (lf 945838390623125526) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015053) (lf 3441023) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655849) (lf 7600770210677578252312) (lf 3825655849) (lf 3825655849)) (node (lf 12544308436063486623812) (lf 7231862342004387381256) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 69826975031351) (lf 8781532974780047196196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14698143901) (lf 900827138327379996) (lf 14698143901) (lf 14698143901)) (node (lf 12819325103) (lf 9371873833230728282170) (lf 12819325103) (lf 12819325103)) (node (lf 14564384969) (lf 738667307253137420) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711701987074490430) (lf 1126030756914511910) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 30239724216359) (lf 981879287706239020) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 90168610832420) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 9002749776382260445198) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 1071965570348187718) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 963883583041880142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131406606491847) (lf 1098993768604794962) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735759) (lf 882787997585014806) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5570453523) (lf 927831143100301328) (lf 5570453523) (lf 5570453523)) (node (lf 12416524441) (lf 7527046288075924013086) (lf 12416524441) (lf 12416524441)) (node (lf 16443416773) (lf 1125974681820905480) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259286072) (lf 8781596025174830497828) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1810589) (lf 810737553727979550) (lf 1810589) (lf 1810589)) (node (lf 499745) (lf 9298140914424935563348) (lf 499745) (lf 499745)) (node (lf 12765696389844770185290) (lf 1071933684510408716) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056893) (lf 1107994367903711282) (lf 1056893) (lf 1056893))) (node (node (lf 12416524453) (lf 1080959579020197934) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 90170758889508) (lf 14564270277) (lf 14564270277)) (node (lf 778273) (lf 78072573739022) (lf 778273) (lf 778273)) (node (lf 3522857) (lf 9224480033421971603530) (lf 3522857) (lf 3522857)))) (node (node (node (lf 94568470151309) (lf 3408241) (lf 94568470151309) (lf 94568470151309)) (node (lf 11363716799950966136868) (lf 1080981569252753494) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965261) (lf 630578717978099720) (lf 7583965261) (lf 7583965261)) (node (lf 16175194289) (lf 1098960780235997206) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832446984211) (lf 774708756306296856) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124077) (lf 8855256906177794457646) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748119) (lf 8781541966586139164680) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936701104186) (lf 7248166950) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12819095695) (lf 1116982328389730334) (lf 12819095695) (lf 12819095695)) (node (lf 2105521) (lf 909815644810723340) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029675210) (lf 9002902897670079692812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 7748524331441874059332) (lf 3326211) (lf 3326211))) (node (node (lf 3020201997) (lf 1144013272338382900) (lf 3020201997) (lf 3020201997)) (node (lf 1053962173263995074) (lf 17247862822) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2105561) (lf 9076689875064563744782) (lf 2105561) (lf 2105561)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p43398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d2e0f081ba95f32be461a427f870a09fa591c55b22152be630f8be095af3064636837b06da44ba0ddc19f03752ade620840718a9296635787fb81ce1ab21d4cc231772302213fc4df075106d63b58765169e1d9c5a98639036a2f843b28a590ff60ea413f47fb836a2f8413f81b50ed21d945a8876716a61fec591869509be31aa3fdc37b06ea427a1c0c3e3074909fe30f8c34836b44cc1c087650ed22d443b38b5304fe1a543498b23169606d4073808484ff0e0402f81a10ed21d945a8876716a609fc55b87fb15ae02142ca830f036a2c8c164819121391fee1c0876514ae1d9c5a9876b169e01dc57c864120c231aa13fc7650ece2d4c3b58b4f04fe06d457c8641051a31aa13fc765032a0e0402f81a10ed22d443b38b5316460c24164827f0ff61e0c3db815b22262b5a1c0c7690eca2d443b38b530ed62d3c8988b23225644cc0da838115f22b5c3208c6b01ce1a4c5a551338ed61da4315512b8eca44c41468b2287031d948988b230ece2d4c3b58b4f0c060e041bf81b503c22be406c912b156d44c63b4876516a21d9c5a9837b06da09c434a913118d61abc60c868518da44be8978bfea2631d943b38b530ed618e45a7512f856a0a8450d47b58f6a22bc3d448838f0a220a896c37f06ea083a895c14f03ea19040348087170144a63b587690c56011c3144823913a221441151279042226c44051258ed61da40da86308fbf1e243ef51238ed61da43145121861e055a50dc7651432286c007511f8492121c33d511d86121c9288dc897115b22bc45651198d2614cc2c686e1097a214444b501f8d12407a88bc7fb113622c288ac1b50c55444e2ca8158a2232e040ff8be0a0971a3c825510f80b60fba886cc6704422ffa885c2f1204f037c813510985f20532883c4ab220b003442488770eed412e3b387650af61c323eac7d520960eca881c50f21ed44062ad84a8a1ff1d942e88606a1fb094c0da81e6a1f714b43b082c306621af485850f99132203287bc3870779436624890d8a15f42bc0ac50b78be21d9485b486b8bd221ac26050f58eba160c37e90f18bd243c439d50f38bd241c4878d0a310c543560cc90d4a1df0e2c28e50d58b3a4352876c34521d542c61b190b1101943161648761218943ae126822ca1d322e445d88aaa1cf151407650c585fa1bf486250e583320c5419e8382a1c70d1415950e186ee437e1b3822c9577023c0468abaa1bb1a1c30950db8b3e10a286cc3a107d1435e40b83b2a1ab171430350d387b6181a85dc3850916171486790bb0c0e0fd42a283a896fb2dec5be8382a1a317c42f98382a19f165c2cc83a8a19b0fd42344ac38d161b4a55fcabf01162b0a405c80b06c542ee24590bb0c0d432e1fa842ea1930c4417c50c7870a0e9a862c73b214b42941b150c3833e079a860c385075142fe2a280eaa17b1a1436950bb879a11a285cc387001d42de234846f0c6a19a285ac68b0da12b263ae8761159142ce3c4886ea1631b7c44cc783113142be2f487b5115e2192435c86510a322bc42847878f0e21ac2f450ad9da213bc77150ab8bda11a2854c2bd0d7e429e1b19071214b2024851c8bb11711e8645287a08ff322bc3fc50a1833e421284fc4df051d2fb61298319036a08325f5cbeb17da0e0a84ec15904fe1edc84dc89b0ff542663458612a12f0c64147509585b203a2849c491085142461b28369041d423e129820ea11b0c641298382a1171694398508381d2420c0775069870a41a2844c2df2105421e43b87e4a10b0e1400750838a924202808c3ef202207c209dc19b0a9a04ea840c19b027541fe1c28612a0fb20b4423507b813641d440c50799ff620aa83bc09b0f9e41d644687908ee3205c3b8882b07dd200645d8800a0e71d0436b47758f221dd43e781c28e7f1d742de873ea0e31d7439f506f915e1ed2836c7630cf241ae1b18883110a203a3bcc29f0ef141a626784b0914f211c3d1c88d114d1de608287a30ef21f440e2485591762152833c87d107722ec41d5065a0224052831d0170fc1418614681bca0bf1f4482ec8770f45416e1bf836d0c6a08ba811c68d2045411682283b0903b218440e505987e6415e80881f2a0ab016410f81f2a0a7049c29147e9903e07cc3c0c7810fd141463f3877d801a1dee3be877aa01340241d8504f8f021f52826c7d5076a412e3c0881e8f1f22943c747cd8f9a071a824c02f0ed61da4314862b077e0724823c3b10386411640e88610fa5410e2559041a0760ed281fc633207b1dac3b28666a077205c4528844905b22344165039854209ba81bc38908420ea281ac2a109da409a819c26d204a12a2818c861109540be43b8848a05b0f3c314502b805e0712814c22103dd409e255826f204b212c43087f2a0471da43b2837b06da1b443698511056540860e287cd8f9a1dc43f6826e97730a7c5dc4be78c322f9a451c27904d91e2e451878aa03f1da43b384d10d59407643b87f0a03700344169019911a1dca80bcffb03852c7635f8b1ca02b01741f84b5d8d7a2d72809c83107e540463f3883190c220c2807c43b201b0fcc805c3b52013400c4154c378c2e30da803c0bd015130b630b8c2c97c708045f150058fce07ca801c8a5102d1f8e44687e2a003318430a8c5a9fff071c7fec7e11ff722943e64ff988760ed27fbc02f038d3fd624182470cf1) (ReplayFast.packedGroup 6 0x218c2f4436390220d8a3b6c80f06c500363b6800c8eff1dfc006476f8ede00320b8c18f02e105ce0c7817282eb063c0ba416f831e05ba05cc195017105de0c78176a0ef18dc83b51838b9e46123dfc5c50f7d45fe3b3917ea19b1d9c866515f833a460a88fc19522bd05562c48154a1fb1d8c88f50cf870a433a86cc54521b142ce16c90fca1171d9c84540d9833a0362069c19d01a503460ce80d081af067406b43a5870a0e9206ac19d01a90ff61c483fc8317065c0c546838ed61a0a257c38b095d3fd63b18ff487470e141d143bb870e0eea1dcc387077112c61c584b089670e2c2594401871210021ffc38907fd1cc63b387308eb31d943ac46f38ed21bca0dcc19f037106de0cf81b6837b067c0de47578eca1d5a3aac7650ea91d4e3b287528e5f1d9c397472d8ece1cb2395c7670e5522e60ce918887030e141c048a583aa20361b1880d0fb3226c3ec488b84de1fc40f8481386c617a4859881290ef463c713484b8e6601742a985590e2e1cf417388b903e222ec101880990120d8a424c0df09562114424884b114a21dc430888b105e1fcc36386c507e609ac2de873d059242928d7c363102a204a843c26f03e61fc684387f0a35b05e405351ab817a020a8d4d1a7234b0e1c8d251a7967e38aa1dec3bd231e38aa8d2c4630779468e231918ea06b12d42a984a888e302f4052400789da156c238800700122c3e1f9907d095511c6276855b08e2002c821447189da156c806446b81be40d2119c4710bde11aa118c23106d208ca413cb0f104e2bf23f5c8bb0fd546861c290dc8fab00bc3ea4b2b81be129a587cb0f0ed21d94595519f805240323bbc7770019459e3b3876522cd2d66173902696732ce45ad87670eca2d6283bc7670eca15f4345870c98971da43b286d30da22d7614884e317492cb683b81c68f2721843c94b1389ea0ed2587c7690eca2c3c5ae8a1a961f1ae435f8b2c8ee71dcc00648599082221442c4afb95f61da43b28b130d762c3a5abc7670eca15dc386488f90ee223a454c87711512cae5958b5696c731345b18c78966346645988c4a9807087c601519d876a466e80187e0a33311042218c4496c713b46324b31887a314a592cb2516b61d9c50d8b250df22cc25a1c76b0ece2a6c5b186f9168541162a984aa911b00bc8228ff690e722344395197a0360fca8cac73523272a8c8c8c6391535305630f8bf697df071c3bdc00d0ef61f4a5d2c02f18292d560ff81f096572cac35d8b54960313bc0168ba687532c045d283a905462fba86bc17902352cfe0bc814c9677209c3b587651676194459f4ba7876a205e0068817114a1dba58bc8a521ad2c061d482a105522e9a32dc7350cb52bf63b4876516022c5c35d86b915f92c5e3b287691602286c35e8b16a31f05e40564871914a21c28c6c43507e5305682681c697fb2ff41508c14a0cb31d4631914118812ffe27183b4964f2ffc63682a118312c963b38a1b164a1bdc5934b5b8dfa1bec5514b5996722d6c37c8b5896731d9c3b28b39167e1bdc59e4b338ece06d459b86f71665404602e9010a033103c1028b1da0ca07c2413c6550ca62a6a3c8c09b001a40643c847b1904e1ec243cc65907de20c443c4b158b9a146a580cb01163a2c528c5cffd03d9462624d825d01ad4336191872e8f7f1224866415782ea1efc45d87950f6602dc1ae8156a30f12442cc86068cf31d8c33c51858336043c0c55183893203528c0c23d0ced45fe35585a10e5945f63b382dd0d4e1bca8bdc30f0e4517862f085d901ee45bc0b99179a2561e9a8bbc5eb0bde10ba8bac53f0b96122c30351738c42188c0265171871e11f420d5133831e11d404a885f8bd244cc0bb43c58a620e3c1e2415583220c040aa47c982e6157442f87c8a2df14bc07b812082b30644185806902b145b6344838b09a212c28b5c2cf0a761e6e2f4879b024145a602080a4a2cf1a2c3875165843a41b23eac7d50389448e1e79122a2bb1a348ae516383c201323cfc79f104f20544135161910e1e76436879ca2bf092424380b6a2bb1da43b286d095471d943b38aa11546003a8adc4df01d545663b587690c0617e431483cf085144862ca9121229e1c928abc38707a20e9284ec685213a12d43565155833e003a8a9c193059e14ec09091390dc145462ca830f0e4a05548a7c8b50f7721b43dd514d8d0a184a8a5c3870c251e263c487c8a0d741ac33d4853870e0f3c1d347b583221ed23c1c78310a51ed609287b502a945261ba836d05f1214e42984bca2370c3c2ca872122361b728a3c19102a945161878595228706440ac47db910a1f6a88bc193222d42f63b48765217945063b48767099a1a2435647ab91361eaa89fc80d06c543e687c8362a16f1dac3b28603216e19b289ec193024a02ec3d5889b0f31300e1118c028ffb22ec3fe4a9b8ed61d9454c8a9b001d44ee16786dd024a44e644f87af90da1eba89bc23d0cf544d60889080a23b1a5488e5133a256218a898c0bd08d11e6e3d5889b10cd1e163c2879a90bf1e2442f512f90fa44ae45d87bea22f04943da8158a2272294445509f8ed21d9c30786aca13b037c3b487670eca1a1436886d30d5e138c14882711813129c812826a96a71da43b28b5297c3445c13e4bb98ed21d941bd836d05660ad43428b538a321b425a8c7d1203a09aa5a7c1270231)) (q (ReplayFast.packedGroup 6 0x488601580dd0552193402e8217043a487c422876f094e12d486383bf07c6481c3ea921d197a206c01b905d0211485e24f805d0dea1adc5e98bcf1d4e3b3c8d8888b234207bc17382e905de087c10c88491b6a154c0a6817f03020ae42928a0c90ef18cc24f86b7242e1f848018ffb222646c40179207076a0efc21a843d207a21dc10b8ff703860a4415081c91b62389c5e18eb10c5e08a486b86ed0dd648848f548778cde1ccc36382a110ed4036017849f0d6e0b9c8068ff703860a4415081c91b62389c758862f0bba435c37592218aea146a806c217043a40328d8c7e5203a1f9c81887e122263a9c76780df054246c290bc64d00ba1bd40f881ef042e087c10e8219242e403601782e700ba48846d88e270bba463c2a984352019488601786330c9a1bd406f82a1243a0efc86384b5094e211490fd003222647141da521d8542037c90387d510364074817888f04d62cac25586c70d8a0b142ac873d0a66486e3709219913222fa90bc2e700ba2f4c5e78db51d4e0a841748849242b154c8d3487790ee36c2908cdb51d4e469c822c0df2089177659f8e268533186402e86f5079e448c88e83b90b9610d422784632422087c013921503e607bc0fd82030c920fbc415878f1ff6026404d81c7032a0ccc15082a905320bcc40288010f8e20242ee8172a42b1f9c4189171a2e20fba908cb872415478e8f190c6877b1864319805d09c613b4278911d17aa2f449089215077a08146a290c7074a167c21286151d9e1a1c26986070e8e485c82a81f31b6a085c232866ea42f0b9c2ba8716a42b1f843f387e51ff640c480e8ea7218e037c150826f096a0b9c2548553234e36d48d4c21f004e071a1ded11d070a01740f881ef05ce085c10f8db50c2a3b3c86384d32352114c1de521189c6447427884ed070a186402e83df07c60f6c66080211d4e037c1509211040a19246a2921320721fcc3f7883107de10d43f1905503e636d410b83bca427008417381e9038e1f4c41891cb2029484644582e7235248367ff81eea3532f547158217043e36d41de91a902f243540a242a7854e0a644095207805e0eca8a8cde71cb62cfc8a8918ea3d32104432511d879e0eea5ddc6192406483490386191d2a2ef45e0863300ba47a41028d3f17762efc86383a5096a167c2018425201636bc30a8e9f0d0e134c3038e9108ca1d1c595866f108e085c3f1882d03e64054173911c977f0efc1f183b3004632ea5ddc1fb177e2eec319864d00ba206440d87e3105a4074817888f0c2a192474f900b07de40543438daf086a154c8c48e911c4a0a5415191cf8db2473a8f4d20d240e186474a91e90c2a3a7c907c4df218d47a6319805d077e0f8c65d80230766206440d87e3205e223c0f8861505ce3a7c3438e9123d2037c20191210956402c15185531b5e2cfc712520d8c322f045de920d07720eec227845f0c2e482c749520d879e480a905d0c7074a14f42cf8606a4131504379520789da481c30c8e94a40f138c1dd83cf240b1864901c6171d254806093804ea3ff0ad48fec2d5022d47ee38b871502961d940cc85a90c0d47e625391f7877e47d625a90c6a3e7087c0f751f1817a01328f7c3ed218212d425251ed839206e28f5d1d923b9402e014843d20160fba8f4c3a521820efc25a83b320762caa8f3c10920ba1dda8f2c77d0fe609aa8f1c4b5165547860bc80a4a3bf220c33c51d985ea47628eec6870c661c5c38a87490e520e0a8edc49501ad476617b8382a3af153c07651d585ce07c244bc897115a1c828e9c4272181474601683b2a39f037c595826b096a473613886b0a397154c8b551c989da13c471551c781be3a928e2c43523871b1c399866e97cb2f9430351c189c610d487b51bf86421cc28dec435077146ee34387270e2946e616d8382a36f09c40fa81bca2df18cc1c3916e853b0c4c10942958dea1b14360829d052a212a899c337226546d609380eaa3671e1c46151b18d0e09bc8c6c2e7224146268c78b3f042e0b9c0f95185870e45528c0c43507dd45ee1f783bf22e3100c1d24b17962e1dba89dc029227545be0cf90dca2d7056c0a5515383ea41828a8c553231944ee21e83b4a26f010c06b51218d8e12ac399911d8aa61c5a0abc19102ad42a619a90a88f93063c3e4511b832242ba87ac32f21e9431619790c4a2331d7c88d50e3832645aa846c19122412c4e3b0913a957f0b4c8714abb805a2c4a45dc19122a122be3af911891372aec55f48858ec64602437c76122a50f1623e83c490db064c8b748698b1645c2433c75f22f521863b0911c904b1d8c89b481585b24232370c7610dc11b7e3b086de8db71d8436d4151832205420a9c19102a51cee3ae873a8e7b1d7439e47398eba1ce2059c195016502d60ca80b48dbb1d8436e471f8ebe1c7a05dc195017502de0ca80b68ceb1d8c33a46738ec619ca33dc7630cf504960c98124823f064c08f412183260482091c19302451c863af87208e4b1d7c392471d8ebe1c72391c75f0e4519de3b186768f7b20543de480790da20923e3c86d0f8d1dfe403877e8feb201c3fa47a590c21e923c6c8610f19210644288409073221441c48579136215a410c89b10411ffe44d87fe90bb22bc42e4835915e20d2401c8af1005216e45d885a8bd321bc2f4486590d217a2431c8670bd1204643285e8901f) (q (ReplayFast.packedGroup 6 0x412c5f28bc91d82489c1dc83bb089e117c27d85610c0e132425852278d1e0f4c1eb856123c612c428384c90c0d2f961e783b907760e94863844f08be13ec2cf84cd17c91f262da87c8a44b00d475d80351dbe2f6c5ee83cf223a0ee42e5844f2415488e1e783a4a443132c2585217854232aa90ac55309c6478a908c62d0c52481617086f2a3f7083c4ac45618ac215b430351f986fa0dcc0cc819d041e021a8b8c43522e147d6786821f1bd547be26690c0a3c71a3c25951cf817e01fa8dcc2850d613fe60ad916b028e03ac07782f505ee065c8dc477188761dc47fc51a389261a0a83ec48d0d053ffe415882f2226407481791cf0d892f2e1f9907d0951224630a8dbe90f318cc8d04657828e06640b18606894b41f41f942038f261f9a01bd105094d00d601a8037040618642518221094a185c2ee8435088236cc5e5843b1d6e43dc1dc83d90a7e32fc0108fff093e017435b81ef03e608141738d431122147c2e1916a8bbb01748d144a5840600d401b86190946088402e8407094a192431d81ef0fc21f9c43890310cb20fb48e384aa894b101c110805d09c613b475b83bb07b232fc01086490c7607bc32b87e08947185c75f4203a40a00de01a805d0bba186401b82210406128c25288790fc21f9c7fd883107de0fc421a843b088236d48d38e2b242a05e48c782f7014e46f6127822e90f3088402e81ef03e60814173863d10f210ec2208d45237a472c1f851bd905620bc7fd902f2422469e154802b038d1296110805d0806192431d81ef0fc21f9c438903123de1962251c20300ba13b427884a5237a1f9c3f28831203a0fbc1f884410aa6128c6da91a705ce40e475351bd844213b427884a500ba07bc0f9863d05ce21e42208db5242a4054415882f0cae40bc00480210952330425a91b187c6431a252c4ed0806430430a84df1d9d080e110805d040612948c091a387de21e4419863d231b1e040f75181879e46f2806c2cf1025212e1e583b8894b017420186490c7607bc3f087e710e240c432c83ed094a12d41e783a28e270f3c1dc47118e26182438846579ff621c40e386bf0cad00de30c900d1d9a1854777884b006e483a869d18f167e05e42ba80a5091e119a01bc05d09da402c6de802f077e0f8c9038cc91032206c40f90030fc620b482e904f07de0fc421a8553231238cc15480dd0212071401b876ea01b186430a8eef178b0f3c9074bbb844607ba2eec03500ba186474e85dd1d2a10ec27686151d3e212c1f7882b105e400c81783b5177e00248fa84a69097100c13f45dd8c322ef45e083cf223a0ee42e5920b09120e921dec4512415080e271911c806b01745dd8619040600d410283bd0bba13c415480dd0056071c3e987cf20621f8c25581f30c2e154c173916b1a8517761de8035040a1864319805d0bba185c30a8e291a863b04343884b1b6622441738ea501be0a84843489182f221de0ad8144909701740138ea501be0a8442545dd877a00d430c863309c613b430b86150c7a191c5e48bcd1d6e3b041c383bb21ee1a1c24583d708be184c3038727152a198c4f143bd806a1864319849f0d6e085c10f81e9077a177407886171b662f1475b92131d491e963e383628bbb18cc30c8035077a07a410b85dd2426185c75245dd8c3221da1dec21f09c613b41de85dc806b186402e8035055200ac906802b01ba0aa427880f10c66127c02e86b7042e087c30b86151b663b043438bc51d6e487c3f0884503e20b9c8908891103a1e9455d810b086a05b40564bc58c660ef423183b90cde14fc3a3851e806b186402e8035178a07bc3f08ffb1fee185c5e5c2a11d492f16276864d0dea087c10e82190c2e38a46d98ea5178e2f2c02e80df0542222c17482e71092154c59f40358c3218cc02e803510ee07bc3f087e7222640c430b86151d821a1c75280df0542463444548778bba087c10b86171c52468c6d9403580ba138c2ee83bb21ee0ef41ec8435043e009c30b81ef197e1f843f3878f1ff620c404c81c307e600d4251877c8bbb185c75b43bda1ee118c14cc6171b65080e5dd86190c661bd41de829910ee177415480dd04062f147fb87d3103a40c48fc9206978b1854910420380560374154863300ba2f4c5e78ea70c2a3b3c8d886870406212e0e390870fa61f441739031111e4482101c02b01ba0aa410181fb0c66193402e86f5043a07a4424826f0fda1e847fd91130212071436382cb109517761028299077a1864326805d0dea47ec01786150c92402c8c091e31b62389c6a081790bba07cc3f087e7200620c490383b507e20efc21a8553074a029c03c81468bbb2f145e1805d201636c417392170bba1f4c2ba8569201a0f7c869521790620fc42a985dca3c7017406f82a1210e3fdc17787d3243a40c41df91e2a3030174805802f0c66085c0f492131b62389c5e18bc51d6235048c09003240e0ed41df8435218e0e94337859f09a610943a38606a30320ac8c05213805e037c150826f243e1fb28fdc203040a07ec319864d00ba1bd45e98bcf1c563a9c6a280df054218543248ecf0d0e485c84382e705de484c4248cc10aa60f8c1c08717218e10943a384d323f5485e06f805d042e087c0f48db520721fcc4189181a302463a43bc63317760a641de86190c9a017437a861510ee03c415480dd242e48847fb8ffd03dd) (ReplayFast.packedGroup 6 0x2e4c1d086170c2a47d47cc8f490c6630bc618802f00ba0a8475f83af10560a340dd81c903b6071443d87d10aa6223c8e283f29d7f30bc61886b709c613d472e90d7231e05e4229811705aa0ad41b482f710f6051409590d497e309c40dd4b9397262f0e30b8f0c972700d43198849833e468430a8f2e85d30ba430b8f7e85d318cc01a819f234218547dd4295806a460414a82e9109208741d08b930c2e3d325c9c4ed006a1bd415086170c2a3e9c90e8687172621145c84b93805e400c7fd9113076a10e45e14b918542037c01784ed094e12ac25a8559171e09c413587ed1ff6444c5e14b8f83761ac40e486d9038a1b1444787d09093428475f42e98742185c7c142958dea017401a86330c2e18548a88217230213b4850829517ea087442482190d6e0ba47a78b8f05220aa45f88e4a971f067c31990dd0d6e0ebc4159233181e30341f783f3081e154c8e68d62909300bc27680df054248741d787ed108a09ac59584ab04e2160c2988559037613040e4884f038a428c3e8873d111e1b1a174c4ed0c66017437a90b717262e3c5c88df11bb2037c1509213075e0ba43f6884904d6154c138887b03b606ea5fac6150c2e00d402e8dc71e26067c31990dd0d0e1adc77b8bf51ffe48cc5fb8bf307de0fcc2078553239a355a5fac6b705222aec5f8d18f02f2435c23281150a86146a14ac4ed0c6600d410b805d0112087c21e821b227642dc5fa8bf317e23c4c40c881b0d0e1f8c416888f07e63bdc2a9829510f61b640ed92318cfe18aa8a8c6150c2e00d410b918100ba0e847c28f09043e379c0cf863321ba1a1c78486b71e8a0a848a88fff246248ce21a866f231e1d1c15b8525141d48c66148c2707de0fcc20785531ada473643d81db0cfe02fc104825ea2a33c247a282a101be379c3438c29184e1adc27184f11cb6463c0bc90d708a6045c16a82b506d20bdc43d9151028a20bc86a901d0dd615248e6826aa45f22643704abb9dee0a8c71c4471a276185c55d83b51aae371c71c802302f211c4667522d83920a440e244d980521362913c02b038947be27692069f2f185c7cb51d58c2e463630a8f98a303461401a4ebf8c2e3c4260ec03522de185c30a8f12874f41a41c391230e26447475f83cf08be138c41783a7074a40bc25a859f0a7a18545958c1d0c0d353e852873c97cb07d48ea4bdd8cd609740544bd1a2d647645e6c1df050206ea43dd1eb077b077c14181ba8743428401ac6190c2e0ef401a8eb7074210ec2ee82211d2500d630a83bd006a18641d0887b0bba10ec5e88bd51d9e13346a74bbfa31a20ca43dc3a10c3200d41de822110f61854347805d1d2a3a7c21d84cd07de12bc41584e320062efc863487b8c2a100c8f78e9e877b00d430c83a10c2e18541de8e9317922f3476082210bba10d491383b8877b185401a861907420ef45f28e9e877b08848c085dc806b18641d08035077a3b2421d85dd04423a622eec05d0bba18ec324865903de1e0443d43bd8c320e8401a805d0c2e3aec1e783b9086a0ef491681ef0c9217721ded11d079e0ee42e58bdb17ba088c1de8db8a45b01743f388310c2e3afc75d522ba03a1dda914c68f096212bc27d8560a43f1c5c90dc70d23f30c5c39851c3863a1cc28c4c2d70de545ee0419171a4620202834c44f1ddf0f4c1dc4ebf879e45c41dc44d9887a45ea264c1f10fe209b21d0c619099248bc30b861509b21a3c1d08ebf1dde13342bd84b09dc3100c8604d4f8d1e48aa5e1c02f1fee071410e86c70d8a14dc39e82cd24350e8630b861507423b042b6c57b22d90e863478633209618541d082a1178648b475843a18c2e1854319904b0ada3b84347805d0742206440d881f0fc6223c8278edf1fee138c10b86c70e6619bc21a83ef07e619242a9922903e10e8602e83a107e2154c83443a18806103c86083a5099a0e846a750698d1e41a2770c6331056400c76f84e3240e0ebc1df82a11d4a48947584edf8af6478a2b6c68f17a23adc9168ece89b3185430b922f0992186401a805d1dbe3aec7648bdd17b63b843198eab054215b48c488191036207c3f1888f209e3fdc10b821f1b7213641f783f1086a487c8e144d9880647e4860845308ca134c26c8606a31300d430c922f1dbe185c75d84c91d921854770856d0c663aac150802f00ba45ec21a843d1b7246243f08ffb075e3fdc27a8217231e38ba8c4c0350c321324764805d245e185c75d802f0c2a3b843438edf0c6641fc2b6917b087a36e421a8eab05422f6c5ee86b723f20fc42a9921f240e0efc86384d32312148415cca0d056f0ae41b382b6a43f154c21e8db9086a017427a91891c5d47e631984030c9243041d281ef09a613641ed82170c0e1d1c337517ba2f60ec22b6c6331d560a84343802f0d6e20ac8018ffb075e3fdc0e284e309ea085c10f81c91c5e36e486b918f02f210d408b83b105aa0efc15a90c70c5e1d2417b86a50e1d0ebe0178ffb243e3fda1d0c63320961a3c1df83af240e10d427184af23c6131c26183a10ada47e43038497093219ac0418081049648c618f820ea43f085c90f522f8c32480c01a8e990d1e2ef45e086151d3e48b6266922ba18e430425883df0ada461a914c2e70e2d0ebe1df83af242a0fca264c6170c321322912c4cd218d1326912861509923afc7778be5899a214a264c68f0c66)))) (q (q (ReplayFast.packedGroup 6 0x2c345888c490c822b0a583c609172a2cc45cf4aff8ed61da430185ff0c5618a40cf81e115fd2bee3b4876b0c562bec0f086030c5217fc85083e895f71dac3b486290c560dfc1bd8bc103ce0f8c60a4ac3977e18fc5864a1b97164442304cafb0c12085c50d8bf90ed61da41bf836d188a08bc017862b0c5241240e483bf086a070c81e87d30c1a20749038b81175e2c1c8d6460997f21dac3b4876515862bec622802f044218ac3148c5303920efc334866d0c1210d41d8881f209e071414886d318aa0a846094ac397f2286c3b5876915862bec622802f0c5618a40e483bf03861f4c40e92071702463c5d74b8189c613bc27a8c4f22ba3152583c6030bfe011457fd08507d12bee57d8c5095872b0c62886030be2119c57dd12318592b0e50d8bf90ed61d943368463086a48da50dcbf918a21dac3b3837f06ea0db45cb822d043e286c62b82f918260bc458386391611286e50d904b1586313a50dcc1317f22e5c10f837f06da08b430185f106f618243198c5308da286c15a82b316a631148cc8c4a9587304c06f8b9700b22fe410f837f06da08b43b587650c0617c41bd866918a611b450d8291056a421c173916694371da43b28a1b1586315250dc76b05422bec50d864f15fd2d3628c82b496671d9c0da8b4d0df22cca5bec37f06f60dd41b68b81081e2df42038b81986a10245c0479f8f3e0f1a928c2cd0dc1493e0ad8084a49b016404c524b82b603ba59dca9b0c7e2a8a101c20301352c0e59d8b02a49310841fe52478c86190459b5245807644f2921c20f00fd49061df910f887a00a4804910ea223300c5cf4b73a22208041028b72a15f0c3c03590aea47f06441858071215d48f63c485e8a4770a845d2523980ba415e82b91d4a46f41246225235985241245fb505980ba4162919c4ad0afd40ce06f9032977f01745df521d8fea228a5f8c1c917e12efe5df83eea4271dac3b2837f06da08bc116845d0ccd2d5e3478b56a3eb089401381c29633279432789de960b1d9c5a1865116322c128f6c8ad102143f687e9161223d2c663288b18a027404c3f351d580ba0fba58cc6f9163147368918c4298f3302c63c82a11849472e1fa857e96072c0c3b587651616193c5834b95888210ec5ca4b8b844608845c551c5910623028d0c05503dd460602a916f85e2222a8a9c6650eb1449618f8212a1a715043144f5d84a21a0a5c7c81707610e861df862c83830e840e080350c2e11c478682210bba10ec8c28f7e88e3070468686150c2e00d41d0864d00ba11c42ee843b23023c246f38f851eba33c401086871e1201741f58f4501be0a845c7908705ce434a7aec1e11eb92e3e15081c70fa61f44818901d1656309c25a8271171d434e35b84e309e2396c0bc90d321ae045c889c3451fff0b5415a4abb815a029c324c24f01b111c60e08d0d0c2a185c1d0864d00ba0fac10b82211b8e3c4c34391811e1213b421d8ef70c920fbc4158fff20062aec23890d3040a0b9c80846498c2e0174784843b09da103c3248f2f08e220643f1882d03e20fcc17391caa13f10ec1f750618442411621d85dc9fcb17442334d0d8882088c2ee4c2781be473260ec3030e4222b44054bf3a0a207c20e0c1c117e600d25fac28d0376189c3584bf3833e0a525e8c2a91b410ebe0fa91ec852b0e2c00741df8af61c5a0e0c035052a07040ef8f2d033e017430a8fe5178607240f083af1a192f0e14681ba90930c64125838283bf070414a803500ba21241d0861723aa30c4617916f1efe2f0c3e987cf10621f8c0f781f303ea192417381b9202a077c0ed91a097873fdc1508f48909307044248bc297231c5c387859b2385212631981c1109200d243dc4470d83419c33c41c1852a070436083a1006a067c02e86170c2a3e9c43d81c903c233e41d7c02103861f3c3f183ae90f747147a646c18c2e0e8478843afa2a607ba141c6830c55070614a81c105060e8401a86150c2e00bc276863300ba0ebc0e481df03b6070c3e987cf103a20c481887e323de0ed40f781f3086a081432482e7207a40542a986c118762f446ba46c18dea1a1c5c88c0d23b90ebe01784ed0c6601740dc81bb03ea0c640f787e12006444c1d791ef22760ed415083bf086a4494317862d0db20b7433f86c10e6619bc6ec8c0d04560e0a141c1c109da0a5401a805d0742185c30a828303b62fcc5fb8f1305d207d40f787e7206221ec8228ef685d3067c83042838742185430b803509da0eac02e81b903ea07bc3f0900322762fd478981b9049618cc0cf90dd1dee06ec14181b903ea07bc3f2901d0fce40c413880df165609b425584b505ce154c84f8bf323b9070614a803500ba307417481c10c2e18546148c271f0a3d740e481e103be076c678802103861f4c3e788310fc607bc0f9864905ce40548d0c55323b93d768e28f44838300d402e916f0c2e18540e08f4e874f41440f742e9806a18cc0cf805d23420e9c30a8f5d0383037c15081c103920ba28e6c2a104d5070606f82a103821f3c3e887e3203a07bc8db826aa38b037c15082e8a2a317ec3028199033a10a404050b78a36045a60ec3a1183a185c7844f97881e101c6b14f2f881e101c6ab4ebf833617ec0cc860109c203aa3f8c29105d306ec0dc827103ea09ac3f881ee852b460414a82e907423e5a5c9c2570d050ba601a821705d2) (q (ReplayFast.packedGroup 6 0x144434684ae95ef0ca415e880a95df1654038864b15db450c8a7872295cb0b2434a86dc956f090c33b415380d6054a551c5cd06921b3c3aa4a9b86421cba424c53f0a9a0462413c16701d120561ef862e8ed70d3433347698b32167c2584767810a020412a80d68ecb03bc07582db21011c4672884bb1c9506d60da88488d8306d47fc466d836a47aa32bc1b523b918ee0da920a8c7306d432b4607836a48a22b0c1b50ac117fe0da91d88bf306d48c345f1836a45d21fdc1b521750ea60da90d4870706d440a437b836a43921bac1b50c0d0db61c181b5836a0fec343836d06f62f9c2fc81b507f61a1c1bd8c1f01be0ea483b8c7506ea31c43b587690ece1d9431581e1180a2da42be82210542008438882e70f990dee30a836d86ea06d41fd8687075218dc83b8b570bfe17c41bd836d18da31ac30d8c352246443490982b50a362bf21bac3a9036a18dc3b5876506e917e60da83fb0d0e0ea431b8b5720010fee1d481b50c6e1d9c3b2857d0e190fe601483b0836b06d430881fb07510dfe8aa828e836b0ea43b58765036a18d41bad2130cd107ee1c4800e83db0ebc0f641b583f606d463385f906fe0dd41b68c1905f20bc41178b0283f706d42fc837506da306417c82f118ce0ea41c487670eca0dfc1b6822f221a2c2c4e68b090dee184c1fd8b04836b06d42fc83a907121d9c3b2837f06ea0db417c81fb07f2184c0cf820f135e271c37c89c487f317e40da837506da0be40fd83a90ed61da43b3837f0c6a306c17883f90e3631c4357863915da445410746398c720fe60da83a90c6a17e460d82f106ea0db417c81fb0ece0dfc57782130ece17e4178876b168e18ec1d48635084230da1fbd1c50cf107ee1d4876b0ece19b431a8c1b05e207ec4138b47248e0fdc1fc8b39168a16c43b3876b168e11e41d4863507d6416c5848c030d821112413c3a90ed619043258a9b166a1bdc1fc8b428cdb0ea41c4876b0eca184c0cf92130cd22f8a0dac5f907520e243b5876706fe0dd41b681b516b619b4309819f041e0be44d78a2b0c8228ba336c5f9036a19b437b91908cdb2a8c2fc81b516b60ea43b5876706ea0db417c8b470c9e2cf41fb863b8c762cda0dac6150bf21da43b387650cda1b4455b86ad0d5e12d413881b518460bc4819861720c906d63b287690da219341d4838906fe0dec1b68735036a0ad4117882707ee0fd454886128cdb19b430b91930bf217fc2f8873520ca310424f91230a352ade2fc919518e919b627185f90ed21d9436982910cda307c885902318c119b63b487650da60dd41b682f90ece0dec35686af0566044c304c0e7028917e66378af70bf23134637876b0ed20dfc1bd837506da18a41df86170c32310c5f583e3228218245b58c65184a1f4c0118ae5103a2d8c1d946098ed21dac31581c903c2302c5b58021038a0a4485e8c788bf331bc30b91cc875317e455b866d0c120dfc1ba83a915f62ccc0cf8611164e083c5a98b25010a15ec5b989b3081e2cc2599d0b90cd92cc63048ab703822e0a57dd1590cd92be62e0833b21e12bc619d873c8bf32adc2fc8af915f50ea633683870ed21d9c3b2837b06da2bc400786110566285c36983a8965f428c39e4b298af6051a593c7670eca1834308870c964b1d9c3b2860d0c222c460a0870e961b02340458bbe960f1834308870d02861c3a57fc0bd00952bee30b8c4295f3448c3364acf8c7e2b3a57bc61518ed2bc655b866d070e1dac3b4876506f60db40078af10c220acc36983a9135a19045094af5916a2bce3dd914695e319b41c3800f033e44b2575d143223e2b5e3c287b8956f19b457891850cd906d659d81b48bf32b5c2fc86170cda448c30a8c3c94370b3c29d86df0c0719e4441889c8bf32b5c80f866d177242f430185f9224610a437a86090ece17c42bf8ab70ab6286c63181b517fa1bdc5944ab78cda2ee485e86030bf2448c214860915d62ccc5928407156e2fdc1508c0e95d71bd48a44ad78dea19b430487690bf217c4575857f18b6156c5798c1917722b946368b2715ae2cbc59286b916b12bce3048c5b0ab617e437a85f10afe19b48918c350ece1d942ff8c6b09c212ec5b08b5f0df245245a04af1a2462be2575c66d224630d430d901f18d52b963b4876721392ad614f802b0f99286e62d840718611e8e3d187008eb71e8c3f181f10c961c02336c66d15fe1d6a336cafb0c121dac3b286030be20dfc1b68469045a19b450d475b86ea0dfc10786090ed61da430185f906f602243ad862b0c522c1c0f3803107c610a48d58b7d16e62b9455a81b515e608f43288487158719e48b080b88eb72bec10b875b0ed61da41bf837b0c5618a482481e717aa0f8c30f92348eb72b0c57591490eb52bae3b2837f06da08bc3b584350cce183414a475b958617e42f8857f06ea0dfc10786090ed61da43b3875b0c0617e41bd862b0c522c1c0f3912907c610a48d58b7d16e62ad45608af1036a2bac57a8af715e6065423d82490a760b3c2d88587065e0c0c4094ac395f618243b5876515fe2b0c81f86330cd2085c21a876b0ed20dfc1bd862b0c5241240f38c4917aa0f8c1008c29080e2efa561cac315fe180c2f8837f06da119c11780a9160f1dac3b4837f06f618ac314804503cd2b0e57d86090c0617c4234903f14372c1c1bf836d045a1dac3b38a1b2092) (ReplayFast.packedGroup 6 0x1f52947c4ed07654a3601183c107614a2e2f585f708cd4a26127836c874f00ac1d3528789de00b41da43a784420e9a882c02d220a2f528e8c4ef23a14a162f585f50a394a0e0ad80eaa5032c7c1ba844907f949fe2448428a4fb17dc2cf8766a4f7095c12e8082a4f3115458f51db80fe476c04252778632083a93ac28f24e70c6c07552718332067403f51f386360c648f9837106360c6406b807ea4df0c44147526d85b603aa935c71b0e0149a60b480eaa04b4094253526787ca0132932c4290ecd498e1a686d2a4c310a404251f3810a125403f4b33867a0db258fc41f23e52b8e2008f9716652b861a4866e958f1d043864ac5963e2b8407b8ac4957b2af457180f5158d2af608180f91579497e040831f0105497621d8e02a4b70d2c0c55259833606640745257849e035a92ac3d70775494e1a68756a48f1e24450524382d213825eac0dd17a948fe22b840117020ff291dc3d70a060eea91bc4e10a9203a291ac5970b3e0ffa59ac133009d2c9e2e386668aef15dc5938b35080148a61ec83baa43f14641dd521380ba07c2905c6e70da147ce2118374a3d7094411644d980b61362806c1932019416e0c9905a908f037c42350a98eba42a28acc53522b141ae0ca906aa163064c858509d832a4272618c05b1861080e02c8202964b00ac5924af9831e2be28eec593247d43d62d990f4a18b16cc862476d86521db28aec19522b940f623b903c982b065460a4af785fa2bda805c05b2015195e0a48656a1c71d84871508d861e4232589c1931625201e2448806a32709248c9517f847a45fa63bc19f18ed2c7602e8b1ca3b318cc84c41538b26054a577c30d15dd22ee3af88baa2cf14ec8b35141890e4502622c5951889300e0148c0298cf18cc6334c0b8a76302a581c5c316052c9e31b8b26a0e71a2c8394b318d162cc28e6c02f0385219e2ca886698eb0d3c63a4c05869e3012582c54116092e2e1a18b8a9537169454d50cd8b5243328e2c48f01a946ee19085a10e5d201e24583a48fbb187430d81d70792201c3ee5199888608945d2519586d20ddc1595193890e02dc8b09140a323166c3965189849608b28c3c23d0cf11db617e82bd0ed945fe3298678a2eb048c15687fd0f4d459e16786dea2bb0bfc12091aea2b3049426088510f51454e3d58122a0d70924243906aa2931f8c8244c6f88ba31ba8a0c2490ced403629d900c8293065c0cc8148a25b18142fd8389070a10a256bcad7017544a62c386fb0abd448e0f081b8a22b1b8c31451118dc618aa886c4ed2475442e2208223177d42c6167853b216105563dd815495e72bcc1b150f1902241bc8a350e5842e029286ac65f0d0542f61fb873c95e3170457850bb912e1b82850c3630f5e048284ec2cb007209146258124a0ef218c42b84f6a0cb1e143b6505b81ea0b043d28176a09716648dd504980b247ca81fc5c30a39041614f81048837005c00d841a97d3308413c8be8a07b14ac2db85e8a04f013c06b502384aa036280fc54909c1406606f9106a00300bc3bf4ff98776122c87b4203840607ca7cbc3ff0912100263cc05520310f461e883ba908f1fbc423826d095209c425a80ee98ef08444d94c758baa1d52638c637243d2d1619e81bd168a06ea59ac4890d1e1da434791e3166a12c2637c6350801229e25488a70e0131b62e283fe96ff318c5bf8c6998d24542635c3cf0c5931a61c2837306fa06640ce807f22aa083a5a6c379032e0dac0cd8115169a045a633c7410ccd31960cf819d03320dcc1be924297532ea430b8bb098c706640cb857d18c305141b9836b05f1317e30d861718d1316e277829f204d31661df8c57839218ba62ac6151761314e62f861518b131460ce819708b2029a5efc61f0c2e2f7a59bcb29166d313e37186ae96ff017402a8b7e989b451c0b9912b0f65312e3d5913e9893170419d8174988b0c3c3904c43a2862b5c05b4c418dc618ba61ec8990f3130de915826e986b10d40534b95891e2e5210ac3d9077108461088371042930c6014843d174d30b602780490a7e12641ba4c29849a09443154c258492121c33c45258696175433087588a4314942f6852098470e2c1c383890b9611a42fe851a983f14fc28d4c1b81160cdc0bb4c19870e0e242458468982b12042c5886298270e141c48c0f8b4a10a2605c2cf0db930162ea818a9807009c00e8cd097fb151429e83ba97f30824105836c97ef0d242e686cf0eb12fae18e917e97cf11641fe4be38c6a11741fe4bd589de129a5e5c4990c592f0604c907510320ec25cbcb9717732ee422084431ea92ee67b2843d1eb52ebe2cd872e973f1a5472b4b979bc2376c21d8ddc972b093c05080d49717171c385875496c30d345b04b8386921d525c0c3b921ee2d4e2e18b5296fb156c5e54b73837a0b640dc41dd83ba06ea5b5c55b095510c6244846c885b10c42fb842c96d33e5c6b34b638ba21d5a5b0c5d122a52c3e2ad8b0e96bf17142e584b296b7171c3aa4b598aee478a5abc25d0d052d4e29f85f8968f11041f94b4585a62cea5a1c34702262d062e7818a967b174c2ea866e9677094c189836c967301643bf4b3785f2051259ac53d1667172c1ba4b318e821b42593c57707fd2c9614f80db16171dec0e24b098cce02843344b058d9a462255bc641156d2c0e29e84ad0a3d2bf631990dc95f7))) (q (ReplayFast.packedGroup 6 0x1c0a9acc4d126b21a2425792d70b864d2c29152a1837a06e413881c925414a462769290a6d3185c7ec4ac58a8644d255ecabd15894d9e1ed862ca6ab165c2e383749ab73c9478584151ab521d691a93548e071c0c4548874a6cb38cc77884f51d994d8e16d8114a6c3148428f853f07714d7617e935ca6bf1af471a535d858a20229adc25d01a94d6634484b0a6af0d14128836ca6ab14f45714ac78c662b1a9a9c5970a7a170c1ba51dba3b6431a9a8c48b269f1234314534d94aa31dc3208a50a697475c35843f180ae10241f8534982d216aa9a3c493092218a29a2c12f02624ce631793378c52096c8615335868e0ad2991c4d70d614b367cb90ff08014ace17c8341028d4a060ad8146a47f173438b51dba1822d4c258519f85a6079a8c2c2d922ff0b74317513393d627bc1d689f2a15305142e4814a9f8b10841d24cc1843e088c796401f93be26a432089e28007037400f80030c1a18d431b90b9264642a495b8fc496e30bc481940038006007c00d8015230a4c8c30d86172669000e00f9323003e005400d801900060a7c06e913316e23514660815b22fe222c84381f5043e01fc05e8db4a2ff0b9c178916b0afa3b4a5b8c389259a2dc40075133803e006c99e801f08b2006c00a83970c2e331c1188389001e3b9c11083d9139d409606e9024803f007c1c49154a20b056c8ed50a98c2e3efa0f5d17902e9007e00f829f01ba07aa846c3c1039e1f5282dc33320b541ae2df913297df16e48544be780b6467a5dec0df22092cae3b1906a95f31d7457c45778c6e15da3e6c75f2119115e23c917e803f2cac00f861f268a115c30681fa88af0a7c06f84590c2e2ef422b8be70f9a4b2c178805917aa370a5f3c21f1b752ef65de80591b752ef65f792cb043e36f259cc2db051d2cae06f93470c3e2cac74a8bbd1b5e32ec966802500b22ce410a92291d3a1dbc3b9884d086a138c111878f0fc612ac0f98b878136154c173816d02992cae30f93470712003c07880df053e4a045c38bef1656138c99c83bb07b233225c3c60d00aa01646498d1f170e085491f8455046236f45f3822125660adc4e54b2b8056037c59552819b6a087c02c92ca97cf2f9c2b392808213042499b826aa68f0e24007860d08b24d1630f933ca3cf15cc2004b2b853e4b0c3bf91e704e2213408e8b2b096a03b29a1c2f11e454d0630b8cc6a67f185c6fd533d8c2e3b2a84cc38921314cee10f9086956b087c55a533988ae43da7e0c6171f814cd699a8fc0a66f09c408e80eca66b3b2c9978cfc896f101425b52c380564b0a999c21507b22fc2632c6e316612dc66328b70a613172c36b43a1a6120e82998c2a123514a661cf839725314c8640f839523dd4aee21a9040a53300bc253903b07650e8601790031ff60ec41d091cca07318dc95d4bd58c6e4a620f5cbd5204a1f4c3f981eb1fed4096991802d09de4c8401b4c2783ca0b92422c4ed204a129c422884d1ff61fd481c8c26a65f07845e1518b805e08840f6503984e209840dd81c9205540962769025207107b68c5827104da1fb43f78ffb0fc607b40e1518b837606f40e481f52316070a996c53d0da94cae24993248dff1d743af86fe97ab207481891d1072a2f52994c1c90c594c9e317932584b61a0a991c39f072e4a9a990c39525553ce630b8f389f8b185c7e2531f8c6a4532627c685189d4c7630b8f34a637061c05353198d0a1b8c3564719a03a22a413687190e014c5e30b861b1ee14c562e68752874307241d0531385a60ad2988c34f0eb14c3e30b8eeaa61b186c779530b8c3e3a82984c6710cb107ae0f5826ea60f185c792530588123572981c7d903a9348e02a8d2297df00ac14f822117dd4c0629d8b12a5ff00ac0128dcea5fb0b7c84052fb844607ca95bc02b053e4ada61bc05d05e230da95bc2f1256d4be62ad92f785e2416242ac85509f14bd630d8fe0a5e7186c70952f180ba0fca977c02705e2016496352ed8c2e3902975c4091a6d4ba612a9276a5cf02f465b52e58b9a1d5a971c29f05463cc294bc059252d4ad695a86d097e31b8c88a862f04b641f225ccbf1184d12de25c84b710254b8637186d2a5bf0bc458e4e9f9d421a1474f52d78d0a4b5a96ed07125b705dc96cc78911890ebe110877d0fa61f9c1d750998c6e426296bc6e30d614b560b18766a5a708841d7c1ef075e070a968c6e30da146ee37181bd0d6246ec35752cf86861d62966c635247d1c6638c82710d654b2e015829f17dd4a5e0139296a5930d343328b62a58f414482a52c585ce09ba961c29f23c9457615f915c90471b7c41183c6a58308040f752bf88c211441ba52bda29e219a95dc57d07fd4a5e3be9296a5730c843875279817a0202628c7570da52f9e200927907fd2e061a2822c88b32f9c22c8c5117014ade11087cc9673009459c52b58daa0d245b152b387ae14041dd4b8197021002958c25d04b601328cfc43d233d20de1e48821106d1fae398870e844f1fac11352afa272048a956c89922cd4aae016881723a1402680483ee97ff10d45ff52a98e821c5a953d1d120762f528e2c25923894a96024915f009d4a8e029877ca5432d440e240978f1e025a94fc5450a922bfa83dc02920f60ec294ec02d1c494a6e7fd902aa53315f420052978fce412294ac0bd00914a4e05e807ea083410425352918542) (q (ReplayFast.packedGroup 6 0x2ea61ed83a497470f3c5c2c5cb074a12242f94b7b8d122db6266805687b30f640264b538a7a146a5a6c6171db92d16013821f0405240648088fb10de28b2480cb37120207a459dc86f13852cde481886f13c121d643a83ff00f203aa599c0df01d203ac13884b518112c7e1e092a6961f037c02d843d161d015e02b84ae961b43048638403248128d682691cc9467122c24b8c668c2728cc51a861280af015c8ed4ae380ae4a2256fc057271d2b4602b9384959b015c9ab487580ae21d2560c05725992aee02b8ae29573015c9aa4ab180ae4d4a557c05716652ab602b938c9553015c9b7481780ae4afa2bbc0570aed19b602b8b1e8c77015c5fc460780ae30b2302c05716a517fe02b8b448bf7015c59d41b580ae06d22fcc0570cd917ce02b863a8be3015c303456180ae15821fdc0570bfd0e0e02b85f886ff015c2f8437980ae0fea1bac05721fd0dce02b838286db015c1ba436b80ae0db2109c75d066a44fa0cec07b2045066e0c08aba8333016c21e81978052205c1fc41498ade12ca02bc057070a0de40cc8373033603a407584df06fd03ce46b81bf11a5015e02b86050bf62d34219408789c62c5a02bcc612072084c5568c2b010e2dec0ce819700ae30341b58149187617cc619840f155203d407980f715a22cdc6174149955a30346308199033603a4348836b01b609c475f857b02920b9c264419d955a2c32043c19d0332021a556cc6120722b7a0cbc197155d2aa60cc819b157206740cd8ac100d22aa20cbc19d032e06645568acd00d22ac2556c19d032e0664038806d15592b7e1098c5f05d22f7a565c4ef220d2abe0ce819703322b7c565806b155d2c361028c3295bb1df480245f38032005c1748bc886d717cc1b585f317510dae5ed8bb309be3b841b54ab3843e26a21b5c5f306d62fec5d6437d87c6483a1b5c36b07d631a21b5cbb116da17cc5c283eb042606740cb837d06d62e8c116821f15662c3456e4bb196da01740ce8197176205242a9901510661e0487281ee976306740cb82e7186a40425b6c5f316da08145d84bfb832e0664631814697b717cc62a4b99a2f205ba5bfc68b0da92dd6017877b239917ce2f9915096cf4e5482a45f398c617cc5a68c1116ea154c0cb8199028a0b9c63c8c16969b06740cc9271225a0202043c213010d17ce0cd81970be6045c1b58379022a144415a45f38be6496462947758eea0262451c8a3002648aa568c0df20321df42a987f3258a05223eac43b201117ce5a683ab0be631845bf81970336045408b86cd09c60a445a683ab0332037c5fd87d516ce456c5684b7f832e066c08a81170d9a138c1488b4d0756066492c8bfb0faa00bc5b38ad1070a2e648ec819f17b6051c00981cf16fe4a6c3b74b9997f6066c0cb811709c60454148819d06fa0dac62e822f233202945cc46018cc608ba2f9c6010be6065c0cd90b6969b2d3492cc199033603ac92c84b504e2037c0cb819b022a045c14884e31811311e915826c969b2d346234c61832e066463053a1879e487a3eac1970336045408b829109c614645fd8c47033a066c024804b03920efc3ea539f87c6012a568cc470062180430283e9185e0f0462b87d4959f2b3c568539d88062c729cdd049272b3ff48d45151832e06640a3421386fa4e540cf8373042642148a84b37832e06641b9836b166d404e80981eea733079c3164ac78d162b1a8aac21f239944b69ca912d22a94e5e06d92c2a72b0dcc1be820ea727088421d8bbea72304ac26b80eaa71f135426d8374a3af151c8eb538d83762cec0de538b8a8e12ba9c4c25901b14e1e6e58dd1087637229c2c53d0b420dd29c0c31d0e59429e2de875d0492193c853537f8daa1d52874c70718e925b615e826104f924a62dc86f90e7643a4390479f8a6e00f43cf80b891ef0fb42c28811114321742af45e791421b7a1e3c3ad078d177e1d6844686c309445c043578bce0d841ab85df0c9e42f20dbc2d5056506360db818d0322063c4938929001d06de4b681910326063447a88f7001d06360db8347270206349bcc179056506369bc937f032606341b88315170224120c6c1b727024de49bf83470326063409e836d11f624041279383849a01229c0d37926fe056c0db837705a64a9409e8049013a064c482c8fb12032404482800ea6f34dfc0ad81b7068e063418f936f06ee4de4106537f836e25b61a3890d85aa043415948a183aa1f7c450490591fe07a44814901920207a448248fb9216243400748cd863e08320dbc18f032606dc47d88f9001d06de16a8127036e0da415941b7919a056c0ae896d031a0b5494480e301c204d41bd81b7029a12541d480ad01a94df6129820ca6f70cf41595289868a4a225e3c49508552de612a820c92db063c070895b119a0c7c12a8077008206ec10648cd832a063c46588cd001d06de0fa818f0082010c0db83a316f225a44ba838f12d625b4007497592ea25cc007496992ce25a40074b7996f207fc5e3495b92b2256c007496592c62594007522f892a01e42d3842e916348bc458537985a207729bbc7570da14d6e24d935aa6eb0d1c98952a3804e4a8a9b7c31f06da094c9b7537384a644929b8c3230e614dbe12a8048958b0b54562513585aa44d2442c883044222129b6c33702e92cce1688b32a6d708840e14703835a09b232dc65b0e6a) (ReplayFast.packedGroup 6 0x18fc4e0825d09961a0a2b3c56918aa102463485671ec531a617885671fb12da67a584091ec515960b487cd0ac627140af892f061e12dc4d78405136602142d590c10e361a442c085650dea3114517c8b50f76450a2b2c30f0b02314c2b391430f7622d439082f116d1158e25b81690f9a057c04284050b5643042b1895314aa28bc03885650ace31860cf82011867350c2038d468acb15a46294563896e05a40af8085033e158c50f8c610aca314c63182f103fe3ab22b2cc61096e158c0af8169010a08146198a1e8ac705a43e6815f010a10142d590c10c96158c2b28c2f18bd158e2c0871b0d220c343258725116a1eec20287cd02be05a404285ab096e43042b18c530ace30ba2b1c56312752f8e50f8a570df2318c1028be298c7067c62981ff1dd9158e0389142896f05a43e6815f010a10142d590c10622318417c85630ace050c1938343067a0cfc6318c6912a6251c4a08955126e249c4988c090ebe0c342e0818f046e30bc6b98d691aba36146c48293096d31a6631831118c20be419f834306d21f34202815f0b56050c38d8169010a1a442fb85810616451c3d9912b18d2354c550898113c63124044808b01aa23ba6a9c64b117531a652b896b13a23124044808b01aa2372631c31118c20be419e8343064e1f34202815f0b56050c2b186110e361ab40b485f50bd616044e2892f135a271c4ac830f0b823134078810313761b8c28f4c618f9a10140af85690b55317e0cf8c0c8e37057c38d4afb8d2642ea38dc60d033e101407582db051e0c4430887cd0e3615a438a471b833e101407582db051e0c4438d90cf02951c6e0cf840501d60b6c14783110e3616640a5471b833e101407582db051e0c443e68169010a2bec38d8c5f040a30ce6198be298bf28bc3258a1e9867067c10082f11a812f8e0cf82011aa51c6e57d81690f9a0214619819f080a03ac16d828f05f60dc42fb8581136627144dc863f13821a0c26591430f6e226438d838f13621e0c3108985138614cc34992508e3735d438d8d78899726cc0cf806b082a103c46880d517c6132a57dc169010a30cc0cf840501d60b6c147831106e217dc57d89b3137226bc629806b11a2036402189b1071e31567d282f11e952bee0b487cd010a10142d58c33033e03ac16d828f06220bec1b883650bea315450f8a2500e236446b98d691aba2e5425d86f31b122bec1598d37053e280262ac5f718a601a403888dd14aa035406c80430ebe18443068613032216048a387bd028a158c04f817907722924942903d1499314e6ca82f11ad130ce61984050f9a05a4497894d128e16648678085128230242b18567185e36446b984bb1b1130ce0cf840501d60b6c14783110aa6052a5caca2f145a1a4c51247cd880a067c18e85a90f9a49b414747cd8b3616a43e681470682052a3e6c59b0e4e0c742d48b948f07011c86143b780d201ac4d94169833e0edc0b485a50b52314a1dbc319080a067c84b837705b649a41064169880a05a42a983b7269231721dbc19f24ee317c62a831902d21a443c1836904aa094c3e683b70c591f3647791450f7622d462286f50df60be446c43b7880a1e0c18c816918aa317c12a824b04a61f341b481910b4e154c34883b7228a1eec45a8c3318890ede20286110aa612c434885f50bd6160453b8a950ec6121c3228a8518c20edc888851a98c3278c54a860d033e19ac53480a9011e194c30c8dbc8f9b0644308855309621a442c087cd14ee2a5447789e30ec6121c3228a850c5a2a542fa85eb222243f428d808f076e29a262fc5a718aa253c4a9875f080a251c0cf861101d605a42a984b10d2217d42f58581042249dc03d82531192065424386451292444428f810f028d31560cf825724ed05a662a81690b4e16644a6416998ba05a461d4c558d22053c62a8a8f0b3230ec62ec19f042131560a787830632067c8a287bb042249dc45a8c3b06d231142cc8c338dea2e5617c814a8f07067c02f82108c8b16bc25085290f06218a202c19f1866101402f82111729101620285a30b3e067c3228c5398760842615c1cf131d23de2d8847511ed10162d1859f033e30ec1088c2b080a24ba61dc19f01024ba40424c2b8b2e30ec61985a30b42183491a8581033e084420289c5061e30aa61dc611244130ce2fb85eb15bd2e5620285a3125e167c4d9806b11a219142cb89bf010a30cc20483ed1e1e26dc5ca89a9043e37b404f81469867067c30692350b3e191420289b3185a305e30f8f8c8c8b10142d0859f136619144e244cb8c323ae2202c5a30b3e02142cb85a10c1a48d42fb85eb0b02137456f84cb01ca1014102819f0402156630b8d42880b067c0428271182e25344a088f5185e36146ae8d731b12352c6b4805d080a006c06f85590ab64b0c8718d950296254417a82dd051d30be0cf81ff185b3af42048ed6982f067c042830b182e30ac0388a4f03fe3b7476b855b257a451a615c271033e36146ae8d731b12352c6b4914300ba006c06f92c30f7634dc45a814702f6052c43383110dea0be260bc19f14aa01c46a58c118c3a3642606cd730c3e352a604c9530c9625025fdc2490171133e267805697f343dc7fc85c506d92f7e0bc811697b7051c18a82f8821700ac0e3905f02152f260938116976740dc92484b525752ec67ea82791dad2eb634586332551))))) (q (q (q (ReplayFast.packedGroup 6 0x67c71a861f07b63982637c19f1c6a187c1e78e609867067c6198e3498d3187c7304c338c3e0f7c7304c11839e004c5ba4aed83fe005c82891a0945f00ec01c89eb0c4e262a45dc4810b2202dc39188ad0f2d22c62448082910b123c0404769953a29dc34d89fc8ce704d407545a98a9a0b7c99b45598232067c53a8a6f122e282c07c935e89b7094c861440594ca0eb45214155862e0be2082c60d033e0554082859f0b42168c91a85a90ce6021426d840514aa27140388d4b0ed230ca26dc60d020a16842cf85a90ce6168c042923502aa067c4a0892f1812352c26d8c2c880b22c42ac840502aa067c442869f1dd1221608284db110922c626e8104910b16a4339860d020a48d42cf8155033e08144d98415081e3ae22acc1050b3e16a433985a3010a05540cf8d4b0ab21da626d81048e4b28c432a89cc8ce704142d1859f0f9916a608285a30ed10416082815f01dd160630d8ea4880b101408285a10b5203ba202c15f020a03bc2cb85a3029604144fe81050b4624d42cf89ed02aa067c3e689ab010a192c0388d4a840f197c5b141cd840e103c63b41558c32057c08280ef0ce60734082815513fa167c2cb814b080a26ac04281ff18220c3c2c08691145e1c92202c313080920960cf8253104921860cf8825862608320aac10501d20734082861102aa1374359415582aa04142fb85eb0c1a067c07792350b3e2b7c421882504f22ec47d08d9103fe102463b484385be021404082530082430a412cd6903fe2da463b47a18c3e3d2a339c155020a160449a8673039a254c311862512a224f429b871b8592218434a88b08ce7041449a81cd12a60c244a781550b02183407792350b3e165c4a0871b129a11fc1b2837106de430c1c0867310fe22b439187250df609e449d8b69062631a2339c673104a193411789308e37041449a81cd12a60c244a781550b0203a407784dd05be165c4a6871b256624ec37d8f7504f23fc238dc94108fe254c308860d0dea1c543868723068622cc2fd836b010a24bc12681ff126222146ae4155820a05542d080ee8ceb0c8425bc19f04ae083a0e6c5a1096d055608285810c1a055425b92350b3e165c3d082e70e3627f449a898b13da27dc1878191039607340e788430cea4acc0a3831302da02144d581ff1b0a450c1f687b9168a27bc3c280b31a4e027c46a4675820a27f43af85810c22183437a870d0e460d0c45988b7110646bc10e89c9045e1934330867513f1210e082893506e2101620292b28e371e8425b85970b3e183491a81550b021c6c0e581cd03461f344e2892f136626fc3af8309032222ec421837125661bd439188b5116e1eec8d79143043a01ac4d4824f11a122ee4df89c50c2218344e3870d0dee3dd413c88ba90870c243af85f70b020d0c576864d18de2704330865f135226dc10f821d0b6211d41f691af10861112637c64d061211fc33a906d10fe087445689a90e4a199413c89b707da3d8a576c683045e27044d4847f044245923e6c19f062631740408255041d1c6e4d2892b06121c6c3e68c6906264acc37a8aec98d302146b447cd80be07fc62e89848f4312dc3b4c59702951c6e13c8c6e8b5711d41f684448ac7092c11744b7820a03ba211c3130295101608289ed13fa0c3c2c086f515de219c4d588b518ba1eec02f914282d3187c77b41558c3a04142fb85eb01de137456f861f1e2504162d58155040204140af84b70b32183438d85630f9a18443868147080a1ab407586910bd605a46ae842318de187c6b98627218d108e0e787a1191105a60b4815f0c2212dc3b4860d0e36158c82583110f9a101435682dd0b321c341a1836b020a16ac0aa820118d20b9c3488271084601fc05f8259019231bc0d28d0b1dfe3c946e78cd701be18f402e801d2455342e0e78d0719d2327402e80df004e4b1a637c9a5117624aa634cf2b1b1201fc05f824f04b203247048d0b0fdb087c0e789868f43049c8d886e3180a10b463793108c7b037c13645ab820a12dc306871b0ac6412c18886110f9a101435682dd0b321c341a1836b0ed2057c0b4819f0b5618f46a4807f017e3b7412e824f0f4236e231ec7ed01be18f23f6c5ab020a12dc306871b0ac6412c18886110f9a101435682dd0b321c341a1836b02be05a40cf8d4100fe02fc756825d049e36c43d0c21f003d18f62d5810502be12dc2cc860d0e36158c82583110f9a18443868343028e101435682dd06d60b9c0b482710bd609b43f68ffb0c7a1e840cf8ac71a963bac03f80bf266236ea31ec4b70c1a1c6c2b1904b062218443e684050d5a0b742cc870d06860dac0aa8c690cfe191c31e8a9498d3057c25b85990c1a1c6c2b187cd0c221c340a384050bd61e8698c93108b570414202819f1a7e474c2b3d2031d350416202815f033e184438d84b70c1a158c82580eb0b320b9c0aa876904e208140ff8e9b028e05b408e819f1d5a3b7406f826d0fda1fcc3d08567020a38c22b3c179024e36ec66380112545041601581048ac7057c25b85990996052a0aac4b70b32057c38d86910f9a05a44e2856302a915968a78c448ac705a43e689c502be24bc187871b0d22160437a8af5188905560aa89af09970c449594155937e24bc37d8c4502aa22d225bc15f0f9a05a420285f7218216ac04284b70ac626cc4e2892f135e159403588d10ace) (q (ReplayFast.packedGroup 6 0x1f1c3268841101e230c578855708894a9e082836d0c220dd498488fd131a04140cf836d06ea174c2e589a7022a45444cd92a38d7e4a6e72c8e3504f23a2a944c48f091649c6467926d80762642934c9931342233c041898500da190c644525985460a7c66e525191ae23cc474826117162362920ca370932237a91ac03d121d48ae201819f03ea068c036864b0106352a5f1c9b317c62952514ca1113ee0984514512987da44a2910c03b119d480e4ca8991075a266a8edc039007e236a8ecc5cd0e19474e29a85391471337e1788cdea333261c0d189a8a2f3263401f8a02a2cb173c28d515d931a03e44cd515b936e0eb44dd5151a2a2283407a8976a2a303dc07c8960a29f24f44a483ad128544b605090e0a22738ec72384ed1c7d43fe47e81bf120540664d68077126d0bbe17785c12031408e1699022a1cb04142a190e38cfa0db280cc2f11d7f05cc96c873a8d371d8c12388088bbb16ec2e08a8688bf1a6c16486dc8293052421a85d30b96117c80c84651d7e046c74382210bba3a0275fc1490b8a174c2e58ebea03305242e285d30b96406475f811aa033052422f8435033e36b46198e35043e187c73083a508063a047f3c201177d3afe15b811705aa0ad43f4c33d0299142e19e8ffe88bf05242e585d30b8a10d4078802b056e142c3f48fe71d7e37947af814d08be0b9c118820313b2040c4e54fe7843e08846ff845f1c351fa628580f1056e18440a485cb0b8a12cc2e987e9053e3afc506821f09de38323f4c50b0c2205242e585c50966174c21a805d1bca05347b6821f05ce1fa4943450b8c2205242e585c50966174c21a805d08ca142c7f3814d1eda3ddc173928704421fa27f3c50b0292119407882b70c22172c2e284b30ba60a7c75f8a0d04423f662778fe68a17052423285ed020a205c2e985c51ebe3f241108ebe829302640c090190a1643dc04c805d0c2202b468590e31cde3f6406f81491cf5438e2858099015a342c15b8217203202242d6805d01b60a7c4b09087065a0b9c17881750f8e230c39d8a19219f171c0a650198a1643dc04c805d033e3acc7af90cf20320b9c0c080a7015a342c72c814d21c603742b78f6ca1c700bc5768c111ad602f467650cf8c1a085c11080ad167a3dda80cc50b21ee3d7c017819f1d66026402e81f30fc23fec8e68ff70392073c1488ced203239640c3811aa03301740f987e12006067c7598611203205247b6501981ba474457683bf23e235aa285c099033e170c2e780ad042e142c75f8eb30c323dca75fc05d01b60a7c84382e70299142e04c85cf015a085c053824f0b9a170c02e86110c1a3afc38b870d05ce0cfc18b81f321a21f843f28ffb203a433c28a850b20320a447fb8f5f1f7a037c13750cf8c22067c71a8c330772148430c84cf22da187430f8fa0a033173c09481149d7f173c2e18e23829a062619f8bda813318340c485c30b9e173404c8e23046102660c485cd0132183433790191bfe379470d83b90a2a088475f50198c1a06242e6866f0132087c4e984411f923ddc1dc85151d7f30cc15b8a3f853e272a0c4c0990c22183487b8dff043e06244e984411f9219bc3a385c71f9a12cc4ee855b1f79062604c90f71bfe087c0138f5f033e3b4402e860d0462062415b8e6f01b60a7c5768d81147e171c2e4866704a208b4570c33f10ed28fe7af805d0c2218342598a111f7a156c8438fcd05ce1d1c38b40998c22067c86782170462193475f8189147e406421e809914ba12cc57084ef209731a471a501980ba067c6f28dc11b5a37cc06d801b25953afe118860d0b86173c2e68e238cce0944116833f029928fe86782310c9a4384308860d147e10f452e809909662984570855b09de06248718e8e831308c4306904b0baa0624637d1eb0ccd2b86570817d20952b867b682b7203239ea04cc43d042e00bc2d6805d0aa6171c2e4905907e629ac685896f065a20ac419875d20e20adc3c78ffb0f0223145038099239a45748244a3f833e370451f8e0d1d7e133430e8e1e947f379486782310c9a28fc2e48ae1056e36b414f84ef141928fe6f280df033e3704867802f1c46298453d83ad09de28fc6378dac9c47438411886110c1a156c71190e38e8e1c5c1fd82510ccd433e308860d219e087c1108de51c3619bc59e87470b9a171c5708e23096636b41788e0d0ab6316a867c6110c1a274c21e843b1c3619bc3a385cd0b8e388c25989dd0ab6383285bd2d920e13b763088edca0bf184426284aea097183408b8d0b023619bc81bc2d520470d2415a5019853e281a802ca0d075a280a76ec5450a7e12ba651c10507760ee42e5844f06d931be02e861f077e183421a843d087631bc0be8ae109c617349038b1710321f8c0d781ef042e02b43378e1a98df10ec21e843500ba0eac24f81050c1a307c57081791c3637cc1ef836d092e0f743358c6f19452b8630681170236342c16a80ad056a2b8470d4d0b822e444c08d4c6f842e3042619c3bf020a067c71a8e591c8e01746198c6f1cde00bc6858e7b01be187c7308edd2182100c88790091b5a10d47ec849103020db27ecce47005e067c71a80ad014e085c5768c1125ce34ea76ec19f1c6a187c73084df1dc1342e619819f1c6a0414685836d1d7e3b7473084cd1dc318747454edd833e187c71a4ebf8c2212bc2e184b09a17) (ReplayFast.packedGroup 6 0x2572517d0ff12110746019840d020a0b8416b82e30de20db40e88a2f1212244c463803d121e188448f925121c243fc8ae52518c1a0ddc1b380a9014e08bc2ea8666a2bb1834870866b04c6194c0478dd0945f00cc08286f106da0744517840d0dda183416b82e30072476c46b88df0dd21884475915d0b9a173c13b866711e6045446590e10c9e03d413181bf1c85457601c88d70c22067c87b811911ca03e494d86bf11e6171c2ea84b3014e444c87081bf04c5442628990f683a30ddc019803101ae07440c08eb18ce218341b7837706ce02b411786670e8e25a62e391088427230c3e38c4883a316b41bb80330062035c0448a2f081a1bb4082819f05ae0b8c15d836f06ce25a44848913123e4574492875d066a060405688f9045e063c3268731041e248c47f8309034608fc10988090fb2428c89581d10e7e0aa40bb49698dd20ddc019803101ae28bc20686ed05c20b5c1718193007e3ac4310917912d203e407a8a3b0b9e259a4b4d15d148e0cd43ae83b90b5a18444b480ad139e173c0c385c9037e28ec259911292d30224082819f05760dbc1bb809d12d21cc41078177148a26c48958309047e20228aec37706ce1754056909d8cc208ba758c611033e284c13b90f7023229fc07c929b0d7e2a642e384b32226073c1508e26945f00c4019840d020a0b7416b82e306ee241c517803f11aa27ac06b854b06da3ac431089f89d6316b44f7890713ce18341bb83670ce2091c23c8277023227cc07c8eb1139219ac0df86531c853ac6044822f013a19344af86790666228e897817684ef18341bb83670b9a173c333822f015900ce20682dd05c609dc0198907145e00fc46a849913d509de17088a304ee126c316427785c60b74170858104ee228c16b89e7081a0ddc1b38ac31e7608ba451c2e305ba0b842c0827705ae279c239840d0932125c46a89f9048a228c561c8d513de272405481bf011e3252451c37706ce438411780890c9a2b0a2c0c0490932013a019c40d0dda183417082d705c6457401988a321c242741df84990922125c05386670dd20f6c92881cf033e1604150930d1d8516062c08eb0a4a3067c928826103523a42928c60d07fa4b1c01c924111b2237492881431df60fb447452c78c1a0ff448988fb1222050c09e92c712394946399860d07fa490446c88dd24a204f4963c3ed0102356a84ec03305c23cee33e862c9147336c0194263920600e4469403385c60b84206837706ce08bc16b915d213a17bc376860d033e1ba43ac92c7077e126424883d301520ff498488c7248223cc4698033172e4e1c32a826104c6016479d88a31d394c2601c8913258a240a963c60d0c5a0ee424d849323b602a41fe89131206231c962c08f270d457648491790072126446b509da1fe06fc01f8039139e126446942778bde1034376819f06ce22948ae86e90eb242740df8276a58708844e5515d85c6457416e80ed0bfa17bc376810505c20d9c37485570cfa1d549b38edf09c145768ae92c304ef0ddc1b3827713ca155c11752c385c617f42f782d706ce1b249618758a54f284c87e88d6a2bb067c37688a50bde10341b38217037e42743648cdb0eb1427616b82771431336e306867d0cd522966668cdb04f232ea13bc75d0dda067c20682d705c60aec1bb83670aae08bc68a909d13a6281c4898331047206fc0c98ccd19b609dc452509d8eba1034376810505ae0b8c1b786550c9e240c4e589df066a126c31088d3139e1cc429c89e3061242722abc60d0cfa199a206c6ed020a067c17082dd05ae0b8c1bb83671316155c3749309254e26548ae85ef081a4b14303822f0eb2261c4d386551a2b332468a8ceaa2bb0b8495386e90dda4c242ab82e311fa0b744c582d7131a04140cf82bb06ee0db42d692c70c424d2408c899b22ba14bc94d81230d7e1e9c4d3912b0baa255c1998172a69326844ca88fd131a18340cf85cd0b9e269c333811512ae193c07a8e551c860a8494d52c78b5a23f44c6804f13224b1c29c85cd0b9e04944d3895725b21e9c19a80f5204e44ac0448176a54f4c2416e82e113161bb416b82e325d24a9a984c55705ba0b844c586ed05ae0b8c2a0854b009e4b1a974c48b25cf12343164d1584f2345296cc8cf0092265447e898d022a255c05380f5259b023464852c791fa067c08c915d2443329c65582791969155e37482e105c623f42ab9289132a17bc37882dd13160b5c4c686ed06ee0d9c962822f0eb2261c4d38655258e18b44c8849b24414b1e4c389950c1a126424883d3119e02a41fe808f172e37441508e1aa58b10342f792c38c1a41a433e866b0a46438495fc179022910364ca85ef08e623f40c9898d0c1a067c1b38119133645742db852f25361afc4d387590c9a19f433589a1242243843b184990922022446789930492309443e888710761e743c38445081a02da2abc6f105ba0b844c582e311fa0b5c4c686ed020a18440cf836d254e1ba42ab90f70232266c8ae929b0d7e269c2e384b322264af615092bb9c9a13b472845578de21bb437482e105c60b5c16e898b254e2654082836d0b5a23f44c6860d06ee0d9c2e785cd0b8604544ab89a7133e03d41998557132218844d086670c9e3a1c72a92a98542390a2abc75d12ae26540188193077e14e401d84770c5a233c45c8089015a05dc11787c52256))) (q (ReplayFast.packedGroup 6 0x15242fe85f5218e10aa9ecc2c101f204829ebc2410b2a05629eac33f0bf52abe1888aaea15f1d7c23a90aea7a71c1485a53d18b8a4f3e244836ca79b172c2f95157a45246c48ab82150a7a167c2e5880706d914361e7850d0775042606d905d203a04229e5c6e30d0a4b5c2d086aea65b151c99652fb86ca0dc411651b980b24bea1fcc43d07f12e8e34386ef8dde135c8dc4713a23a2e8c389519b97fa431a5ddcbbb0886466c1fc52578142495a86fc24d21be079a9e4c22123414f1e16882b5278b0d9414753c384b203429e0c033055e1b529dfc3a5218e122456f539b83ea4e6a846c2a121194ef61f2804aa4eb49d407652eb880e4baa9ddc1471886052a9dcc37106ee0a3a9dbc407221d4ed60608080a767100c92753b1818a029a9d7d0f71ff20dd29d6c5c508d217dc2bf4b0181ba2c02963c5b9258d3ac62dc8eb0a70304340c5519184b60b4c1b54ad7a3224e0419180ee82b305640348ad6a7571d043198668983b1d7c1968c1c855b0afc0df82aca46b121491a53a9808604ea2efc4770bbd1e6e0c9858f0f354e9e04f8c04a5bb170404a865525b9419e16f81e69147115c04a8337114521ee23c887a888f11e4329845720ce111a90cc73b24321b7a9d2c34d0ea944be624912f18494e8e29f836ca72b0cf42fd523787160e1491b80eea71f0e2c1c4938d8b8e15fa8b0cc2522c22fea9c2c5d30b96045a80dd1d500ba406a344c68909a212ba9b7c75d0ca211fc879535f832216548f68866a6af14c41c7886a87bf0f7c863511b80d6446a9aac6e706d94d4e1788f88a6931bac1b652e9865a05d2963c6b90e754a8e35286f2a4a316948d884328fb70dbc3ed5235811608ec05c522181ea0b04091445f8a66117a90bc18f08f6023490b5077894216bc83b52178b7e217a906c2e30a9e42021e2cc1510420f12621c34103151996332823086ab0d541a98c42a27b167c896c49106d9067624a819ca19746ac18f8080a033153c17186f29d631afc39d467788fe19da2efc5b70bbd37363649208992f1d8c197864f0df216f46a74bfb890e2fea55ecabd1d9608146a24abd840207fc6bd48a58b5e03dc0b848898a860db2440c48921951a3607b81228747100c325838f074635ca284c68d0a1212ca3edc371063a0c840de81e68f5b33046e6470186220cfc1b546f181be407481788a904da12a43508700881b017490642d7891e4e220e8c015003231ea019c2e105ba0b5c17186110dda103401981d10bde17b42e285d30ba2172c56184b30de21f6c48491790c421eb23edc6110dae1f6c8a888f9020624623edc19f0fb6220401c8907124a4a8c48c4881833e23cc47292a311a91f6e0188105033e0ddc89680d7102e1f6c0e781bf1c6a27943efc6bf13b11f6e0cf91131c4a38dc72287d984f227ca3d6c0310c221b5c082860d033e0ddc4848a19141a284c8a8803911ae44b406b8b091396205c3289113039e38ca378c1d10bda1bb416b80330ba218442e586d70b8a12cc1718ac30ba60b8416e86f1009e0f8c89e46f1833e1bc433c88a5157a32a2378c19f1212279c8a8922084ef152c245836c83ab4b9c1b641d18066041417086f125d20db20c3d1db246a231a079c60d0e9a199a019c1d10066103408282e105ba0b5c17182bb06ee1bc4374836d01e62b0c0c381d50c42013c06c86791212279c501853901d204940a787ad20321f6c0d1823f03ad07560c382e305ae00cc08286f106da2b0c07986e903a2103437682e105ba09dc0ea8679992e485c65b41d586ee00cc07982e305ae0b7417086ed081a074437886e9030e09dc06b810506da0aec1b78a071426075404e8eb084ef4844082836d0c22183415d836f06ee0d9c1f182770cce1734928456b848e08fc4e04277820a067c117915d03aa06fc4ef824708f209dc0eb87d9110219ec398820f003d09de0df89c9033e4664106807701d107560cf89e71426272c1238457110e22243dd87df03ae068c4d6820d00f6017c80c8a05060e164c8a1418783a21034376819f05c20b7416b82e305760ddc1b3818713ce281c452804f0c42284c123847903aa1f64440867908ae193411789ca830f03cc01981050de20db437481d10dda0b8416e82d705c60dbc1bb8367030e013c1f18621258e15ac2e1827726374a0406a530d93a6298c3288a6aa6132e5c1308724945318342008a6114522e5a2b5c10506da1844306856b045e199c928c5c724a115ae082836d258e2b0c30680ad0cd60354984913d0ac215ac17c80e900ee24148a88d9f1c8638f46868e40a27b041489e5309820a184492852cd812a4e1a963c1050c22173c2e49251896644f627080ec958704542e78118830f035c66692591952061c08a40f380660414378836d0dd2074420686ed033e0b8416e82d705c601240798ccd114a279c561925921c24c6c65440f380660414378836d01e643fe0c080a6992f49641548cec81e7103416b90e101e60b5c20690e122ba0b8c1708a2f009200cc08286f106da0744376819f05ba0aec1b7837708f643fc310913d13ce272c0478ca1192609e464b513d848a067c56181bf139e14e4092913d0f5a017c3ed820d2332075a87fd15d0c1a19ac87f89df037e284a8aeca07037e274a87fc19f21fe279c4e586531a2943fe0cf8ac3037e345432789e50b9a175408c9151259a) (q (ReplayFast.packedGroup 6 0x2c84a32875d0676502446190a30f8e05dc0448361046250d4a08832306d608d4a3392d914424d744ca5467939a4d744c35465946227fc4aa89a7065a0bf419182c528ae19d456690eca8af29ac0c78c6715321a6c89581770112025411889e496430d5c2ed90b500661bd45908a3112aa0c8c1b58253049a43b64e38c4d83d22792590c5dd0c221b5c01982b301e21adc082833b2812230c3e38177011243b4a1a832315f31b8c3984357833e42d42ed86a700661adc37a896512ee260c493896f12be0cbc2dc83230e760dac851835712ae094c126895903d225721abc2350eba0cbc9ae819506ae232c12e897c8bb3184436b90b500660acc2ed870916421bd435b80f115f216e42ec90f71d7e2594180832f0e7622f48378bc9228e164c2c7896b21b225ca590c6b70bb61c2430886d7216a00cc15980f10dea176408b854f13061c24518832d0602184436b90b500660acc0788a870b7605cc3e0906f1642295c2c98c4ca2ef04143984b218e1228c4180917700be05422ecc5d9150e260c5188a6b148e16ec19683ad0a5605cc42ac4f910ae1f0a2ecc5d915f2215475f896695f33afc4bb48558a563afc4b2896f065e0eb4590873a8bb742d401986110dae1adc082860d0dea1c3c386833d056603c408b854f28ae4f4442a814128c217642ed8af9148a2a144c08a690a560eb459094088bb7249c4a485d9229e24f4a04852b164117662ec85da95f32154082860d0c221c3485a86d700661c3c19e82b3022e153ca2b93d10d6e1bd42ca946128ca176e2ed85b90b7a2be451d5465a16a1834308870f0e1a1b5c19e80330566045c2a79457020a4f44a308595032221543ae80f10d6e1bd475f946392ee25bc4078966a8c315d41c148558c1a184438690b50dae00cc387833d0566045c2a7945701e21adc5438983154216ec0c78854901f14ac1d68477101d21563af810527a229ac2ba814107060db44aa8a4708e6165429583ad101f21544074ebf8bba0cec75f545f87f61c3a325c6430c962a52915d22b13a14c36247804c96334c3458c86550ca62a6257cca5d12de29ac2958af8a8af1834308870d0af6515aa27c67d289d48ae4c389c91352234c91589e2a8bb234c04689d2a8b7384469484151bdd5166057848f093249044b38a4725b2273a937c19f24dd515e30686110e1a515c1d290c107b615d456f54578c224b4485a860d0c221c3c36b833d00660acc38681170a9e0414270945706220c5407754578066067c147814101dd51562ba836ca8a7138407754518a6214ac537544f820a4eac633822d0b8a5136229836ca89705043e654498b22164c4a9544794aa26cc9eb8940a88b1d8c3b08a9298db18342378c6d0465510e1a6833f0e1d2c6e198833516354b3e2e692cea88306fc3298dd0888f0eb4223543f867a0ad2a1ec33f036950ee1a780aca873325466c844319a150de0b684e322a2040c484543592aa24c496c8942a867170496d873896931d7454bc5c11a9d23c60ca852b16911ff654b916111e10ab63fe833105592aae2cc85c306d92a9e05680a7049e1c02552c4f10552283244dc89b15562a9404a8aa6a863187c72d542f9e6202647e7542d8aea05041b6854f01d550ae717861f1cb9459e7378e75087a36b256dc58f0b1a2b6a33dc243090619ea89cd1670a7644e40905401a80215bc1b654298782481aa13cd1f040a36ea891c6cb170538e686083a509162b7a028d2ed1c720e048d883e322462d2c0f0807b01ca0142a12c023078210ec5c75423870a50869768e3890e700bc4395063843e41240139062a83f12641d2541d849a0d14117541b84ae44425bfc6e325a22dfc3a282b2a82b008c008877ca3eb056c03f4873a6d63ff49e44853854207121e7c3cf0c52151c42947278e4e10ba32cc0592581089622191f5044a1f3c439865896830d2c5a04b21917e215c27c44178b16105a574cae715d20bfc5904ae7861a0c241818ae6a39717b42fa91ca969312144084ad9875a02346ff441788fa105a56ac5b928292b4e56c8ad30b1a163c56a4ad395b22b4c2ca8b4895b3162c2c8859315b1105e1c78416a8330bd43875417870e0e2404f84688b431a942d084e0a82b1d7487946a7863a1a9aa09c75d031e353aa08c9ff13de257c96c89c8a5bb46640d18959138e26dc96cc33725b949c608e927125b14d5e1c7858b22b1353e23e858b26ad21a63ae8d4e9073162c2988865107221a2a07cd850402351a597c75d065e2cbc9ae540d8eba16e435f90f2a81716943974baf8e122eba353c2dd0d4e0a3aa04c33b0e7515962b29144a80f0ff42b88276a2ef0e0c2b89176a80b17bc2fe851ca5cb1b54369834325c9500e0ad80e8a80312cc2588507098e0db20acc24102b14ffe2458499014d4ff622683fca7f748ec1b653f98ba6028c92d53f781c624da9fac12702294fce2b78508a7e312541d253ef8a920db21e8c3d1170a0ee29f6c5a706d9495e2479256a7d713b425345a38b4613821b0c63318ce0d843375125a24a420a9f4c6e309c1442e203910aa7cf0cf41a38144a7cb1c041a5814497ff463c5ff90d69fd7186c7f553e39bda37cc6f484711bd542ae2fe90aa89b3207441884d8968f016c5a340978496083a00ec053003a02c404b876ea7c30bf41308af727bf200c17953dd847e0c141b153db8a9a) (ReplayFast.packedGroup 6 0x514462815b1aa200640088ccb10ae3b0a462c0170036004c0ad8c8d1aee215e86090c707c20e0a27bc611095e067c7e78ee3028a13dc00b815b1b1513de30884af033e3b8c27b87db8c3e3e6a27bc05d1e6205242a990c1218e100c1c19015079a20cc8008fbc83971834308857d0e2d03f609081cb01fa13dc50c8a0d14020bbca1b86dd81c6051227bc60d0c2203f438b85530e1e072c25a812106ae1bd415b80f11a16045c16a8549056a4a8c19385dd031e067c75f8173150e27945188a9f0f8644ac3b0852d1132215c27b80df095221343fa826b05fa0b2440486dd043209e475040fd86ae03f42c7c7db023503f617381cb024217740c783570dea0adc50c8a0d0eba0ceca0488c3118a1f1c20880fd286e03944f38c490c12163a550c0e3028d182602c933a8b1f02240cf8ea104e609d417b91af046a086c11689ca898309cc13a886888230adc75f8a18839704841ab82910666046c0e58a870206391c14984c1150e17740b987c10f8622b444c858f0d2218243528411153d1826308860d0dea1c345508141188a25522c7c19f1dc238d2260ca3104c218244ff41cb8dea072c75f44118a5a1b720e5c19f01ea040c14f89191d4203944f982791e82137c30f8f1482430d5c37a89771306104415b8961066a3ac445f87ab024223e429793d882430d5c4c1812112e610445f490a712ee1bd415b8961066a3ac446286bf0eba1844306819f0a9203944af82bd03960a7c2608ea1180e3c8413a8bf9235e1c3411a81f7062e47ea0e5c2b712c20af40cf8bb51c8e38d413a91af043207dc0e5895d12b2255c16f93d4898325dc15b89610d7e067c14f84ef1d42163c13c84d10981429e4bb82b712c21afc72c915111f215246108f5f09de3b7c2c74c219e0a04147fc90f706da052422a8f6697d325dc37a898306ae104415b8961066a3ac446286bf024225cc3ae86110c1a067c387896517d2454447c80e512be0bf415e826118423c1475991af046a07dc0e5895912ae19d4833804112fa09244654bf9820a2fe25f4c965056e258472c82610c12257a208c12112e6260c3ae89770b720d5c308860d0dea03c4685811b022e257414882d50a920ce4a1f870f0e2e2594951855312fe1ae429692c7117e231444c885709ee1044782822103d23ddc4ac8b9d8cea19a2208c19f01be12a442687f504d60b2417e86dd17d209e48d782191d4104864c1897706ae184430684b5095e1044090871712f612842c782b70fb747f4a1f458f92ee046c4b086bf1eda142e798829f1cf510464c1897706ae184430686f50e1e26042088033287e046c4b083350d7e3ac445e88bf115a1eac28586910d4249bc4af450ba87e25844c08529096a184426086b3188a249c07093d911f110464c084b512ee1844356897f0d261ae420884c10a16046a260cf791e820adc745829f12c1104608b88f9056e4544745412192ee14a44c1875d0b720d5c37a870912ca0cbc3ed897f0d724b1c45e88bf118641bc42888990f56117c4af8411022e23e415b9151059e0482208c31d020a067c16d80e1051e249c34881910602163c3c39143098211cc02f8411071a10cc4b547db93061c244b2897706ae067c0198b9d0d7e1f6c4b04b9d833e1a9c4af870912ca184425a84af12ee0d5c5ce811b12c2098472c8f6d22a213bc47c8f5f1feb48a49064b9d8e1225940cf803306ae1f6e15b82b51a160d941b4895d041e07a44ac45db8a52160c3b190768bb3112c226823086af0d5c85a85db0066184436b81050c1a17641b2831705661c5c08b85c50a9e09dc1b6848d0c5a049c3ed4b9b8a522c86a288a3a95f3163c2c589409183171438b45d9a16a176c223c10515f10d5e0cf90b50bb61a9c01986110dae1adc082860d0dea43dc1ab87170bae100418b833d056603c408b854f06da176433780ad088e50440c785dd1d7e29ac4f28b97066e02540b9912b0f8e23044d382c5164219d44e392dd17124f72590c2c514d6279404a83370c1a19bc0cf8b1928ae09d46de48c18c1a19bc19e836b046a067c9ca9191138e2c641828b9d286a36f2223c0ad0c1a19bc19e82b301e20dac20090f7033e25ec4bb898312de257c2d7895d088e2e5c19c865512ae4e548c8825912b225f44658305032a023c85382731b7917665718acd014e319c118444792de260c23982350c1a067c33780ad12ba0ce432a873b11821e1444184471196023c05c8dbd0907073c6e8444784ba51647fa897c86af067c85a85db0d4e184436b86b70c1a1bd43848357064e0da41a2866f015a111c4b28977130625bc4af895d0b721cec32a88c11106120c4ab8239165e2e6c10f8c008907188c22b897c888f00cc2ee85d9218600c431386231632111ca0488bf1182230c41088830f8e2c844e98a3714c6120c8c34b21964227644e7852b08ee0f1a590cb2108ae28aa223c5dd150e29ac4f28a471532025422345d98bba063c306866f033e1a9c2ec8a3114d627fc4d389e504720254a32935d22564ba2a32c19f03522e222ecc18f033e1d74a0488c321461f1c2ec92d9012a19545908dbd1ba237844f4898f04ea072ca1ac27310114b664e4898728ce091c11f89df0cea26a2590c09525d1176651089ef132a274c11c935c86af176c384819f216a1a9c01986110dae1adc37a82b301e217641ab818f0bba)))) (q (q (ReplayFast.packedGroup 6 0x8844dd8b9d1eb50a5e54386110c1a067c15b8a0d0d76024454183bb00fa00cc2a5870d254648a4353908101d9024672682a91df101f61dd854b17f1018e0908a8701fa0d5c0cf806316b2024403e8d0b0236045c4ec82d5287e0ad4513836506d207a410789ba80fb2a1c19d875d0bba063c08286110c1a1bd415b8a0d0d762a0c01986f30d220a5c48c9081057229bc03e89f322fa03843868a8515b625242b88c4506da22d423983e516421e1a03ec6910c22067c13882bd0d6603bc394807d04fa1fe44058235041e26ec120823f11ca01044cd407d8c1a067c17e8305144e26ec384821100fa0ffa15cc6910d4a1aa40718a8513e6252415e830917c2311214bc0f5033e389c30c8e52812309bc15b8a0d0d762a0c2a3854f0a9629bc48c90c701ea1c443758e5680c72a1c07e812106ae018c048826f8256045a048c19f056e283435d8a830a8e153c2a58919218e03d4033ce4b0c3e389a031c0fd06ae018c0338d0b056e28340e580590121072e5e88dc481231bd40908a8700c6019c118864d15e2230c3e3833b0bba05cc1ab80671a160adc50680fd0242067c07d82a91d223bec14b8be7002e154c9408d5480cf018c54380fd024217741ab86f513b2072c048806683970cec6e2822115e2230c3e3817701e20aa415c406786ae048407e806313b2019c1d581050c2218340498095011629745d388e50466123c1b685c50e1a1c5c259858f0c1a19a45438105056e283435d8a8300661884951826f218e10a2033c3ab150e0cec2ee86f500ce025452e82330c9a2bc446187c702e603c407d82b880cf2a1c19d85dd0dea37140e5822101e24b6c578406381fa04841ab81050c22183403180670396342c08d8117015a029416a848f287e23041b641cb833e0adc50680fb1c9e00d4729406381120484543833b01fa17741ab86110c1a067c37a8c490f821f143e388030f0a230c39e864d0396342c15b8a0d0d762a0c031822f067e510c51386a705e60bf44f94063849e092c12888e5137629fc031911e83970484543833b0bba1bd40448c490f8e230c39e864d015a02944ec865114fe097483e406780ce03f41ab81050c2218340e58297015a029421a848f174e0db4017802d0b8a38dc2c78716852f03f41ab82171a160adc506819f052e3bfc01a8efa852f00bc15487731ca61f8c96041cb833e3a44017876f174e3fec21a80ad042e342c8d38e2680cf03f4543812106ae0414308860d0002072c1b6829714ba0ed423285c510321c5c2598a7b105a019c05289d9060e0e4c83e8a7e88230b649374393833e1bd43288eaf1eca3dac57891d508e2155445e847f106a106a183c19f06ee095412e8259287e26ec53f899b141a19440d281bf1d39019e04480a1067e23942b1822f13760944624806714fe1f143c2911e852f04141ab80fd03960db454381210c1a10d405680a70bae342c2b082b7141a1aec54180330de60a5c9d4862112322c2453f80f50c9e395214bc10504de483c214426f94760e9452683931c963bdc5528f4883972a1c30693ff1476072c21a80a7092a126c1d28a4d161229fc1c9864f1e99072e9ff8a3b000229741da8489091e207c1d28a4d014a413c1c982171a16392c8d38ef68203126c33340fd86ae03f478281210396040408d8e5902060a5c8a889190bba1bd45439409117e22641378c211ebe230c3e388bd10ba03ec0cf8eb318923b7c044821f00b23db44ec90e121020c1c20883bf008e4aac0d5899a860f040407e8357023639648a881210396040c48c85dd0dea2a1ca0488c30f8e31240448f05043e2764870829704621934152818f01ca038c4f9814512920c1c1fd823510d1104651d8a6f218e13dc7a88f67071e402a137c5270a9e1b7c54141cb81fa0d5c080811b1cb2048450694371dbe3db42778f5f07761534610410186ae03f409086f5056e045c16a82b5064e50fc07885dd1d7e05cc0a28a310f82038440189ff05fa0bca07ec12106ae03f40e581010b1e0b9c30884af0bba1bd415b84111432282c50680db286e502446187c7189209bc27784a11422301c3048f2084df182479841018242177437a835701fa072c1738291023609bc0818a872812230c3e3819f053e3a840808611095e142c199818f1892215400b801b0026358478a8cdd2502430486383e128c1215602c80df0eee2b7480e82230436130431e44f78dea0fac2be8a7b0b06157a137c611095e142c37a826b1d7e15f45438a7909422a42132c1491ce9072e1ab861101fa12bc37a812104ca072c148811b0c1a1c5c0a2857d04de289c081826a84df098413580f50206246407089f284d7067c73a8c331c6a431c634426581b6037c75f8e7b028a28c408b826501c227fa0e5c357039609ac7eb819f0c323b6a135c35701fa18343088717039613dc2a981210bba017442b88c5028a21543e987e70fe609ac1378bb50dea056c5f44c07877615345fc4be9833e354402e85dd031e0844775820503de271c9e482191d7e2cbc9134bb58bba183430887170aa6017442a87f304de0cb413582fd04e21f9c0cf86f504e609e430c815b176a4d2c1088d9317f207fc7e189c7005e2b2c75f4bb5831e31cc6cc81ff23424a5c10c87a526d92156818877d095612a40158027005e14a442a8170918b0d5c0cf8ea10c323cda42bc575033e) (q (ReplayFast.packedGroup 6 0x14ec3b090a08437048448c803315061d841bb836712ee0244513832d00c60bf410d82b705a61adc3a0899b045e276411c90b0843709c4090891900662a0c0488a2700c61844506915104c205343828a8504331abc5cf412180662a0c0488a2700c6184416a82db141a1b544f98261029a1c1454286af0d2a395c07ecf0305523de2048c0630e0e2a1404880fd0432454448c821b00660b6c090421b8122018c3838a8501fa08648a889190d221c2c93789f30d422a8453740fd812225dc03183430e1629ec2da8707150a161c37a821b150600cc1598a0d22a20ccc48c835713e60c2415e80fc86af03840a3421b812225dc03183430e1629ec2da8707150a161c37a8357141a454419982c312320d6c07e8309061e27cc070894881fb1d7c0c78721115622dc89591af02ea08d4044821b01f90d6e3af818f05b60b7c4f9899b06121c8445588b7225646bc0ba8239047e02244ec918913750d5e3838a850ebe0d0c0c782b7232a0acc16986b70e822abc11782bb05aa266c4f989d912320c2419b823921f2302a155c0e101c61aca10cc2b7232a1b2c557812195061a544f9409192ee018c3858a7b0e0e2a142c386f5024208645068691066602443e483330b6a161c37a81730f821f0c456885d0ffe1c8438e855f06b611c4155421980c625dc0908a0d0122067c713861d1cad04863858a7b0e0e2a142c38343031e184437a82b7232a0acc3658741155e08bc15d8a8313e61abc4ec869506120cdc1ab8e4481230ccc148870b14f61c1c54285870686063c0cf86f5075202441498121043227cc94d83090e821a7c1abc75f0e423a1445b8221235e276411a822e843349bc01982db150644e448c41218b6a2a142c382e70d2204843e481730c7a1f043f788ad10ba1f8c390855f061a484a090c691150a1d7c0c7861104e20c243578721006622ac45b912b235e05dc11a8219011203f61b592fb13b102463088e470daa00cc371819f1c4a391493787d880c70d5c07e80630122048415b8a0d05460ea6150819f1c4a1864720412182420244543833b0bba0d5c308860d0dea03c4685811b022e276416a943f0e1e289c0f4817313761f1c33a88c314fe194439e409180c603f409085dd06ae024415b841b07260ea423f86bf097e09c4260869109ce1c243528a11141614a4250858309d2213c25e44e98dea216c2ae44e7856e106c1c9847f0d7e12fc13884c10d220b9c2ee86110c1a1bd438686b3142e01f42a384e90d221a2426f84e689d31f044568c45028224da273c6bf06760adc0cf86f50a1622b427391c909da13c4a1844e789ee13a42738e668a170adc622893701c650dc8898b6702ed13de35f875d031e1ea427b88110b2a24dc0718909058e21b227bc10508e6515225fc6bf0eba106c1c980330bba063c08286110c1a067c37a89e724de1a9c35486910e1a285c505807d0b1a14a425f881108e650b225fc5290b1a22b4428871d097a18648e4447f856e106c1c980330c2218340cf8a1905420a8c23f89ff24de1a9c354870d095e01f4889447f833e3894308860d04e209e4722868923ae444c7fa807d223a03b42d0870c875303f41ab8091056e106c1c980630c2218340cf870f0d4e0ea450c8a3104c227fa1d4c0fd06ae024415b841b07261834308871700fa067c38786a700c604842ee818f0dea1d7419d86bf1402279c23f84c10d221a942578a0b23ae03b490680ef097e1cf432682310752022411a824d02ea2634895935c897f14a445e88c310a21f1c0b984f109ea12fc30f8ec8875308c427b93ff00860ea405344f7820a280c6a78a0527a2468c05380410c59130601991d70de511fe15b860d033e272c0f489ad0cea19a4509823d0ca213049b2409181fa04842ee83570c2218340cf86f501e2342c08d811705aa50fc15a870f064e0d941b4820f01220c1c27b86a708fe27a227bc307031e09c423f89cd135e08dc18284f715e221a446182c50f8e263c60d90c30082236227bc9cd0c9a1c943288a2120fa28aa23fc75d031e05cc3e2912b0f8e1e1444188c30e7a11fc96c89a921861e0c02086230062273c46989df0cf609042428205017511fe32681e90caa19444db907d13810c1e8768a30812313dc04886b9189a28c2048ca2d03d22782031c0fd024217740c78357033e1bd4031809109da0c1c685811b022e0b54a1f82b506d211fc28593c71dbe2f24401480b93fe1ae44fd48039dfa067c75581e719ce200c0e789a690071ae451689e1134627ec1108219165d142e1ab80fd00c60244183811702360b54a1f82b506ca0da423f84ed033e083c27b850b0d123da2285c19f04021a2475544f7938e1ae44e1447f8c1a184438784ed033e153c95184af1ed21864755430789da13d430882b71ca2106c25783930a8e00cc34486f28123018c07e812106ae04143088307056e02441dd90f708360e4c03e82771fea12cc22a94371ca6393c2388e5088371ae435e8a1887272a7c35f8a1481230adc3088e4d012213c4a1b8a191eae1ae42578a1501ca4d6480c430786ae1844306819f1a16046c08b82d5287e0ad438b836506d2301c75383071eb2083c10089a8860f3be4082860d0442087c7ad8ddb0cde1194229829782560db2031c0fd06ae18443068063052e342c08d811713b20b54a1f870f0e2e289c6038ef903d2) (ReplayFast.packedGroup 6 0x9ac6d341c192c205dc7fc807d033e2a9427a8ec90c3e3dfc0e083a527fe12642458df904d7235c0468a06838310747d881c11f7105de0bb847f09d209aa2accec90aab187c7bf44e98a9e04d40b744a58fb63b8a202d11309d23c842778f3084d711fc1dd826b023601f403181050c2218341b683750e86171c3a5874709662b0427b80ad094a444c20284e989e213d478d4405880a50ba252c10500c60dd41b6874b0e8e13dc056860d0b8e2b0430884b30e8611fc1dd826b023601f42528265029250bc2778fb6894b1844031810506da171c259837508fe0eec135811b00fa12ec4b084a5140d12ee15082a925751296082806306ea0db43a5874709ee02b430685c715821844259847f077609ac08d807d172e0a8450189cb09760eb404a8aa51bf111fe0bb826b023601f403181050c1a153423f93af06da0dd43a185c70e961d1c56084f7015a12944b08a07139602549c384bb09a62a9427a8df889a7052470344a587be040c4b78b97053e0a8c971840589de3c821efd113257a179a0bbc063020a05dc1dd83d7275d05de274806304d612f403e82cd02360f7c31784d3080a14b40bb440589a613a41ef862900c609ac25e807d059a046c2aa84a52226101471d455589d20f7c314806304d612f403e82cd0236396472692bb080b10145ac865f1fc912961508e6f080a2d8432f89e104423a1a0bbc1c90d7a0b0c72c8e471cde1b7c14d802f112a44ac89c88f9121e16ec1d68177094a016410f877489a7134c8f1905f0ac1134e135890909d22854167807d0a5e25842dd83df140618bc314825b00c612f4166811b033e444c25d85ed0aa2134c5038b610cbe272c3ac846f066e0d9c04481e702ee00c48a987c289a7067c1d68e2b0c3a39b42699430897704141b683750aa90f7e274806304d612f403e82cd0236041437a847f0aba1c1438585c706da149c2a283df0976242450a8a0b142e280416783030b1a2bea25dc6110d5a444c2af85590b421c4425d82a11cc1157e72b82a11d15157603e826b059a018c25e811b08fe444c27481050c1a067c2af8ac10a8a0f7c2ae85a10ab2128454686bd2095156653a85590d7a31a22aec19f0aba28422afd113020a067c2f392bb054228442af837516c217447f2865f08d215141f3862b014a03b416c825903cd179e6198e748b4339ec1508e508abf444c082819f0aaa0db42a283df0abb282c250942a8aab281c4b0874b0e8e13dc4e580ad012a142e1108daa89d3018c13584bd00fa0b3408d8733020a184430686d909ce4ebc1b683750b5a171c3a5874709662b04889826525760a844b086c3140e28444498909209e13a450186211426228c4e584f7845e08c412780a689d3063c15084770a560eb45d58e671cca46a42aa923d1149139e01984c1833e12fe2a386eb24e912f608286110e864d5436a44a582ee306c046890316c2244a23fd1e31dba1582166d43722a223e2135c063020a09ac01982d305a20b5408b82b70e860db4137d0e70c5d09ae0318349020a0acc15a81170e861b2c1b682198a9a4d120b7c5a90c5d01f6031810500fa046c08b834905aa0ad43a1816f04de0db20b7c06300fa046c1a4811705aa0ad43658a830e821adc0b78219057209ac86142b98c5e125c315426b86e227644bb919104b2094c53f88e5014a26ec9a3808b149a020c321806d1a4d08662398291042e08c4a0e822f049e02249ff80a7133608d44728a3b086a0b343cf8537007a2e942f341f7843207dc6e24219843e088c780416f979201f2090c16f045d03f60448223012308c44ec407d92ee018c08286110122289c09080fd0e861d143a082b3141a1b5403e80f51232153c906836d043209ac78082b9045e27641118dc506b7031405242b99e02033c0b780a513b2088c6e2426b92ee03d448c826b045e27640df821f0442266c8b48de084d7033c0b789d9014a087c0fbc2211bc105be0678231049a4ffc026407d8242018c07e8745056628343a089770122289c196819f00fa389c71b8e55044227641178563049a093c12889bb1336239453f820103fa0afc595407d8122289c0cf861101fa0484031874505661b54506826113e61a9c542860d0e2a01f4133874112ee1bd40b78293028a063c0cf831b051e0dac0738691046a29bc2c68c1c82df154c71d8e431dbe15f471f8e3d0956017421d84a481fb04840488a2712ee063c031819f0dea0adc50680fd150605343828a85057205bc13089f3028a15f418d80e1051e24640ad80e70d220b04537826b0b1a08441508c1d137607dc712416f8dea024407e8a8300c6053438282b9144e2a14181807d12ee39342a9832d0dea0bcc2be88051c9e1f1c5f3816e8573289c5428303056e28344bb861101ea246480c869106b60ae453786b30b1a03843908af512910d6e4bb82b7141a03d448c8a27043309844f980e1028903f6090809100c6086407e8705029903f636c82b7141a289c3088a8506b627cc35782610d2a03f21adc6d9048d086636c81210122018c0a6870506b6091c54286d90c2208644f9435b856e2834513826113e6091e0a2821b8c22067c18d87fb051d04864bb8091144e0cb40c7806306ce0ddc15d80331506048448c821b13e60b4416c91511336091c1ad82ff060626ec54283a98cea18aa123c239048e276484e8a7e86b7))) (q (ReplayFast.packedGroup 6 0x91c0bb8ff900fa018c3a287410d9604841c185610d721c4438dc24d045d1c4624483370db340e411946c38b221d8c31f91ed0e451ae627b83370d7225bc4e98a630ec608f436188df0116142e2858d9e8d87281c4e98331031e067c05782592482079c1b5852b0062010417d891324420b0462546b989ee0cdc239819f0d7219dc24c825903ce0dac018804105f61b0c04a89cb139e240c29583c70f624882361c96112ba25f447c8331047a194c0c982c120d919de33b895d011e232a35cc60d1b46367c6d583ad087608846d289cf0bd312441fe456182ee3fe4123826b00c61d143a086cb02420e0c2b085e924cd19de04a808d11a517a6123826b02ee3fe403187410d9604843a28383179515869068bcb0c1a18b49ff848b092208c41fe85e90cca19dc2b0803904c6237c32988ea8ac332a46568561195d19de517889b1b3d19960cf8e431c66073c65945e98462255c46789a1132a261c329808d1b550e0e306848d0926126c24b84f707fa0c2490686230706061c6548cad195e32cc2b0c43b22b90e0e93888fc8613126c8b9412180c609ac36587410e8a091c0bb8ff900fa0b34906803102420d6c18480470082188c1afc35f12ba259c465897d070625bc32983ad011e37f21c1c23b08e6183437a8489046625ac7cb87050e1626044b285910c7e0c0c39188b30f0a220c05c82230ced0d7e239860d031e16ec08189cb1426280c46b87630a56022c91a87950f0a20ec432835f140e12241198a051f2e16443828a1686bf194c2ef430986b600c4239835705920c2408189cb14260d7c0268a03091e14ac50383c7224e115a1afc4990916235c503808b0ca64582184c60d12c225740df862d0932122c24888cb12de0ff496242c98936125c026426b848e05dc031861105920c241358247038205dc7fc85fd00fa0adc16682b905be4204018804700820d7c0818a0311ae18a42468ad9140d0d7e1c1896112fe259c161862908e612344b783ad10450c2612381770bde0c240314357931a040c4ab426b848e05dc2f7806304d60c269ff8337069a0d5c330862884d705dc031826b069a08b412682b884d709ac12381c102ee3fe403e819f06120adc72c8e351cde391c6d6847f00b2272c4e6895d13c20ccc161826704c216ec2968c11139205cc0a287c301c21eac09189028613091c0bb80630c220b263a2830884d7091c0e0817700c618441a182c904d60d7c4f0830908ff391c10f8dac86bf0b2413581770c1a018c3858f97048e07047fc82310cca2cc48b38a64859305dc0318343048e07042f793ff066e0d5c598845305924fc405343578c221d6411791950da90cde052848f01590b260cf904a84d705dc30680630e163e5c173824703823fe4135821704622cc473a91671b5a0b2402c840320ad09ae03e826b02ee1834031870b1f2e1c1c12381c11ff211cc1ab93470a5a1d842d78a5512d60b244e88587031e1d0419b823310be0254524435782ee1834031870b1f2e18441a182470382100c16483098daa0acc16982b88593067c71a85e7074a31a2135c0630e161c1c0e0817708e601f44bd8a8d151e063c2dd87610a5a09ac52785910bd2218c3c4889915ca27dc0a3817302e2086c19b833301120b4487089ca84d701f4031870b12f616ec0bb860d1f2e0d0c12381c11ff21224249849514c20d7c05384f71662459a123c1c102ee11cc03e80630c221bd4078811b022e0d2416a82b50e821b2c12384b308fe09ac1ab875f061225ec54689f7031e16ec2968ae505921a5444f91190f0e25342c680e314e10c2623985af0b0e158435c852d0a520e0c18493ff09321ecc11888ed2256306c4f046b9831e161c2d7875f0bd2218c83b87bd11320c2457289f101c624d418791468613161c53a89fb0612038c8a389508ac325fc4af852d06122b9434a889688ff1c1c0a6445f8b1216144a043838a5a14ac521435f92f6298454588a313b909ae2fe85ef08e618445478a9d06ae16bc3b0852d0d5e0d7c244849309ee09aa1afc981031e041452a858520ee29dc2708e3909ee29a483589e2848f018c08d8349022e0b5415a86cb0e8203c40e0817700fa1bd4382870b0dba0d7c123814f02890d7e2b085fd0bde11cc1c184890926125427b847f288a09ac1af8973119616340ca946286bf063c35c835f14e6117c53146b99472273c51b88db0b1a0cdc90b435f831e0d7c4eb89d308bf1634407435f831e0cdc4518a5b11be1634045885e84d726045348a951146278a123c5610236045c16a8473048e260453b8953153a29540c785bb0b16086c3b0886313fa226422f42478ac2046c08b82d504d6091c2dd847f12fe249c4b5848d043625f44af863f0e35091e08d811705aa03c4239824686a7122c3144247848e09ac1a9818f06be25fc4b9895f15ca1a4c44b45618a5a14a453a447f8b7616dc4b743538ebe09ac2f488630f0e1e2444c88b506a625fc572895e86a705cc1a9832d172a1c82135c58d0b22292a0e0c0630d6e070408d9037022d070676f86b7056e05dc7fc807d00c6067c20284bb12c2070413584ed08fe281c2b080a701822af410889ac8ac3368c10f808d1396235c1a6855d849e08b223fc2b716c2123c4e580a5043e368a135c405056e399c1358a03075a281c5b0848f1396029410f8da684d725849ff84990916) (q (ReplayFast.packedGroup 6 0xdac1fd84e102ba052c3828ad30ffe00f4a289447100226ec4db89c50e8624ba400c497091a3fe4239819f157a05648a747ff8c2218344d88613127a2bbc52247fb833e266c4c2899504f62642392c49b092e012c86182b88e3f094411741f98152301203ec0630bde4c4433e8063069e17bc988807d00660ddc30681f90112213a0fcc07d006607e41b78377033e1c7c10789c28e3f01f401981f915261c7c03185ef26221934299934714a514ce0368643232507e676f807d0e3e1fec443879d1002214404488550bde018c98884530806220c0199445069e1ea40fc836f06ee3fe423985330e4a017c041911f03ea1ffa392c403032a04140cf820d0e621c942c888650b6e26dc531806d223d21561b78377033e29fc88f805f00da08344dd4533833e14b429d853314fe2464537911f00be01ac03680e3041a24ba428c063069e17bc988807d00660ddc306884f845a0d4c33548118252046416880ec90031fec03e836f06ee067c4008811041e26ca408c033268d200643f88ad00c60d3c2f793110f5207e403e803306de1bd49a38800900b018c08286110c1a067c3988abd229e200e09f813d0e2920060828a510e622954320830d10ce1c8c4a08587027e293a3fdc71f00c617bc988807d0ff619346128033268e29423fdc71f00fa018c1a785ef26221ea40fc836f06ee193423981050dea100c40081f5048201b43fd808311661cc43c2864b016e45046ae8089043e08b44ef480186de0ddc082819f0ffe450431f820f0e6227123ffc36f06ee067c10789c08ff7100c082819f03ea01b404187310c9645046a58a9503fa164439147f9938218fc4e2471f80fa018c1a785ef26221ea40fc836f06ee067c37a871f041e23423fbc2df05711c7e01988ed11d60dbc3268473020a1c7c39888ee8e3f19041868ab710fe22b438f88670d2a1a4c46488d501ce238a3d4c49b0f5107e603e836f00c63fe430681f9091a124c24b8525096e0ff404183a501523b7c301871d1376293452e89d900da023c3eccc611a4d1c7630683fd033e1c744d889b71352456c0478dff1bf600d46fb471d874a18341fe8611033e2af438e8613075a292238ec06d18c21c72301c19f11ca234446f88db04f70eb455e41f98d2201f401982bb06de0ddc2f7806326221934239819f041e07e447288eb11da2344296824304f50f7e07c83de84f7180c37041f9833e01f41b7837703f2083c03190e90066511434882bb0bde4c44326862b05a60b7c16c87d90fee29fc51389bb141a09ec4f947f78a5a1b8444e889f11061ebc6128a1327b2247a3ecd445142a2a4c51689c313f609ee17f8249032a09843b68af711061fe48a0820104f507e603e80330c221abc16c82b8838323242b288ee80fb17bc031931106ba1a441a7867d0f520ad43268ff90c1a1bd476f81f909121244335862d049a0dac1fd85f9045a0bec394813f011205e40e0840500fa12ec2f241f98bde018c988834f0cfa1ea40cf81f90c8a0dac3d8c31f0f3f020410846458496094c66d848b1e7507e681c8edf0bde018c988835d069e19f43d486f5010607e409f813d0bf217bc988867d06ba1a441a787a9056a3fe4239819f046a09ac602811901c21e7c21a8b61100e038c12f81c905e606543a58645157a01b46308d931b12349c6ae84ed0052087c51a479f81c61e7c179c8d711aa236417e82f28f3f3fe4239819f032a1dd43a5864500da1e7ca0783ed14f5191632289ba8e9728145288a1f0e9627b2322c9c1137e26cc4dc87630b0a19123cfc19f157a503c21e8d2d09da34920fcc5ef00c64c441ae8691069e1e7c0fc47478cfa18ac314824d0916336a1aec67d0bfa183437992110c5605dc245824d0cd507e6042867d1dbe018c3d4864d1ff211cc0cf86f503821c940fc835d128223244978c090e8d0d762b28c45076e22cc8ef88ea83f319f432685fd0dea08d41ae836b07f605dc19286f30d522b4c39088b3116a220c3dd87b1228a0edc0fc88d08f63253c61288c88f5318342478711013a19aa3cfd0e90e0a052a3c4c67d0bfa18340cf9019242218ac24590df0cd51c960cf8a9511de295439289c48e8f2af4036871c8bcb24dc0908a1685e70ca44b682610fee200417945e38bc617943a34775940e298c51089ef0e971d8c3a3c32927c11d0e2db90ae8e4b01b43218abd0e3b364c2768d888e231834247855d0cd511163c28841110602dc222840f22811b0e14d90648ac3073c8b0435f8b5616148f4430988a61834054849b0cd509ae2298229018e02a2123cf5f09de3db20e0ca7f11ca2a14612894910fe22b462241778cfa067c315862907ca079a03ec69105f6067c31681e700620a2c03e8121152a45844774121988a165457a407d927624d449b914f04c23d7a031c06300fa05dc2fe8ff90382091c135803302420adc3798561059a4834018830907ca18b402081e306be0d345b0838286bf11cc308819f0dea0cdc1af874919b60dac24482fb0e520a2c35980e30102084436188cb1302249c9eb89588d87063c2dd81031426280c5028a170a561b0a35cc9cb020625722b0ce6f0ac20cdc6d6847f12ba1ae4246849b28b91ae60cf8e350d72201c63446b98c1a19ac4e984431d0d15862f7860d069a2d843ac83831e7612441fe85e68707067c12681e7276208b2090c26b0066) (ReplayFast.packedGroup 6 0x10ec46f8a631492190c87e47f98c221b5c4e389bb138226b435f8d97114a193c45689b6876f1fe41db89b291672194040479f89b618b236cc06300fa1b640cf88650f3d228e35380e890cb1844306813f027a1c5a36cc3530066018c1a382b302f21b6424e8063068e01f41a985e9046200cc159810d0c2218340cf862704be0dac1fd870f0d4e214619180e88db3018c03e85e91ff21b64031835300660d1c9bc45e98c1a19a433384530696122c116824d0c59111e245848f009a219447e435380fa183422383530ccd111e03e80630c221b4422385e907261394451835310a22c62439c1ff10e522b60518230914b271c4e086511351228e0cf8ef110a2106c244848b074a187c7d448518e3618aa20dc0a9083517a61a38ffe88373fe43068e1b1f923cf410f89d913a60eb421e89cf0bd23f6a1c9c41b07262a0a223c4e50c2201f436880630c564dd408c93bd0bde18340cf86290916199c38d844703160d9c1b481e68837106c54386bb14191c6e1a5871a8e4b0b3c89c444786a602a203ec07d088e1b2c3928063069e21440bc82b3113b0b4c315486589124a24934427b833e2464487827b11fd214642880630e2a0c8c392807d088e1b2c1a78c0510020dac43282530c55200e4d188cf11fa264c4cf853b1005219642880630e2a0c8c1a7807d180a17bc2239381027a1b2c3a08231020a1cc4348885781e22402428c07d088e1b2c14887250e823fe430686f510a221949a382b90c520f94169941d09160f6c26d83fd0152225444e88570c960edc173886716ce357244bd15b1361225638287070295220e30f8d72876f1fe41db892e90cf380c6f684091a4d215e30683fd113a220c42b486590a201f422386cb268e0202428c07d088e1b2c39284e5893218a2223c4e50e0a1c1c223814a8ff3214403487f890a323240368940901f235c13088d89007065447b477591be06543ba47bb8466298c5098a2b13f209845cb444780fa139430886d50646111a272c06309ca1c56308860d10051396392819f09ca072438a87bb04222f2c04047bb8e4a13940e487bb091618b23fcc3b711b9192e32587f8900b067c6ae8d4b039e32223ddc6f500fa1d0439284e50e2a02147fc860d033e0ff43dd8499113a2014464892f1286254c55e806d061a503c21e8864900b18341fe889d010a067c1db88a30c1a0ff444e86f515de18341fe889d010a1bd444188d08fff0fb44df43b7876e01c446847bb8e4a4ca42724715839218fe248862c89cb183438a870b1f2e184403e86d500661c943a086b700c60d3c7fc86f509ca12242488495100a02a460283fb01e208d431f807f0f73094c316463f9ff211cc0cf8211109e180c0c887230ebe165431f89bb136e26c42db880e8c7f067c55e80690c7e503a391c19f04221ffc534463f80d245143dc87bb0f0a22d405b8867087a190453144e58c2212cc0198ff908e6067c3e680850e4618fc46e8a51149a29544a08a4f18ee1d8c32083b70b5e2af46c484e526bd18fe01980850e4618347cb8ff9112e21441198089014618fc49789530482192c036830d117518fe1db889513822714124863f061e22ea44ac2410c960c2c6c78d5d117608844f1485180660214391860d1f2e067c24e8627132a24ac4c2899f07da0edca0747239ff2126424788510ff6301408c804127851c56308807d0daa1c943a08063069e3fe4082860d0dea1c54391849909161244a038081113a220c467871b10ad220e0cf8211110624bc4a18abd0c9601b444a4883833e08441db8883114727145348abd0c962252441c19f0422220c044823115de26dc04789a8913b067c040821111ba29445248a55128231dc32083b7157a2256a07843b1b1d220e0cf8211076e5124187889510cb090432588ba90af067c10888d311b207a4468472380c61c8c7fc807d0e821844306871510ae02240cf848f0912020410886d50e4a0d3c23986f502f218b4432803110da220c44bc8ef11922bbc4684883806611cca24803103c60dac17d8883112a01b40ac90fd129d22564e0887f125d220ea24864b159e270443fc3b715d521b6a2388dc90cb067c30886d50066079c5bf8863a772420a42ec8d1007623fa42bc57d04651c8e308807d0daa00cc39286b700c61c8c24a8851180a046407888551342266c4c98995132224ac3b185b7289206444074855833e096402081e690a33fe40cf80c7018a030486182110ff51c8e0318ff9069e01f43a088050152301408c81270e450f1e29583c6909f067c497914f1579201611782310ac609348e787fa8e47184403e86d500661c94031834f1ff211cc0cf86f50e860dac11a862d04a61b8c8fa93b90c0606543ba87ff15ce1c8c402892e8fff067c54289c504f62912391c595228e1ee43dd8785110622d4391801f011e115c05b806913811d0e0198371218618b2392c07d0e82018c1a78611091a124c24d84970e3e02a4602868110020dac1fd87250daa188c0ae814b0e0a1ffc4cd88cf132626544c8892b134a14ac0ca94490e851ffe031849b091a0d3c03e87410e3e02a43408c0510020dac0ae84930102067c10887fe8e4b126c246834f0e821c7c05485ef0d964e0439248018c224f023ffc4930936020c0e4807d00c60d3c340848d1dbe125c1d28ff90bfa11cc08286f50c060ae40ca80330dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180c0bc82b30daa43dc76f807d020a02641b685270c1a1bd41928393085e215c49786670ac62c647e48fd91d0d24be308860d0cea095ca2f48578726215a217c0630d5605fc301817905660c941c9807d020a02641b685270dea10bc42bca83141a2a1c52e82c3066a16f490c481591321b7a217c063064a2194355817f0c0605e41598bd51dbe01f4082809906da1bd40388429085e473c94990c3102901c687b86110daa10141c98527010a215c4a783b7013a24bc4e1895100e2294a497c08521ee10144a785270ec20b0c4b689b7125e26a44d989c70b7a0644198865508ea164c879496da1ee067c55e896d229e15341ef88f492db064418580711492274452b85bd0662195411b886890af28545038a19126e26b4502855f8ec216f423a91dc864b184403186ab02fe180c0bc82b30daa2f5487b8edf013201f4082860d0dea1d6442b8715123e0dac17d83250632157c335809d00fe10bc1db894d080a254c2f28a1492a712ec4a7cd3b053e35aa4a6c949150a26ec5778a4c8abf0c9403186ab02fe180c04c861102f20acc36a8759123e0dac18c82fb07f6215c38a8525127a1d842af8a0d12922a1451389d913760b0c0c88595065208dc579455f9dbe43dc03186ab02f205fc30182b30132184436a8759123e0fec192836b0632149449e885705f61c545ea807d0dea10142af85e50d7a091e14f82468bcb041449b8a17135a17945778693140a282c56f84288abf157c4a1ca01139607a44d6455fa1ee184436a8405127a067c35e855f0c3a38d249ec9e1145a07a44e14325864a026403e810506da24f42a68628927b018c42b871501d10c9603186030d5605fc04c861102f20acc36a875910ae1c5448f83fb06d60c940cf85250422401c841491f8c1a08a45ee4857820a4dc444a46ab80fa041404c836d00c61aac6028857021a1fea460ca9d0aca254242bc07d0c0602643558063180a0d3c08c82b50e821b2c48f88c1127a04141b6885709ae154242bc0630d56301408c8603069e0ad4365807d01321d0448f88c1127a08c4348810506da18442a286ad17261c1c42b493d833e4ee434148c18d56180c031834f180a046415a86cb00fa041404c836d033e24f44609274927b018c3558c050232180c1a782b50d961d04118807d013218440cf8691127a1ab49e9870722d6084442b493d869e0ad4365810511820db248fc6ab0c06018c1a78c0502320ad4365807d020a02641b686112646018c08280e926e21c52355c07d020a02641b686ab0dce42d2355c06310ca01f4082809906da180c308860d033e4cd43fd818b18860d9438788c501d6247c355828e923f22cc03148c58a9a13a23fdc1191092153c9a240998c0601f403186110c1a067c2f685d30b9217543fd84010e1a0d0418b813d21a206040be82b30dae02641c988c50de5026630680990cce08c458c89268133041412e867500fe026421783b68133358404c8d868c0701f403181050c2218341b383770066180c16a86d5123e15341b685d30baa06045ea8393045a2cf449386831631249e79e80991fb5247e30182df0e39232e0c388cf24da23f244bc45d17a9180e1b7807d00c6041430188970baa0db438a8ba30e6123062a2862890f7106c1b647fb8c2218342e485d50e2d190603f89ab126a262c4fc89fd11aa01a432088048c074254019837706ce01f4031860d0c0606041168b3d05051c76019862e8c0701f4082836d212a00cc075841b8a8a18ba203c9f313ce0d4e25d840480fb018c03e841b06a600cc432909505710d4e1a9849b092e106c025868109260e94306848d07fa01f47fc8063033e430c301871d0cea1ca4041836b04f621943fd834b23b60edc402866f190a32046418c7d18f6322c100840727251c761a986810936125c20d804b2186124c306848d00fa3fe4308819f0e1e1c340a0944b01020edc13d87fb23b6201430c8c7a8c07106c306807d0c22180c387870d24de05040744603820a1cc48e1885088370d4c3408493092e0e9424d848d00fa3fe42fe85ef00c6041430888c1083621ec33a873101060d941918603076e19f411780a927021b5c76f86f309c21c741c98a3b149a29bc1c78d76883701f40318b0711820d4c340807d00c61ca44328493093612dc1db80830c1a12343388ff90c220dac1a3834b0dae19bc05488cb0392188c1c9841b1ac236041128d2c9197067c15c88c58d4e1a9407748c180661fda36cc19f16710d4e03e8063033e0d4c01986d9093221ec353862d10aa22ce43280e884f709ec48944a389463b9a43dc07d160e018a36cc6d9092201f41a9803310f622cc03f88b5117b18b445bc6110c1a17ec129870f06420daa45ac19f212122ce03e889790ca018a43dc6d90922018c03e85e910f61c6c316487b80c63fe403e85e90db212242488897033e0844301887b00d22194427487b9632271c4dd89c1136e26c44d485b90492456c047887a912f067c108862d0e362c646be88970ff3067c45b46d980c601f42f4819f0dea1b64459821110ca0edc3fc88b5116f35341008d8e916b067c7fc8211076e1fe455e86110dae11cc45a8b19091622dc45e8a9914fe23ac5208a5114262c6c4a7875d0b7206542958eb10b2646ca45ec64314ae19444e848b79b2635746b482a1258522d6306819f046222b404483fd281e) (q (ReplayFast.packedGroup 6 0x18341fe8759046214643018a290f7623b43a5877511ee14ec48489070bc6242a48ec56500c60704087813f01d123b611e824911a523a603185cf020a14fc1b6849102b60202459c60d020a018c1bf85cf0a7e0db42488497033e22cc0408083063e22d4107824b0cd6248c43248b38aca018c0e0810f116623a41b4803300c604142e7853f06da1b246e6892320d215b460f48e98066159403181050b9e14fc1b6861111d21b241a78dcd12460dac8348729183e134435948e9833e084403185cf020a14fc1b68491092e0dfc30686670bca02a458c88c110ca0eda460c19f042234a43fc8ab31abd159603185650382043c44ac19f0d4e00cc0318b07125e3732301c60d0cd622544f0456580c6173c082853f06da125c1bf860d038205e40bd819f0aca4ee4116866b021e470c38a8b0701d61d6428883db09c1159603181050b9e14fc1b684910d2215b4301856507a6307a44bc19f042223fc47e891110ae231a2b2c19f042207040bc8063021e03c4306810506fe173c29f836d09220ff424b85a90c221adc51986d304622cdc2b2813f112a1c9448988ff123a2444463806d07da503a44ac19f042229944e18a9314a623b403686530ff1159637a83b7112a230439285648c07056c61d41c180c6173c082853f06da124424b847306fe16a4308819f0dea180c1b4823506e20ddc0c58089123e02a413d871b112e0a3c348856d280a4d841e583d50d6e420449794450da623a409f8705076e07042b288c1016e30f460548e98bf2020c30683fd100625444a6885711da231c47488df0a7623da4a6c9c311fe2534468495194a6244446e894d80724c02497c19f0d521a9c47ac71501d5225e03185cf020a180c1bf83690316247c1bb889711ea248c432908292471b243ac48f5820a018c29f83e506d9225e03185cf020a14fc1b6860306fe0da40c5891f01521c6c15c485780da3184402460380c6173c082853f06da180c1e985229007200c4ca45659246159447a46db80c6173c308860d180a310c0ef460380c6173c082853f06da0dfc308860d146617940548c0518861c5c2bd83d3280917961a5822e8b53018c2e7810502262d0c1a39195056e16a41bf853f06da28cc24c822f015116a60318113056e0d1c15982d3097b1b3431743a988a20ee2192d05f06d90a5e36d82cf255d08662a380ea81333acc03ec61f1ea101c650389cb0caa2862031c06300e221941a7860304320c7c1b582530e2a19d403e810501320db414b854b0c590a5e031807110ca0d3c3018219063e0dac12983a90e2901c603e810501320db414b90bf00c601c41dd829700fa041404c836d097a151c2d48325013e180c10c804b0b5f136c31745a980e20264301807d00c605ec0bc811908de2cc415a44bd87760a5c038807d020a02641b6860300c618442a884bd02f605e408c846f08d20ad42be87410dca31c225ec60300fa0eec0318611064a05fc15984bd0432180c14b807100c60eec192809f0096136c0bf80990c5a24bc32f8758852f01f4082809906da15342d4421980fa041404c836d052e16bc2a782188b5f0264031829702f201f403885af08de05ec082836d0c06046415a86e7166116be14b807d020a02649fd429780fa041404c836d24aa01f4082809906da16bc2a68296897b12f436b45af8b5e0a5a192c071013201f4234857d27750a5e14b80711dbe01f4082809906da180c031819f0dea03a4075854709ae0c94147926f266a0d9417d831d0296062c2be809f014601fc49e88810bca25341db88b68b5f0a5c03e810501320db42d4c54f0a9219cc0b743df8a9e05ba192c6030c2242d43a282b30da90a5e038807d020a02641b6860300c61844432842f069e0dac1ef854f052e0acc0c586d50eb2197c192855f826a16a21efc06310ca04f409f807100fa041404c836d07be301491d855e87bf01f4082809906da215c2a2854b00c621941a78603085e0dac11a813d027e01c476f861102f2027c05182b30daa1d6444b91a50cbe24f4a2289050b5e0f7c4dd8a2703d227622d7ca0d135a28044e58a131422235c50582ff065616bc2c18487201922de4a984048bf306542fc485780c621941a786030e2a04f409f807100fa041404c836d033e0eec2af81790566215c2a886a701d9215e1a786110a8e4cb43ac86ab8cbe18a22fcc193118d157e04c860300fa018c2378c05175a149699a8118864b027c051825e80e301f404c860300c61aac0bf817905660c94038836b123e12f43ac407180fa041404c836d00e2151c2a7806301d610be1918714864b01f4082809906da01c42a3854f00c62194075427b84aa092c054407180c61aac0bf860302f20acc5ea8edf00fa041404c836d0a4e1bd4192842f04f62194292836b239e2c1c3938071150625245438a5d1376157c52645258c221834394941884f710bc19286910c22018c355817f0c0605e415986d521ee01f4082809906da149c0cf86f50eb2247c1fd836b0bf20bec394813f0d5a15242a2885703ce18a457f827b109e1c8c2928595127a0b3c85d485780fa0264192861100c61aac0bf860302f20acc36a8759123e0dac39486ad020a21ea217c3250c22018c355817f0c0605e415986d5013210bc3ac891f06d60c8418c86ae885f018c355817f0c0622dc497862a864b184403186ab02fe) (ReplayFast.packedGroup 6 0x79493a4951812a28824a6c53f09320db2497c0630c2218342e1923e916722cc1b645618a82150c369811526c1025e4e489ef012a257a03dc063020a18443068c5d012e01ec03b85610a7e12641b685c30b9a1f3438b492b85420a8c721467592c2281c04a89ca8ac3317404b8561019601dc0318105033e19d43168629008215041b688a30b5d19d662e80970ac2032c03b8063020a19d42d7867386da14f433945a9972e07dc4e945618ac2136c491836f096d158662e80970b52495c2b080c100c60414316862f0cea15042d7836c8ac3158411845a9812e16a462e80970176018c0828337015a172c1b6853d0a8624aa36dc5430db524ae03b80ea8b5322e42d4492391d2136a322c3b90af6191448e83c10442371a48ec2211b9119165208653146d025e03180970a7a15042a1853f085f012c217457b844232522b0c6110c1a4624a2187490cea199a04bc19f0af619d41908561012e191247bc61d1f691916082860d033e19ac33483750c8a083a47ac2211b5d22f610b8223014a22d61108dd2913725744ef88d313ca273c4e889d70b821d8c1e2c5310789225602e90128ac3018c2bd8675020a15841bf819f0642423c316479f805e28d22b0c57b064219d405d8105033e029c11885030f3e2c646de8dd11bc222d410791bf06ee094c88882b51c360a8446b8a130ac226323cfc57b0cea018c2e6879f112a18a23cfc10500c615ec2e6836d064219d41f2879f00c6173426d862b112b22d4491479f833e1ce61bb820e8e1b029c232944c8cef2bc439c897f0d7625822bdcc5d020a067c2d7836d0af6124c93d91708af704142d7836d0176018c30688b50cee15ec24480a7231219ac9a38033124622f233bcc5d0b5e22d4031819f01020c7c10782530cee1c14491862a8e0b18443068b110e1919de0cf8c5d0b5e020418f820f020a19141b6457b80c614fc2bd45018a020db2302c5f3085516be03186110c1a170c8ec45a98f3e18a22bdc063020a184430684910c0a47641b645038cee25bc46f808b13a5120e08a80a5033e199424180c71b79120e33b889b12de03d450343d192c6236404589cc819b37bc30f8dbc818f120c64f40bb8176041403185cf018e03343a5849926b60f442bd85af0176031c03183d10a06033408285cf0e9617f424c83b90af6147428d810f027e16a4308819f160e228c36940cd87a202ec03185cf020a22541b68495019a04fc04240cd8176140c03185cf020a22541b68499077203341e885a90c2215ec28e851b02f623d438283210da600cc1b548f580c622542e780bb020a0db424c83d10af6126c58385af8b5e18a244ac3d100c614f42a18865827e03aa281c10500c6173c05d80c7091e1d2c1bf93cd06da0f44306857d027e11b48558503274e2c1c5a086690cea303c04243d1818e02ec03185cf020a0f44247837f06da150443288b90c51219608280630b9e02ec06383d1091e1d2c064810500c6173c05d80c707a2123c3a5836d0a7a1b023a5c36d0a8621921e8c0c70e9602ec1a780632306173c08288951172097430381e507a122563a580c7180a02ec1a7855d00c618342e781050cd64c44491850509ca0db23a5c60d00c6173c08286110e2e1d2c1b680bb0936126444a83fb11d300cc31448958936126412c862c90cb035406982590c0d1d2e43280c700c6183430887170682460c36dc53d01d5031e03180c70e96150c29f8aff0db51d2e03180c70a7a1d2c2a188f48e97225405d8063018e14fc3a5834f0a8223a418e836b04b218ba474c063018e22ce2a188978a7a03b244ac0bb00c6031c2e785fd020a150c29e837701b2200e30387bb85b203b23a5c063018e14fc2a0862901761d2c06180c7013e183404e866f0bfa1a0a3a5c063018e1b6e29f85430a8214f4217c71501d9031e05d80630b9e04141b684990936031c062874a87a30dac1fd842f029507066a58d6904f2364205dc3d100c6173c08280bb0a860db408781c10c520ae4246867d07721c6c28e80a90db5146646a90fd13f10f460cf80630176043c0e085430a322c1c353920d009a00cc08286110c1a219407786a503c60fec38b857b207e0f4427045198b9e0d3c28c87b98d92148a05dc0bb112a07040258715017514662e7810506da328c1d493110a32062a38ad185267102ee05d80ec8b5f0d3c2e7854112461b246519164817702ec2d78323020a1cc403180bb0b9e16bc568853d10ca04f40e0819f0d221a9438a82110ada18a424683b90a3a146c07881790e8208c448047158e2a4d1c04147158cea18a22d7c7150177070402580630b9e04140cf80bb010201fc3ac82570926083c1b6836f0a8216ba3acc7b90eb11e7e019879e8eeb123424983fc8d87067c361475980961d2e0cf86290d8700cc9cc4603891a178e1b685658a8218ba179c04b267102ee05d889501d102ee0e0804b0b520bcc05d9095266d02ee02585f9033e268c4c6899111fa233c4958761059e00ec24280bb0422261205dc30b048201a405d8c7d0d8631fa179cc57038307042b28063021e03a403181c1021e159447480ed123a173c082853f06da125c45994450bf203c4306837f09220ff42d4819f0dea05ec0bc842f10ca04f438a82110e621a448b684df05e6178c633866b22ca08b412683d5046a200c44b874b10ae2cea2f1d4450bf2))) (q (ReplayFast.packedGroup 6 0xb5429d89248d4318440cf864b099e07045b48c2d176209e42048fa08383067c0e041fd820a018c0fe853f06da18341bf8497022228cc05d93ff0cd643841ae42e58d421da20fec10503fa0dc417287310b5e270c1b649f78b96173433349c38aca018a47bc9a9060a2722172cf3b022107f603181fd0a860b9447a88f6934b26b40d189e6931f01341648711818a1c42172c06303fa150c08881050c1a1c741b58749131e0db42e582e4931f04443a4860d0fd60cfc4c5c66912db123433747eb820a184430687ea88db02ec03185c3028d0b96497833f0cdd07f623681fd05ca0dac03188f50aca23de08881051e760db247ac5af062e24ba382c3230e090b9601982e488db11b402786c30c5511b6088874906ca07f403181050c2211b436985410cfa0db444dc7310b5d11b61b38063241218ba0fec063160a18ba088c063020a07f4582811105a611b444d85af06da229629f862e913704441b791768d3327bc32a89c888db04440fe82d300c62c1415c411180c607f45fb846d020a1a641b8919502221cc438280e88d3307f408286110c1a1a641b5833d0fd522262fe94050562146a34cc0bb0d320c5c19181448d331844306941888db018c308860d033e4ee416893c7155e0a3c367831d0e1d07f603d8063020a067c0fe837f0b9623d42368083091e0db429e85430d3203b493a93b905b2409a34cc46d020a018c0fe837f0b9601ec47a8083091e0db42a18aff0a821c540fe807b11ea11b404180630b96041424788b28ce70284118446d820a018c0fe837f033e19cc23693b9045e46149e2446d80c607f447a846d020a0dfc1d280bb01d203bc2a18b2909c119ce236810500c607f447a85cb00f602ec34c80310ce611cc2478337076e23043ec89a91262234c4e8859302b11f6611182211a411a6603181fd0d32172c082837f0c07180c082837f0c591a66236819f0d32419c84a81e68d3302ec0fe88f508da0414031837f074a067c1bb93b9266e1504594945288db23d4082806303fa0dfc05d88f70d320b5c34d80a508da4cdc8618dcd06e21cc4382446d80c6172c082837f006618a481c848d08d91a6e0cf824d03ce0d9c117469991ee0414308860d03c61a6434d822e8d33018c47b810503fa0dfc0cf807b11ea2224247804b05be12343148dcd0bfa1a6401883a50176029409380e3114a0eac3ec889a914b018c2e582330aee14723ecc48f014a067c3ec88c1114a22f40ff8963843e3a7245ec95901162342452c8c1116a516c0ff89b28fb3123c05281f7091a229411188bd123a22d4224827911aa27b403687d892a726a4469806d13a122262e5836d0a7a150c4a94607809a181c247888891ef018c0fe85cb020a0dfc47b89518a82075247bc10500c607f41bf862e91eb018c0fe85cb020a0dfc0cf848906da14f42a18809a4ea1c2e8c280ec83fb02ec08286110c1a07f427b869b86ca1cc4a21430d8a8649d20fec07b0176067c056830d03fa1a6c4d4895d13a6272c469818f066616fc23d824102ea1f148958785016e01a4498870b0d32272418282bd10122e845c6827917111c2e08a870983fe22d234dc30d017602b434d469986361b620fec30d17aa02ec0568063020a07f40a2892f129a0ee42d486990d371c244094699820a25340cf89cb139a09844e4831b230a0a3a29bc2211bdd07f605d80ad061a0bd429b82bb00661a6434d86d9022a22d40fe87098c3a1c220fec0bb015a045445a807b135225744e989cb0e16278448185bf0ec207f482d48b5833e36bc6d88813147e367234cc537006602ec056830d033e22d46df88130d32278245ac53700660c3405d80ad00f621a44d4895d13a6272c38589e123320c142df876105be416c481486983ee09e4384469b817602b403d89c913de257c4f389ab13f6204c0c783330b7e08dc3b0936d225607f44044537861a02ec056807b24de0fec12c825d0a6e1a6c384881304f227e44f789e72882262a409c19f11ea36f2384c8b51c311a6e4d4895d13a6272c4e4898713be063c19985bf057a0c1434d912b02e914de0cf8db103ee46644e4430d97aa02ec0568063020a140c18685a907722534272c5af23f224ba186c0bb0cea140c056819f061a0b9c1308145012e4ee418d86d9051e056c16c92a501a10c3605d86750a0602b403d84e512ba274c4e683330e121c2c186853705760af493780968e1701ec4d48235047e090c1fd898713be079445c47098176274c4e6850317aa018c082819f0886110438485af129a0ee447b8ec68e1302ec28180ad0e121c1c58c928126b50c364d48105061a0c144f191c3012d14de05d895d0b7e063c03181050dea21a44f285cd259e1c1c38586c9129a278c4ee89e1139e1d7c2c384770a6e204a272c0bb0cea140c5ea807b00c604140cf86f504460cc44a884e512de256411b896312ae06fc15f8c011e4e3a7421e843f03fa3c7c43483b9130617344a6496380f602ec4ac850300c61bd412c83fb057600cc16f82d912fe23e404b8761032614ec1828809227e428c44c867713064b3c38386b715ca2602272c223017619d428180ad00f602544db896312da0fec019862b03ca139406b496d8446140c0cf82592772265404b81bf03463a724b1c0bb117209741fd803303ca18bc4ca8043037e045448980f51c8525464a8896292a7) (q (ReplayFast.packedGroup 6 0x157603d860d0c9a02ec0cf84730cfa319c333866b0e9243842ae822d056a020c11a850712b226dc46889c1136626b42df844506661f140ba4507a84e07fc1008d268863020c4c389a913a2215c469410180c60414306821706b2040410990e30cd5040605d821706b202b4080807b00c6041430688130a0e0db42e185cd0b5e2aec2188577163238147088201136e1ffc4d94577822201ec341927b04fe1052218c1110176085c056807b0e4e10c458c91a304ba47d22b8c6a50c5d141e05d821706b202b4080804500f6141c249863e8a0f18340cf83fd0a0e020c065849909360e9432280cc8a0f2ea420a4359808a018c08281d586fe172c0ea4101842e011405d8063020a1834080821306da0d641bf8f3a86b31834335849b0a05084e2e585cd0cdd0406111808900f6018c082860d043e04042e585c315763c9c2b68f330a26141c49384711981040610f84e5044601ec05d810506da3ccc1008959117a025424789b6808b01ec05d8063020a18340808213042e0d642f785cb0b8617340568abb264a2c64218850304b2035c02283b90adb139410f8f331e4e3c7c100843d136d0d6603181050c1a0d642be8aba8aaf18646e744e58446067c4b143598176084c10b810506da0cdc03d810100c6067c1ac837f091e122404183a5082a22f411187f903fe08147734415842e204c2ab87d903fe26cc433840f082a37a21acc3590176084c10b810506da0cdc03d810100c613941df894d0922140c04188130aae1f6432989b7248201b452445579c2238140e688c089cb0d6405d8213042e04141b6833700f604041dc85570ada0fb432184e5042e140c04a849512d515b605d807b0202084c082836d06b2155c10b856d0a06088c24a8a490c86087c799456d817601ec0808213020a0db41ac8557042e0cdc2b684951492190c6e782211c2115b608080bb0426085c082836d066e204c031811100f60d642ab856d047a19c4239849d11be10b402f80b70f3a221c51b86190cf515b61dc8671218e489488a8b528aaf085c19b8959136e0254329843190260ea630c8e1087070f048b043598176084c10b810506da0cdc03d810100c60e0c21885570c4a123424d83a50772140c041881306b226cc4db945b04424e1a1acc3a914920d6446f4557842e0cdc082897d138229442ab837f091e0e94041835911d5155e531809510263bbc1d44431842e0cdc21884930922125453189c10772140c272c3a910250e0e088807b020a0db410981010176018c30685771576090c24993d109c9090e10b8337020a18341fe837f091e12341d2808312fa27044758a51011601b43ec945a8427044403181050c1a084c1218577157615c41b683830eea277a1c1c10506da19c42ab89d306fe11241c145578ce204141b6860d086a0ff4272c49107720e0e88a851a848702ec109895d00f626a408080630dea0e0c2f785ad0b9617344e989e506764c944ef8b19048611e485e438380f6084c4d48101017604141b683370706126424a849b091e27444ef89d30772190c1f6c3ed09ca3efc2208fb289cb110c21e8fd287db067c1d48dba87070cdc4d4819f070610c424889d30a060ee41d48dbd1b6e10ec6da43a9875208046fd43a984024974708438391a626a404189d117520d66036819f18c23032109c101022202ec03181050462093434d822f067e24bc1b693ff0752031402580a717e2414a080c0bb00c60414306819f0706084c2e5836d0202123c246866921be0dfc08880631946012c88a905284270e0c32680bb00c6041430686f50cde199c12686230aae0db42d685c3125e23d42368789067e0dac044870d03ca0d649c4807904250e0e05d8063020a17343a4874120460db41f6824d16c208b41c193ff07520b7c08a852287db041403185cd06da336c08280630b9a0db43a0844f061a2c521aec12720cd0c362b6811083fb063c0c988f882231394186870503fa044405d810506ba1c5c44d87ea86bb041439880630a8614f418681fd0c221834387841101d90c360fe81110176018c08285cd0e921d04186837705be0b641f6430d80c604443a085cd033e0d7429e830c85cb0b943b4869313f50d76082835d06d92106019920887db0fb441ec89706d91fae082860d06da04043c4898a8203114c080870c8f130cfc87544e583fa1fac20880630db603a43c481fd022202ec03181050b9a1d243a084e506d91e2603d81fd05be215403f81050222018c36d883d0f1221042e184ad156243942708a3318ce22041d24841820a1844306921a8f13041405d811100c61b6c0fe82df10aa1c3441e86110c1a486c5818ab1024e1e2241ec0eb01de0b6c93747eb80c620f436d87178c1a184438b892f03fa044405d8063020a0db43f5836506e2513c1f6483d80c624bc08280bb022207f43a4874109ca1b6c1b645ab89624d82272c3ed06ee0d721f6c5fd26260414306835d05be04542728ca30a4507f605d819f03fa0fb4147926f063605121f6c1fd07da067c9dc81110176018c082860d06ce4614272c37f0a7e25341b680a7092e08b433543ed820a470c2d7435f86b2084e4b58a5704262bc20fec10509ca07f21acc35f06b205d43e287c71082230c39e8a6b0b562a421afc96f12f616142d583ed114220f21acc18f06b20cec1998a6b153e2a4450c847506be) (ReplayFast.packedGroup 6 0x18347e2842124920ffc1bc83e108b51a8e09392948d3f037c34f86a3114d2b9e0ff906283e701740f94ae5a31e46f48d64adb82fa0db256cc3430ead116e226845a95af088c1108dca959f193411087ac9593126c0544ab99982382a263c4c728012a6e3d8820e907f208441f431d95361cbc18e81bc8b6b027c025420382da080a14ec2530539144e100906287970f2c86345018a261402196c02700b6087c20691a916ce2cb417f87d3065a20c43be92f123aa16d42c281730f921f0406f93de956f301408043d79ff20f5c1dd4ab58c2e3ab2559c6171fe12a9673b8fe31c123cac5458f68952f185c97a4a958c2e3822549c6171ed12a3e3aa822d0cdd2a3630b8f7095170bc406d8ab494ef185c30a86191d8129ce5398017002232fa539cd4300263202538cdd9043e3bda532c3b921ee14548964a61840a08046a143d787ae0db2144c28906d5296e05e90ca94931bcc80c854102311ca634387290d5d28e68a392ad0f6d28d6276913a94673c5c2ad8f0c945334cc9758d3493f310d44fc49fb84b2012a4fcc217231d270e27190d6931700a4221919d2371262621e800692fb0a841788b6692f716143e449738a5650324b5c989130e003a4b1c2df008242024acc38721dd16fe16c870082eb16fc0ba492f85b606d2494c2f11bbd249624a80d2921f14fc28e48f980b2087c80b876e91eb01fc04081f5273922fe63a8145029a16749c6445b88b60db245dcb4d1d7522869878ec29137004c00b8c7e9133150c57f4111853e044244bc0e5050204ec86348898c5e4cac3144887a64e18a2440d20f203114de44085371b8d220610f82231e2121d62a28ab88f37090403688ba8b37166c56b45358a6a1e6a434c18f1839215e1b493e49097015457643038606325a398c59b0e61211616091748fff0c0c49447d989ae4d2a3bac0db25951d2643488128b5308cc2d44447891a111a3a3c33b28651c9e2d89128803b004400e43cd879a466a38bc49324a1066e2f7819a8e2b037495542e5896a0b92187c5ef111105de3a3817682430c3c09040fd8c9a03f2382c0591775073602f81cc8d1b14bc346467b87124c7a33bc0db256d190e25a8b9a8c03472c23c45f38ba6505a2d7c68525a115c61a393808ad7094430041d1803607422b2c3351d61158614685fe8abb0c5c5d744798b324f42236c54522790d5606f884482af0d540ab43f58dc61a14356831d25ad0f5636a85cd0da50c3602e9196846f0844129917083bf087c21e91cd20f24752088c2a31e29040636b86d3250a50142e780b78a820db203dc6191bd9018e1a583450229011603d80b70222184403180450a8214f4358853f0a861c5405dc04b0ce6198c314407b816e018c022854100f617b429f85fd0be6150c29381050c1a02ec4d489e11206273c167810113a210a421983f500be21d4469848504824912080c063008a14f405d89d70b1614fc4e7838f0a86240c2a089e1059e04443488ba322b200c401f9337130d02ee05b81110c22018c02285410a7a1ab439480bb0a8607f4358807b0bda14fc2fe85f30a4e1a4408286f502020b6499b86db0062012c12c862920fa0dac326865f064e0c341ac81df067a0f544d9896b14a6295c50f823715e21d8423c43d587aa291c54f846d14f10f563ae83d512ce26c45218a1d15e208dc23cc2cf05fe42921eac3d512fe25cc236c2cf26ad0f563ae85c115e2353c45f8a7511320b3c370435983fa23e448789171592249454b8910861b01e421941df83aa04943d387af2146227c33b86e1153d075616082cf1429040603180450a7e159205bc0630176011408885ed0a82184429e86b10d5a1ca429f85fd0c1a18a4317918504b64c941b587490cde2b3438081df0ac1011603d80bb0c1a067c02280b706b204040ea83fd061a126c164849701060ee41d283ed157a0f541fb8c2f281e201421e899487ef29244b5808d11b90f5610283d487db25644db808d11a10f5630683fd033e2af4630940f06bf10f4524430d82020d6405b80890176018c082860d06da24bc2bb821316ae140a0eac10106b202dc0448045022202ec03181050c1a124c555836d157616bc4978c0f03aa22e42bb850283ab46c41f1857082030d6405b80890202011403d80bb00c6041430686f503aa0db42e689f70462261c4ae89d313be2c644f2856b08f20fdc57841d586b217bc1ea81d518ce018c834830d183d0756022862c816f0114031810503aa040403d80bb00c60d7c05b83d50b9a24bc1f680ad067e13da1f6c19f046226a458c8dbd040238421eac101008a01ec05d8063020a0db431f83d527fe18b21eac60d07fa041411889a913a627444ef864307da212c1dc83d5129a10c205bc35f0202011403d80bb020a183405b836d09360b2424b8493014e0e941fe8231086102de1af810100f602ec031819f0bde16b42e68f5d0d0626a44ae80ad13a6279411a825d0676234c23d81750f8a1e1405b805f0a0d0d7e05d8063020a18341af855d09260db4555892f08da084c55d833f245e0944386822c8abb0d7c0228063020a18344fb863f06d90d7e02280bb00c60414306855d0e1a0d7c4fb894d0c590d7e05d855d015a08ac082870d123e193403186f5093619841b685ad0b8623d41b5803306bd157603181050c1a15741b6892f13ee084c2bbc33f23d5)))) (q (q (ReplayFast.packedGroup 6 0x85c2e5810505b218a442c883c817301143088187139e02e409183cd12060bb44e583c506c60d9c01982d90f82278431489c9139a081c13089e50da62bda1e2c5cb020a180a1b1c045033e079c1b4837104b20be446989cd0076337c66642ed833e0adc8ca86cd233e18ba167c7c126f5048e0c389cf011200c409185b5009e240c4ae8539054a272c36f833d05a60aca152c33301ea2e6491041238062061c04485cb020a150c22f836d139a1b7c2468489091e272c4ef89d111a61d8c1248bfb032a1e5c3c2906f0eda054c4e480e1126102e616785cb09c610d4082879f0392181c2718435059e1e7c0e48ba5030e273c2e58105079a240c05c848f0bc502e601f853903260afc0448045014a234c0bf8485048a02e43cc879d0f56048c14f82a519de2d941b182fb05da0be44e64187859e172c2718435008a041430892c901420f145d2879f0522072402683cd030e19e44a886d2878b10642a980a1059e0eac2718435008a0f141e6842f1196333466f8ca920b200b406d8cd30af2410c66a442f833e0934339803303cd0f365628834878b106405080a3008a4b242e58105033e10bc025804d05ce150c126814506da116c2918479277e21dc0ae80e101c6123446692d70e5a2f8c3258d5b18aa102462942cf808a18341e283cd083213ec22c8ef91e460bc421783c5079a106427d845d0c1a116405082cf106a334434d88ca89f7154c2e58435008a04142bf84fb1df23c8c97b8f1889f713ec40b441981461aac0a643cd878a172c08289cf0a020b3c4e58835120621fc40b8451079a2ff4941841890ff38ec66880f50076257404f88d2906b172c02281050c22150c906908106da205c291836708a63142280c3c5008a0414280854308be205c4e693431df114061e285cb008a067c2da8aff12060cdc5b0895d279a106477c8e3b1e463a546ac80db01ea118e0ff9180883314f402281050c1a116427d86050afe2bd44ee8a331e150f162e58045020a183420c83c508b2205c228846309f614041e68ba317fa15042a18ad90afe0adc2da8aff0d56272c4ae860513c2240c4f280f50d762bd473043c588320f140cf842f139a117c027804b15fe09644308823957a26a23e0c0450f81117e04485cb008a04142a1836d16c21234244848f02fe050c09e89df009a234c17c89dd1262117c16f85fb05f621fa217c5cb008a04140cf80a30142012c026854305be09341b6845b0a3a148c386822f091a12241b2833f222a287c0a28877051e1cb446686a113d110661e285cb008a184416784190bfa114c2468451091e148c21792c90d361b4c9068b6d11962ea2217c0450c2227344e789cb11a64b945d4920d0076240a20cc2cf0b960114082860d06da150c20c842f08b213ec5d1857f0d56273c48189cb0cf200fc01d898711a6096486187c186ce0dbc17c46ab808a028c0c4442f820a172c1b6853d0a8615041e286ab139a028421746ab8c2204142e5836d0a7a106429084b102821b6a20cc1050b960db42a082cf078a011430886d32592273435592e4859f011415b86cd26a20b3c19e82f906de0aca1e2c2e7078a0adc3669351059f1b7c8ca82b70d9a2ebc0228aa30b9604141b685270a7a13f420c8673056e1adc4e789e11206234c16784850076208a20cc089008a0414050809f01b2273c4f2895d13ae05340a2805f00f231242bf89d115ea1f041f5847d0b1620d420c46df856e1b345d786b7008a2a8c04485b5009e012c0a68abf091e2ac44f0890313ca25748e982cf1892491c36f4baf8b9604142a18baba69e0db21e2c2e71746172c02281050c222ebc2a1836d0a3a148c2468489091e0e945d589cb1406284c50288d72592028c3b186d3143205344b0920d0b8212b401883c514152eae5d5819f17612ebe1738ba31756172c082819f175e0db4229848d0912123c1d28b6d17630a7c753861f1e892db60258b6d13952ebe1738ba31756150429e8baf0ce6272a5d7c42f0142027c48180f512b92eae0228e4d05e239c25d4cce3053e32b25d1c5cb008a04143068459102e114427d85010afe150c15b814d0146027c2da89cf1206272c469803b0cf11e0e16f87829743126479d464f9342269c327899482634dd408c813110a91a6634c89fe973f4dd43174ac990aa18ba42cc48d15911496373852489f316dc1d685df10b213e25cec0450eae494ca1d4b9b8ba21d4a5cac19f1d4208847784b93a3fe0ada5c6c54d1713153c3174b7f815a0d1427b4b6d8d3618b25b0c105015a0cdc2e5836c96bf08847ed4b59a6163c525abc61116d91b960cf80330a8e1b9493a4b538c221b9c36a4b4da2a20b3448c4b41805e41348154b3ba1a60db247dc8fb143a00ec46c4acf891a19a255ccacf15712bee3088b5e8cab2bec32a8af092b726ec4d6810312b52cde56b8e0480c71834118806318dd2cbe5518114959b183411892fb21c22b343334b2d808a0bc47444b29808a37f470e8e0b1b5637441788c5a96432c642818c9e9637232c6484b11a00a281a583c60d07fa4ff422581f6960b4e2c1b64afb950e0eb45234af78d763c12339c6290c5e198c34d867300952bd64e889d7071e273a578c9d313b20eb44e74aef8c3e3d1a576ca2114d61be45344aeb880a0adc0a484bb1421229e08290c7218214fc89643e18c1a19bc2d44379820a) (q (ReplayFast.packedGroup 6 0x2832122c3bb008a049447d8c5318aa104c1228a471476291450183310d7e1ffa122c19f10ba0f0455e40f9809603e40c3812511f6012c0c385f905fa09140f4885c848b291c51d8a410ca22fba07cc5f91396280c4848a011432235c5098485058e0cac17e865120d900ee05080b9008a18441b3803305a61f0416c86d502461d541c988e90ad6091402582c10076061c6768d1d05e2280201dc12501f2280c484803b11ad03e62fc80f91232231c490890b04760b5a07cc6110daa03e401d823b1476290c50e82d785fa43ea07cc8e5101e03e472c42c18096279c4f5890711aa00ec0c3424581420b640f2940305ad07f60918045020a16d422e836283d707ac0fe80a1039202e40228105033e00cc311849f0912123c1d2804b2186136c1b880830e5e11646748cd719ee32c4644805503a22c920fec0b90c2212cc2bc84af15f602840e483bb008a04140cf8031085e07ac0198623093e430c26d8489091e201c1b48371232a020c397845903fa1b5c3718757051e0c24208845f08a236a47398e6903be39020fec5470066134437941eb81722bec0828629091a0c92050c1eb0142091405c81fd0c5e00cc24f82b3068a0cda0fec0a103fa09120f5c0a1059e09140f5814d03fb05fc38e82b283d702e412280a1056e0b3c0918045020a18442bf845b08ba1b9c95a40a181720914176809f169a07f4050848f0112013c1dd819f0c5e10640f583cd093e13cc2028a2f0b4212ec160852f176e39bc72c8e3509d60a6c0e7899112ae0f0c2f0885e89e7266c48c803f1475127e082861115f62c120f5cb4d195a32a40f58a2e8833041430886d70dce0dd20f5cca9030e32dc4c689cb141a258427982cb043a07ac34642ed848a013c05c8435008a1844465862f0c5a0bb40528b4d042e4b2420c8663195632e436b855319660bc432d8cb685db12340198105033e060425e4245848a08c4331862c848b013c17688cb01720114316848d093e18bc27d8b4d195632e46548c9105e228bc10f897d16ce0b044e788d312d632dc29c8485048a1f743718cb489f700cc082819f0ba612f625f836c893f18b424680b90776041430882b7059e048c1b6846f0cbe482a22fc6110dae30145a643d1859e1b5a176c0b907760114082860d091e495c06b88b906d20dc48ca82f902460db4237866916a61d52091c5c50ba6053205cc1050b9602e42f192e7017302e45c285cb020a048c176854306da12341e8845f04ea18a2228cc2f0d4226aa13ac2df210200c4244848d033e1144070815d02b64df4139c2df10aa01140cf90cd03c60dac193845908220c146178b69185a27044d588d104ea09cc595445f820a172c1b6860d08922aec2bc851c860b28144f68c7714a2237415e830516551166325934c8823011420844518912123423982df10aa01140cf884301de1a9c5f6886d076e192c208cd951ad2349c6ae8a8b1a6d0f4608285cb0a860db402280e3277612b428e84490afd0bb605c8b850b960114082819f05da0db42468489091e012c86f89230c5200cc0f3836906e2062c17c872f029a0f4425693e916050f460c5814d0c5200cc0418045033e49d4371851f0eaa15e45f1864b10ce0f446298c55185e22f457a42ed8172172c08285fd0a8214f494180ed0e960b640259336854b05141a882a4824b273c481803b11a5048e05c85cb020a067c5a182b7232a1b3416782d3029a079c314848d06da2ac42a1804b25061d2a05cc045033e02e410b8123056e465455186cd059e1adc5d7812505a6079c018818d0b6a2d840a685270a7a13f430092750d220d645898a9f12fe290c53a8b4914a5049609184bd056d048e2e5810505da181c17681250172085c308812310b2188c95890d50da5048e2e5810516760bb409281230172085c0448b85008a114c2268451280a0cdc0bf8b630c221b4c247848908e600c40f186e306d6497c0ae84590bf6104418b83b710da1a84325851888b3123c2448045029612b42cd80ef06e62f8c1db864b1ad228a46ae829f254d0bb609281230172085c04485cb008a04140cf82ed0a821b241b6845b102e14745b0848d0912123c0bf862d03ce136c371837101060a3c39682f917c61a8446a8ae913fa192c4f489ff13561be43cd42ed82464ce2092c1230b960414176836d0a82049499c43cda2f224220c3c679030e3332152c16106d5049608285cb05da0db42a185410172085c02285b50c520a940928351078b197c3a94125820a0db42a085430c52013c57f80310a7a149c044861106860f1420886910d5a1c5c1ac81d5024a1e9c3d7912b113e1b8454f8c4912fd0f1608288b2854b04142e582ed06da150c027812303c62bfc2da80310a7a15042938089008a1d541b582fb08b20c4418b8315028e0f1424f85790c0a2b4c152891705ca0d62152c1d5079a1ed4152893688b3048c08285cb05da0db42a1804f03c60dac2da80310a7a150429380b9042e02240a6814515520c8c1e2849f120a07541e682a5142a282c4578a16879b25fc4ba88af13010f1602281050c1a148422c857e824702e410b85cb020a0d9c01987c102460f14176836d0a8614f43dd804e878b172c02281050c221b4c5b1830908ba0db42a184fd0b6a0d8e2bf814c824700cc091862e85db172c2fe84510a45061e33c92591951048e1e680330172) (ReplayFast.packedGroup 6 0x67c7378e3510e63a1a05dc10501761224035836d08f2174c940406b800e01ac03c40bb800e03e403c4061800e01e405d806101f3056c42140bb8246001c03c810509120db4035c54f0abd018601d86110172028436b800700f20b7c42a83bb074a02ec03084b50c8612bc202806b0b1606340a988db11ae11f41c786bf066a30fc07c418d880a286452384bb071e3d4414f8e6082a7184436b83bb096a12bc2028643031a280450e833502a506360ca86430902162c3ae85b90f0e230c30886d7077612d42578405065e054c501856505e206320a9c5b90eba30544108481032a162c30886d7071e054c1c980f981f23d420a9d20d00620f2207cc75d0b721e1c4618ad50e7619dc730406b8076184405c80a10dae0eec25a84af080a190c091800700f20b7c42a8045020a18343098a0511ba287c52b84850d7e065487a84e9149e0db42bf845b0bb2274423f829f160d018605d83a5024600ec30880b901421b5c003807905be2154082860d00d6184c50288dd143e292c52b84850d7e0cd40ca854901ca038c1b689ed1282123413082bd05fa29447a88d6b1e0a3964124801900c201a407f83a720d901ae05d800700f20b7c42a803b00d6236c47988d911c614ac23e875d0b72039407188d511920bf40c8859321e101ae09180a1000e00ec082819502a6286453c8a310a920394071832906da27fc4aa848d04c20af417e806b0b262a645bb80f882a702ec1d2803b0c2202e405086d7000e01140a9859303d607f449d9449128e06345f58261126907f607080e3144a27c4130818c83d74fdc5054153817616e43ae80a1000e07ac5018a0b11e2038c8378153126d07ae05d85b9090206541d281230076184405c80a10dae001c03c81050d7e0cd4274836d091a07ac50e8a2b144a14ac4b980e326de19340a288ad139907ae0c6826103d6038407189f083d70b7c8408031090207ac0728bed137205644a341eb8b721d7424089eb126a14ac180911a831b1afc0cf80988177048c01d86110172028436b800700f20b7c42a810511ca28345438a4d144e06543ae8335017629bc2a480e506da27cc071848d057a0bf44a48a7f0b2603e61248af28177239451d8485149a0e940cf86430b160e3c05d8237137502ee3ae8195008a01b412082ff1aee355c6bc8737054d0286003807905be215401d80b90776011408286110c1a067c15b9195157e0b3c15986b70da2079c091832706ca0d1c2a786230062063488a836d028a0d6c43b86690e5a11cc24480e3119a08cc22c83eb17c6104407c86430176028451d40f991c601b44dc40bb8a52162c05089cf148e29043288ad48143105c1c7883680f3001c0828b8901420b3c16a812300f10286317803b0c2202e436b800717120eec0228105241a4064026862d0d221a24907848f25620db42d685c50ba6048c0c49281028e035443080e308b611945e380a10176101425d8a031432282c502941312c102ee51d8a8714de25dca098a4c8143067c152895b00ca35840ff8ea080cb05247b38b5f147d00ee003803b171202e400385d1007601941b3810500f30db4986908080cb0114308875700ca06dc9bf4065820a153c906898f06d900ee2e8800701720114082861105be00ec1ba854f00ca0acc9bf40658ba2011430883490daa0f14314403b8076001c16f8855008a4b2405c83bb0c22067c2fe848d091242041d28079064e0da41a4834f06b605340a288770aa6038c07088cd095e433422c8aa508220c140328e310c3e397a032c19f25fe256c06e8abd00de0194565407989120e9400382df0bfa00ec02292c90ba202e430882b326fe1d5c184844b03161b7413a403b800e0b7c42a80452592174405c81050c220b3c1a18ad90bf64dfc10382f90a9e0c5418b836d23ea122418483b708b21042003c0b9007603e424780bb000e17441a18244800f02ec167819f014200ec07c825903ce07ac05c83bb086a011408286110dae07f42f685c50ba6051c5a6807915fe116c41282a50726188c379920f178e433422c8e691d0639dc0038e7280f302ec16780b903fa174c5a680450b8a06240a386110dae03e424780a1077618348e2807907fe31b4334862305af0e4c152c2651c8d07f605d82cf0c2202e436b803b0142067c07c825903ce123c1dd810506da07f46218469238a2d34260837907263a0430b8e6083fb02ec167861101721b5c173803b0142067c07c825903ce07ac1dd8aff0b6a2d3426083931cde391c72c8e351cf634ec017805503fe005c06f8bf2817700ec050819f01f209640f3848f03d602e4082812306da0b5c17682b701760a9426081fd110d0a9609182590316471411682a485db184490540bb86ca0b5c08280f9091e048c1b6803b0142067c12c81e701720adc17680bb0c5215441a8817f26b6135c0cf828f28050bb608280f9091e048c1b6803b09810b5e08280f9091e048c1b6803b033e02e4022824506922d4c1e284bf0c510916022861105664dfc20c875481f300ec0f580a101720eec0228611009610bc861933706d20dc48ca82f9024603e436b84190eae0c24225818b275a053207cc03b0142012c8618369008a0dc417c8123232a096c11a933709b610bc05c83bb020a067c3aa80f905824ee435393bf23ea1a44375836d091211645f18245030e34446588cfd09ea))) (q (ReplayFast.packedGroup 6 0xc429380f1008a045c08a853d0a0a13fc5519313287e0c9c0a6860101da067c9e3869106b2047c43787a7153e25fc89585c102e5027e0c6815700f2001c45c809f022a18bc0f5c2d3266d063605c8079031a150c29e804b03d61c2c99b41eb80f218ba0c6c157017217b42fe8079000e18441dd815917be045c08c846f0cbe1b445cf4159817201e49a2800682af01e4314410397b6053205cc00700f2041405c817d175502e603c810501721f0408140b980f2041405c810382462eaa05cc079020a02e42e58baa81770da41b882f88173001c02281050c22046ca1f86d1256a05dc1ba4079800e0414308837f091601e41ba836d0da205f42c7812280f3001c2a688490a8a0114308819f00f20b44939828f01d6433452c4091808a432203cc5450a9a03b2030c2e50ed21a5453a4047808a3de41788ff2807727cc4f489f11392202c4ff89fd05ca0cac2c687fe800f041401d82b70c22001c1bf82cf024609dc36883490566011495a865f113900ee082800706fe184401d86d70daa174413b403b800e04141bf8045008e0724030803b0bda152c1c983c50c5500ee030803b000e122c082837f008a18341ba836d072617142e98afb024600cc31081890cd201e427882cd0d7204ec02180a5157101e6082800709160dd4306837f00c20e4c310836d0246174c02285c5031219a457d8047007601e45098a19139619443328e79245213b473540798246174c02285c503122bec35f89e5152206fc2028e491c7e390c22a84610ab62b5a030c0470076001c245810506fe0114306819f00c209dc310849f0b8a174c2e88123031219a403c8e3501760f8c6344079808a051c18a82f906d2062416686b901c23fd45ca9281014221844d24061808e00ec082800706fe018403c85ed1dba02e41f380ba80f3011c003848b020a0dfc022819f06da17142e98123031201e45a680911c8e38d448189e10a7618740e7829680f30414003848b06da048c02285d30b8a051c18a82f906d20624030803b0c22067c070928101c61ac443080790d724a6c4e44079808e00ec082800706fe067c04881bf0206256c75081a312bd018601d800709160114082806102ae0db42e285d315f6048c03c8a11028e06244b08043029e272c05288d703d6022c2508e0c82af0f9c0034061808e285401d8007091604141bf804500c2242403c836d0a8a3b7450580bb059a31d450c80f91402054c5088601027e2be449b83011471054e37e84a11fd103e609e80ea8177067c7238e35039e32da03cc105000e0dfc02285c50ba6048c5a681890122272a030c007091604142a6813b06da1f040914047800e122c082837f00f2263431380bb072603e4030836d0ba6048c5a687c1008e04ea030c105000e0dfc03c898d0c4e02ec1c980f9143200ec50a85ed0a9a018448482cd0316027c05188d7139608ec3128a130ca2121c50d40bb8916011408285d106ea01843aa40798076001c245810506fe011403c85d318ea0db405d815301f3024407c41539dba041405cc3d70143091c202407980760414003837f008a028405c92c9017603e45a6807906ad03e6082800706fe0efc21a8e470bce03e4737802f208d03e6082845507ad02e64b586b912ba189c2dd833302e627843e1852d05861af440a40a180760414003837f008a02842e285d10246051c18a82f906d202e404880bb87261afc31389a681732d343c18356814300ec003848b020a0dfc022827706da1534166809107261af43aa8061134502460038e4708fe179c110845d1d0d01860cf836706d2024201dc007091604141bf80450c22067c01d8a870ba20dd413b86d526fe0f141b3836900c2266c048c3e703cd01860e4862a80770414003837f141a01143068733007601844cd8091072609dc31085d3024629fc0c489d90cd206fc3288e4305463c02048c105000e0dfc030899b0076184439986d7141a122c022809100d615341b681230ba61f040c489772752276447280a5037e022c6ea409194f601140cf814b09964acc4f98313062e26ec54281a30dee3bd2030c03b020a001c1bf873300c2189c1c9806b00f3153402392fc80d729ec30887330dae2834022806b144e1bf47bd8f43053e3a3a035ca7b0b66184439986d7141a0cd4022813d169a06244bb8e4702e6276411090b680c3122c0228105033e052c95981470f820dc42e981e707ce0db201dc105000e0dfc399848b0b8a09dc1b683930a9a151407586110e661b5c0a0813f144e2d344bb82ef1cb1001e05c8007007601e416f88550142018405d882500d60e9407c8a3b11ca2a1c52689bb09021d7403681530b8a050c0a08977129217742c991dd02ae149c044808b0fd602420a9c2df10aa2394526806d0eba12040ca860d07fe29ec63085b30b0a20e4537908901c600c40ac894881f3209430886d705be21541dd80f91432295c52388f3138e11f4295806d02a612cc45b4153828605044c189550b76040c5b791dc81f3209430886d705be21541dd81530d7e13a407c8141076e253c6b040f98d7e20940e486110c1a12cc1ff840501f2253c1db813d0fd6091c15241538b721d741d2860d1406235c50289ad0a5611f40ca806d23ba24dc0f5814110720ffc630406b8176001c082848900d60db423c85d3028e038c863843281f3101435f894f048e) (q (ReplayFast.packedGroup 6 0x554031815306da1d54122814504ca03a45f580ea84cb18442a1890d0da9091602290cc83ab184437741538baa171c13a406384ba055400e8007008a0414308860d052e0a9c36982c302a6138c2e788a706da14fc2a183b904ca03c40bc80630cde07541228f511be63e1c7d78fa905e2262a122c611003a0a9c36980070c1a054c08282970b9e0db42a1825d058614fc132817900c619bc0aa80f103aa067c122861f1de10916308801d054e1b4c0a982970b9e0b0c4538007020a0db429f825d0a8609940bc806302aa03c40ea824504ee088457a4277800e18340a98105052e173c1b68543003a0a9c161853f04ca05e4031866f111109160cf8b5883ab001c306866f008a09140fb81d504ee0a841788f3f0446375a0eac007008a281c4848a151432282c501847703aa1d842de8535219a24da132c0070b9e1844369936110ca12c20a9c2c30c22007415386d3052e09740aa84af07260b5c1728153023e0bb4132415385ae0a9c00e839305861844257800721ee1b4c14b825d02aa0114082860d06da23142a880eb027e10042f3806b0142280450c8a0b02a62842035c06b150d0b5e1538297020a05f43fd836c85870a9c14b810505860b5c0be93ef02310b5e153801d052e0b0c1c9800721ee01145f586110da609740aa819f05fa3a3c72c8e6f05e2289c51089e9075a4a6c50e82d7023e179a17ec2a7003a0a5c1618393008a2fac30886d304ba055408282ed06da0b5c2a488510e590bb60228611023e17240c084b305ca134c0a48f6715163f7a172c00721ee01142028f051e860bc451342d7820a18443ec836c859b39bc790829f1ebd0a9e14b825d003a0414308811305a60a9c16186d1056e05f443d42c38b9e2b42089c611056a0acc08986d0854f0114082861106de0b44358872c852f09740228155219a051213bca2d0d7628c20aac04502a909d60228147029a0c8c17c425d808a04141b2872e839709140e582a30a1509260038071135a07fc69442078c22045c36882b7040d091e2e38343029909164f289e10d76272a103c61107aa2b0c08f8b4d05ad06360708145028e2abc0c6401d808a041400e872e83fb05f402282f9056a05340c6c5c30235056658c80cc82471014290811f033e0a940a4895b215a07fc6c3411f800e18348f340b9a11a37ba04fc0070772061c5888cac80f3001c87f401d803a04141918317028a052c2e49348803b067c3538045020a1cb41918317028a052c2e491d706d9001e08f809f003a01e40cf88a301720074103811f013e01e40198007020a067c1088123003a122444240b981720074103811f013e01e40198007020a048e1b685410a4a045a05cc01d023e027c03c8033000e10d4022848d0912123c041804b076e11649948c531aba111c0c690c3022e04541b486cd2625007608f809f00f200cc0038435008a041409185cb170a15041b6848d0912123c02581fd02b2056c2248817243e143c227857f173608c431690c309b60da417c90cd029a11645f1816d0486049405c801c8487322467b84091a0d07f608f809f020a048c2e580790a820db4247804b091a1d0a0acc1050246172c03c8541023e2e14003804502b2039c86681fd1082144427041fd89a2313c28d4159823e027c08281230b9601e42a0836d091e012c2468033000e18440cf92750c5a4454861851b06d212c415a813f0229048e08f809f00f200cc00381050c1a045c08c817d027e4cd40918f9726a9048e03c8033023e027c003811702324cd4365817d17be0eec2348233091a17a208fc079020a0dfc0918276813f001c04f810f023e051c0a2810500f2153c2e5836d0912123c3e6855d076e04142e5836d0912123c040848d170a07f208fc15b008a433403c803301c2001c04f810f02b20534082854f0b960db4244848d170a1844306819f0422116409380e30d661b0c4208dcd0c5a0934288866917c6047c19b857f04860c1c05c86511e65056608280790a9e027c2e5836d091a001c022819f062a0be41b4835d0c59048e0918159062a081a04fc007024e027a10ec9ad135e26cc1308b6880db23544d5806d13d907f60cf82110439027e03c854f020a067c0fe90c7013e1a9c070820706da1234244848f187608441db821d88b23032103c207000d07f603c854f000e041407181fd06da081e0be85c5028d07f603c8045020a067c2f7848d0912123c9df808104220edc62f84590d4a1caa0c6c16d02f22d146934159800e01140be812302360cf417c409f820a03bc0ae80450c22027c39786b282af267c4cc88cf1342266c0ca85da813f01e4077815d2496184425790c70a9e001c022810520321cb404f811b05621b2c17c8123029a0db4300857f091a317422685d908962f8c22c811f0a6e02e430d8f348173088410f945a813f01e408280ef02ba011439690192496184425790c70a9e001c21a860d033e05b40bc817d021a04f409f836d0dae2b042468489091e4b24316823708b2027c08f80b9003b3cac6e78eff1aba037c00e411fa18e01144e68af518a902e610e821f10ce0c1204fd0c719ee335c64e821f15e901e60ac8079013e013c0f280b9000e027c03c804f02ae063412e8045023e05ec0bc820706d647140b081730db60462030c2e500c227c20b9c61116861b449ba411f800e01e404f804f0172) (ReplayFast.packedGroup 6 0x2c64493892b140e242450b8a191402263450989cb03260b2c11e830282e7139c001415582aa04fc00181050b9208641b64155820a000c05b8033000e18340a2811702aa0acc0b981cb0b8e19bc333862304a21884027836b02ea05840cd4173820a000c0198173000e055427b80ad020a000c05b811700660acc5a690f70c2217b408f85c70ade1b5c37982a503aa4a0c0f590c7218246c431089251632140c6d541eb800e0f8400e8045020a10ac62e8be312860a8471e8f2f1c81075608b800300660acc30886d7000e13dc87b80ad07c22d340a28097003a011408286a9080e21dc0ae84df08560dac62e823517c650841508909142e28644b08a01058e164437c886882ab041400180b7022e051400390f7006618441b48155014e02b4115806b068a0d3436b8b4d039617b408f856f0de60a940ea86a9080e137c00e8045020a067c43b842b17c61a0c3258a291c6207fc10e41d5823e00740038045020a4a0c0cd91b108562f8c341864b145239cc2048e5e83970414001803302e505561b48105000602dc08b8007008a18340aa85c706920d341b68b4d0a961b943a9866b0c46409c0278503163505561b48105000602dc08b800721ee18340aa8345046205d433340b78b8602da0bac0030c46184436b8b4d0c42409c02788cb013d05561b48145000e0554281815b01a905560038097000604140aa8de307c215cc9a44155800600cc08281550ae605ce260836c82ab0d44003860d0cde0da419385530006007402281731ba238746fe8e0505e22bb421c8965146205d43e388c320e21adc23582b71c16045c256815482e7001c001801d008a2c643118621009e409c4658ca51932326c21d8aec81cf001c0cf8dbd102636dc6da843b13a5025e0018033000e0414308860d033e1a440b9854706da1bcc08f910927e61384073940301ee025c0a685531562171c08b86d7232a0acc1a280ad0cde0f8406a8503273e2ca40f38b190d32188413c88cb1925025e3488045012e000c019810502e6151c1b686f301ee039c074815d2806001c884811f096a1834173814105f206241b48343067a02b42eb866f07c22b0c06a84e301be140c25388b5243a213204bc003006604140b9854706da1a4437980f701ce03a40ae940327e6001c884811f008a067c04b81d5029a062417c80ad06d20d0c0e541d5820a000c0b9854706da1a4401986f327e6039c04b80f72806001c884811f0c22067c55885c7022e1b5c8ca82b3068a02b40e5c3e101aa09e42818db881ef4fcc00391090c22072a073c0e724de42a204bc105000605cc2a3836d0d2200cc37980e902ba025c00391090c2203dc0e5c17d030606041598ab681ef27a4483801d13fa0414001854706da01140a6895f1562171c4f9811713fe03dc37c8e7c812f001c022860d027a050417c81890a120d0c05680970cde1a6470541738d22000c019819f24e905560828611096215bc05b84ae822327cc34a804680d7067c18f807716f1018e30f8f4e8007007402281050c22067c001815d02b6018c035813f022205cc35680ed24ea4ee41688367041a04540e58b4d0daa05545ad83928397170c9d141738222000c035813f020a15145588875040e0db2088c1110c5d044e00380d30c9202b2088c00300d604fc031815b02ba00740038611033e044412c8b7901aa02b40898ab10d5a03b416c9274822701143088117157e2d3436a81550726171c9d24111800601ac09f806302b605740038611033e029c02581eb21be4cdc08a850306ee0b6410680ed15622d3436a8da11b3a240413c82c080d7018c001815d003a01140828611033e05340358c750baa0d3c1b681110316141452c811910020dac93a8545022627ec0f5411380c60534022806b18ea0d3c2ea8111031604141b68505000620040ae836b24621d5a088c04500d6018c0a685d5069e1d5c082836d18ea001c001815d0c22247c1b581110daa4cb429f870a8223000c0ae8007008a01ac031814d0baa0d3c3ab891f06d604141b682d305a209ba035c063029a0414308811102e601ac36886d30b9e044c1b682d3114905ce031814d022204140be8b3f06da072c08981731686106c40841cb820a0db400e8611033e0464424853d0d5a2022035c063029a0444001815b02ba00740038105056e054c1b6818b039643dc82f839300d6075413d8155046a0ddc050821b121228545008a191422279c0c990c483ab0adc0cf836b041a07540aa90ad0142280430e80468397001c308853d0b550556022819f1d1e396471a8d3b05e207fc4d74153856e053430680070802173c1c982ed05490446001815b003a04141b38369030605fc10d836d01aa03b42a282f280c7000c0ad815d000e0114308860d033e04f40a082f903120da41a1833d015a19bc10686d3022a035428188b50492072c6f28dd5053e36b2001c045020a03a4001836d2152024426583430306170c103400381d612d4074819f0bda1b6c5fe854509ae131426a8063278e1fec8c2819f278e09c402281050c220a3c937836502964dfc2a9857f07260b940018e8f1cb22dc473d4003800e000c7a88f8702222c42001c0030c363de2001c007053e000c5888fbc80c7067c9dc86110d6e1b449968349155e0b440a282b3051e425c078817925f62414392893c803b0114082801d04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x10c2e185cf029a02ec98d406b820a000c2a1836d0b86173c022814d031202ec021800700d644dc281406b820a000c2a1836d023e010c2e185cf008a05340c480070c1a173433780790a2a16a403587c1028e038405d837b003a1844073928101c6218412486b3203201846e982a11c3d01e60358003020a150c1b685cf0b86053405d87830f82051c30880e321024ea425883d90a4101ae08280030a860db42e785c3029a1f040a380070c1a173402281890cde02ec1bd80430c22067c28b92e521024ea428183e30c420562021c003000e011408280430a860db42e785c31c4602b2021c003000e041487b806b0a9a0db40c08079015a010c127819b012e435c685880115c6063443b815b01de0c4c86c8084812f42043e0887680d7000c00e81050c22025c06180330a9e0db42d690a9030201e40a688550b8e01ac155901880d7001c056806b0112184435b86d716fe0d14571864d05660bec18d80f1016e1d7c06980f3013e259c5238a1d0df21d1a061c0970006001c082861101861b5436882d506920acc59f8179231e46b42e3814515c60db40b0812f0225030e0038111018605fc05640c382220d141a680c28223025c00180f901860b5499a8b9281870e4c06140f9808a31d486787548187007486b80c3012e000c30880f9144e2a0c08880e50d5a29bc349804682232a0c30886af022103e686b8097000e43dc0018105033e13a41b6811f2152060403c82a500d603840a689630ade0d5c05089a52159030e00390f714d22a145228a1701f22a7204bc0c3012e027207cc3ad0d7a0b32061c7c10006001c08280ad0152060442a8b8906d9027605d8007067e179427b4097812e02ec3e08003003a001c02281050c22183406182cf0daa03e43378393067e1c0417c86af062a0c4c091814303020274200836d00fe15249ed8061076e3662091c007012e1f040018ac9014d03e6003804518ea2e2c0c480ac8187025c3e08007000618440bc918f1a1646b436888550cc218b204bc0bb0f820224001801d000e0114082854f06da16b40ba81810c4602b419f818909ee198438082f90282193417d8313012e0b3ca1f80f10d6e02dc3af80d301e6027c4f58967148e264406189b081e7001c535896f13de265406189b681a725dc54389f31376266c061c18f02e20cec162823f0f4902de0038a69148a2a1404fc52b09f1025e32681050006153c1b6856f0302047c00390f70112007430890d70dae483407786f323e2137c34884330e46213c2ca91470f661edc41d909b013e025c152812312b6354c5264097800e43dc20382bd012e09f204fc007140e280c2ef8a0c812f0a8c1509420800704140cf8003006604c404f8623012e05d425e4097833e000c019809f026202ec0f386270096041404b8541016e03541b685cf2501025e04f80030c4e030c00390f70006027c311860d02621e243358097020a0d0c1a0833d02e62c6408b8b4d06da1bac74240c3826202ec0cf80030066027c0f3804b01aa011417c8091104d02ee02280ba813f04c40018007020a03cc1b6854701f2030c05686e7013d030e07c804503120504075409f80060414079836d0a8204c4019943f0232151c061804f18862d3404f88cb2506034a079c0c3009e001c1dc8131000600cc30680f3287e2b0c31681550aee22e44658187140e235c4e5808f0af6326464f8213162105560988003006603cca1f8ac3023e030c0278007077201140828181015a062405b856f169a027c15284f306a60f32079c131000600cc0038045020a184407b80f3015a05d419f818909ee198405b811707a103ce001803301ee030c0278131012e001c07985771172232c28186e3194103ce31680c38262025c0018033000e0114082854b06da030c310817502aa1b8c07b80f30462060c18a82f906d20d0c06b8b190a0638620c1c003006604c493780e882eb001c022860d0302029c056833f031213dc2e38b0882ab055408280030a960db40988033287e2b0c06183e90de62d5c2908621008a05cc17c8091062a03a20b9c131000e18341a18341067e19bc58c81730bad055600180c30c4204142a5836d0262001c022860d21ee442428a85cf0b8617344fb82b70312051c58c80ad062a0be41b480d70a06120c6d58957131a03d447e40c380920414001854b06da04c400380450c1a085431083e302aa060405680c3067e0624593822e82ab000c31081050a960db408f8131000e0114306815505f20da41a18341067a0cfc8af866716324a040b9c11f0b522b0c0018007020a18442a980b70ade2ca436b8b4d0cea4aa44934155820a0dc418a831324c2457a098c0030066007400381050c1a0554200814d02e604c4273836d030606042ea85cf01ee0acc87b8193009e18840ba4193800605540b984e700660534082836d0302060c0a5862703c6012c1b5816101a904c60b98155029a000c082817d06da152c2a0804b009e1b9c098417382aa05340038003006604140cf81730c4e188c86184db049a0964054819302fa12f20c9c0070c1a19ac20083b90b520da40a69195180a062c58c80f7124e24ac4a1417382aa053430680070802000c019801d008a04140b9836d02fa060c0c085d50b9e03dc15990f702ea188445c88cb030e28645088a0116221bf46814175800e1834333823107c2) (q (ReplayFast.packedGroup 6 0x407405d8269035a26ba032c0070a06018642a862c808f001c5bf8231000617bc022943f17262e0c43b8369163203442818e1a808703c40018007008a05b40bc810d02f6043c87b8127008e0dc41bb80bb0d02018463a809704622c6402180651e7a386c7e4821f15e1019600382311632067c1c98065110207dc316853710aa136c8fa806b1ba236f4150824880d7187c27240438462001c87b8003008a183424883fd00d60e4c80c86270d12010c6e88f1f1e7e3c9c4c48f2c80d7001c306800309220ff41df8f3d1c363f247ed821f00b210f483d4061800617bc0038045020a1844306819f0d6e1b5c3ab87a90cd6085c86f918923ea18b4248872f08b2018470b8507125226ba030c60d000e0ff48fa90f7008a01840a583b70aa636146bd8c53087a4162030c60d000e0ff48fa90f7000611cc0cf80e101c604fc8608157100a01b410e81a3157a30bc1af8ed6808f001c087817b021a05e400185ef008a184411680470dae336c3ab404782f605e41168127033e419c003810f21ee0434001804518ea027c02180471baa37446eb8dc90e6a2c6453584970ca9011e0bc810d021e049c0cf906702f608b40228c75013e010c00390f71806011c02c8f3d1e02336478f8e9d0726004c094901906d61a24145815d1e5a03bc06f84ed096a00da021c043008e018410f806593ca1f7c4e54061833e345c3f68ef0808f001c87b80030c1a2c640388223092e124c4f289d313b22bc41fe84410d7e3eda021c00721ee000c3068043163201c424b849307fa0f841508dff04422bc2021c19f193e386c6de8de1039e0a844c6403b833e084411182251045007600180cf03c6499a001c105000601ac0238079003a046c0978ada803b011c0218003000e04143068133026a0db401d823125f600742ea834b0cce09441b5401d808600ec97d8231020a011c001813506da047c03c806b003a001c308860d016e1b5c2eb86670ade15dc85480e101c61acc80c839300c20b940a48fdc807704140238003026a0db408f8079000e01ac87b80430c22183401d8065028e171c2b786d70cde02842028a5d13b24b344bb40a180f218440358105008e000c09a836d007601940a385c70dae001c306866f0ade047c87b804307c2154c85480bb0d062c644938b29054219d2032c105008e000c09a836d007642a408f813300f2001c03590f700860114308860d0286175407b8b3d09664acc1f082fb00ca406434880a1080a034c06180d50dee161c0908721126e22ac851856481ab001c03590f70c2212cc202811f00f2284457582a1053e39d2061c0790086007450b80c313c5034e03c804314322794061c2a1053e11fa050c06b003a2a144a48a8714f61bdc0904065823e01e4003806b21ee010c1c98927054a01c403280a101fa375201dc105008e000c09a836d0266007430880e102ba038c359803b027a175407b85c92032054a01dc0070c1a02dc337803a816f011412389688077007430886b300d612bc08f80790006001c0cf86d70bae40640a0803b07260b94032929a80f3011c03580430006001c08286110c1a0b5403c8acd0cde02dc15b82cf0566465436883470a9e05141b6887701c6047c06a85032362034a05bc003024e011a03cc00305aa011c0828349056604bc086836d0b8e05340a380bb06f5011e03580030c22011c03c920d0da21b541a481b680f3011c003806b21ee010c02281050c2218344008079016e030c1b6811f01ee42a408d8877029a057415881130aa6171c1b586d1159a140c33783e101a6431c86086270c42100c58c825f1c3a38140fa92de81a7010c082819f0856317428384151351030e001854f0a9a05ba05bc003020a067c05d9067016e2e341b640b7817601e403580471002000c07b811b031a0dec077407980d6011c400800721ee010c001801d008a0414308860d033e12d42a480e506da038c08f80f727e642a40a3811b05ce02ec2a985c7067a2e0483380d70cde0f8436882f90a060c4c073807907d2436431084df24561d2432040798006067c8338047008601e48cc86e30e9101e6003806b21ee010c89990331bf1011e0358003020a011c2a4836d00f205f408d82d5287e038c85440798a92038c84087c12151011e0018079008e420409d83de808f184400e800300f2483435682b700d6067c1b387c105b60b7c07c80610726346c779804718563d0203cc06b0c2212bc0218003003a001c02281050c1a067c05b854d06da047c0be8d0b02360b54a1f8b9310ee42a445f836506d2044c106807901c219bc83385030d5a018401d8dbf0e92466205bc003020a02dc1b4837106ee07f41ef836c816f000c00e81050c22067c833862f0a9e40641b686b302fa063204fc007008a18340be817b151d025e00380450c1a19ac3338c751a1501e6001801d0c22406407086b280d7000c00e81050c22067c2a1836d0b9e170c0a681470f8202ec1bd80e100d6027c359807920ce420428b8a490c5d01e6035809f218e01e408280030a860db42e785c3029a1f040a3831501c2001c30685cd008a062433780bb06f6047c0218611009a025c28b92e522e64a04430842b04e5027e08280030a860db42e185cf1541025e003806b07720414001854306da170c2e7814d01761f040a3837b0c2212c49fa852080f30414001854306da) (ReplayFast.packedGroup 6 0x854038849b09260b2402583fd0702072411b811d01060094111841480e3001c10a800307ca085c66d80390bfa17bc022862d0c520724038849512c6025c06587530f72448c62e845f0a16088c03c407180060f9431681c90c52001c10a821719b600e42fe85ef008a012c08e80251632088c48e87530eae1ee437183650db21d248994025800e085c0018cdb03ee00e42f780450086140c0b68c43008e2cb401282f11e7d011e0038a21011e2362012c043004a001c10b800319b607dc06d87788087001c10b800319b607dc01c80450a16374470e8dfd01b600b414f82f1204100f601c8045193e336468c8a8b196500e600180470cfa001c3068003008e124c1fe849b235a00f424b804b074a067c11880390086232c0388681153610c2038c2230af5010e01c80070006011c24d91ad0c1a124c1fe8497077208c42d48043007a012c12d90c305a60b643e080710d3209849848a208073001c0018047093646b4306849307fa125c1dc82310b52010c01e804b074a01140828611033e027c04180390c46096c86182d305b20dbc3e088c10e5e2f8c03686af28b6203c0588d148073001c0018047093646b4118860d09260ff401e849700960ee44658c9f19fe342401c843d11bd027e00180470936124c0cf87b1096e011a035c039119d011e01e8047008601ac04bc0070c1a000c24a83fd0932067c31686290392096401981e7018a032c1188b1918ba230403c8e111b7a07347024079808a08c4460819f00f2116435390cd01d101e60cf8ee715ce3cca035c047008600f40018473000e011430685f9235a08c458c806b0eb212441e983db07ca0ff42d48079012e140c01c817b11be233c46988f3118e23ac22b82390b7a0ce4165887d20da428c17d873d05f20bac46c4097833e033201cc0070072274c4c3826319fe10f46844039800e023c48989950072087c66c4079800600f4035875907ca067c26d809106e6094c1b79403041901ae0038047235a08c40218b19007a01ac03c8231008a067c04b804b0c52327c66c8ceb1a3200cc10f82f103ce02ec4e640978006001c30683bf09220f4c1ed83e507fa33fc67c8c9f1a124edc687409180060d9c1b493bd2185010e00185ef008a1d5c1a7804280f3011c00391ad04622c6403c819f075236f203cc007008e46b41188b19007a000c2fe810500f202445328097083e15b204bc07909ca08c446081ff01622342048c003000e18341fe849d07a615b203cc2310006049446984910162020c460406b808e001c8d68231007a000c2f78045033e01ac46580570922020c283850302f61d5c58c87f903fe02c427288d280d700f40018581008e001c8d6823100d605ec0218b2080d708c400185ef000e01140cf87571632327c66c8cc919d63464178821f139a466404889c8808f00f400185ef000e011430686670cd64e941a6804302f208b412680470232018636482b880af23fc46880391309011e00185ef008a448c15c4043807a01145978116807b049c02180030bde001c02281050c1a067c01e8047092e126c24983a5014e0ff402b806b0a2215fc0a68147017615dc18a80e120ce140c17c924b06862184337806080d7001c306800309260ff402b849b092e17f489a867d000e18341fe80a7074a0ee42718045046216a498a850301ce01ac003860d07fa0ee411885a9074a01c403289d315ea4e1c1508df280cb001c1dc8b37013e15ec050853680af000c2f78045020a48cc55040478086000c03c8491008e431c20e80571541011e02380650462010c003800300f2125428185fd020a299424885ef033e025c0a680570cda084428389a9136223444e08645013e0e0c29b4097833e02ec833862c80f3011c03282310086001c306819f07fa015c0a681470176419c0ad80e301a22334860850300c310542184057808e01941188003007a138c02185ef000e011408286110afe440c25685110b52015c98a8b1900c2140c073806b9ba2327c6fe80b91c35018600184990c5200cc03040658086000c2f78007008a0414308860d033e463c8d693ff173a13dc04e849501820d940a6814507fa0e94108872f01c2038c2bf84590d662f8c350845113d627c44fe83a31355011e01e8043000617bc0038045020a1834333866b069a1d542888047235a12541fe857f1c45011e003860d0cce0114335834d000617bc3aa86c921c205da01ec043000617bc00380450c1a046c16a803d092e01ac0018497092212649ff82d50bde0114308819f008e419c313836926ee0ad2023c00721ee18341fe82310a06039c00185ef008a011c063862b22462c62023c0070a06000c239896b1326233c4d0899512ae266c11d86530b6e11143e2936c807b010c08d82d5000e43dc00185ef008a067c01e80470d6e2e4c685809717060da40568b1920ce01946de8dfd018e480a01ec00721ee000c306819f0d02126c2499067014e0ff41d28b810a0601e407380b7130e234c57889cf007a326205bc00721ee14dc59b809f2406031c2bd80a188760f0451b409f923a37f203ccb810006001c66d40478086046c16a8003000e17bc022860d008e01ae333912302ed011e021811b05aa0a44001800721ee17bc022819f16fe08c402382b10eae2c640328dd1193e36f470e8dfd1bc2008c06382f1038a480c3e8906709b6))) (q (ReplayFast.packedGroup 6 0xc33d40b98006426205bc00320fd02860018afc813f000c14a409d8006437204bc0032299024600190b880f3000c842400f8006003a038c221087601a2036c2710c7901ae148803280d321c41d0406598d640b41e7920480af0f2c2f8404783524792022c4b50211010e008877e807b00dc8fb8b1680770dbc84140398006452a019c02f20063fec9038c590389009602790190c5d007e14081dc803b000c0fd4007861a47048834003807a010c0038033000600ec24884950072013400e819f0822423c8fa40078066000c01d8491092a01342498025008a041401e80430e5e001c1268253003d001e0828045007a010c3978033000600ec24884950096013416f8493004a001c306819f06d6083c036801e808700ec1b292fb00ad00f601980030076124424a804b007217f402682df000e0ee4249801d006217bc02281050c1a022405480a7049a0d2c38d836b0c9a199c9a382fb02ba4e943dc86e300d21cac3b1916111b6237c47788c911ca16540c881510f7a40f201dc0330006001c01d803d07ca127201ec0070076183401e866b0cce0d340198711000500f601d80070c1a0ff400e8033004a00e400183e50702127406580c518ba104411889a918c2274201dc0070c1a0ff400e8033004a00e4001819f092e126c164867d008e0e9411b885913a2020c4d48c61082100760128003033e017c00e803b093619f4023821112a50076019800307ca00740328031007217f42f78473000e18342498495268e00f404480a9014e179432686670f7201a48b088db11be010c47240698066000c1f2803108e6001c5208a6314fe010e2ef883f078d00f6001849300660074003860d007a00cc00183e5092a012c9a38493003a017c01280390bde001c022860d033e277c469866b00ae0c9c1b2820d135201a449880e1139223dc0358b190086448c281870880d70094469819511da00cc01880030bde11cc003916120da140c15e85711395015e0038003092618343358495004a234c4ef8033006200e42f7804503161d5c2818b1922c100ee02b8033004a000c003860d0076274403580cf018a00f2036c76b046101ae02f8c77033e08440038045076e433452a806b014e04f409f8a1f149e1bec631406b98ee00944e88039000617bc003819f24b60fdc283405780be067c10884030076001c30683fd00be00cc0188003008a015c24e83b707ba433461789c5136e23444e0806b0112029c5fd813d027e1e544d789bf10b61c9a035c0251352001c306840307fa00e400185ef10ce496c1f640578c1a100c01d800707fa00cc01280030932033c06283a5185e26a401ec2310ed608b201dc05f006600e400185ef008a04140cf821108b21cbc866831706ca0edc0a280c5031500ce001803b0cfa00ec3268039000617bc00380450c1a067c3358667274a00f486f8abf049a01c404490c306de00cc3e082d9268e18a424c805700c308dc041405780ca00e400186110daa501431483db0932001c306934707fa1adc2398045020a067c106872f08b2313c02b806d08a208744888a5111ba294c1208a1a80af070428c403d8076000c5d08071007600f403080070c1a19ac01c80030bde496c333834d008a4bec17c814d23120414308819f1196015c24883fd010615fc283872f099e0fdc22c8c2f08210186003860d0076199c335834d007a462497d803900060114082862d0922020c3978459193a33a46588d131516335a01ec03d000e000c01d826b008a17bc306866b0cce4e941a68105033e01844658491222218ac019836b24be08443958459100a05741db4061807a000c3168491000600ec13580450bde001c306866b0cce4e941a68039020a067c888862b00660dac92f82110e5611646748cb11a26335c663880501b60a7c231403d800600ec13580890c9a26844679161119e268400188cb0922264c299806100ad00ee00185ef000e0114082860d00e200ec035862d26ce126424883fd007a08c404e9253014e05fc2f2856306e2020c397845917c6090c02b8c2f1b1e2014327403d800e1834001803b00d618b424883fd09320ae40388065004a00e42fe85ef008a261c05482630b5200f458c80430ea61ee4891850308be3242035c03b00e2000c34d806b0932027a035c02513be00e400185ef000e011404888d30152062c3ab895d0a062c6489789e4807701c403280250006001c306819f0ce2125c24d84930d02011c1d283fd13a602a409285a9007a50e40308431010626a40e4803b0a0d01860cf8a9a808f000c24d800704621c7c0bf80a6808700e400381f9163100960128003042e001c05480c5061217bc5ce885900e2025a012c2170072000c2f78007008a336c0fb802500e2018401e80650086139403c849900d6140c0e78c431e7e0bc4023407980e200e400185ef000e01e404f85030122062a04fc003093609643148033218501e6001862d0936232a035c039000617bc003860d0932124428183fd03160244035404380ca01840128007042e000c66d8813018e010a032c003000e3bba030c02500e2001c10b800319b600e42f780450446142c0328b19180a1d4c3ab836706d20d248618061169901961118025000e085c0018cdb0c1a125c24983fd074a0192038c039000617f4840920d0fed009600382170006336c306819f07ca) (q (ReplayFast.packedGroup 6 0x5400c8c7c836300446ab41ab800a000415081ab03622d4442942038fa61f9c9694201840237b430a8df08403185c97941e9a62e07a20fecfab0c2a3e8a0fdcb25039206ec138939683f33e9c30a8f9e83ef185c7f541f390ee07ae0dd9373037907a67a781df8c2a3d2a0a0c1411141074630b8fee831b29dc0e8818d1d79074630d861f1dd1073e30b8dc6839b1d041b041cb8d0a46ea062c3950189071619f82f883870d9c42b41c18b4a0c720dbc1d114e506ce12685be835b123c2f94045834201120c7c0152849062698e8f1282d305a474841518c323e9209ec61f0c323c3a098cec50c2e3bb2084c2991b7503fe2f7926481e7079459a408788764432022c09f0089015e00981cf01be30443be87cb0fa61f9c3f9902b010e06b413081f0808b01e4022801b002604c4022801b02a2042400e8057008a03fc007801b000204f40c4815b02a602f409f807f0c3206ac0d880f31cbe2564277829f141e27d48ca92768313011400b801b031d04f600d81888213011404881c081ff0114009801b19c2011400b801b003a015c7a380911e8a003c6b1815b02a602f40d2813f00fe100c0fa8f4b272600d47a68f51036e1d044ac9073166216bc8ca86e907f6018a022c057003a01140a180ff0c3e05440e7802101be042430c818900ba1df43bf8c11164a1f4c40f821720560a445ff8e5e8213037c0e7802102ee01743be87d310a64dac09d861d01223e0c7c38d6d1f0a1a2c3a0815b021104ee010805d0efa1f9c3e981cf03fe04ec09e81f082ef02447be41098dc616bc36984e305222b1459940ff8c3e04c2079c17910ee03fc173821701e6070a07fc15b027e05e48c780a5028e10d4060856902ee0db2043c1b303d218f2022c61f02a2050c07f80570c3e017406f8109005e021c3bb8619008a397a084c61f012204220dbc179236a167c386404589de0a7c0228bbc834f138c1488194834b056c93c4195887608845d24087805e1df43e98179010e48b49fa416f824e2f7a09fc5750302051a043c1792402021c5e4413d84c2071209dc1ff024b1df48f287cb109606fc0d9410d83ea47d2035c7410dc601aa07fc01d01f3186460b40398d0e00e2073c5990851026e0f1941a80f713bc618405780ae026c03c807a813704ec02bc0790326015c00e86f501ce03e410f8059087a026c3ba832d053603fc133923920b225ec5a240ff804e0c340b7897b203503e602b861f01f2027c07dc0911efd03e606f9297040202447c040e78c3e039c06f80f7813e3e2a073c21f00b2009c3be87e70cb23e3206ac3ab0c9a110c118823313a902de8b58877016e154c1a584a9125e12d494140b7a49640d48b5409b843e016406f813c80af04fc00e80570136004c0ca80b7043e007407b8091070246c4201842509be2b7c2ba916b05ce0bd491c908b087a2ee456381b6816f226c10f80170702455c2018d6503be10f40d28bbe8137005c00d80011bb23d1c6b1815b01223d1421e8a71039a154c0a5814705ce080a031c6330d161d0495c81ca80af015c31981eb00c603fc01786f500b610f405b809b043e03e204dc43d00b600bc37a8f691dbe087c27180d522762f9c8058ba51032161483a809b01f6039a05bc619087a18cc10f810d1ee61a2c3a081d5016e3dc430d8f4a821b087c21e8a3509da20643cf81a7229103fe6ef80351bca1a2c05b817080c7015c0868619070e02840fb405783d6007402b83ab172e018c09f40f9824a08047f387e1081a225494b840b20061e3c89d809b01fe039a031c61900b600bc3d080e503ed015e09f81eb00c604340a1805722ae03e2031c1f303f2018c9d0915703f6073c07bc61919d1018e07b806283f7009c28988f901ba394a07bd3330c3e03da0fccf591a1a3d6a0f9c1b703e607e47b98d0d1eed07e601a81f78c3a3dc20f9cbc503e63dcc7bb8f510402442a0f9c0350f41018e30e806283d700740ca4065891211a202bc68f0a1a015c26684c300ca131c249922283cf18cc3a0896d2755011e3b78ffb0542011c42941dd89c62f22043c3bf010d01ee00d807a81a719a4337821301a5075637185af16ba1b4a0e6c43d043e225497881a510563fec8aa41cb8e821a2c3198bad0e621c3a0e0c01b021106de7af80351eb106be5498f48834718cc05b419f89c631920cac6191ec501ae59886d309c601aa0c9c61f00f5064630f8f7c831f18646b9418d8c3a3e820c4c6191f19061e07485a301d905d672f81751f3d03de6ec8ce101ee3d2a0c1c0df01ba389a0bbc12b17be04542718291168105d61108173853e13bc5d241718c3e37620b7c059004e087c3c8415da67a3ada0acc8911b75055e76786151d95055630f815082a70f9c09a8afe82a318647ca4149815e49320a1c61f0c323d2a0a0c61f0c323e8a09fc6191bbd04f65ba81a7252d04ee0d581af20c504c630c8cf6824b087c32c41238042326208fc02b1cb5044e0108cf08223187c084410d8c323d62084c6191f01041630f8d6c81fb187c7c340f99ed2339c07bc1cf0a2503ce7fe81f281cf0ccc3e440e589be483c86083bf08064022071c55b232d03565d39215232d034e33e8468812f0e1404b40d184fe137c1fa940b2631033e13690330fde1a743d140cd887601c441592f0818f138c5b540c5873e0662061d3cb0e5d000e00188788177) (ReplayFast.packedGroup 6 0x240d3803d00521a1c0d188ba80533a640148eaa80a7443c1ce8198805322ec772802900a63b5421e80e480a7002405d897d1dc500f60988e910262069c029803d0ace037c0048633012e0352029c1311d463a4401e843d00b6156c1f9882f026226240d386911d3e037c5be84b505e21c6201ec1311d2204c40d381d51d423a5c014856701be13b40048635176634fc029803d00220df465d41d5801202ec74b4131834e04c40ea82a505e6090c12242f3848610f417e88a0854b069c09882fb03ab075417981d51d6a016c21e855b07e620ac8018ffb07f20efc62081c922a9075621e80df03aa0a9417ec21f22190a9602d843d1dea2df406284b5161a3b0a0eac0df087a07541528617018a3bb2152c2a51d890756342843d0012025c26c87d3043e45540ea81c90cba4442152c21f25f1031602d843d018904c600e81311d510a563438294826304c400e81a70d0e002431980df05fa3b6c15093310c121f4c3e882e72062223c15242fd82620bee0d3821f0d0e002414ac7410dc6075436984350399090e3438294826301e4098800900f2090a06ac0d51d410bce75a89891d650a560d180088487063405d8242826309140a0897d0261001606491f4800300140008295251d062e2e4818a81c700a407142ed887a00a40cb42eb8ab60bc463c40d5887a00a427680d5208101ee06e807a81cb016c07240e380b610f407142e5a5062ce492542d78a3a1b52167c77d17e61fcc381403b841e49dc01d42cd86ee218a165c05d1a45000e001815c85933b1c6868eca858f492c2a494028027006c0098cf0858b15f45ea81470ba64eea145c28b104d0b0e30c88828527005c14942c19f463fb40c78d10857b05e40a241658ad20fec0b242a589da448214dc55b0eb6405214bc6191b290656178819485270154828819484d703bc2cb9236847f166404041d785f20c4401d419b8b8a066a0d3c0790319065602a8b548307370401a8dba82e716742bf416d8722427a0a4c14702b610ca062c0c516f9042e097850517bd035625a8b0c80a736bc0298d3e8013027c00480790945002603c88bb01aa02c400480790306042c02e843b052e065c81292ed044201a41ce882b213d042e0c18ab50292016402a819509de007474b8db71a8e088414f810b017a05cc0b68c34832b007471641839c523a9474984ef053e065401641498c2e409471840d581aa01e445d40d580f2002406a814908760fac1d58617030608cc1188e9b0442275400741838c2e060c74d41499d2608840a44183824e05e45ef81a727e9041e02c80551a3d035606a80df003a3aa206ac107001203540c1802f003a3a5a06ac019003a351c093800f25063a5c11081d701aa36da0ebc15b024e05e40d28bdf253e051c1558aaa8307007475481831db6075c02c80551b6e351c0bc800f017a183c05380a5086a085c74b826b0dc60754614834d045d075e5eb8bd900621dcc3b787e31ff63a5c110829b26d640a456e8329052608fc0eb82ff1019060e08e805900aa36dc6a38179017a029c0528435042e443474b411d8efe207c276928f006f0e5401b410780f200b600e8eb8801301e400484a280170fa4443400980f2041c004800b00ba02c40c78cc5204a329a005c02d00ba10ec75d8e2909de2c04943900f0ee206dc40c855308061f8c9278be522d50026083811d03064d04152805d0876063c004800b1b72037c6d8418382f2060c9a0419780ba2e3c1c8901a8307017421d8023031e0f0494687d51032102441692f10aa6051c0ad8d4901be350208ec079020e04746d982230293411475e411d997e008c0bc8e93023a06dc0ad81470aa6033208ec05d057a01c43b7410780f2007475c8ed51986008c00a83c1032e36dc0c18e2d01ba13bc58f91d10e2a12d440d805520ba351c0ad80eb023a041c0b68148832f110c02c82c3032d060e03c801d1d72330c1e08ed503060b04161c0df1d510b060bc8cc30782005401181488307138c27690d71db63a5c14882b10442223421a8ae482930ecc58b881b00aa40bc6a384ab0aa64a02058c1831d56036c717400b84460f049468705103207d483a814923e9002600580090582037c65e8d41016236c2160ccc51a9236e4058c3c10162110c1118bc0857b471c75d42b98522270a155c49508f246b2153c029005e36ba152c0290046324a01ec4ed00790a6e1108ff6805b008c0168ca6852f00bc94e4295a0764faa0e3c42725a9001e2ad8006835727e40e340478356011a13ec57f0b3a051213dc05d168e11041118b872371086e06f821a840f0bc4103427985422c8a131c29f04c5086e013933104361dea13bc43525e109d630c8f24840f0a7c015820684e716642ce927884df1fd482784b910a509ae30d861f1db109a6797930482cb05940a542678c2e3dd2132c0f91d2d098e06d802b254207d420641d983b206e211bc027046d097612c825b8c36185c7ea42599f1a18547c7424fa60e3c2a124c01500323212123c6171e15054630f8150848b2ad475242439d72090630b8ed6847b372c0228db6844b1854787421d844a087211bc21f03d9081e44581f5254106c610381b1199d086e00280010542086a112c015003231fa10ecce10022358a10dd39b2541086630a8fac842b085467d8019191d085600880151af1083630a8d72840f)))) (q (q (ReplayFast.packedGroup 6 0x1e40f480df05e208dc10080e11f4201bc138863d09921fbc32387a280df01bc0de40e181be0174178855b0de21a7c41784c902b207d49d940cf801601e47d2800b00f20862037d24b2806056c5e68b4b0c7605fc841812b09c2165c0a3406d80f20962031c0e100de018c0678a9701f601b40488d7e80db102409882f10ab6056458e882f03ea407403681bc8263002c0488fca81f702447da406380de2a5c00580cf00de037c12d805d00c6366c06282071a5601c469c40638016017406f801900c6102417681fb1066056471080711d19033e30d806f80f201bc06780911e89033e0378079029201e406780911ad9033e03c80fb00aa037c09882f102be156c37887e503e207d40de8271019d057e03c8176829302447c2413180f2002c0488f8881b33974038c12302f2066403882f9015a02941b4833d091e4fd406c4123967e05e415e815f0afe170c5e4819a80df002c03c806f1f5a3d3c7cc8f8f1f420bac6ba406f80f2077c03c820d00f2002c01780550c2a3e547c68fa501be156c178869f0de21324417877700de0562029cbed2249002e04f800b00a601e40d740e180f207a2005c091001503561b583fb013b05fc43b400b813a002c02980cd00f2185c0f48f5917860a345e6805d03b640941fd80871ca50276005805300f2185c0f4809d1ec5033603c861703d2377c146813080170244066805300f23d2c00584711ea1002e0298079001607a2066c05300f23d1c04e81e88173006400a8c8680d318ec0dc40538122014a021c0210085018e02a80192001014e029806900c502761c48637013902861158185014901a65e181db03c20a343438bcd0fb20fec043908100d203b2043c17903e60af2034c1e1179a4224841940303d5018e029807900c60e24050814880c701e4029800b1786072417481f500c601a4831933e80d3086c6f3400b9786076c0f0828d0d0e2f3496b86e30016135c59887290e820dac36982b10ac240fc32b406380a62f0c0f0812303920ba40fa807900d2021c05c80cd10a61f3c03187e320922a52066d0630c2e385205cd06327c5021e31986870e821b8c14a85af0da6085c10981cd03ce11a2034c053178607840ed81c905d207d41468bcd00f2002c0349063034d01a6831806900c6386c0668e0680d3021c6f4406386aa0e54948400b8d0e4b5c37184d70e520dac3a285af0da60c3c005405380f201a40298a970171014e02980b9005e018c06a861b03a103561aa826f264102e60298079022e01e406f8063005e07f4150835509da09bc40f884d112647bc1da84ab0d8e1b1429884770b62160c3ae8697187221aa031c063179a01c49d5867f07f5018e3a0868b0c662e4403181bc80e32f3419f80d5036650f40dc405380a601c407080b90c363eea05cc0e1043e02e400e82088173088413180b90c3639b205cc0df00ba05b411081790c3602e4680416d804200541d740e180f23e0c7bf80e1003a3df2070c0df044201e402e82631cb605e405c8cf1004207b410182e70efa21dc0088d6c817307843f893f480e3014c03880b8819b00bc21d805d04062074418816d076102e605c8a9703ee037c01780e1019a007412d40cd8442037c03c843b00ba4114131910d05823a046c981e10d4502e603c811700f200740fc80df23160b9c03c8175167e154c06680b880e301c402940e1803201541d740b9805e01e415e8b3f02f2056c2a98d6f00aa0754101884d282a12ac0ee8cf280e302e407081f7044201c412d904525e901c601780df04b601c421d805d1056065c1ce83ee81c302e403c80e1022f46347ca40e180f207e406f868b00f2462c173817502f2003c15e88770c1607ac5c880e1022e1b3c08a41758442096421d904502e9014e11e80528437016410d423d80f2052631b857d20722f547cb846f0ba617ac0a4421b9efe086c7c3421f8c363f1a043c5371bde37ac0438df28413186c7da405380f20974029806980d23f047c240698c3618547c0405380d2080410486171fc2037c176839700a508267d38d0d1f4101a602e802f0402186c30a843d043e3e7c03482030fc220ac3c9827a83ab1e04827805525a5071e21293b48383082431d83fb02f621da0d3ce011c12418470541a38d0e137c5fa920e83330d9414380d483074a0c44b924a82cb009c0108c9a8247009c09141598ab64052091c02f0245055e26f920f178609fc146862703821ad209dc1b903b64412098c1bd037607d40e4906282130dbc0b24107871a09a207fc5fd055503962fb81c681ab2f3455640d180b20b2a05dc599012f00742bf4057802e04ea014c02300ad000e0018dbb0052025c6dc8b7b0531025e0018109000603546da80090176007411e86330052025c0c140bb8052000c6e180d51b6a00246d7827f01a236dc05d84211b82041c2838db10542037c8b740d18052483c1df827f0806000c6e180d51b6a0a9c2ad90151056400c94780d11b81035606a8003021103565e2802982b2000e001809f005222ea01ec5eb01fd00a604f8029000603547644003800600a40488e948007024401480031d9a007416440038052024401e80031d4e037c7698bcf17a61a4410f92ef05e241543f388312062039400e8ec681cb037c2ad92f9202a44045b5843f086e162c294839b10d503565e2803d831a1c4c0ab8029813e) (q (ReplayFast.packedGroup 6 0x500a058c6e90716183c1c386d507aa4a1428e85430a7a200a04cc38b0c1e0e1c04c81bb0daa0f5428e890f1131026617082e32529019e1c583870a420adc04c80fd01320e2c15b838528560e2c1c38521070a019a04cc38520960e2c15b83870a4202c404c8f5f1da20a7c05b8a0e81630e2c1c284a480570e2c1c283870206148415b80b102120434252802b070a0e1c1c480dd01323d7c7688fcd1f0e3edc14f801b186d02661c284ef141e0a7c04c410d870a412a084c38b02060adc1c38521070a03f4084806780ce50c47154067870a13b450782a100cd04261c58385285503f61c58385070e0aa450784f509e2156205bc38b070a02dc3ed8385070e13bc07e40b7870a31a2058c19901620bdc04e40b183320114086838b016202f404486f5070e040c2908385071200c408b80a9016e092c0da815f041e193452d816102120c840918491092648dc34887fd0242252c4a283ad127d045e0cc811702a712240d2411783320e141c383890246045c94584290349048e1c2838906e2296c0848428822f19340cc810d017a022437a8103056e0e14305838900620dac114825304ae19a40ad812302e60a3c38386910ffa0484499892d037e24e2086c0bd23e9040e1c583850c1e0e1c0868103000602f4052817f0566040408b874102a5045e15980bd022d040e0868045020602f4052817f0566045e0e281c9017a0acc0e280ce8207040c159815b27cd040e022838b0c1e0e1c55b811703960dac0648103038b07140b1823e838b0e2c30783890389072e1c5860f071205840a28147062602142cc81c58afe4e3c2e186d6822f0e2c3078387156e0114086838906ca010c1a186d30dae150481f80ce821b0e2c08680b1008a044e1c28387022e044a086c10d0332044e97d81c5002308c40088005845a462400240118716183c1c383450e9e0d2c0088112821b0e141c3810d022f054c1c58389045208ac08b836b039305842119292821b0e2c3078387008a02dc0048741045208ac1b583fb056605840808144816f02f410b838707123a9c7638e2b00ba0a7c84382e7016e1f9c08681ee816f0e1c1c58ec9206202dc8fa41bb85aa0b4c94a41b386364a4a0d7c345068e02920d5c38b070e0e2411987ad13a9068e808826482e70e141c4814b24f2166493f415982e605642ab800302af068c0ab41a780de033a0cdc13d000505660ac8dce8333002c0228002832f09548f0417b85b60b7c0dd417785a24d8a068c0bd02f246b4068870d08a605d6139863882e7073c6e7416d80f233ea0b2c00b1d6e01147c4411d8262017406f80018002047208fc279023d00061cb839f0001054e00e80bd02a606948fa815f200e029494585d3279d057e12580bd045e0d941a5820f014e46ac945927e82b318546e9414f8c323c720a4c42506d904c608f861f00162ad408f4123a00e0694925845321b5047e091800b023d048e03c8142823f01e4752411784e603442bf4113868a498a07dc7450b5d03861de863b00d206f40ed828881b318ec0ec822e8067138c0194063a006018c15c942881a302f423290fe819b00bc08f40b9805e044a043c33f00eb0dac31d81d880e30bc4036cc47236e2fca031c02f20063fec0d5928c8017027c0054053887a11047c1404386a205340a2875102e5004636b814d0dce40fa005c01d0022018c1748bcd0c76002c1468b4b00de01e40ad924b019e420c26e857f02f6170c01e88770bfe435a008c04300f206bc031804300da0174029801105d207d4178861717860724831828d169602e46c4828d16962f3417481f500ba07c43f3878d081240440398075086a02bc0a79083235a3822008c2e903ea2f0c0e4828d00f2002c8318deb1ae22d2c67a8011164a0362029c00b008601b40318bc303920ba40fa80791f3a36347b7805d20c600647078b251cfa002c038404380da018c14682e903ea010c04380530c2e35a45a58079043a156c02e8bcd001610241f88b1d10520b9c3c58075029e420c09180cc80a7018c1468b4b00f20ba40fa806d0086021c5e181c920c62f3412980531bb1021e2ad805d0d2201e417880df163a07c444587e70fca0a84418903111524bc45b591010dfe11d42db84b50b160e6429492d7187e21aa021c00b00f2010c1338f528087002c031828d169601e410a8bc3039201b417481f520c6017406f81fb01a20384010804317e634bc0438d3c81c332940388cb88087102406f82e903ea0174010804317e6003441982e70f160fc403a8553029e052a068c0df001601e410a805d1bea33ec731802117e6021e173812280db018c17481f5001601b46c18f611fa2015417881f10fc23fec5e181c9051a002c5a58d050042214c0e58fce80db018c5e181c905d207d4146800b00f22f345a5806d0492038483180871ace33946ee805501223d541e0871500e2393a043c24903ea0bc406f80d104a6014e14e808700a50346068816517e503861468b4b00f2002c17481f526d201b66b78f471f2633cc02a82f101be00840088bf280c7018c54b806c80c701b407080fb00c6186c54680df05e201742ad806f001608dc30b82071c2639fc0ad80cf179a003c0bc82bd108e09ac553882d04ed03ee12d806c81c301b4005861b1565033e0ad92b322d501be143820b037901b603c811700da033c031855b00ba) (ReplayFast.packedGroup 6 0x16a025c01b00ca04bc29f804a80cb308c002800b071605641c3860b0712146c2e1814d008e084c02dc06713aa23840458970809f02f40c281af0236016c2a181148037006c05e804f0142001431d8075036606f2027c01b017a001402780a5030a0132027c389070e006c024928b017a0014051804f035e046c1bf81e123e1013e06c8004809302f40029007014e0d2c026401b870e0e2400d8233000a08c4005815900ce275435b80f1034200c40f08069132e0ac411c81d314120ab43eb401b800a006c024804d83c201a2024c60f070e182c1c482b10e9e034c36b401b800a4bec03a834b0035011e00292fb010d009e1c383891df63be421e8f010446275200dc2b127e90016305801b000a009c04480490cde199c128822d17020d2c9fa80050092011c01380890c16006c337866704a208b419f80108093009c044804700361d3c3a0874d00920324026804f06d6020c15980648107049c0264065980a072a027c38b0c1e0e1c09681390dd20b5416b404d8036011c3a687410e9e009c044838b071201941b782f9009a0abc602827d02990136023801b0e821d3c032836f05f21ba4026804f009203243a6860f0daa25341078163029616640424065809a013c02480c90036011c3a6874f06d60a2c0b3882701d6425c2368084809b012406480cb0036011c3a78385071207941b5804d0bea10a40b3882706e60212026c04700361d3c02480c903ca019402682b280cb011c00d874f009203243a6860b000a019433586230c1e1b544ac804d816e0dcca0140498036182c00280650cd601340418048809b006c305800500ca19ac023874f070a0e2495880b1009a0dac92f867d085205ac2cf807f06e603ba041c01b0c160014032866b008e1d342a6867f22f6125c1b6846d0b4e01fc107831901dd019600d80470e9a1d3c0138089045a093412580c50192013403f80830a9a12449f64027800a009c0ac80bd235a006c0029007045602f405380470716183c1c38099056604043a08112808f001400d864d004e0e2c1c2838700be00c40328089017a401c02394230a420adc2028a5f141e239c23d80b50f2a428c0618a890cc2458454040c3866a1cfc1518168808f011c032409b8692026c08d812f1629026e1a78349022901960618065000a006c3058127018a19ac33f809b069e0d249fa409b824e0e2c1c3809b009e0f9c58a8119056a0b44a01409b87160e1c0f2809b06d62c540b386da8093012c3128048818b0d3411680c92705030e03280270716056400283870a4210146028a5f12f2025404689db11ce0d34064822c80cb001400d860b0cde199c128822d067e0d2c43b4005800a01940d6802a81670e2c1c38521080a239c507823b01660cc4113879480cb01940d2840323ea07d40ad8435004e0e141c4817305ce068a032c00500360e1c305838902b600ac0408b3d00c902c602682df009500ae0ad838707124a042e2802b019644c2015c387010202943df400580360e141c480a3000a119422981a5005610a2002c0a315c20012051c38707120d2c0d680a30ba646244588468805717d40ba401b804e00ac0939423003602f403d80b1086a029c1a5822f049647d2058c0b1004e00ac0939423003601ec05e80890266017c01880a711c20d2c11782b3046a093450480b3132e0afc98187988163009c01581272846006c09a80b108f20692058c02b024e009ca11801b00f64fe4940407b817a0e1c1c49007014a174c030c15308cd006e1c3838900060564119823100a6006c03381ab13aa018403d807d84463c7a030cad71e4d00ae013802b017a0182033c0671e32110478f4067888610f479340618006187c029c231070e0e241198159070a3c2c29b805313a900ae024806100960f940158067070a0e2486d40678092012c307927507ca189c3568c1300c100ae015806705b20f9c0274067805603b42a280f2805700ac1c5838505ba1bb40c3402b83ca0ddc02480cb0505009e0338027017a00ac8f081790216034409393f5283a4a52033c027008e00aa02dc38b070e029c08d85cb0a35011e05e838b070e049c94a8aff013614fc8b2851b270a029a013c00300ce009c023838b01be0e140aa404783320e141c4804700b60e1403e402780ce0e2c0cc8003070a0e1c1c48027008e02c47af8f6d1ea23d9c0628f7a81630e141c4805b95de0e2c1c283870c3e3d147a989891e91011e1c28170804f000c30f806703320e2c1c283870162009c6f98deb1bce37d4276811e804f02c40338003070a009c02d8047028102c60158067024e0e141c383891f223df407b82a109da056c599409b969e4dd45e440678056183c033836506ce0ac404d828f27ea0d3c970409b80ce0d940cc809b0186313a04dc06700560ac41c583850c1e049c07680e9265a490a033c02b00ce026c033802b01ba0dac18c80b081bb00ac157812d0232138c001819907160e141c38389028605440aa811101f22c3c0c940b78c1e026c058836b055e1ba414280f307aa0b94236924e8163049c1c2838906de0a2c0b3927500fe021406590da8137049c413836b055e1ba46134067816e026c064806703c602c402640b7870a0632058c3850712097c041807f092e169c2144067870a0e2411680c904960934026808300fe169c849402b8056019c05882d105aa))) (q (ReplayFast.packedGroup 6 0x167c002836d030205f406b83772101009e013803d0336009c8b582f705ea056c0a38011009e493c04f805f000a04fc8e7817900a2003c1b6836b0d822abc30785270db6151415d813705b24cb42028a7d137a252c4ce891b147a1624185803e804f45ac17b82f502b6051c008804f249e0664002813f239e05e4028836d06d61b0416385450a8e0b643174011807a42440ad80270056004418982f9058a01e4015815b004e07d400882e706260be40cc80410806007c58e8553277617ac01d84288083009c01e815b0056004418980468077009c01e815b0056004418982f903320b9c0fa85ef2776154c2be801f163a100c023402b807a009c001809f02b6001401d817d00820c4c015916b24fa01e400e804d0afd010601e8739007a0014024803b02fa009c0ad828f06d64e44020804301ca0522021c17d0cda00f4001804306da166402680ce808700f400185f7008601360cc813c8087027c0214049807605f4002802702b6492ca0182c724fa04a41b6836b0082094c12b863e808715fc067403b90ee0c4c01e8739004e21dc18982f90332056c0a3857d003e154c173836b04aa23d2013c027063200ec0bc817706d606d40cb403b80f2056c0218147000a21dc0eb85690afa027c013803b000a17f40608765010213842448285036a02aa021c005004e42cc18c809102b6060402485f50bee0144021804115be0dac1f4917e8093060404f8005004e42cc048815b0092010c1b681c70182138404086a921b2014a024c01d004e17f401d403f807e445a01dc03d24ee01e40244027800a00f40ad802721060ddc1b7820e804f492c01384dd058e500c0ad82bd02f204a418982f9028e0fec09f804101fe0db2013c03b02f2009a01dc005007a056c01d403d82b600f402c814702fe013431d828102f6500a026c05922d6056c01e814702fe00140bc81d705ea01e404f924f239e0ba4028836b0502013202cc03d00b617242e2887700b206f45b98aa680b3016c2e4887705ce170c2ba85ed0aa6007401e80050016027c0ad81f504160be41b393e721ae007c3b29083096a09c4146802524261f9480e88a900b240cc034826c80b7002c037805b0b2e492c860828d00cd016e037924f007a016c05f8061003a027c2bf836d058e0a041fd809d0c7501be01e805b017e0074002809f0b3206742bf806f16e6035202dc061003a00140ad80810b32016c2144061807a001404f815b0bee17f40e380c1010203fc244876500c21384a0190891785019e033802480d3036c71f40678c360892030c15b00fe00f4140863b02fe070c055403d813e056c01e806100fe020410580cf00ce16642f7841f0afd019e0ad8061010200f403f820b019e166403c801d0851018600e8061007a069c2cc849500cb01e42144061807a027c92780410416033c00280d70bee17bc04b403d800a01e40ad803d00c217d42fe876700ca4eec2be842880c300f4030806580ca070409d406582520a04a01406180f2027c0ad87652776165c270828d1786500c16f9082807b01e40ad8575028e174c5ea803c80b7056c02d8adf06da4a0c095818280b71094a0f808080b33bfc9358f0680a7124c31840518bea167c3b2403b859a00ea027d1f5092a493a026d24b203e500a024c4290081011e020820e808700143b2404182b6020412a924e8057059c8da91f301dd009e007815b04d64a02012c0790311007e00f802480373c941238f2502ae006a012cf290c2a3c9200fc01f04ea3a5a00fc157049d006e30a8f28800b001400740118296062c0a24005800a007c002800b07160e1c30583890036009c0088521080a00ac0ac8025180a0d2c02082330ba6016a020c3870c160e2452f866f00cd0096002800b071600ac0ac8387003600442028521004e01444bc802514be025404689db11ce011c1a28a0f01ea246c02081b900ee0512012c00500560e1c1c4802508d230640659162804b0e1c015838b003600442908005001610144bc8159004e01442e2814d008e0cf44ed8a0f011603d4473891b275201045e180248057009c015834b067e01240328387004e00ac115804907120182015c0bd004e06bc044838700360e2c002800b00221014290805f0062276c059864d00f500460138011017a00ac0bf80a48057004405e8027035e00143078387071208ac1a680490dae0784945837f23e1004600d802b008e0042015c38b004e0e240158745069e0d0c1a48042805700140058027009a0e240ac8059003601441c3802b00a6019c0d5902500f900ae3058387071219bc334848d08d22cf4015404d8c1e182c026874f0cde013c2e985cb0b8a1fa436b404d82b20e1c1c482330099013e0ac83870c160e24027823300b72b3c234404f870e182c1c4866f009b019c4ea404b8c2e3c72013c04d0009006e002804d003600140058031064e013c013834b068e0d3c5a7815901e20e2c1c3860b0712308c08791650cde149c2a0806714ce29b450489150d762112013c01b07160e1c04d805b00960014005801b009e4fd41c4815900b20d9407883870c162b8c19e866f00a6019c0d5802713aa25c45368a2301be01f4049800105dd016e00d804f18462f22025c0050016006c0278159070e182c1c4804b02360d141a4833d00b608cc334848d08d201962e2814c80b70e1c30583890cde) (q (ReplayFast.packedGroup 5 0x3e00380010006005c06f82cf04c206a4585400d805e00f2005c0070006000400b81ff01be0492004c003008a0002003c13100070104000c0790006006c000804f0002000c0058f0f000e00440d8800b0c2a014a003c00300160004033809f00163c3406f805d1e1e0244009800701c200340ac80e31862002478b400d813e03840058f0d01be0014667802300561dfc0368f17109a0b9c0bf814d0aa612ac004c4e309da03ec78a4007813e002c78680df000e355c1028f2f00ba1df4006901b0fce1e2c01d40078016008c9978cce8003000c005861b004a185c00e801f0012003c79c8eff013e002c79580df0122004c003809f1e5601740c7802307823ccc0008b17033e3cda007c00b05d207d400782f11dfd003e04f8f2b0ab600fc58e40098016186c0128617002a001e005932f19ad000e2b3809f1176001c001802c800f00741208003801e01740018007007a04c406f802f006e2c5a003c13101be024494c80128007003c004800309c6469400984ef000e0064026800502de34c2003c0030012138c8d28013005e003c08e86171dd6002400784e30262000c8d28013005e037c02e86170ede13bc0038e31004e331a007c3eb000e32fc0028d43001e3af4108842d081e29844da4007806a0174010813101be00c4026877f10661dcc01c861700863bb40038012807301747628ebd05e20a6a01ac13101be008402e8031009a1dbc0048633031a1a1c01c801300863af401a806b0281010e09880df00421dbc001902500a10026004803d8122004a019c09f02a9009e09392bf17be0a4436680328027009c02b80270086012403c80470026012c098807900b2037c01e819505e2118c30f87e705260a446789031019a031c5a74059813e1552009c079004e057404f805900920114098805d0c3e3dfc9a980df000a004c05c82ce80b3009c02bc14f1d29012e03c8027020a3512013c00b00963c240138f1c8093012400e801e809301e400e800b0091014e0f08bc30049006e00e801a80a3185c0318e30809f04c477b404d802206da024c1911d8d011e30f8164808701e40ae404180f204f201fc011020d006e005801a807b015c0984029805204c201dc43500e607bc057808f042e02a40ac402b81be01c2013c61502ae0092008c02724960044927803d02b600ac0a3804f0b3e0db42b98064804f00f40138011009e493c8fa809f02b600ec2cc860106da172443b90c906d2070c00280ad01ad00f604f80270022493c2f682c7017600ee013916b0622033a013c0790022493c013857d009e039a013c09102b6051c0158079004d00ae008804f249e47d49259403058e) (ReplayFast.packedGroup 2 0x800300f200ca001c00d00060014000861f0c32002402a80068013000430c861f0012001e03c8d728007004400180070002037c178829300f20b0a001c00300790026007800a8007000430f8001000600240b6802900aa0a5a006c00d0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43398 : (runProg 6 (evenMask 217) (s43398,get4 s43398 0) p43398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h69 h74 h77 h83 h85 h89 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s43398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1102 21),Z4470,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1923 u69 69),(R Z6433 u83 83),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u112 Z2483 112),Z7145,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3828,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1347 74),Z4680,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2045 48),Z6721,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2885 116),(R Z7390 u118 118),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z529,Z4064,Z529,Z529⟩,⟨(R u32 Z1522 32),Z5529,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2223,Z6853,Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7584 u83 83) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4246,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1657 96),(R Z6084 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2348,Z7007,Z2348,Z2348⟩,⟨Z3328,(R Z7736 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1161 21),Z4522,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1957,(R Z6525 u89 89),Z1957,Z1957⟩,⟨(R u116 Z2671 116),Z7171,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z336,Z3864,Z336,Z336⟩,⟨Z1375,Z4730,Z1375,Z1375⟩,⟨Z2084,Z6745,Z2084,Z2084⟩,⟨Z2965,(R Z7499 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R Z588 u10 10),Z4110,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1560 96),Z5606,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2239,(R Z6888 u83 83),Z2239,Z2239⟩,⟨Z3181,(R Z7603 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z883,Z4298,Z883,Z883⟩,⟨Z1749,Z6159,Z1749,Z1749⟩,⟨(R u112 Z2386 112),(R Z7057 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,(R Z7760 u118 118),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z184,Z3684,Z184,Z184⟩,⟨(R u32 Z1215 32),Z4574,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z6564,Z1993,Z1993⟩,⟨Z2749,(R (R Z7327 u83 83) u118 118),Z2749,Z2749⟩⟩,⟨⟨Z383,Z3884,Z383,Z383⟩,⟨(R u32 Z1419 32),Z4957,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),Z6797,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7528,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z654 77),Z4154,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1601 96),Z5733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2274 112),(R Z6948 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3248,(R Z7630 u83 83),Z3248,Z3248⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4354,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1822,(R Z6352 u83 83),Z1822,Z1822⟩,⟨(R u48 Z2411 48),Z7093,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,(R Z7788 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z249,Z3756,Z249,Z249⟩,⟨Z1255,Z4630,Z1255,Z1255⟩,⟨Z2021,Z6644,Z2021,Z2021⟩,⟨Z2822,Z7360,Z2822,Z2822⟩⟩,⟨⟨(R u74 Z497 74),Z4020,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1457 96),Z5235,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,(R Z6829 u89 89),Z2183,Z2183⟩,⟨(R Z3078 u52 52),Z7549,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u77 Z705 77),Z4206,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1639 32),Z5846,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2327,(R Z6969 u83 83),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7705 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u116 Z1031 116),Z4410,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1859,(R Z6384 u118 118),Z1859,Z1859⟩,⟨(R u48 Z2464 48),(R Z7124 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3519,(R Z7824 u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,Z4484,Z1133,Z1133⟩,⟨Z1931,(R Z6444 u83 83),Z1931,Z1931⟩,⟨(R u113 Z2515 113),(R Z7153 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3832,Z300,Z300⟩,⟨Z1351,Z4692,Z1351,Z1351⟩,⟨(R u112 Z2058 112),(R Z6726 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),Z7394,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,Z4074,Z536,Z536⟩,⟨(R u32 Z1532 32),Z5540,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,Z6859,Z2227,Z2227⟩,⟨Z3141,(R Z7588 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z769,Z4260,Z769,Z769⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6115,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),(R Z7017 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,Z7740,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,Z4534,Z1184,Z1184⟩,⟨(R Z1971 u118 118),Z6536,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7310,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3870,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1380,Z4742,Z1380,Z1380⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6766 u83 83),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2988,(R Z7514 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z594 74),Z4124,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1573 32),Z5678,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),Z6897,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z7609 u83 83),Z3191,Z3191⟩⟩,⟨⟨(R u50 Z898 50),Z4314,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6254,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2390 112),(R Z7063 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,Z7764,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3703,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z4590,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,(R Z6584 u118 118),Z2004,Z2004⟩,⟨(R u50 Z2753 50),(R Z7331 u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z391,Z3978,Z391,Z391⟩,⟨(R u32 Z1426 32),Z5055,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z6802,Z2168,Z2168⟩,⟨Z3031,Z7532,Z3031,Z3031⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4166,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1605 96),Z5800,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2281 112),Z6952,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3252,(R Z7690 u89 89),Z3252,Z3252⟩⟩,⟨⟨Z989,Z4370,Z989,Z989⟩,⟨(R Z1844 u52 52),Z6362,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2431 112),(R Z7098 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3467,Z7792,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z261,Z3761,Z261,Z261⟩,⟨(R (R Z1276 u17 17) u57 57),Z4642,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2025,(R Z6678 u118 118),Z2025,Z2025⟩,⟨(R Z2835 u115 115),(R Z7365 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4030,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u21 Z1471 21),Z5441,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2199,(R (R Z6834 u89 89) u118 118),Z2199,Z2199⟩,⟨(R u116 Z3087 116),(R Z7558 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u74 Z715 74),Z4216,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1645 96),Z6020,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u77 Z2331 77),(R (R Z6987 u89 89) u118 118),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7713 u89 89) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1044 21),Z4426,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1866,Z6393,Z1866,Z1866⟩,⟨(R u48 Z2471 48),Z7129,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3525,Z7832,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4494,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1937,(R Z6502 u89 89),Z1937,Z1937⟩,⟨(R u113 Z2519 113),(R Z7163 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z314,Z3856,Z314,Z314⟩,⟨Z1360,Z4706,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z6732,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R (R Z7490 u83 83) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,⟨(R u96 Z1546 96),Z5564,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2231,(R Z6876 u118 118),Z2231,Z2231⟩,⟨Z3154,(R Z7593 u83 83),Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4274,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u50 Z1724 50),Z6130,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2362 48),(R Z7028 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,Z7746,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨(R (R Z1197 u83 83) u85 85),Z4550,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z1975 u118 118),Z6544,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7315 u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨Z1405,Z4775,Z1405,Z1405⟩,⟨(R Z2134 u73 73),(R Z6774 u118 118),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2996 u114 114),(R Z7519 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z601,Z4134,Z601,Z601⟩,⟨(R u32 Z1577 32),Z5700,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2253 48),Z6918,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3210 u118 118),(R Z7616 u83 83),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u50 Z903 50),Z4330,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6274 u118 118),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2403 48),(R Z7084 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,Z7769,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3708,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1236 96),Z4606,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,(R Z6612 u118 118),Z2010,Z2010⟩,⟨Z2796,(R Z7346 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z400,Z3990,Z400,Z400⟩,⟨(R u96 Z1440 96),Z5100,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2172 74),(R Z6809 u83 83),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3046 u115 115),Z7537,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4178,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨Z1624,Z5815,Z1624,Z1624⟩,⟨Z2292,Z6957,Z2292,Z2292⟩,⟨Z3256,(R Z7695 u89 89),Z3256,Z3256⟩⟩,⟨⟨(R Z1011 u52 52),Z4386,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1848,Z6366,Z1848,Z1848⟩,⟨(R u112 Z2435 112),(R Z7103 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3503,Z7802,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3820,Z267,Z267⟩,⟨Z1307,Z4654,Z1307,Z1307⟩,⟨Z2029,Z6692,Z2029,Z2029⟩,⟨Z2840,Z7369,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,⟨(R u21 Z1484 21),Z5476,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2205,Z6839,Z2205,Z2205⟩,⟨(R u116 Z3098 116),Z7562,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z746 u13 13),Z4224,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1649 96),Z6046,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2335,Z6994,Z2335,Z2335⟩,⟨Z3320,(R (R Z7724 u89 89) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4442,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6409 u83 83),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2475 112),Z7134,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3559,(R Z7847 u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1149 21),Z4510,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1946,(R (R Z6516 u89 89) u118 118),Z1946,Z1946⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7167,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z323,Z3860,Z323,Z323⟩,⟨Z1369,Z4718,Z1369,Z1369⟩,⟨(R u112 Z2074 112),Z6739,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2961 50),(R Z7494 u83 83),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4098,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5579,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2235,Z6880,Z2235,Z2235⟩,⟨Z3158,(R Z7597 u83 83),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4286,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u50 Z1729 50),Z6142,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2376 112),Z7034,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,Z7751,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z158,Z158⟩,⟨(R u32 Z1206 32),Z4562,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1988,Z6557,Z1988,Z1988⟩,⟨(R u50 Z2745 50),(R Z7322 u83 83),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z378,Z3880,Z378,Z378⟩,⟨(R (R Z1412 u83 83) u89 89),Z4912,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2141,Z6778,Z2141,Z2141⟩,⟨Z3005,Z7523,Z3005,Z3005⟩⟩,⟨⟨Z611,Z4144,Z611,Z611⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2260 48),Z6929,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3233,(R (R Z7626 u83 83) u118 118),Z3233,Z3233⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4342,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6288,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),Z7088,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R Z7777 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3721,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1244 96),Z4620,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,(R Z6634 u118 118),Z2016,Z2016⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7351 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5176,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,(R Z6814 u83 83),Z2179,Z2179⟩,⟨Z3052,Z7543,Z3052,Z3052⟩⟩,⟨⟨(R Z697 u10 10),Z4194,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1631 32),Z5830,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2306,(R Z6962 u83 83),Z2306,Z2306⟩,⟨Z3262,(R (R Z7700 u89 89) u118 118),Z3262,Z3262⟩⟩,⟨⟨Z1027,Z4398,Z1027,Z1027⟩,⟨(R u116 Z1854 116),Z6371,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2456 48),(R Z7118 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3510,(R Z7811 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z288,Z3824,Z288,Z288⟩,⟨Z1316,Z4670,Z1316,Z1316⟩,⟨(R u48 Z2038 48),Z6712,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2865 u52 52),Z7379,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),Z5480,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2214,Z6844,Z2214,Z2214⟩,⟨Z3109,(R (R Z7579 u83 83) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z761 77),Z4232,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1653 96),Z6061,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u77 Z2339 77),Z7000,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3324,(R Z7730 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u21 Z1098 21),Z4454,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1905,(R Z6420 u83 83),Z1905,Z1905⟩,⟨(R u112 Z2479 112),Z7138,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 Z1104 21),Z4474,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1924,(R Z6436 u83 83),Z1924,Z1924⟩,⟨(R u112 Z2484 112),(R Z7147 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3829,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1348,Z4682,Z1348,Z1348⟩,⟨(R u48 Z2047 48),Z6722,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u118 118),(R Z7391 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,⟨(R u32 Z1523 32),Z5534,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2224,Z6855,Z2224,Z2224⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7585 u83 83) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z766 77),Z4250,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1658 96),Z6096,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),Z7009,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,Z7737,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1164 21),Z4524,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1959,(R Z6528 u89 89),Z1959,Z1959⟩,⟨(R u116 Z2672 116),Z7172,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z346,Z3866,Z346,Z346⟩,⟨Z1376,Z4732,Z1376,Z1376⟩,⟨Z2096,Z6746,Z2096,Z2096⟩,⟨(R u50 Z2966 50),(R Z7500 u83 83),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,⟨(R u96 Z1561 96),Z5624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2240,Z6893,Z2240,Z2240⟩,⟨Z3182,(R Z7604 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z894,Z4302,Z894,Z894⟩,⟨(R Z1759 u114 114),(R Z6242 u83 83),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2387 112),Z7059,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,(R Z7761 u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z185,Z3688,Z185,Z185⟩,⟨(R u32 Z1216 32),Z4578,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z6568,Z1996,Z1996⟩,⟨Z2750,(R Z7328 u83 83),Z2750,Z2750⟩⟩,⟨⟨Z385,Z3885,Z385,Z385⟩,⟨(R u32 Z1420 32),Z4971,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,Z6798,Z2164,Z2164⟩,⟨(R (R Z3021 u51 51) u57 57),Z7529,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z660 77),Z4158,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1602 96),Z5743,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2275 112),Z6949,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3249,(R Z7632 u83 83),Z3249,Z3249⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4358,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1825,(R Z6358 u89 89),Z1825,Z1825⟩,⟨(R u112 Z2428 112),Z7094,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3463,(R Z7789 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z250,Z3758,Z250,Z250⟩,⟨Z1257,Z4634,Z1257,Z1257⟩,⟨Z2022,Z6648,Z2022,Z2022⟩,⟨Z2823,Z7361,Z2823,Z2823⟩⟩,⟨⟨(R u74 Z498 74),Z4022,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1458 96),Z5241,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,(R Z6830 u89 89),Z2189,Z2189⟩,⟨(R u116 Z3080 116),Z7550,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u77 Z706 77),Z4210,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1642 32),Z5864,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2328 77),(R Z6982 u89 89),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7707 u89 89) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u116 Z1034 116),Z4414,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1860 116),Z6388,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2466 48),(R Z7125 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3521,(R Z7826 u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1138,Z4486,Z1138,Z1138⟩,⟨Z1932,(R Z6448 u83 83),Z1932,Z1932⟩,⟨(R u113 Z2516 113),Z7154,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3852,Z308,Z308⟩,⟨(R u74 Z1352 74),Z4694,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2061 112),Z6727,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z7395,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z538,Z4078,Z538,Z538⟩,⟨(R u32 Z1533 32),Z5541,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2228,(R Z6864 u118 118),Z2228,Z2228⟩,⟨Z3147,(R Z7589 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z775,Z4262,Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6120 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z7020,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,Z7741,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1194,Z4538,Z1194,Z1194⟩,⟨Z1972,Z6538,Z1972,Z1972⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7311,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3873,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1383,Z4743,Z1383,Z1383⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6768 u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2991,(R Z7515 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z595 74),Z4126,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1574 32),Z5681,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2247 48),Z6898,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3205 u118 118),(R (R Z7613 u83 83) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u50 Z899 50),Z4318,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1765,Z6259,Z1765,Z1765⟩,⟨Z2399,Z7064,Z2399,Z2399⟩,⟨Z3434,Z7766,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3704,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z4594,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2006,Z6588,Z2006,Z2006⟩,⟨Z2754,(R Z7343 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z392,Z3982,Z392,Z392⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2169 74),Z6804,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3032,(R Z7534 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4168,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1606 96),Z5801,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2285 112),(R Z6954 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3253,(R (R Z7692 u89 89) u118 118),Z3253,Z3253⟩⟩,⟨⟨Z990,Z4374,Z990,Z990⟩,⟨Z1845,Z6363,Z1845,Z1845⟩,⟨(R u112 Z2432 112),(R Z7099 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3495,Z7795,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z262,Z3762,Z262,Z262⟩,⟨(R (R Z1278 u17 17) u57 57),Z4646,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2026,(R Z6680 u118 118),Z2026,Z2026⟩,⟨(R Z2836 u115 115),Z7366,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4034,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1473,Z5455,Z1473,Z1473⟩,⟨Z2200,(R Z6835 u89 89),Z2200,Z2200⟩,⟨(R u116 Z3092 116),(R Z7559 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z717,Z4218,Z717,Z717⟩,⟨(R u96 Z1646 96),Z6028,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2332,(R Z6990 u89 89),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7714 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1056 21),Z4430,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1871,Z6398,Z1871,Z1871⟩,⟨(R u112 Z2472 112),Z7130,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3536,(R Z7843 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4498,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1942,(R Z6504 u89 89),Z1942,Z1942⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7164 u118 118),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z317,Z3857,Z317,Z317⟩,⟨Z1362,Z4710,Z1362,Z1362⟩,⟨(R u112 Z2070 112),Z6734,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R Z7491 u83 83),Z2958,Z2958⟩⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,⟨(R u96 Z1547 96),Z5565,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,(R Z6877 u118 118),Z2232,Z2232⟩,⟨Z3155,(R Z7594 u83 83),Z3155,Z3155⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4278,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1725,Z6131,Z1725,Z1725⟩,⟨(R u48 Z2363 48),(R Z7029 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3388,Z7747,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z149,Z3670,Z149,Z149⟩,⟨(R (R Z1200 u83 83) u85 85),Z4554,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z1976 u118 118),(R Z6550 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2718 113),Z7316,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z374,Z3877,Z374,Z374⟩,⟨(R (R Z1407 u83 83) u89 89),Z4799,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2135 u73 73),Z6775,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z2997 u114 114),(R Z7520 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 Z605 74),Z4136,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1578 32),Z5720,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2254 48),Z6922,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,(R (R Z7623 u83 83) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z904 u17 17),Z4334,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6282,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2404 48),Z7085,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3451,(R Z7771 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3710,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z4610,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2013,Z6616,Z2013,Z2013⟩,⟨Z2797,(R (R Z7348 u89 89) u118 118),Z2797,Z2797⟩⟩,⟨⟨Z401,Z3994,Z401,Z401⟩,⟨(R u96 Z1444 96),Z5158,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2176,(R Z6810 u83 83),Z2176,Z2176⟩,⟨(R Z3047 u115 115),Z7538,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4182,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1627 32),Z5816,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,Z6958,Z2295,Z2295⟩,⟨Z3258,(R Z7696 u89 89),Z3258,Z3258⟩⟩,⟨⟨(R Z1012 u52 52),Z4390,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u116 Z1850 116),Z6367,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2436 112),(R Z7104 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3505,(R Z7808 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z270,Z3821,Z270,Z270⟩,⟨Z1309,Z4658,Z1309,Z1309⟩,⟨Z2030,Z6703,Z2030,Z2030⟩,⟨(R Z2861 u52 52),(R Z7372 u118 118),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z517,Z4046,Z517,Z517⟩,⟨(R Z1489 u13 13),Z5477,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2206,Z6840,Z2206,Z2206⟩,⟨Z3101,Z7564,Z3101,Z3101⟩⟩,⟨⟨(R Z747 u13 13),Z4226,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1650 96),Z6048,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u77 Z2336 77),(R Z6996 u118 118),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3321,(R (R Z7725 u89 89) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4446,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6410 u83 83),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2476 112),Z7135,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3560,Z7852,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1151 21),Z4512,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1950,(R Z6520 u89 89),Z1950,Z1950⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7168,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z326,Z3861,Z326,Z326⟩,⟨Z1371,Z4720,Z1371,Z1371⟩,⟨(R u112 Z2076 112),Z6740,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R (R Z7496 u83 83) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4100,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,Z6881,Z2236,Z2236⟩,⟨Z3163,(R Z7598 u83 83),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4290,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1730,Z6153,Z1730,Z1730⟩,⟨(R u112 Z2377 112),Z7035,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,Z7752,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,⟨(R u32 Z1209 32),Z4566,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1989,Z6558,Z1989,Z1989⟩,⟨(R u50 Z2746 50),(R Z7323 u83 83),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z379,Z3881,Z379,Z379⟩,⟨Z1413,Z4923,Z1413,Z1413⟩,⟨Z2144,(R Z6793 u83 83),Z2144,Z2144⟩,⟨Z3006,Z7524,Z3006,Z3006⟩⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,⟨(R u32 Z1582 32),Z5728,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2261 48),Z6930,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R Z7627 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4346,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6349 u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),(R Z7090 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,Z7779,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1245 96),Z4622,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,(R Z6636 u118 118),Z2018,Z2018⟩,⟨(R (R Z2813 u51 51) u53 53),Z7353,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z420 1),Z4010,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1451 96),Z5181,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),(R Z6815 u83 83),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3073 u52 52),Z7544,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z4196,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u32 Z1632 32),Z5831,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2312,(R Z6963 u83 83),Z2312,Z2312⟩,⟨Z3264,(R Z7701 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u116 Z1028 116),Z4400,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1856 116),Z6374,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2458 48),(R Z7119 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3512,Z7813,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z289,Z3825,Z289,Z289⟩,⟨Z1329,Z4674,Z1329,Z1329⟩,⟨(R u48 Z2039 48),Z6717,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2866 u52 52),Z7381,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z524,Z4056,Z524,Z524⟩,⟨Z1519,Z5524,Z1519,Z1519⟩,⟨Z2217,Z6847,Z2217,Z2217⟩,⟨Z3115,(R (R Z7580 u83 83) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z762 77),Z4234,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1654 96),Z6062,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u77 Z2340 77),(R Z7004 u118 118),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3325,(R Z7732 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u21 Z1099 21),Z4458,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1911,(R Z6422 u83 83),Z1911,Z1911⟩,⟨(R u112 Z2480 112),(R Z7140 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1105 21),Z4478,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1925,(R Z6440 u83 83),Z1925,Z1925⟩,⟨(R u112 Z2485 112),Z7148,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3830,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1349 74),Z4686,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2048 48),Z6723,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),Z7392,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z533,Z4068,Z533,Z533⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2225,Z6856,Z2225,Z2225⟩,⟨Z3134,(R (R Z7586 u83 83) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z767,Z4254,Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),(R Z7011 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7738,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3658,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z4526,Z1167,Z1167⟩,⟨Z1963,(R Z6532 u89 89),Z1963,Z1963⟩,⟨(R u116 Z2673 116),(R Z7307 u83 83),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3868,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1377,Z4734,Z1377,Z1377⟩,⟨(R (R Z2104 u33 33) u57 57),Z6747,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2984,(R Z7512 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z591 u10 10),Z4118,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1570,Z5658,Z1570,Z1570⟩,⟨Z2241,Z6894,Z2241,Z2241⟩,⟨Z3184,(R (R Z7607 u83 83) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z895,Z4306,Z895,Z895⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6244 u83 83),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2388 112),Z7060,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3428,(R Z7762 u118 118),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z186,Z3699,Z186,Z186⟩,⟨(R u32 Z1218 32),Z4582,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2001,Z6572,Z2001,Z2001⟩,⟨(R u50 Z2751 50),(R Z7329 u83 83),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,⟨(R u32 Z1424 32),Z4979,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2166 74),Z6799,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7530,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4160,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1603 96),Z5745,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2279 112),Z6950,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3250,(R Z7688 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4362,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1840,(R Z6360 u89 89),Z1840,Z1840⟩,⟨(R u112 Z2429 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3464,(R Z7790 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z257,Z3759,Z257,Z257⟩,⟨Z1260,Z4638,Z1260,Z1260⟩,⟨Z2023,Z6652,Z2023,Z2023⟩,⟨Z2833,Z7362,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z501 74),Z4026,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1463,Z5422,Z1463,Z1463⟩,⟨Z2191,(R Z6831 u89 89),Z2191,Z2191⟩,⟨Z3081,Z7551,Z3081,Z3081⟩⟩,⟨⟨(R u77 Z707 77),Z4212,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1643 96),(R Z5987 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2329,(R Z6983 u89 89),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7708 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u116 Z1035 116),Z4418,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1863 116),Z6390,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2467 48),(R Z7126 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3522,Z7827,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3616,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1142 u85 85),Z4490,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1933,(R Z6494 u89 89),Z1933,Z1933⟩,⟨(R u113 Z2517 113),Z7156,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,⟨(R u74 Z1353 74),Z4698,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2064 112),Z6729,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z7396,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,⟨(R u32 Z1534 32),Z5562,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,Z6865,Z2229,Z2229⟩,⟨Z3152,(R Z7590 u83 83),Z3152,Z3152⟩⟩,⟨⟨Z777,Z4266,Z777,Z777⟩,⟨Z1712,(R Z6127 u89 89),Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z7021,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R Z7743 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4542,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1973 u118 118),Z6540,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7312,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3874,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1385,Z4751,Z1385,Z1385⟩,⟨Z2110,Z6770,Z2110,Z2110⟩,⟨(R Z2993 u114 114),(R (R Z7517 u89 89) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,⟨(R u32 Z1575 32),Z5684,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),Z6899,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3207,(R Z7614 u83 83),Z3207,Z3207⟩⟩,⟨⟨(R u50 Z901 50),Z4322,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1770,Z6262,Z1770,Z1770⟩,⟨Z2401,Z7066,Z2401,Z2401⟩,⟨Z3436,Z7767,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3706,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z4598,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,Z6600,Z2007,Z2007⟩,⟨Z2787,(R Z7344 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z395,Z3984,Z395,Z395⟩,⟨(R u32 Z1431 32),Z5064,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,(R (R Z6807 u83 83) u89 89),Z2170,Z2170⟩,⟨Z3035,Z7535,Z3035,Z3035⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4170,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1607 96),Z5809,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2286 112),Z6955,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3254,(R Z7693 u89 89),Z3254,Z3254⟩⟩,⟨⟨Z991,Z4378,Z991,Z991⟩,⟨Z1846,Z6364,Z1846,Z1846⟩,⟨(R u112 Z2433 112),(R Z7100 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3500,Z7796,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z263,Z3763,Z263,Z263⟩,⟨(R (R Z1279 u17 17) u57 57),Z4648,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2027,(R Z6684 u118 118),Z2027,Z2027⟩,⟨(R Z2838 u115 115),Z7367,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4038,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u21 Z1475 21),Z5460,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2203,(R Z6837 u89 89),Z2203,Z2203⟩,⟨(R u116 Z3093 116),(R Z7560 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨(R u96 Z1647 96),Z6038,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2333,Z6992,Z2333,Z2333⟩,⟨Z3317,(R Z7716 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4434,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1873,Z6400,Z1873,Z1873⟩,⟨(R u112 Z2473 112),(R Z7132 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3555,(R Z7844 u118 118),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4502,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1943,(R Z6508 u89 89),Z1943,Z1943⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7165 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z320,Z3858,Z320,Z320⟩,⟨Z1364,Z4714,Z1364,Z1364⟩,⟨(R u112 Z2071 112),(R Z6735 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R Z7492 u83 83),Z2959,Z2959⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4092,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5574,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2233,Z6878,Z2233,Z2233⟩,⟨Z3156,(R Z7595 u83 83),Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4282,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u50 Z1726 50),Z6136,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2364 48),(R Z7030 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R Z7749 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z153,Z3672,Z153,Z153⟩,⟨Z1201,Z4556,Z1201,Z1201⟩,⟨Z1977,(R Z6552 u118 118),Z1977,Z1977⟩,⟨(R u113 Z2719 113),Z7318,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z375,Z3878,Z375,Z375⟩,⟨(R (R Z1408 u83 83) u89 89),Z4804,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2136,Z6776,Z2136,Z2136⟩,⟨(R Z2998 u114 114),(R Z7521 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z606 74),Z4138,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1579 32),Z5721,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2255 48),Z6924,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,(R (R Z7624 u83 83) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z920,Z4336,Z920,Z920⟩,⟨(R (R Z1791 u33 33) u51 51),Z6285,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z7086,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,Z7773,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3716,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1241 96),Z4614,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,Z6624,Z2014,Z2014⟩,⟨Z2807,(R Z7349 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z403,Z3998,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5163,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2177 74),(R Z6811 u83 83),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3049 u115 115),Z7539,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4186,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1629 32),Z5825,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2300,(R (R Z6960 u83 83) u89 89),Z2300,Z2300⟩,⟨Z3260,(R Z7697 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z1014 u52 52),Z4392,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1851,Z6368,Z1851,Z1851⟩,⟨(R u112 Z2437 112),(R Z7105 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3506,(R Z7809 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z272,Z3822,Z272,Z272⟩,⟨Z1312,Z4662,Z1312,Z1312⟩,⟨(R u48 Z2032 48),Z6704,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2862 u52 52),Z7375,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,⟨(R u77 Z1502 77),Z5478,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2209,Z6841,Z2209,Z2209⟩,⟨Z3105,Z7566,Z3105,Z3105⟩⟩,⟨⟨(R Z748 u13 13),Z4228,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1651 96),(R Z6058 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u77 Z2337 77),Z6998,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3322,(R (R Z7726 u89 89) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z1095,Z4448,Z1095,Z1095⟩,⟨Z1899,(R Z6411 u83 83),Z1899,Z1899⟩,⟨(R u112 Z2477 112),Z7136,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1159 21),Z4514,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1951,(R Z6522 u89 89),Z1951,Z1951⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7169,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1373,Z4722,Z1373,Z1373⟩,⟨Z2079,(R Z6743 u118 118),Z2079,Z2079⟩,⟨(R u50 Z2963 50),(R Z7497 u83 83),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,⟨(R u96 Z1558 96),Z5585,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2237,Z6883,Z2237,Z2237⟩,⟨Z3179,(R (R Z7600 u83 83) u118 118),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4292,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u50 Z1731 50),Z6155,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u112 Z2378 112),Z7054,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,Z7753,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z160,Z3682,Z160,Z160⟩,⟨(R u32 Z1210 32),Z4568,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1990,Z6560,Z1990,Z1990⟩,⟨(R u50 Z2747 50),(R Z7324 u83 83),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z380,Z3882,Z380,Z380⟩,⟨(R u32 Z1414 32),Z4924,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2159 u10 10),(R Z6795 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3009,(R Z7526 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u77 Z647 77),Z4150,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1599 96),Z5730,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2269 112),Z6931,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3235,(R Z7628 u83 83),Z3235,Z3235⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4348,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6350 u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2409 48),Z7091,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3458,Z7780,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3735,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1247 96),Z4626,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z6638,Z2019,Z2019⟩,⟨Z2815,Z7355,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z421 1),Z4014,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1452 96),Z5208,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2181 74),(R Z6816 u83 83),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3075,(R Z7547 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4198,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u32 Z1633 32),Z5836,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2318 u13 13),(R (R Z6966 u83 83) u118 118),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7702 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1029,Z4402,Z1029,Z1029⟩,⟨Z1857,Z6376,Z1857,Z1857⟩,⟨(R u48 Z2459 48),(R Z7120 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3514,Z7815,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z293,Z3826,Z293,Z293⟩,⟨(R Z1330 u10 10),Z4676,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2041 48),(R Z6718 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z2872 116),Z7382,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,⟨(R u32 Z1520 32),Z5526,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2218,(R Z6851 u118 118),Z2218,Z2218⟩,⟨Z3121,(R (R Z7581 u83 83) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u77 Z763 77),Z4238,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1655 96),Z6064,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u77 Z2341 77),Z7005,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3326,Z7733,Z3326,Z3326⟩⟩,⟨⟨(R u21 Z1100 21),Z4462,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1920 u69 69),(R Z6424 u83 83),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u112 Z2481 112),Z7141,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,Z4482,Z1114,Z1114⟩,⟨Z1930,(R Z6441 u83 83),Z1930,Z1930⟩,⟨(R u112 Z2487 112),Z7150,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3831,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1350 74),Z4690,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2050 48),Z6724,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),Z7393,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z534,Z4070,Z534,Z534⟩,⟨(R u32 Z1531 32),Z5538,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,(R Z6858 u118 118),Z2226,Z2226⟩,⟨Z3135,(R (R Z7587 u83 83) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z768,Z4258,Z768,Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6114,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),Z7014,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7739,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1173,Z4530,Z1173,Z1173⟩,⟨Z1968,Z6534,Z1968,Z1968⟩,⟨(R u116 Z2674 116),(R Z7309 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3869,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1378,Z4737,Z1378,Z1378⟩,⟨(R (R Z2107 u33 33) u57 57),Z6765,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2985,(R Z7513 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z593 74),Z4122,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1572,Z5661,Z1572,Z1572⟩,⟨Z2242,(R Z6896 u118 118),Z2242,Z2242⟩,⟨Z3190,(R Z7608 u83 83),Z3190,Z3190⟩⟩,⟨⟨(R u50 Z896 50),Z4310,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6252 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2389 112),Z7061,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,Z7763,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3701,Z187,Z187⟩,⟨(R u32 Z1219 32),Z4586,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2002,Z6574,Z2002,Z2002⟩,⟨(R u50 Z2752 50),(R Z7330 u83 83),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z389,Z3974,Z389,Z389⟩,⟨(R u32 Z1425 32),Z4985,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,(R Z6801 u118 118),Z2167,Z2167⟩,⟨(R (R Z3025 u51 51) u57 57),Z7531,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4162,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1604 96),Z5748,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2280 112),Z6951,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3251,(R Z7689 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4366,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1843 u52 52),Z6361,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2430 112),(R Z7097 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3465,Z7791,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z259,Z3760,Z259,Z259⟩,⟨Z1266,Z4640,Z1266,Z1266⟩,⟨Z2024,(R Z6676 u118 118),Z2024,Z2024⟩,⟨(R Z2834 u115 115),Z7363,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u74 Z504 74),Z4028,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1466,Z5432,Z1466,Z1466⟩,⟨Z2197,(R Z6832 u89 89),Z2197,Z2197⟩,⟨(R u116 Z3086 116),(R Z7557 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u74 Z714 74),Z4214,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1644 96),Z6002,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u77 Z2330 77),(R Z6984 u89 89),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7710 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1036 u83 83),Z4422,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u116 Z1864 116),Z6392,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2469 48),Z7128,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3524,Z7828,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3617,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4492,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1934,(R Z6496 u89 89),Z1934,Z1934⟩,⟨(R u113 Z2518 113),Z7157,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z310,Z3855,Z310,Z310⟩,⟨(R Z1355 u89 89),Z4702,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2065 112),Z6730,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2936 113),Z7397,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,⟨(R u32 Z1535 32),Z5563,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2230,(R Z6874 u118 118),Z2230,Z2230⟩,⟨Z3153,(R (R Z7592 u83 83) u118 118),Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4270,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z6129,Z1723,Z1723⟩,⟨(R u48 Z2361 48),(R Z7027 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,Z7745,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4546,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z1974 u118 118),Z6542,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7313,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1396,Z4769,Z1396,Z1396⟩,⟨(R Z2133 u73 73),Z6771,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z2994 u114 114),(R Z7518 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z600,Z4130,Z600,Z600⟩,⟨(R u32 Z1576 32),Z5699,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),Z6900,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3208 u118 118),(R Z7615 u83 83),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u50 Z902 50),Z4326,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6264,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2402 48),(R Z7082 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,Z7768,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3707,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z4602,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,Z6604,Z2009,Z2009⟩,⟨Z2795,(R Z7345 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z398,Z3986,Z398,Z398⟩,⟨(R u32 Z1432 32),Z5098,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2171 74),(R Z6808 u83 83),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3044,Z7536,Z3044,Z3044⟩⟩,⟨⟨Z671,Z4174,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5813,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2287 112),Z6956,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3255,(R Z7694 u89 89),Z3255,Z3255⟩⟩,⟨⟨Z992,Z4382,Z992,Z992⟩,⟨(R u116 Z1847 116),Z6365,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2434 112),(R (R Z7102 u83 83) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,Z7801,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z266,Z3764,Z266,Z266⟩,⟨(R (R Z1280 u17 17) u57 57),Z4650,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2028,(R Z6688 u118 118),Z2028,Z2028⟩,⟨(R Z2839 u115 115),Z7368,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4042,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1477 21),Z5462,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2204,(R Z6838 u89 89),Z2204,Z2204⟩,⟨Z3094,Z7561,Z3094,Z3094⟩⟩,⟨⟨(R Z745 u13 13),Z4222,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1648 96),Z6039,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u77 Z2334 77),Z6993,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3319,(R Z7717 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4438,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6408 u83 83) u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),Z7133,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3557,(R Z7846 u118 118),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,Z4506,Z1148,Z1148⟩,⟨Z1945,(R (R Z6514 u89 89) u118 118),Z1945,Z1945⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7166 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z322,Z3859,Z322,Z322⟩,⟨Z1368,Z4716,Z1368,Z1368⟩,⟨(R u112 Z2073 112),(R Z6737 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2960 50),(R Z7493 u83 83),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4094,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),Z5576,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2234,Z6879,Z2234,Z2234⟩,⟨Z3157,(R Z7596 u83 83),Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4284,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u50 Z1728 50),Z6140,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2375 112),Z7032,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,Z7750,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z155,Z3674,Z155,Z155⟩,⟨(R u32 Z1203 32),Z4558,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1981,Z6556,Z1981,Z1981⟩,⟨(R u113 Z2724 113),(R (R Z7321 u83 83) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z377,Z3879,Z377,Z377⟩,⟨(R (R Z1410 u83 83) u89 89),Z4875,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2138,Z6777,Z2138,Z2138⟩,⟨Z2999,Z7522,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z607 74),Z4142,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1580 32),Z5723,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2259 48),(R Z6927 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3223,(R (R Z7625 u83 83) u118 118),Z3223,Z3223⟩⟩,⟨⟨(R Z931 u114 114),Z4338,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1796,Z6287,Z1796,Z1796⟩,⟨(R u48 Z2406 48),Z7087,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3454,Z7774,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1242 96),Z4618,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2015,Z6628,Z2015,Z2015⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7350 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z4002,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5164,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2178 74),(R (R Z6813 u83 83) u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3051 u115 115),(R Z7541 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z695 u13 13),Z4190,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1630 32),Z5827,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2303,(R Z6961 u83 83),Z2303,Z2303⟩,⟨Z3261,(R Z7698 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R Z1015 u52 52),Z4394,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1852 116),Z6369,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2453,(R Z7106 u83 83),Z2453,Z2453⟩,⟨Z3508,(R Z7810 u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,⟨Z1314,Z4666,Z1314,Z1314⟩,⟨(R u48 Z2035 48),Z6708,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2864,(R Z7378 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,⟨(R u77 Z1508 77),Z5479,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2212,(R Z6843 u118 118),Z2212,Z2212⟩,⟨Z3108,(R (R Z7578 u83 83) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z749,Z4230,Z749,Z749⟩,⟨(R u96 Z1652 96),(R Z6059 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,Z6999,Z2338,Z2338⟩,⟨Z3323,(R Z7728 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u21 Z1096 21),Z4450,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1900,(R Z6412 u83 83),Z1900,Z1900⟩,⟨(R u112 Z2478 112),Z7137,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1160 21),Z4518,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1954,(R Z6524 u89 89),Z1954,Z1954⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7170,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z335,Z3863,Z335,Z335⟩,⟨Z1374,Z4726,Z1374,Z1374⟩,⟨Z2083,Z6744,Z2083,Z2083⟩,⟨(R u50 Z2964 50),(R Z7498 u83 83),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z587 u10 10),Z4106,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1559 96),Z5592,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2238,Z6887,Z2238,Z2238⟩,⟨Z3180,(R Z7601 u83 83),Z3180,Z3180⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4294,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u50 Z1732 50),Z6156,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u112 Z2385 112),(R Z7055 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R Z7759 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z161,Z3683,Z161,Z161⟩,⟨(R u32 Z1212 32),Z4570,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1992,Z6561,Z1992,Z1992⟩,⟨Z2748,(R Z7325 u83 83),Z2748,Z2748⟩⟩,⟨⟨Z382,Z3883,Z382,Z382⟩,⟨(R u32 Z1418 32),Z4929,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2160 u10 10),Z6796,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3018,Z7527,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z648 77),Z4152,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1600 96),Z5731,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2273 112),(R Z6946 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3236,(R Z7629 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z941,Z4350,Z941,Z941⟩,⟨Z1818,(R Z6351 u83 83),Z1818,Z1818⟩,⟨(R u48 Z2410 48),Z7092,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R Z7787 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1250,Z4628,Z1250,Z1250⟩,⟨Z2020,Z6642,Z2020,Z2020⟩,⟨Z2821,(R Z7357 u118 118),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z426 1),Z4018,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1456 96),Z5213,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2182 74),(R Z6817 u83 83),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3077 u52 52),Z7548,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4202,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u32 Z1634 32),Z5845,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2319 u13 13),(R Z6967 u83 83),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7703 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u116 Z1030 116),Z4406,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1858 116),(R Z6382 u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2460 48),(R (R Z7123 u89 89) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3515,Z7817,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3827,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1333 u10 10),Z4678,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2044 48),(R Z6720 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z2873 116),(R Z7389 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,⟨(R u32 Z1521 32),Z5528,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2219,Z6852,Z2219,Z2219⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z7583 u83 83) u89 89) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4242,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1656 96),Z6070,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2342,Z7006,Z2342,Z2342⟩,⟨Z3327,Z7734,Z3327,Z3327⟩⟩,⟨⟨(R u21 Z1101 21),Z4466,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1922 u69 69),(R (R Z6432 u83 83) u118 118),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u112 Z2482 112),Z7143,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43398 ok43398)
