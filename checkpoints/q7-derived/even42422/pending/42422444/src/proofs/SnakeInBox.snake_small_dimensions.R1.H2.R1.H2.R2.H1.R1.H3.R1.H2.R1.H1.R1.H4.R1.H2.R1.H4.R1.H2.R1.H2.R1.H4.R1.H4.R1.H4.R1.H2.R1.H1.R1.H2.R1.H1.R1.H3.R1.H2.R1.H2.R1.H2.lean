import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s19634 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141300800765988) (lf 90117) (lf 90117)) (node (lf 12349513906) (lf 7748542316153569624078) (lf 12349513906) (lf 12349513906)) (lf 6376087583) (lf 7379481334988652527632)) (node (node (lf 1171471) (lf 141300532674630) (lf 1171471) (lf 1171471)) (node (lf 12819325087) (lf 111063962566726) (lf 12819325087) (lf 12819325087)) (lf 1675405039931916340) (lf 9371783744745506291740)) (node (node (lf 972878685320454294) (lf 945830694041714696) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1679437) (lf 7748542322750639390746) (lf 1679437) (lf 1679437)) (lf 3358987) (lf 8043681238323460374586)) (node (node (lf 100067236446375) (lf 76973196476428) (lf 100067236446375) (lf 100067236446375)) (node (lf 119311441649815) (lf 909824988646293554) (lf 119311441649815) (lf 119311441649815)) (lf 3293515) (lf 1157533965415399438))) (node (node (node (lf 4764803079) (lf 909818394999078950) (lf 4764803079) (lf 4764803079)) (node (lf 3825655833) (lf 111060741341206) (lf 3825655833) (lf 3825655833)) (lf 1827037) (lf 6862900447727854010392)) (node (node (lf 113261375783055) (lf 1157562557281550418) (lf 113261375783055) (lf 113261375783055)) (node (lf 1564833) (lf 950382) (lf 1564833) (lf 1564833)) (lf 69827377979451) (lf 7527082316872943042590)) (node (node (lf 120407060603027) (lf 1125974681821151240) (lf 120407060603027) (lf 120407060603027)) (node (lf 114912858300615) (lf 97861098684452) (lf 114912858300615) (lf 114912858300615)) (lf 3490073) (lf 9298239990318203011150)) (node (node (lf 12483674284) (lf 9530343438) (lf 12483674284) (lf 12483674284)) (node (lf 16711885015) (lf 111058459639876) (lf 16711885015) (lf 16711885015)) (lf 3440993) (lf 11946696754))) (node (node (node (lf 79791760605869319544422404) (lf 1157536166854606898) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12685107379) (lf 557092) (lf 12685107379) (lf 12685107379)) (lf 581671) (lf 7600959361861928157208)) (node (node (lf 12013756563) (lf 639585916293333000) (lf 12013756563) (lf 12013756563)) (node (lf 1459208065542299652) (lf 891795194289618966) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 114852675792889672658288700) (lf 8043681222930297585694)) (node (node (lf 52231030431771) (lf 7748272099076415275020) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027432081) (lf 1126015363751493668) (lf 14027432081) (lf 14027432081)) (lf 3260709) (lf 141296371531784)) (node (node (lf 105015105872015) (lf 693632415725469710) (lf 105015105872015) (lf 105015105872015)) (node (lf 138003542139091) (lf 1126008766682005574) (lf 138003542139091) (lf 138003542139091)) (lf 3342709) (lf 88520752922646))) (node (node (node (lf 42333143965709) (lf 17247862852) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107381) (lf 137450094542886) (lf 12685107381) (lf 12685107381)) (lf 1639378441600868396) (lf 6862945485923151052828)) (node (node (lf 10256777031044749778950) (lf 115457848393736) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12101460473106039095304) (lf 1125984577425539098) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 2105593) (lf 9371864819434403758126)) (node (node (lf 270353) (lf 7748326142271943819276) (lf 270353) (lf 270353)) (node (lf 64327135158341) (lf 909818391979180070) (lf 64327135158341) (lf 64327135158341)) (lf 3408193) (lf 801729253753634828)) (node (node (lf 168228903354419) (lf 7453286324582622838798) (lf 168228903354419) (lf 168228903354419)) (lf 9224371956933029675162) (lf 3539327) (lf 891801247240732698)))) (node (node (node (node (lf 1089541) (lf 17247862820) (lf 1089541) (lf 1089541)) (node (lf 31339772796951) (lf 945833994456023054) (lf 31339772796951) (lf 31339772796951)) (lf 14967070927) (lf 8043618164838932889616)) (node (node (lf 17043571204103) (lf 141300801044554) (lf 17043571204103) (lf 17043571204103)) (node (lf 17114325175) (lf 13288505414) (lf 17114325175) (lf 17114325175)) (lf 16711868599) (lf 9150566931048665137180)) (node (node (lf 17044376608779) (lf 747672309497905160) (lf 17044376608779) (lf 17044376608779)) (node (lf 59928551661581) (lf 84669778198554) (lf 59928551661581) (lf 59928551661581)) (lf 3326221) (lf 9298140900131284402234)) (node (node (lf 1384489) (lf 909804097925365772) (lf 1384489) (lf 1384489)) (node (lf 118211661586583) (lf 9224317890641246437426) (lf 118211661586583) (lf 118211661586583)) (lf 3227987) (lf 945844441963970574))) (node (node (node (lf 2617434119) (lf 91270270517286) (lf 2617434119) (lf 2617434119)) (node (lf 8120639513) (lf 10335059994) (lf 8120639513) (lf 8120639513)) (lf 1810649) (lf 6715371531134182948888)) (node (node (lf 26939175854089) (lf 141304022384748) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548449) (lf 6567734527049943171094) (lf 1548449) (lf 1548449)) (lf 1702429936633724986) (lf 8043600158137004769310)) (node (node (lf 981886983818403986) (lf 891787500795248648) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 999913480378728590) (lf 7382532132) (lf 999913480378728590) (lf 999913480378728590)) (lf 3277083) (lf 9372063014101892137072)) (node (node (lf 1417261) (lf 5682272792713718054926) (lf 1417261) (lf 1417261)) (node (lf 16711885001) (lf 7382859844) (lf 16711885001) (lf 16711885001)) (lf 3244397) (lf 14094180434))) (node (node (node (lf 900812294115631236) (lf 97867340300338) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16845889723) (lf 884772) (lf 16845889723) (lf 16845889723)) (lf 2039977) (lf 9298059816646293913624)) (node (node (lf 1237015) (lf 7453124191697502322696) (lf 1237015) (lf 1237015)) (node (lf 5302198343) (lf 891795196839772182) (lf 5302198343) (lf 5302198343)) (lf 140754468700348) (lf 9150566932148176764958)) (node (node (lf 86441664369572614550765582) (lf 9395535884) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 185823237144659) (lf 7453286337776762372134) (lf 185823237144659) (lf 185823237144659)) (lf 3211559) (lf 88519813726216)) (node (node (lf 3288670225) (lf 909805195020763150) (lf 3288670225) (lf 3288670225)) (node (lf 138003542139035) (lf 1126010965705195594) (lf 138003542139035) (lf 138003542139035)) (lf 3506553) (lf 88520753250326))) (node (node (node (lf 81000834017453136398098436) (lf 17247928388) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12685058221) (lf 115460666966066) (lf 12685058221) (lf 12685058221)) (lf 7584210991) (lf 8043555121041219354652)) (node (node (lf 118209782161559) (lf 5682272789415183171592) (lf 118209782161559) (lf 118209782161559)) (node (lf 13490512009) (lf 7453232287984164061210) (lf 13490512009) (lf 13490512009)) (lf 3227907) (lf 7600977391653600460852)) (node (node (lf 1319057) (lf 76970377641996) (lf 1319057) (lf 1319057)) (node (lf 14497259730) (lf 9224317884044176670758) (lf 14497259730) (lf 14497259730)) (lf 3547567) (lf 1157540562351046668)) (node (node (lf 102816485367955) (lf 801718806782558222) (lf 102816485367955) (lf 102816485367955)) (lf 6241820701) (lf 8855121781696298680336) (lf 1157540563290570778)))) (node (node (node (node (lf 2483134469) (lf 801732003941990438) (lf 2483134469) (lf 2483134469)) (node (lf 12416639143) (lf 78073111101454) (lf 12416639143) (lf 12416639143)) (lf 14967038111) (lf 9298059812248247402512)) (node (node (lf 81604190059559036492267526) (lf 1126010968322555978) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 516157) (lf 13556891722) (lf 516157) (lf 516157)) (lf 16644751542) (lf 6862945487022662680606)) (node (node (lf 50031738724379) (lf 801715505026449416) (lf 50031738724379) (lf 50031738724379)) (node (lf 114362968260748) (lf 91264028819492) (lf 114362968260748) (lf 114362968260748)) (lf 3457297) (lf 9298113888429124780108)) (node (node (lf 26940786647049) (lf 84671925010446) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191327264458147414166) (lf 909835981346619460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424597) (lf 88520216444942))) (node (node (node (lf 13745036271623) (lf 91270270582822) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416622761) (lf 108861986488346) (lf 12416622761) (lf 12416622761)) (lf 1777873) (lf 7527055291976643887128)) (node (node (lf 79724190736521) (lf 141304022384750) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105529) (lf 1125982378402283542) (lf 2105529) (lf 2105529)) (lf 139654890217658) (lf 7896044219945569435678)) (node (node (lf 10478164998020239958028) (lf 945830696323792904) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7583965257) (lf 108859033698340) (lf 7583965257) (lf 7583965257)) (lf 3473693) (lf 111061479989322)) (node (node (lf 103365905588364) (lf 675618013994729486) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232909905947) (lf 909835983762571334) (lf 52232909905947) (lf 52232909905947)) (lf 3342703) (lf 1319028))) (node (node (node (lf 1812045835) (lf 1157562555134066738) (lf 1812045835) (lf 1812045835)) (node (lf 16845856923) (lf 97867675353126) (lf 16845856923) (lf 16845856923)) (lf 16174882985) (lf 6862900449926877265948)) (node (node (lf 30238247673863) (lf 639585921662042120) (lf 30238247673863) (lf 30238247673863)) (node (lf 118211393167559) (lf 82471157612566) (lf 118211393167559) (lf 118211393167559)) (lf 17114816735) (lf 7896026211044618059816)) (node (node (lf 8191075032088930599054) (lf 108861046964236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 120410953375891) (lf 91266713419814) (lf 120410953375891) (lf 120410953375891)) (lf 3162419) (lf 1125988426656464904)) (node (node (lf 11879702697) (lf 78073110495246) (lf 11879702697) (lf 11879702697)) (node (lf 122610245001371) (lf 115456506429522) (lf 122610245001371) (lf 122610245001371)) (lf 3244411) (lf 82472030076950))) (node (node (node (lf 112710479093893) (lf 1157536168196784198) (lf 112710479093893) (lf 112710479093893)) (node (lf 9298010295745849426076) (lf 137450899849266) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13503584177088541343790) (lf 8043600157037493141532)) (node (node (lf 963857191877664914) (lf 675614715459846152) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1486237360290627659) (lf 9224119719063502241818) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 3326211) (lf 9371864822732938641460)) (node (node (lf 1315079681179164676) (lf 747674508521160716) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 48934106587207) (lf 891810587452407858) (lf 48934106587207) (lf 48934106587207)) (lf 3260741) (lf 725164211931660302)) (node (node (lf 102266796662930) (lf 78072708104206) (lf 102266796662930) (lf 102266796662930)) (lf 16980353243) (lf 7379400270195359711248) (lf 1125988427864424474)))) (node (node (node (node (lf 9396355205) (lf 891803990382395425) (lf 9396355205) (lf 9396355205)) (node (lf 105015642742935) (lf 91269531746326) (lf 105015642742935) (lf 105015642742935)) (lf 778329) (lf 7379400274593406222360)) (node (node (lf 113811198713999) (lf 141301337931858) (lf 113811198713999) (lf 113811198713999)) (node (lf 96718788214909369626001440) (lf 14093811794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1693423836756377656) (lf 7527046288075924013086)) (node (node (lf 10404368998033204142090) (lf 945830694041976840) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 61028197556295) (lf 91266713174052) (lf 61028197556295) (lf 61028197556295)) (lf 3326231) (lf 9372062994310682837068)) (node (node (lf 12416524455) (lf 9530015758) (lf 12416524455) (lf 12416524455)) (node (lf 5973286937) (lf 108859436351556) (lf 5973286937) (lf 5973286937)) (lf 3539291) (lf 1318948))) (node (node (node (lf 40134926016521) (lf 97867339956274) (lf 40134926016521) (lf 40134926016521)) (node (lf 33539064487963) (lf 10335666202) (lf 33539064487963) (lf 33539064487963)) (lf 1712289) (lf 7379517368183718068248)) (node (node (lf 7674638256168252833928) (lf 7748263089678137262088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9445588753034933305504) (lf 747680008763654166) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2072701) (lf 9297996769550045495326)) (node (node (lf 34636696870935) (lf 639588115316588556) (lf 34636696870935) (lf 34636696870935)) (node (lf 14027448521) (lf 111058056986660) (lf 14027448521) (lf 14027448521)) (lf 3408159) (lf 88519813136392)) (node (node (lf 11879702671) (lf 6567734522651896659982) (lf 11879702671) (lf 11879702671)) (node (lf 67626072694811) (lf 945864780781600838) (lf 67626072694811) (lf 67626072694811)) (lf 3178869) (lf 88520752660502))) (node (node (node (lf 5033385995) (lf 115454224400417) (lf 5033385995) (lf 5033385995)) (node (lf 8389107771) (lf 115459861659686) (lf 8389107771) (lf 8389107771)) (lf 68727060930605) (lf 8855148809891132719132)) (node (node (lf 47830836371463) (lf 97865662087176) (lf 47830836371463) (lf 47830836371463)) (node (lf 14362984647) (lf 945840589646364698) (lf 14362984647) (lf 14362984647)) (lf 1056889) (lf 9150503889449974857772)) (node (node (lf 1318945) (lf 9396142092) (lf 1318945) (lf 1318945)) (node (lf 119861130453138) (lf 891803993067012134) (lf 119861130453138) (lf 119861130453138)) (lf 3326259) (lf 88520081571852)) (node (node (lf 11879686289) (lf 747675610851360782) (lf 11879686289) (lf 11879686289)) (lf 138003407855771) (lf 3506557) (lf 1157516374034399258))) (node (node (node (lf 918820095555379332) (lf 141300532625478) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228309023) (lf 884804) (lf 4228309023) (lf 4228309023)) (lf 68727597867093) (lf 8043618171436002656284)) (node (node (lf 1253401) (lf 747672307484622856) (lf 1253401) (lf 1253401)) (node (lf 120410416455883) (lf 84669777870874) (lf 120410416455883) (lf 120410416455883)) (lf 3514795) (lf 9298239976024551850036)) (node (node (lf 2751782919) (lf 7748434228663000907788) (lf 2751782919) (lf 2751782919)) (node (lf 47834326425623) (lf 97863917404210) (lf 47834326425623) (lf 47834326425623)) (lf 3539273) (lf 1157522970298957838)) (node (node (lf 64324987412517) (lf 891790798793261070) (lf 64324987412517) (lf 64324987412517)) (lf 16980353229) (lf 7526983229984559317008) (lf 17247535140))))) (node (node (node (node (node (lf 141837671120900) (lf 115459526115364) (lf 141837671120900) (lf 141837671120900)) (node (lf 12617949362) (lf 909805197302775822) (lf 12617949362) (lf 12617949362)) (lf 8523604055) (lf 6715425569931664982032)) (node (node (lf 17043571204107) (lf 1157562556476244038) (lf 17043571204107) (lf 17043571204107)) (node (lf 17114325179) (lf 115462009143366) (lf 17114325179) (lf 17114325179)) (lf 1675407238955171892) (lf 8043681221830785957916)) (node (node (lf 7969822190145161576584) (lf 74774038741000) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 59928551710789) (lf 909811794506760218) (lf 59928551710789) (lf 59928551710789)) (lf 3178765) (lf 8043699252721969889338)) (node (node (lf 11678318759) (lf 76973599129612) (lf 11678318759) (lf 11678318759)) (node (lf 122609976631495) (lf 909824989048946738) (lf 122609976631495) (lf 122609976631495)) (lf 3342667) (lf 909805195020738574))) (node (node (node (lf 1543626759) (lf 1157536166049300518) (lf 1543626759) (lf 1543626759)) (node (lf 3825639449) (lf 115458787917846) (lf 3825639449) (lf 3825639449)) (lf 1827033) (lf 7379409281792660979736)) (node (node (lf 113261375897743) (lf 17247879276) (lf 113261375897743) (lf 113261375897743)) (node (lf 2105535) (lf 16778215534) (lf 2105535) (lf 2105535)) (lf 68727731871803) (lf 7600869293167915466782)) (node (node (lf 837756402579759250) (lf 7748524298456525225992) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 122609439695047) (lf 891810587452260388) (lf 122609439695047) (lf 122609439695047)) (lf 3522841) (lf 9298239993616737894484)) (node (node (lf 1425580) (lf 9530359822) (lf 1425580) (lf 1425580)) (node (lf 14564384921) (lf 115455969345604) (lf 14564384921) (lf 14564384921)) (lf 3490145) (lf 1318980))) (node (node (node (lf 110512261243017) (lf 945853789087875122) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685107355) (lf 13288128548) (lf 12685107355) (lf 12685107355)) (lf 1974473) (lf 7822320290746845429784)) (node (node (lf 14161240211) (lf 6124958618387998687240) (lf 14161240211) (lf 14161240211)) (node (lf 1459212463588810756) (lf 82470754615318) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 114852675792889672121417788) (lf 8043699237328807100446)) (node (node (lf 34636696838159) (lf 639588120685297676) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728595) (lf 7382859812) (lf 1728595) (lf 1728595)) (lf 3309861) (lf 891801246032773128)) (node (node (lf 855780697969049742) (lf 747675606019506190) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510733439131) (lf 945866979804856394) (lf 121510733439131) (lf 121510733439131)) (lf 3252619) (lf 1157533965952270358))) (node (node (node (lf 42334217707533) (lf 10805428292) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107373) (lf 11945934898) (lf 12685107373) (lf 12685107373)) (lf 1639371844329504812) (lf 7379454319987958022172)) (node (node (lf 10256777044238889312262) (lf 9127706632) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 14027399367) (lf 6567788572444494970906) (lf 14027399367) (lf 14027399367)) (lf 2105585) (lf 9298239972726016966702)) (node (node (lf 1319071) (lf 693631315811188748) (lf 1319071) (lf 1319071)) (node (lf 12544308438262711230546) (lf 9224281855247157641254) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3440961) (lf 891801246301208588)) (node (node (lf 168229171789875) (lf 7748434229762512535566) (lf 168229171789875) (lf 168229171789875)) (lf 9224371956933029609626) (lf 5829855753602429288464) (lf 1157533966220705818)))) (node (node (node (node (lf 872488965) (lf 10805428260) (lf 872488965) (lf 872488965)) (node (lf 34638307680279) (lf 945833994858676238) (lf 34638307680279) (lf 34638307680279)) (lf 14967070879) (lf 7822320286348798918672)) (node (node (lf 25840603766799) (lf 111061479833674) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226783) (lf 137452242026566) (lf 12819226783) (lf 12819226783)) (lf 17114521783) (lf 9298140883638609985564)) (node (node (lf 32437673631771) (lf 7453232278088559411208) (lf 32437673631771) (lf 32437673631771)) (node (lf 114912724082829) (lf 84670180851738) (lf 114912724082829) (lf 114912724082829)) (lf 3211535) (lf 9371927876426256826426)) (node (node (lf 26940786663461) (lf 9224281840953506480140) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134423) (lf 97863917731890) (lf 14430134423) (lf 14430134423)) (lf 3277139) (lf 1157540562485264398))) (node (node (node (lf 4764917767) (lf 141298385125414) (lf 4764917767) (lf 4764917767)) (node (lf 12416639157) (lf 91269800181786) (lf 12416639157) (lf 12416639157)) (lf 1810641) (lf 7379472332187444281368)) (node (node (lf 44531361898505) (lf 10805477486) (lf 44531361898505) (lf 44531361898505)) (node (lf 2105533) (lf 7748326147769501958166) (lf 2105533) (lf 2105533)) (lf 139105067032763) (lf 7379535385880762466334)) (node (node (lf 981886983952621714) (lf 909801898902110216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 999913480378695822) (lf 137447141310500) (lf 999913480378695822) (lf 999913480378695822)) (lf 3375389) (lf 9372081028500401651824)) (node (node (lf 59926403915789) (lf 675618011847245838) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270233) (lf 7785513028) (lf 14564270233) (lf 14564270233)) (lf 3309933) (lf 1319020))) (node (node (node (lf 900812294652502148) (lf 141299190448178) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12550824091) (lf 901156) (lf 12550824091) (lf 12550824091)) (lf 1646761) (lf 9371846792941266337816)) (node (node (lf 17044108140551) (lf 7748272096877392019464) (lf 17044108140551) (lf 17044108140551)) (node (lf 5839069255) (lf 891795196973989910) (lf 5839069255) (lf 5839069255)) (lf 2089087) (lf 9298140884738121613342)) (node (node (lf 87421577519247) (lf 91268860657676) (lf 87421577519247) (lf 87421577519247)) (node (lf 185823505580115) (lf 891803990382641190) (lf 185823505580115) (lf 185823505580115)) (lf 3326247) (lf 88519813742600)) (node (node (lf 7583703081) (lf 945833992576598030) (lf 7583703081) (lf 7583703081)) (node (lf 122610245066955) (lf 111058459934794) (lf 122610245066955) (lf 122610245066955)) (lf 3539321) (lf 88520753266710))) (node (node (node (lf 95117487743109) (lf 137449758998596) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685058205) (lf 11946262578) (lf 12685058205) (lf 12685058205)) (lf 69826572574799) (lf 7379481341585722294300)) (node (node (lf 118209782145171) (lf 675614713312362504) (lf 118209782145171) (lf 118209782145171)) (node (lf 972891882211819656) (lf 7748380193164053757978) (lf 972891882211819656) (lf 972891882211819656)) (lf 3260675) (lf 7822338320538517733428)) (node (node (lf 29140078370853) (lf 945832893064970252) (lf 29140078370853) (lf 29140078370853)) (node (lf 14765695186) (lf 91266847965222) (lf 14765695186) (lf 14765695186)) (lf 3178821) (lf 88520082178060)) (node (node (lf 102266796671155) (lf 891790796243107854) (lf 102266796671155) (lf 102266796671155)) (lf 8389369885) (lf 9297843639466133225488) (lf 88521021685786)))) (node (node (node (node (lf 4630618117) (lf 1157522971909570598) (lf 4630618117) (lf 4630618117)) (node (lf 100617327796375) (lf 1125977980356427790) (lf 100617327796375) (lf 100617327796375)) (lf 17114587343) (lf 9371846788543219826704)) (node (node (lf 81605370651179753903570950) (lf 1157562556744679498) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 516153) (lf 13556940874) (lf 516153) (lf 516153)) (lf 17047404726) (lf 7379454321087469649950)) (node (node (lf 32437673615371) (lf 7748434226463977652232) (lf 32437673615371) (lf 32437673615371)) (node (lf 120960038027404) (lf 891803990382395428) (lf 120960038027404) (lf 120960038027404)) (lf 3490065) (lf 9150666036628746534988)) (node (node (lf 10920724719606218145800) (lf 9529753614) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5973401685) (lf 945864778902454340) (lf 5973401685) (lf 5973401685)) (lf 3473749) (lf 1125988427059118094))) (node (node (node (lf 22541129293831) (lf 141298385190950) (lf 22541129293831) (lf 22541129293831)) (node (lf 16711622837) (lf 111061009776666) (lf 16711622837) (lf 16711622837)) (lf 2105561) (lf 6715425574329711493144)) (node (node (lf 114908697043081) (lf 137449758998644) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450145) (lf 6567788570245471715350) (lf 1450145) (lf 1450145)) (lf 1144052860663316666) (lf 8043618172535514284062)) (node (node (lf 990895282853224602) (lf 74774576201736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5436416017) (lf 108859436351524) (lf 5436416017) (lf 5436416017)) (lf 3490077) (lf 725157614459142152)) (node (node (lf 1433647) (lf 7748308128972945932302) (lf 1433647) (lf 1433647)) (node (lf 67626341195803) (lf 909835984165224518) (lf 67626341195803) (lf 67626341195803)) (lf 3457393) (lf 2105460))) (node (node (node (lf 5033271307) (lf 108862456250436) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150620029082) (lf 11140628518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16711753897) (lf 7379409283991684235292)) (node (node (lf 47830433718279) (lf 82472499068936) (lf 47830433718279) (lf 47830433718279)) (node (lf 117661570236615) (lf 747682203089272858) (lf 117661570236615) (lf 117661570236615)) (lf 1153061709118423230) (lf 8043618178033072422952)) (node (node (lf 8191210140627843104918) (lf 111060070252556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119861130461395) (lf 91267250290726) (lf 119861130461395) (lf 119861130461395)) (lf 3195187) (lf 725157614727577612)) (node (node (lf 11879702673) (lf 7305658328797149446158) (lf 11879702673) (lf 11879702673)) (node (lf 138003676356763) (lf 115456506445906) (lf 138003676356763) (lf 138003676356763)) (lf 3342715) (lf 1125988427595989014))) (node (node (node (lf 112711552835717) (lf 945864784204152902) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228341815) (lf 13288128580) (lf 4228341815) (lf 4228341815)) (lf 62129856946225) (lf 7379535384781250838556)) (node (node (lf 963870386017198226) (lf 675614718681071624) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1486230763086635018) (lf 7748434236359582302234) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3350935) (lf 9298086853637220974644)) (node (node (lf 1315079681447600132) (lf 747674511742386188) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 48934106587159) (lf 909824986230325298) (lf 48934106587159) (lf 48934106587159)) (lf 3293509) (lf 88520215789582)) (node (node (lf 1482805) (lf 78073110757390) (lf 1482805) (lf 1482805)) (lf 14832853149) (lf 8043483056850111528976) (lf 91270269943844)))) (node (node (node (node (lf 1006706695) (lf 891803996489564198) (lf 1006706695) (lf 1006706695)) (node (lf 12819292327) (lf 97866601611286) (lf 12819292327) (lf 12819292327)) (lf 729169) (lf 7526974227183351070744)) (node (node (lf 113811198828687) (lf 115459526393938) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564861) (lf 137453047332946) (lf 1564861) (lf 1564861)) (lf 2040025) (lf 8043555122140730982430)) (node (node (lf 10404369013426501156891) (lf 74774039003144) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 43435743043599) (lf 91266847391780) (lf 43435743043599) (lf 43435743043599)) (lf 3375385) (lf 9372081008709192351820)) (node (node (lf 11342766217) (lf 108861181181966) (lf 11342766217) (lf 11342766217)) (node (lf 8120901657) (lf 945866977925742660) (lf 8120901657) (lf 8120901657)) (lf 3318163) (lf 2105380))) (node (node (node (lf 40134926082057) (lf 141299190104114) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576115739) (lf 10335715354) (lf 34638576115739) (lf 34638576115739)) (lf 9445732885817342951584) (lf 7527091320773662916632)) (node (node (lf 10403111059) (lf 78074452492296) (lf 10403111059) (lf 10403111059)) (node (lf 42336097181701) (lf 747680009300525078) (lf 42336097181701) (lf 42336097181701)) (lf 68727732084845) (lf 9371783745845017919518)) (node (node (lf 52228882915351) (lf 6567680478356856487948) (lf 52228882915351) (lf 52228882915351)) (node (lf 16174948559) (lf 1126010965704917028) (lf 16174948559) (lf 16174948559)) (lf 3440927) (lf 747686057956655112)) (node (node (lf 12819226791) (lf 693632412504244238) (lf 12819226791) (lf 12819226791)) (node (lf 67626072629275) (lf 108859034009670) (lf 67626072629275) (lf 67626072629275)) (lf 3228021) (lf 747686058896179222))) (node (node (node (lf 9814001127880497659915) (lf 115459526115396) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 4094074909) (lf 11140956198) (lf 4094074909) (lf 4094074909)) (lf 62129722466349) (lf 9150296715071022415900)) (node (node (lf 47832447049751) (lf 9127362568) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 84669643391002) (lf 1646665) (lf 1646665)) (lf 1056881) (lf 9298140892434703007788)) (node (node (lf 270367) (lf 9396191244) (lf 270367) (lf 270367)) (node (lf 1744981) (lf 891803993469665318) (lf 1744981) (lf 1744981)) (lf 3391803) (lf 141296639705100)) (node (node (lf 16174686381) (lf 747675611254013966) (lf 16174686381) (lf 16174686381)) (lf 138003407790235) (lf 3359103) (lf 801729254693158938))) (node (node (node (lf 918828891648401540) (lf 108859436351521) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8523341855) (lf 901188) (lf 8523341855) (lf 8523341855)) (lf 68727597867061) (lf 8855274910680699322396)) (node (node (lf 31337759301641) (lf 801715503818375176) (lf 31337759301641) (lf 31337759301641)) (node (lf 13826097355) (lf 1125984577425801242) (lf 13826097355) (lf 13826097355)) (lf 3547567) (lf 9372026952319524274228)) (node (node (lf 3691307015) (lf 891789696731480076) (lf 3691307015) (lf 3691307015)) (node (lf 119311441748167) (lf 891810590136778802) (lf 119311441748167) (lf 119311441748167)) (lf 3162443) (lf 88520216051726)) (node (node (lf 64325255864357) (lf 891790798927478798) (lf 64325255864357) (lf 64325255864357)) (lf 14832738461) (lf 8043492064049366286352) (lf 108862456250404))))) (node (node (node (node (node (lf 1204357) (lf 141301337702436) (lf 1204357) (lf 1204357)) (node (lf 12617973941) (lf 909805197839646734) (lf 12617973941) (lf 12617973941)) (lf 8523603999) (lf 7379517363785671557136)) (node (node (lf 25839664226315) (lf 945866983227408458) (lf 25839664226315) (lf 25839664226315)) (node (lf 12819292335) (lf 13288439878) (lf 12819292335) (lf 12819292335)) (lf 17114800343) (lf 8043699236229295472668)) (node (node (lf 972878685320454280) (lf 74774575611912) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 42336231399437) (lf 909811794909413402) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 8855419042361449857082)) (node (node (lf 12215189671) (lf 1125976880844406796) (lf 12215189671) (lf 12215189671)) (node (lf 14967038163) (lf 945853785531105330) (lf 14967038163) (lf 14967038163)) (lf 3162451) (lf 909815644944941070))) (node (node (node (lf 2617368583) (lf 945847192018108454) (lf 2617368583) (lf 2617368583)) (node (lf 3825541145) (lf 10067214358) (lf 3825541145) (lf 3825541145)) (lf 2105567) (lf 7526983234382605828120)) (node (node (lf 1187857) (lf 17247928428) (lf 1187857) (lf 1187857)) (node (lf 1548473) (lf 16778215540) (lf 1548473) (lf 1548473)) (lf 69827243499579) (lf 7896017198347805163550)) (node (node (lf 981871590655615122) (lf 891787500258377736) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 113813078204559) (lf 111055641018404) (lf 113813078204559) (lf 113813078204559)) (lf 3195163) (lf 9372081013107238862932)) (node (node (lf 1523884) (lf 9530408974) (lf 1523884) (lf 1523884)) (node (lf 14564368585) (lf 115456103563332) (lf 14564368585) (lf 14564368585)) (lf 3514795) (lf 13288874054))) (node (node (node (lf 756688309946753156) (lf 1157540564901183538) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16845873339) (lf 13556596772) (lf 16845873339) (lf 16845873339)) (lf 1974441) (lf 7896107267041817853976)) (node (node (lf 14161436819) (lf 6567680476157833232392) (lf 14161436819) (lf 14161436819)) (node (lf 1459212463857246212) (lf 1125982378402545686) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 140754468946108) (lf 8043744273325080887326)) (node (node (lf 86441664369572614550798358) (lf 82472767504396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 50033618231379) (lf 7785512996) (lf 50033618231379) (lf 50033618231379)) (lf 3326245) (lf 909815644542287880)) (node (node (lf 3288703017) (lf 78069889269774) (lf 3288703017) (lf 3288703017)) (node (lf 138003542139083) (lf 9224317903835385970762) (lf 138003542139083) (lf 138003542139083)) (lf 3424633) (lf 945844442500841494))) (node (node (node (lf 42334217805837) (lf 17247879236) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107357) (lf 108863597101106) (lf 12685107357) (lf 12685107357)) (lf 1639378441399271468) (lf 8043537106642709839900)) (node (node (lf 10256777044239291965446) (lf 9127755784) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14564270279) (lf 747682205102555162) (lf 14564270279) (lf 14564270279)) (lf 3162371) (lf 9372026949020989390894)) (node (node (lf 1319069) (lf 693631316213841932) (lf 1319069) (lf 1319069)) (node (lf 120960776315090) (lf 945847188461338662) (lf 120960776315090) (lf 120960776315090)) (lf 3506497) (lf 909815644810723340)) (node (node (lf 168229171806259) (lf 801718806245687310) (lf 168229171806259) (lf 168229171806259)) (lf 8389369947) (lf 7379382255796850196496) (lf 909815645750247450)))) (node (node (node (node (lf 2483101701) (lf 17247879204) (lf 2483101701) (lf 2483101701)) (node (lf 30239992635415) (lf 78072708431886) (lf 30239992635415) (lf 30239992635415)) (lf 14967038159) (lf 7896107262643771342864)) (node (node (lf 43432789811215) (lf 141300801060938) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325167) (lf 115462277578826) (lf 17114325167) (lf 17114325167)) (lf 17047683286) (lf 9371927859933582409756)) (node (node (lf 50029859676187) (lf 7748380183268449107976) (lf 50029859676187) (lf 50029859676187)) (node (lf 121509793849485) (lf 84670180868122) (lf 121509793849485) (lf 121509793849485)) (lf 3244303) (lf 9298239979323086733370)) (node (node (lf 31338833174565) (lf 945832894944395276) (lf 31338833174565) (lf 31338833174565)) (node (lf 14967038151) (lf 97864320385074) (lf 14967038151) (lf 14967038151)) (lf 3293523) (lf 88520216379406))) (node (node (node (lf 4765048839) (lf 91270270533670) (lf 4765048839) (lf 4765048839)) (node (lf 12416639145) (lf 97866870046746) (lf 12416639145) (lf 12416639145)) (lf 2105565) (lf 7527046284777389129752)) (node (node (lf 82209907429036952849072140) (lf 8657993838) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515697) (lf 693636813235109910) (lf 1515697) (lf 1515697)) (lf 140204578660539) (lf 7527109338470707314718)) (node (node (lf 10478164982626875817996) (lf 945830695786921992) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5436465169) (lf 909835981346619428) (lf 5436465169) (lf 5436465169)) (lf 3391773) (lf 9372081032898448162936)) (node (node (lf 11879686285) (lf 6124994650483552600078) (lf 11879686285) (lf 11879686285)) (node (lf 1794139) (lf 7785529412) (lf 1794139) (lf 1794139)) (lf 3342701) (lf 1319022))) (node (node (node (lf 900812294652559497) (lf 141299190497330) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16845856947) (lf 950308) (lf 16845856947) (lf 16845856947)) (lf 16712081609) (lf 8043699234030272217112)) (node (node (lf 30238650343447) (lf 639585921125171208) (lf 30238650343447) (lf 30238650343447)) (node (lf 4899528711) (lf 891795197376643094) (lf 4899528711) (lf 4899528711)) (lf 14093889002893577273406) (lf 9371927861033094037534)) (node (node (lf 122606218076303) (lf 97865930522636) (lf 122606218076303) (lf 122606218076303)) (node (lf 185823505596499) (lf 909818389160558630) (lf 185823505596499) (lf 185823505596499)) (lf 3424553) (lf 74774575587336)) (node (node (lf 7583703057) (lf 78072573624334) (lf 7583703057) (lf 7583703057)) (node (lf 138003676356819) (lf 1126010965705261130) (lf 138003676356819) (lf 138003676356819)) (lf 3187075) (lf 82471156981782))) (node (node (node (lf 112710479126669) (lf 141304022384708) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992669) (lf 11946278962) (lf 12684992669) (lf 12684992669)) (lf 8523735119) (lf 6863008536317934354460)) (node (node (lf 118209782210711) (lf 6124994647185017716744) (lf 118209782210711) (lf 118209782210711)) (node (lf 1663051) (lf 747682207786909722) (lf 1663051) (lf 1663051)) (lf 3293443) (lf 8855355988668131672116)) (node (node (lf 1315079681447624741) (lf 76973061996556) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14765719765) (lf 91267250634790) (lf 14765719765) (lf 14765719765)) (lf 3195205) (lf 88520082227212)) (node (node (lf 100067639189650) (lf 909805195021025294) (lf 100067639189650) (lf 100067639189650)) (lf 14832853205) (lf 5829873768000938803216) (lf 88521021702170)))) (node (node (node (node (lf 4630814725) (lf 91270270189606) (lf 4630814725) (lf 4630814725)) (node (lf 12282388647) (lf 84672461881366) (lf 12282388647) (lf 12282388647)) (lf 14966972575) (lf 5829873772398985314328)) (node (node (lf 81605370723237347941498886) (lf 115459526328402) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 516145) (lf 14093746258) (lf 516145) (lf 516145)) (lf 2039929) (lf 8043537107742221467678)) (node (node (lf 50031738740763) (lf 891787497708224520) (lf 50031738740763) (lf 50031738740763)) (node (lf 120960239378572) (lf 909818389160312868) (lf 120960239378572) (lf 120960239378572)) (lf 3211543) (lf 9298239989218691383372)) (node (node (lf 11879653543) (lf 91268994875406) (lf 11879653543) (lf 11879653543)) (node (lf 5973401625) (lf 108858899480644) (lf 5973401625) (lf 5973401625)) (lf 3539285) (lf 10805755926))) (node (node (node (lf 22541666230281) (lf 1125991177113255974) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524441) (lf 115459056353306) (lf 12416524441) (lf 12416524441)) (lf 1777825) (lf 7379508360984463310872)) (node (node (lf 7674638256168252850316) (lf 141304022384756) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105521) (lf 7453232285785140805654) (lf 2105521) (lf 2105521)) (lf 138555311210682) (lf 8855274911780210950174)) (node (node (lf 990895282853224588) (lf 74774576218120) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7583965201) (lf 1126008766681628708) (lf 7583965201) (lf 7583965201)) (lf 3522845) (lf 10805641224)) (node (node (lf 61026049777679) (lf 675618017215954958) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072694859) (lf 9224281872839343685702) (lf 67626072694859) (lf 67626072694859)) (lf 3482023) (lf 16778535034))) (node (node (node (lf 1812062219) (lf 141300532297796) (lf 1812062219) (lf 1812062219)) (node (lf 1548349) (lf 108862791794726) (lf 1548349) (lf 1548349)) (lf 136355549610152) (lf 7526983236581629083676)) (node (node (lf 47832447000599) (lf 84671522357256) (lf 47832447000599) (lf 47832447000599)) (node (lf 13826064583) (lf 891797393312612378) (lf 13826064583) (lf 13826064583)) (lf 1056895) (lf 7822230229749414133804)) (node (node (lf 8191210140627843104910) (lf 115458116829196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661972979858) (lf 7453376409769309945894) (lf 117661972979858) (lf 117661972979858)) (lf 3277107) (lf 10805673996)) (node (node (lf 16174686383) (lf 7748380186566983991310) (lf 16174686383) (lf 16174686383)) (node (lf 138003407855819) (lf 137447141703790) (lf 138003407855819) (lf 138003407855819)) (lf 3391869) (lf 88521021095962))) (node (node (node (lf 112711552966797) (lf 141300532609094) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341791) (lf 13556596804) (lf 4228341791) (lf 4228341791)) (lf 13577380161132323012656) (lf 7527109337371195686940)) (node (node (lf 963870386419859607) (lf 693629113969360904) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1486237360156401674) (lf 801725403315453978) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 3449251) (lf 8855392017465150701620)) (node (node (lf 1368103) (lf 801717704049704972) (lf 1368103) (lf 1368103)) (node (lf 52232641470535) (lf 945853783786160178) (lf 52232641470535) (lf 52232641470535)) (lf 3342661) (lf 747686058359308302)) (node (node (lf 31339638579237) (lf 7453376396575170412558) (lf 31339638579237) (lf 31339638579237)) (lf 14832804045) (lf 6862900443329807499280) (lf 141298384551972)))) (node (node (node (node (lf 1543577607) (lf 891803994342080550) (lf 1543577607) (lf 1543577607)) (node (lf 12282290327) (lf 10066886678) (lf 12282290327) (lf 12282290327)) (lf 1056857) (lf 8043483061248158040088)) (node (node (lf 95668115996815) (lf 141301337981010) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564857) (lf 901228) (lf 1564857) (lf 1564857)) (lf 2056315) (lf 7379481342685233922078)) (node (node (lf 10404369013426501148682) (lf 74774173220872) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 61028197556239) (lf 91267250044964) (lf 61028197556239) (lf 61028197556239)) (lf 3408153) (lf 8855392031758801862734)) (node (node (lf 828759099802173576) (lf 111060204470286) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14564384981) (lf 111057922768964) (lf 14564384981) (lf 14564384981)) (lf 3375457) (lf 11141390374))) (node (node (node (lf 79791760533807327459983364) (lf 891810593559330866) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 67623924949019) (lf 11140382756) (lf 67623924949019) (lf 67623924949019)) (lf 909383) (lf 7379535382582227583000)) (node (node (lf 12013723795) (lf 5534662808028219293704) (lf 12013723795) (lf 12013723795)) (node (lf 1459212463857270853) (lf 7453286328980669349910) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 68727329366109) (lf 7600959365160463040542)) (node (node (lf 34636696870927) (lf 639588117464072204) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027448465) (lf 115455969345572) (lf 14027448465) (lf 14027448465)) (lf 3178789) (lf 801729253485199368)) (node (node (lf 11745419407) (lf 7305604285601620901902) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357895706) (lf 108859436662854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277173) (lf 801729254424723478))) (node (node (node (lf 1155085) (lf 115457378631748) (lf 1155085) (lf 1155085)) (node (lf 8389107765) (lf 11140972582) (lf 8389107765) (lf 8389107765)) (lf 68726792233005) (lf 9297870667660967264284)) (node (node (lf 47832446984199) (lf 108860778528776) (lf 47832446984199) (lf 47832446984199)) (node (lf 44535120453701) (lf 84669777608730) (lf 44535120453701) (lf 44535120453701)) (lf 2105599) (lf 9298239971626505338924)) (node (node (lf 270365) (lf 693631310845132812) (lf 270365) (lf 270365)) (node (lf 48933972369477) (lf 9224263840848648126502) (lf 48933972369477) (lf 48933972369477)) (lf 3350935) (lf 747686058225090572)) (node (node (lf 11879653521) (lf 801718803561332750) (lf 11879653521) (lf 11879653521)) (lf 9224371956933029675210) (lf 3383707) (lf 1157522971104264218))) (node (node (node (lf 918828892453732493) (lf 108862456627270) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325111) (lf 950340) (lf 12819325111) (lf 12819325111)) (lf 66528305913909) (lf 9150422815860589019164)) (node (node (lf 10330573028833030774806) (lf 74771354386440) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 14631403723) (lf 891797395863027738) (lf 14631403723) (lf 14631403723)) (lf 3211529) (lf 9372080995515052818484)) (node (node (lf 10846928735012546469894) (lf 909804095509397516) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14564384979) (lf 891810590539431986) (lf 14564384979) (lf 14564384979)) (lf 3195211) (lf 141296774184974)) (node (node (lf 103366442524850) (lf 891790799330131982) (lf 103366442524850) (lf 103366442524850)) (lf 6376087639) (lf 6715371526736136437776) (lf 141300532297764))))) (node (node (node (node (node (lf 1196164) (lf 10805411876) (lf 1196164) (lf 1196164)) (node (lf 1499191) (lf 945833994321805326) (lf 1499191) (lf 1499191)) (lf 14967070935) (lf 8855256889685120040976)) (node (node (lf 43431850270731) (lf 1157540566511796298) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819292319) (lf 13288456262) (lf 12819292319) (lf 12819292319)) (lf 17114800311) (lf 8855419025868775440412)) (node (node (lf 1269787) (lf 1125974681820889096) (lf 1269787) (lf 1269787)) (node (lf 59928551710733) (lf 945840591525789722) (lf 59928551710733) (lf 59928551710733)) (lf 3293453) (lf 9150566947541339553850)) (node (node (lf 12215238823) (lf 891789699415851020) (lf 12215238823) (lf 12215238823)) (node (lf 14430134471) (lf 945853785665323058) (lf 14430134471) (lf 14430134471)) (lf 3195219) (lf 909805198712061966))) (node (node (node (lf 4764852231) (lf 1157540564095877158) (lf 4764852231) (lf 4764852231)) (node (lf 8120639529) (lf 10067279894) (lf 8120639529) (lf 8120639529)) (lf 1826977) (lf 8043492068447412797464)) (node (node (lf 9346855575561) (lf 137449758998636) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548465) (lf 6125012669280108625942) (lf 1548465) (lf 1548465)) (lf 1702428837122097210) (lf 7527091324072197799966)) (node (node (lf 981886983952629915) (lf 891787500392595464) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 999913480378728646) (lf 115454224400420) (lf 999913480378728646) (lf 999913480378728646)) (lf 3244315) (lf 9298276037806919712880)) (node (node (lf 1523886) (lf 137448483930126) (lf 1523886) (lf 1523886)) (node (lf 14564368537) (lf 115456506216516) (lf 14564368537) (lf 14564368537)) (lf 3539297) (lf 13557309514))) (node (node (node (lf 900803498022609028) (lf 141299190431794) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819325083) (lf 14093533220) (lf 12819325083) (lf 12819325083)) (lf 2040009) (lf 8043681219631762702360)) (node (node (lf 945853788618670227) (lf 639585918440816648) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1630279) (lf 7453376400973216923670) (lf 1630279) (lf 1630279)) (lf 1153060609606779068) (lf 8855419026968287068190)) (node (node (lf 86441664369572614550798350) (lf 84671790792716) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1522266157846528083) (lf 7785529380) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3162407) (lf 945844441561317384)) (node (node (lf 3288702993) (lf 891790796242845710) (lf 3288702993) (lf 3288702993)) (node (lf 121510733373595) (lf 111058459918410) (lf 121510733373595) (lf 121510733373595)) (lf 3449251) (lf 1157540563022135318))) (node (node (node (lf 81000834017446539126980612) (lf 10805477444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16980091067) (lf 111062620389426) (lf 16980091067) (lf 16980091067)) (lf 8523751535) (lf 6862963500321660567580)) (node (node (lf 118207768879251) (lf 137448081276936) (lf 118207768879251) (lf 118207768879251)) (node (lf 119310502125705) (lf 7305658335394219212826) (lf 119310502125705) (lf 119310502125705)) (lf 3195139) (lf 9372080992216517935150)) (node (node (lf 1319065) (lf 747674506507878412) (lf 1319065) (lf 1319065)) (node (lf 120960776315090) (lf 945847188595556390) (lf 120960776315090) (lf 120960776315090)) (lf 3522881) (lf 945844441829752844)) (node (node (lf 100617462112403) (lf 801718806379905038) (lf 100617462112403) (lf 100617462112403)) (lf 6241869853) (lf 7526956208386795044880) (lf 945844442769276954)))) (node (node (node (node (lf 4630585349) (lf 141304022384676) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 78073111085070) (lf 101717107859607) (lf 101717107859607)) (lf 17114587351) (lf 8043681215233716191248)) (node (node (lf 25840603750411) (lf 141300801110090) (lf 25840603750411) (lf 25840603750411)) (node (lf 17114325151) (lf 13556875338) (lf 17114325151) (lf 17114325151)) (lf 17047683254) (lf 6715371534432717832222)) (node (node (lf 50029725442059) (lf 747672312719130632) (lf 50029725442059) (lf 50029725442059)) (node (lf 120960239378634) (lf 801731996492808228) (lf 120960239378634) (lf 120960239378634)) (lf 3440913) (lf 8855365009061525962828)) (node (node (lf 22542605918217) (lf 82472901722126) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430036119) (lf 97864320401458) (lf 14430036119) (lf 14430036119)) (lf 3342675) (lf 141296774529038))) (node (node (node (lf 1122313) (lf 141298385141798) (lf 1122313) (lf 1122313)) (node (lf 12416639129) (lf 10335322138) (lf 12416639129) (lf 12416639129)) (lf 1810593) (lf 7379481339386699038744)) (node (node (lf 82209907429036952849055752) (lf 17247928430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515681) (lf 747680004066017302) (lf 1515681) (lf 1515681)) (lf 139654890217690) (lf 7600896314765679738910)) (node (node (lf 10478164998020239958042) (lf 945830695921139720) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 5436448841) (lf 108858899480612) (lf 5436448841) (lf 5436448841)) (lf 3440925) (lf 1319041)) (node (node (lf 12684992653) (lf 6567716508253387145230) (lf 12684992653) (lf 12684992653)) (node (lf 67626206978075) (lf 137447141654596) (lf 67626206978075) (lf 67626206978075)) (lf 3285391) (lf 2105454))) (node (node (node (lf 1006739467) (lf 1125997774183022642) (lf 1006739467) (lf 1006739467)) (node (lf 138001260109979) (lf 16778215460) (lf 138001260109979) (lf 138001260109979)) (lf 16712081577) (lf 6346391615862070296604)) (node (node (lf 47830836387863) (lf 639585921259388936) (lf 47830836387863) (lf 47830836387863)) (node (lf 5839052807) (lf 945838392502534166) (lf 5839052807) (lf 5839052807)) (lf 14093889002892771967038) (lf 7379517376979811090472)) (node (node (lf 7010483411371519295630) (lf 9395798028) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 120410953392339) (lf 945847186716393510) (lf 120410953392339) (lf 120410953392339)) (lf 3522857) (lf 74775448682504)) (node (node (lf 11879702701) (lf 78072707842062) (lf 11879702701) (lf 11879702701)) (node (lf 138003676356811) (lf 115456103776338) (lf 138003676356811) (lf 138003676356811)) (lf 3219847) (lf 88520753315862))) (node (node (node (lf 95118293049477) (lf 909835987185123398) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980091053) (lf 11946328114) (lf 16980091053) (lf 16980091053)) (lf 8523735087) (lf 7379517370382741323804)) (node (node (lf 819742003801809042) (lf 6567716504954852261896) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 50033081294923) (lf 747682208323780634) (lf 50033081294923) (lf 50033081294923)) (lf 3318163) (lf 9298077846437966217268)) (node (node (lf 1315075283132653572) (lf 76973196214284) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1761367) (lf 1125991174495961126) (lf 1761367) (lf 1761367)) (lf 3227973) (lf 10805690382)) (node (node (lf 102266662445202) (lf 945833992576860174) (lf 102266662445202) (lf 102266662445202)) (lf 14832853197) (lf 6862891436130552741904) (lf 88521021751322)))) (node (node (node (node (lf 9463472261) (lf 141298384797734) (lf 9463472261) (lf 9463472261)) (node (lf 12282388631) (lf 10066624534) (lf 12282388631) (lf 12282388631)) (lf 17114587295) (lf 6862891440528599253016)) (node (node (lf 81605370723245044522893318) (lf 141301337915474) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 499769) (lf 14093762642) (lf 499769) (lf 499769)) (lf 13872528070710125068344) (lf 6862963501421172195358)) (node (node (lf 10404224882845128286218) (lf 909801896486141960) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1695823) (lf 945847186716147748) (lf 1695823) (lf 1695823)) (lf 3277079) (lf 9298276018015710412876)) (node (node (lf 101716168335497) (lf 97866064740366) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973385241) (lf 108859033698372) (lf 5973385241) (lf 5973385241)) (lf 3473755) (lf 10805788698))) (node (node (node (lf 40133852274697) (lf 1157562554328760358) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 10335649818) (lf 1531963) (lf 1531963)) (lf 2105553) (lf 7896017195049270280216)) (node (node (lf 7674638256168252850312) (lf 630578719186059272) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105505) (lf 7748380190965030502422) (lf 2105505) (lf 2105505)) (lf 139654822838458) (lf 9150422816960100646942)) (node (node (lf 17044242358287) (lf 78074720927756) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027448525) (lf 945866977925742628) (lf 14027448525) (lf 14027448525)) (lf 3359007) (lf 725164211529007112)) (node (node (lf 11879702695) (lf 693632410356760590) (lf 11879702695) (lf 11879702695)) (node (lf 50033349713947) (lf 945864780647383110) (lf 50033349713947) (lf 50033349713947)) (lf 3506545) (lf 17249026170))) (node (node (node (lf 5033287691) (lf 141300800766020) (lf 5033287691) (lf 5033287691)) (node (lf 4094124061) (lf 111061815083046) (lf 4094124061) (lf 4094124061)) (lf 68727060930637) (lf 8043492070646436053020)) (node (node (lf 30238650327047) (lf 9127100424) (lf 30238650327047) (lf 30238650327047)) (node (lf 14362935495) (lf 909811792090529818) (lf 14362935495) (lf 14362935495)) (lf 1056893) (lf 8043618180232095678508)) (node (node (lf 8191210140627843072142) (lf 9396125708) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119860996235410) (lf 891803992932794406) (lf 119860996235410) (lf 119860996235410)) (lf 3309875) (lf 725164211797442572)) (node (node (lf 11879686313) (lf 747675610717143054) (lf 11879686313) (lf 11879686313)) (lf 120410684874907) (lf 3416479) (lf 747686059164614682))) (node (node (node (lf 774704907479523460) (lf 108862456578118) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8523341883) (lf 14093533252) (lf 8523341883) (lf 8523341883)) (lf 140753663295664) (lf 7896044218846057807900)) (node (node (lf 963870386419851410) (lf 693629117190586376) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1486237360290619402) (lf 945840589646626842) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3482023) (lf 9298113875234985246772)) (node (node (lf 30239321546759) (lf 7453286323483111211020) (lf 30239321546759) (lf 30239321546759)) (node (lf 52232641470487) (lf 97863783186482) (lf 52232641470487) (lf 52232641470487)) (lf 3457353) (lf 801729253887852558)) (node (node (lf 33538661834789) (lf 7748524301755060109326) (lf 33538661834789) (lf 33538661834789)) (lf 14832803997) (lf 7379409277394614468624) (lf 10805084196)))) (node (node (node (node (lf 2617319431) (lf 1157533967026012198) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 108861718052886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 106390194915959185433296928) (lf 6641539518842936737816)) (node (node (lf 113260302041231) (lf 1126015366369067090) (lf 113260302041231) (lf 113260302041231)) (node (lf 1564849) (lf 950380) (lf 1564849) (lf 1564849)) (lf 69827377979483) (lf 6715425577628246376478)) (node (node (lf 102814874558611) (lf 74774575874056) (lf 102814874558611) (lf 102814874558611)) (node (lf 61028197523471) (lf 1125991174495322148) (lf 61028197523471) (lf 61028197523471)) (lf 3424537) (lf 9150666037728258162766)) (node (node (lf 12550791341) (lf 115458251046926) (lf 12550791341) (lf 12550791341)) (node (lf 14564384969) (lf 111058056986692) (lf 14564384969) (lf 14564384969)) (lf 3408225) (lf 17248337958))) (node (node (node (lf 79791760605864921497911300) (lf 1157533967831318578) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104751533025091610) (lf 11945787428) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 909351) (lf 8043618169236979400728)) (node (node (lf 14161207443) (lf 5682236760618164142088) (lf 14161207443) (lf 14161207443)) (node (lf 11953868503918762827780) (lf 7748434234160559046678) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 68727329366077) (lf 7822320294045380313118)) (node (node (lf 52228882915343) (lf 7453124193896525578252) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027432137) (lf 115456103563300) (lf 14027432137) (lf 14027432137)) (lf 3227941) (lf 88519813398536)) (node (node (lf 12819226767) (lf 693632415322816526) (lf 12819226767) (lf 12819226767)) (node (lf 121510733439179) (lf 108859436679238) (lf 121510733439179) (lf 121510733439179)) (lf 3309941) (lf 1157522970835828758))) (node (node (node (lf 24740957921293) (lf 141301337702468) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107741) (lf 11141021734) (lf 8389107741) (lf 8389107741)) (lf 1639378441600868428) (lf 9371657643955939688476)) (node (node (lf 10256632915856673923078) (lf 111059801817096) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 40136939708425) (lf 84670180261914) (lf 40136939708425) (lf 40136939708425)) (lf 2105597) (lf 8855355985369596788782)) (node (node (lf 270361) (lf 6125012663782550487052) (lf 270361) (lf 270361)) (node (lf 51132995625029) (lf 7748542329347709157414) (lf 51132995625029) (lf 51132995625029)) (lf 3375425) (lf 1157516373094875148)) (node (node (lf 1466419) (lf 7305712371992677990414) (lf 1466419) (lf 1466419)) (lf 8191345281055680184474) (lf 3506559) (lf 88521021358106))) (node (node (node (lf 918828892453707908) (lf 108860309143622) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819325103) (lf 16778215492) (lf 12819325103) (lf 12819325103)) (lf 68727329169461) (lf 9297996768450533867548)) (node (node (lf 10330573028833030774792) (lf 909801896485879816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 14631420107) (lf 891797396399898650) (lf 14631420107) (lf 14631420107)) (lf 3326217) (lf 8043618185729653817398)) (node (node (lf 100617059377319) (lf 945832893065232396) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564384967) (lf 7748542335944778924082) (lf 14564384967) (lf 14564384967)) (lf 3244363) (lf 891801246435426318)) (node (node (lf 103366442524850) (lf 9224263827654508593166) (lf 103366442524850) (lf 103366442524850)) (lf 8523604059) (lf 7379454313390888255504) (lf 111061479538724))))))
set_option maxRecDepth 524288 in
private def p19634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1312074c16701d115360c982990ac6171c2a645678532107c61585668d470a642b48566856f02c403d40eb89be137415b8437084a0ac415582a301d61a341c586ef1892204c2578bf504a20f540a9832703fe1a0437487c3107e22043f187fd0f0204dc0fc8beb0d451ba621e8437084a03ac37784dd09be12bc1ea832718922fd4151868d07160adc409825102a61a04216830f05560ac40ff884b111a1e3c40688a310ca22bc0fc8beb0dd11bbe07584e309be10dc21282b1055620bc43c88830dde22045ed87fd0b4a10fc40f872b107e07fc62781f906561bca377c82f17ca1cac41f87fd10e2220c26f8437085a0ac4155888103fe2f6c0fc8875061e215418186ee97cb314c417c0eb0d1a10dc216842505560a8c5f2882f0e56313c1958c4d05f60bfc129831506a231140d24c4f886610b415582a30d76094c06183d706da0d5a623c31f0a1b01542864be5905e1cac21e842d086e0c3c15582b103fe137c458884b111a20344518865115e07e418184bb0ddd1ba618186e897b7311c43a40eb89c21374219842517b631245f2848d091e0e4410e80ea97b7138c26f8437084a0ac41558c4f10f2220c5ed883f0ffa3144195888103fe21d40fc84bb0b4a1bce37c846b0de531466288c4f18a721e421f881e989f138426e882f189e08742474c4f884a138426e8433189d314627084dd08661094605821d189f0e442464bd9840e0792417cbd9105d2f6e27084dd086610945ed482f887a20ba275c4eb0005302e0de81869027137c26e84b08feb029c04a475f802e310a075c83317ea209c40984e109ba10cc21682b105560a8c247848d043e03ac3fa81ff1056313c40b8365000e302c0fc8361002e1bac184875e82db07e40b64c4f89c6138421b8433056a0ac40ce82eb08a9302e15a82b1189e302c0ce4bdb97b6123a627c4e309c210dc219845518160baa624c4df09ba3122626c3d705fd312e1ed84ae97d7312c5f5887898970c7418f8870989309342584c47897622025f5c31b11191cb606183dc8e4b01642c5470b88ae1bc236dc05907760bda251c4a5094616922bcc6d709421b6a286c1370046025c0018beb0a19148e07f82e10af2148a37ec26d02691b360ec80b4867f0cfc1f7843a88eb136c23a413582ca04d2261c25f098503a6074822f0d99152e0fc8a64822f000c2a581168a2308a41cd841f0a2203f2366c3a302011aee0de81a68b4b16943d945798ad215e22d2c4df09ba13843968433085a0ac4155820506da1bf423e87248a271694289468d89c213742464681837a028a299c5a50a65197e35d868d0d02045432f46bb8d9a1aec086870a8d9b044408586cc825f057407f851d025d0d3e1a783669877057c1f585a08e57138426e8215091d147e2e3851e8e53158c14c46fb89ba138c26f872b09c21ca415882ab040a30ec37d450f82be03fc057851f0b8e143a290c5a50a41168612f81308a23147c2e385a089ef13dc28845378bba14da5fccbf903c11c6e27084dd071e123238cc253034d1bc626e84df0e36138438c82b10556081461d86f0987f0b1461f81708a5b0b0461f816e8a3b14b42eb851c8b6713dc2d945b5802e06c22bbc5b50aed153e00b800689f713ec2a74c4580e6001a621c0bb000d17562eb85d49883005416285750a8a05ca61fc5430ae7166c2b94c3d89f6148a61dc47b0f6530e60608006986f015c1794c35869a162e001858b0b5e13aa0a5c14b024930ce1c482d89863030c00345a38b4604c2099c165026513d620f84f50b41167620f84cd0bb61672616c16507e630b22e2c2f9061d13d627a85c50931047e08f8006985f03040914c2d881210ea3cdc79b0f320ae22b0c561053130ae27d85a68b47107c29685d70b3d13e627c85a3083d157e0078a40899f0a64267855f0bb717742ed45258a4a14562e785149853061c0ce4b4196820edc59d4c2786961fe608e85890a4f170c293475b8ff21fdc15c47598eb61d6415c4c2584fa069a0a7c163029d1e7e3ce879f0571308e007800d1481040e0b381028afb025c179850b8a16173c2be4c218012001a60fc34b183b0bd460dc57f0b11306621f89589823097c6084c178b86143260ac0c5148d304e12681a6899f13542674c1189ae0fac14c81310ac2303e2eb852c981b16242e8c5c30ba116361a584ef8b1a120c27785be8dcf03144aa46e5870e124228bc5af0a2d1b8627184df09ba1b9c37284570dc1302e21b842d000e302600b8314980f2fb417b44e989d2000a2a5cbeb0a4d13b600184ef09d913ce279854a980b04dc08e80970a4a2fde2e7850a8aff170c2bf4be589be137425784df09ba2f94258824d17ed15162798544980715ac2c24bdd80062f740b94c0183c62fe41a54bff8b3616325fec5af0b152f965f283ad09c2137c26e84b1046e2ff4103848e97fb138426e848d06de2fec21f889897f70d340f28bf98b1a166c2ab4bf7887e212a5fac4e109ba0ac4151848d091e0e2c10f4bf38aa214f62e6853c97e307e40f145038b9a140a2aac5af0aa92fbe17a8bed800615fc5f5c5c309d12fa600a816e97c72f8c16045818b3616025f3c30305e92f9621f844117c221e25f1c57b0ad717342b54be189c213741c3848c97bf05c40018bdd8a7a17342724bdb891a085c1c84bd9888210fc43c45498b9e15225ebc36f068d) (ReplayFast.packedGroup 6 0x1c2e23685a48df711ac38546f988da1bea346c4a310ea20241c8888909c6138426e848d091e2f841b78207112e1a3445483b5069a16142b5845510c2229416d80150dbb0d84161468d912e0e4426f84dd095e12c465683ad046e32fa2e9c55503c116b626e84df096208dc25783ad07221384246848f17c20dbc103885f195a20ea251c86509c6138422a82db101a00541c8888d11460c0c160857117fa22bc346836f01d616a444c447d85a211521c8c7af196e32f41c8847d0e1a1694233839108fa32dc2d684a3035232f422f83010dc61b742e946e3834a0bf411b83ad094d11f61c88cbd0e3610b42198cb706ca138c27084df09ba169421e843f08d2119c23686e30e461c84246848f08fa220441982d118c111f626f84e109c61c9c15882ab08fa0d8437c88170e5607fa251c391197a128c2d2871b89761eca251c391197a32dc25185ad08ce1184386c4bb113916b665b85ad0dbb1564292c4e109ba123c103843f104e078444e81f91009128e3c584e109ba12341b78cbd0946149423384628a4b324c2d544a389461cac0758391075a0ee417f83250a4a10fc3ec44a38f160e4465e84e309be1c6c251849f08ce1b74386819f08d21b8a38dc4dd09c212341b7834d0b12159438d84648f170e4426e84e1091a0dbc24e8cbd196e10b4212830105fa0eb41f082fb01d60c94292834d0b12159438d877988ce118238dc4e109ba123c103848d06de12ec2508bfb1099149615a82a30e56070c65143918722137426f84af0f6d0e461d68cb709c21374246848f06de081c1c888a10a4a21441a6858f0ab2078440781f91169149639588368723138426e848f091a0dbc1d68cb709be10cc21284b1189608dc38d8391189210941518153040e0ad415882ab043e1efc3e3877917f61e2c29287e88ef31f7429287788f8f0c943404525826e008c02a811d0a4a03923dfc7c717f61efa38dc71b01d5312e26f84dd189532f665b889709c213742478207197a211c65c8237034a21844528809035200542e14cb9997207942ab8bff069221841b088a4997f2fec4234cbd8e5632ee21f882a9973138426e836f0919301602a8023180932de5f080ea996b01546154875887a21d244ccbe1113132b626f84dd085a109465646ef80b21bba659c437084a06f41944cb1802a0b12296c0150a5932be6018348995b12c4257824f07bd2fe61a481f917f132ae0c48be8908b10fc4194827908a1cac413483b97f620ea654c05509d911a623784690df5329e12881a6994b10fc40b4837887e20da2e3c04f0b8d328e12581a6994300542af48b1895e22c264fc3ed07c532760cc81849937075423b4c9985160552021c043046a041264bc3a5073a0b4a3bec77b0efa10ea64ac3d901860d5a649cbff06991e3e0d9878e99230c0c16282f506b60eb41ab4c8f840e0612646c02318d1322e13481cf057132261818769803631a23b3c7690ece0ae23f4c7e90fce0ae2643c361090532161b08a5e99070c1c181897098f70d8463ccc7b0ade15fc179831718f20b620edc1db08ed320625f83e50acd31fe2bf82f498fb0eb41a54c7b857a0b6c16b8c7986de313a63bc34918eb0b6c639c36f05ad30a606281f0830330a40c04c7183aa2fd21e6c38918660b5c19c83cc98df003c00e84e898db0c0c16243cd85ae0d6417283cc98d70074634c4e9185615fc2e64c6783ca31962aa84ea8abf157c46b4c63896e12bc13384c898c305fc22a4c5f802e012a62ec2e305a9316e06281ee98b30eb41ab835b1097212c1624c57858217362e682f2879b0f041e6843a98ab14f43e14c538332060a628c56b0581313e1a485890b0a15fc2b582f30b9a0af2615c84b0581304600d88d6841f0664107818497eb0cec23b4bf398360d2a5f5c19503052f9600d89b08dd30edc3744bdb88960612441c2d905ae0c5c16d8be305e51f0e0c787c290f300342ee4871802a0034484485583f20782425c56b000520fe00d84ec905f13b440fc55703c1204e25c84648ffb0d0405b47e3831205ba3e1c00d02dd1e3e10381868f030bdc37ec36f0de70c5c16c46ef876e0b5416b831706de1ba617b8c1b0b35177600e84ec8baf0b6c16045cf84de13222e6c2db062e0b522e3c01b014e002c274850500cd170e0fc85bd83c22fcc0b945b98ade159423245af802205ba2d4c3610691169e12780c103dd168e1a48c03058916860f285590b05166e1db834c8a470e64291415d82ba168a288c15f0a2115a60ae8c108987135c261455d82ba168224cc4d9093104b60ae812c8263057409844cd89aa133224bc4d9092d02be0b080ae815b058405640ff82be03fa07ec15f01f9130626b84c08a6b15a429a44f18aba13c22acc55d0ab114662ae85188a13157428444ff8aba13fa283c59b0a0d16462e385908ab7175c2ad405b8bba016a2cfc5af0b7914a62d785288acb170c2d445058b86141227ec5cf09f914062e685b8883f169c20f44e58b3e107a14cc5650531016e280805a8007139400144f189e2000a273c4e7000505160ad8144828f056c0a3414982b60522366c06f0df9158e0b486cc817305a405c40b782d202da05ac1690169055e0b1815682a7058c0a9447789c611da082c167020904060b381008993137c264415182c605420aac16302a9134e26e84d2898f137c26344c589be)) (q (ReplayFast.packedGroup 6 0x59c30c8623008204240868647011a0fa4044408d8f46058c0b3864305860d3c2ba80f109e200743ca40898f460104083816702c6188c0b28619021a042c31e808d0c8e036404484ab098219242ec85330ab902263aa87a302ce059430c81630c4601040868647020e0424085863d011a036423f82a90012109c0b4842f07c20d0c26386490aba14bc298859109ee0d8c20d819f00fa18ac18081c718560224056447f82ce058c3118169013a18bc14ac08b0edd036615782a9085e059c1b082050f5218d41ea847f098e1922046c1670c8e058c31181650c32109c21783e3093a12b4255864b0c92101413d855d0a56176c266404182ce059430c82a90eaa0abc15982a10f36005c39a80050012058c3cb812500820fa4046404182ce058c31187a3055e0aa415982a10c860b0c1a7856d0ad603c432284fd0f2a036400180410106063c3b786970f3d02360b18165000a1e5c092864107b20abc154842f02ce023410284c70c6a11fc324408d82ce059430c812d0a6213dc29785910a5614dc32083430f2e058c311800500120d8c20c841b011a051c14a80ac811b058c0b2812507ae1e9c1d681670c460224041808d180d1906002816502c61d543cb8123024a059c31186190f4610d42138169085e1ea41b3864307d20d8409685330bb213041ee86cf011602343178641101b067c17c807c89831274255864904be1302367c16302ca00143cb812507b6048c0b38623084e05a4150876f013e203426986ce901b059c0b18623054214ac29b8147080a192c256870c9013000c29e816902ca30ac0b98301100b06a403e474b887e1d2a400c1a902e51f763ae843f0ed51b3e13d864a869f10d4217834e8c7305a40b386cf0c7200d4302476388821d8a38fc33d0e3d1f66118822b03091f1e1dc834c826b048c1f981348f7f0ba416a47b7932604dc51447b3839a0cd423a4417882e055a1d2c3b906950e761d2839d05ad1ebe1c182d88f17108421583288ef30d243adcc0305851d060e0809d050e061a395c32505f5086610c81868e4f0de41a44723845e0612390c28f082e055238fc1d3013202d238ec3610d190a0e1468283034d1c6e1428c2484cf099c0d2471785f61c5617f86ed85aa0b6420386ec8e27104464c4711876e2fcc385470f8366068a27fc25102510c4e1fd8134807f13fc01f4311862610ac188470d8826134a27fc4ff0ae91c0e1c384928dfb0b7c16046e1876a1b8237cc1a704c6068a37ac19b03051bc617d82d50ddb0e7c19f46e3863a0bda370c2f70dbf306c1a646d9848a069236ac1a70306068c13e822d03ad142e17b850b012d075e0eb826304051a6e0b181650496048a34bc16902c61a12346c64f05891a160de809c8c9f300c1a5454798aa151a2d6c43f109116a60b481630139169641e8441102114fe1ce8525881a0ae228ec3d505f90aae0588017055601e4136813289c7074c0d144e1817e0e2c1aa44df871e0b6226ec51d01f912be0d1827f034911f61f783f506ad076603f807903b202da23dc02317ee145404b86fd01c911860cc82110309039e0738c8a879b039c1e6433f81ce0cfa21dc0e718590ae6073843a8407039c15c420184060a94100445f88c2117c0d483010dc511e615886ca88d3043433f4437858a15cc2df4433880a09ec2ce442d86c2168a212c6850d86042c38143918c9e1a6c088869686cb02c402342f184a20692075c0eb0de90ade00b8c30856b08340f042b18e12042c34542a387120d62075c4590da9039e23e844b08fa06241c880e7111a0ac40d4880101d60b5c1b7885717d2150c2a0888f17fe155415142b181d60e44073888d095e0e4421f88228557005c15b42a397c216a429240e788f60e4421b842501d60b5419480e7034606f41518ca5108a10dc1c8842d061e0c0c37884670b490a8e23e8437072210b4187818909be10cc457880d10ca0c0c2d284e111322f8423c836106ca1c42073c4370722109423e80eb05aa0ca418b82d708f6062426f84dd056a0ac40d480e7033a0a8c457880d10ca2fa418185430a7e16042b282f108ca0eb425d88b081cf0aac15a81b108660ac40588017000e011c0738100854703ac21b8391085a0c3c0c4819b19660a8c271886885470ad415882ab05461a343ad8741001a11a415882ab056a0a8c3ad816f0a7e159421b8391085a0c3c3708779097616b4436468d886e0e44216830f09c70c0c27145a5886e0e44216830f05620aac10285a489c71bc4271846908ce1b7a23dc39108fa062421b842511462024430847b03522fa4075854105aa1554194843f10561cac35d8c0b17c214944238237040e32e223dc8a3086e0e4421280eb05aa0ca40d181bd197511e600a847b08f230fa270c4e109be1c5c22c86d88b4b138c27084df0e2a1c4c23d86ec895f0b5465981a289470edc1a5447d894612bc2d28467095e1be407584e309c2137c26e872108fa1232257c6f901d61a34251839109c6138421b842d061e12bc22a870d09c6138426e8433085a12345f082d106ca1c7c387871d060611e4434470d886e0e44216830f08ae119c37844af81d61a341c884af112612ec44744af89ba137c2588237095e0eb41c884e1091a123c5f0836f040e221c6568bfb10811c2e02c82f68df7005416046f9886e0e44216830f0d1a128c38586fb0df1) (q (ReplayFast.packedGroup 6 0x13540ac822504521b4c383844f0e0a0cd422984750e0216dc1cc84f88943058c0b2865f085e0aa424e84c708f2127c21c82b308ee119c382447982c6059425284a108f1127e0b18165093e11a623486b887eb0f5428e835307ea0e7415c453f839e06c229dc2d505b20b6c1b787788a6f14dc5264539817a030420a815305360a741438281040a07aa29bc361148110460de818281db03b420881528a6702d462f80b68a630154278452f80b21ba2295c05718460bda285c31d036a142a27bc2d706720b6226ec7c707721fe2260c2fd066e0bfa256c00f0df90bde00d831d180d06fe2c182f6829700140a541b9837e06e410144ab82e60d3e0f181a9046e0692141c33708fa0d6429f835681f70d2c60684a68113092414184b6810b10bc0b18169084e02141a1808907be0f7407d834f0d0a1f740298086869f10bc21c816502c605a41288123061e096e002807881f7022407d87a6821306ac2d74089821202240a2c16902c6110421e86851059042621c842704b60224163832a811302240a28697021105160a282950f4905163b7808900aa02141a1814509560d3c14b87a0869f0d3c3ed44ab84b60be40b2816900f2001403e819f0f4205b610a81f0828b096c02a82f902ca05a403c800500fa06a40428163075a05140cf81230f2d05160c381830312051411b81a6828b081c0f285570aa22ffc29e834b028a05b223fc16302ce0e3c078441b8836013c02a875688371d4c0288770869f109c2178c1307c105b6433816d0fed096e1d6808505f60c043d187b1028f000438e414586c21ec2084c109009e1dba084c753009e1d52046c43f10ed02160468109052a0212084c08d02120144027812c82130424046875300aa0512042c10902d2058c0a3805500a202143a94147821202340b48163028a096c027812d0d0a0d3c1eb8146869f02340848145009e04b40b481630d0a1104412425b84b621ca042c68501090a560b48163064a027a096c78907ae1dc2084c109025a01543b7412d811a1ea41eb816502d204b400b80770352059c00087d5052a05bc0c48044852b0a540b48165025a005c03c830102ce00042a1857305820b6c023429781821a6a096c7a9011a0a54096829705f20e1c16c429782d2059421a842f00f200141c3836d06a90a56084808d086a109c21c842f0efa216c02a83d70fbd04b60848295086a02340b4816508720bac02e812d0f12200c44a874700aa0b7c3f3803107b601e403b889f060206a437d856f0aca119425d889a825b042414a8435011a05a40b2843905d601741ea812d00aa1dcc3c687330f260b7c018807900ee0c040d486fb0ade159423284bb0f2104b61eb83d5086a05a40b2843905d601743ea87eb0fe204b4018807900ee0c040d486fb0ade159423284bb0fdd0a56046877f10e6015412dc3d70fc10426046816902c616a40de810904b50a46220843d1059096e0b4816500ba10d421c80790e56005c175803104b6214c21e886284b7052416f819190ee10fc40d41498e961cea0a3c4410fad051615782a905660a843b383d70ead04b608783d710e60b7c3a3410f8fc20b7c39b410985f2027a046c7a7011a03ee02b876e81b30b7c018408f842a1c0a046c69701130abc15482b305421eb421f879e810f208421f888a810b1d8c3ae404190421d143e187fe806305a40b180310bee059c2f281650be21d5400b800500120abc15482b305421cd439787a30f360104043834f010a182c3ca83e9072e03bc046808f01120514202848b0c2502260b481630bee059c2f281650be20564084848b0c2610140a4801b01122024112819104b602b607e851f0e51023e29c853b181e147c098829701f90236148829309ba04c2043c16902c617dc0b285f1024a183c0868796810b0abc3aa82a905420acc3cd80170e6a002401887a3010a063c3cf819102d2058c2fb81670bca032c07d800500821cbc0b285f102b20d3c30583e9010e202412d81310a660a640a180ac810f05940b480310be20014020834f0c160fa40b185f702ce17940668605021204b42958537010e122c309840504f6051a043c00502ca058c3aa8169006217dc2f881090f2e048c00b873505520abc15982a10f3600243d180850322059c2f280fb085e050c2b48251098e1842042c16902c617dc0b385e5019a181406582a9055e0acc150879b0bfe02240ce817f013a1804047876e808305a40b185f702ce1794078860d019e1e52018c0050eaa005c02080870e6a00d401882a9055e0acc150879b0f4600240b18165011a021409286c10f2e043c044408d800a1d5400b8041010e1cd401a80310f460aa415782b305421e6c004816302ca0214092808902121e5a043c735006a0abc0b181650566059c3298663033a021c0bf80ef0cde03343ca408782ca058c3298169013a0a5433540858eaa005c39a8041006a00c415482af05660a843cd87a3000a00240b1808d0d260674044816902c6021404380ad8d0a1dba043c16902c6059402a8057010e1e5c3d386bd101a048a042c16902c6027434e80850edd02363d182a9055e0acc150879b02d2058c0b28439085e022404181090ede1e5c04f809d0246023429681a90b8a01f2046c16902ca0c040cf807c811305a40b28003185614f4180880502dd01063aa80170e6a0014004816302ca) (ReplayFast.packedGroup 6 0x120c2df85bb0b8215cc2b285d10a8a32c422f845b02e50d960d786d8866b0c3415c432783f20ac611e83b918010a8e1ea851d061a318a14fc36113490a4e1d6830105f90a3e2c5834a84f71bc416c427982be148a13bc6d5030d09ce00b836484bf02fc15141c7817a071a076c28701d90966147841680870eac021425787ee1b32114c007008e02ec109c2350201076e10982290fb2076a114c213017a076c0f882610409089614f82ad043d076e05e81ec839b08740c341c7842e07b209dc037066604ec20f41b1871e0b5a0acc013109505060fc84ef0691049e21f87d68223008c603410f870e0d62086c09d0ee100c63ef84350872043c175803082171b7c17a40af83520692056c7e50fd60c0c3ef406180c2058c0b281270f2d01860578165015a018408a816902c604442f681db0cb20cd426d81670c2a1014154842f099219741f282590cbe09dc08583990736194c223865a821705642ce40af815a05940b18427055210bc15083ff021a197a030c16902c610e4159810b0bea018419a84770d69018621c82b308ee02b42528061099e0e6c0ac816302ca042c32883e7015e096432f83ff09f216dc0b485f50d6a119c3d9413b987a03fa086c4d3099212d2030c0af02c6042c05681650282018409d83fd07fe1ac4242865e815f058c08582a9085e135c086406182c6042c0b280ad094a10141ca83990d621aac242865f00c2113427a81630d6a12140a081690bea109c15484390566059c2298691006a02bc28985b708ea11ac35782d1064e069425b82fd03621d44039804480c3058c0b485f502ca194421c842f00ba018418a86ac8283058c0b485f5066a0ccc35a844d0d5504ee056816302ca042c32883e702d217d4252815909f2139420f85d9181e30f409d86b5089e113434886ab044a157209dc0ad02c60594085865107ce129420282a9087210bc26484690986115c3568425187504e615782a90409043626486b882170aa421784c902d20594056810d0bde076c33d8335039a058c09c865f09aa042c20084a5080a056423484b307ca229c22c84570cce19d409d84cf04520e6c2b384f9097e172424b413b82d205942f785910ea200dc01a867308a6198209cc165015a043421c82b3027211dc33d4139821602b4086813b099e04e405684a502d2059408685ef066a10040ac8478827705a40b2810d0bde0cd40e684db080212940b18159055210bc0b38487090a19b407a8677019a08843e4839509921f3c640846882730594154842f07ca132433f410b82ca058c13d84b8815b042c21c82b3015a11dc38240ad82ce042c31f81c70e0e095c0b2867902d218240b186b302b20aa42178293039a0e6c114825f0272050409d80ac8273097c1f58335039a0e6c1148567027214420e3c2570216059c31f81650cf205a430481630d6610140ac82a9085e071c11282210da61bfc22784870e0a197c19a84c908a60ac438083eb073210ca12bc10b02c61acc0b282a9085e135c14941c7821609e41c881c702ce18fc0b2867902d218240b186b3080a0564154842f05660a642b0851304ae175438082730da600d426482b1089a0fac2618705066a116405786d700ba06c2139c10b04f20e440e3827284f3058c359816504f609e432f84870dfd0e460b2810b0cf2058c35982a9085e097c149c4c9056109ce0b3863f02d218240ac829904ae114c38042578a420e642ae41c782d218240e481cd0da6113c382410b880a05a40b1815902ca127c0e3810b04ae17ec1498419083a0e541cc839b0d8a1b043648273090a197c1c884030d4607240e6869508a21b1a201c163044a114c34a43918bc21332139c16302ca09cc13b86a9090e197a149c163038e042c0b485fb093e0a4c34a8035039208940ed86c7066a143c0b1816505520acc02e805f03620e42149c163038e042c0b485fb093e10140ac8165055210bc26c84990526088411486a90d92113c3638335090e197c24486c5080613342ef84f90992128224cc16302ca126413b84b98cbe096612c8427054212d42694499838e042c0b481630bf610e41598499039a12e224cc159038e042c26c82570e52147c24f849901fd157601b80fe89b3058c26d84d90d8e113c36444b988ee1b1a24cc1c702c6042c24f81690bf600dc22586c0884b017418a41c782ca071c3458259885e0aa426441c782c6059432b8275093e0964212868904520e6c0e341db88720acc23b41c789ae05940b485f302b210e424c85cb0d46071c0e6866903b61a1a212c4b9093e15742598405114e05940b485f302c615e4343845708b2109433485910ea200dc01a868308a619922c8c169087210bc0b3859108a63024022459182d20aa415981670b6a011a2bcc16502d217cc0b3844f089a199402680350ea1157625c816302ca195c24f840502ce121c242867101ea033425a87d2880b109c150849d09a6101227ac16902c617d40e686b4899f058c0b286b7021a19f2234c16302ca11a2252c16302ca059c30b810d0c41128608583eb0d95127e0b1816502ce189c085861c88f31364114839b09e9101621782a9093a131c0b4816302ca10e432f8479093e18242508405038e07342bc81db0e0910160b28679085e0aa424e84c70e120fac12f81630d66101413d84d502b2133c0b186b3080a059c31f81690c12)))) (q (q (ReplayFast.packedGroup 6 0x121e1fd8a42890b0bfc17d83ad06021a32241c1bd04ed0fee21e8a4a868f00ac2c58726840b31fc2b741e9876e1c941a3416d82da2662099c13300ea07a2036c13300da07a61f982fc80ef01dc03d83fb026506b60d681a481d703ac10281e888fb102464f42a38ae616042e686fa84831efc0cd8183030a122415142058fb20804120820488cf15cc5ff845d98ee0b0a0f4c0eb03d205b2215c33505720c8417d41e983d20a141bdc37b053b0e1c24b4269860631a2119ca0506c22802059c0b3065107a60f4820104820814119822b092107a60f482010482081414e8233045607c4126838d08550906120826903490fbe17f82fb080e0fbc1f0444f93b60d844ea434186460cd2118c0770ffa01fa0f4c005040207a411883e50682081414e82ad089b070c0d3442b89a6123a118c20103d213d40d281a704d20814118823305461efc650853b133d05b6075816d08990eae0b2816900ed0d06135826906820eaa0b6c20102da1f641028261042a30a21d5c2a704d609a405b807682ff00ac276416d82fe05b40f9842b138e27f44fb89f513f2005463685750ae215142cf8173090606a425d89ff05e206944de8237049a0eac2614433832a080a215c9a5132612e410081db03e6263c21e80150e4e117c2c285430b7e15ac0b9848319621174506430b840207a43ec81a504d208120f3c26904c206920b6c1e704020c2c130816c86171f6410241e78fb20014100820503ce0a9c1358269030a01fc03b819b061602da1e0c4bb094d0efe1008205049a08ac6144285818a0802080c28501cd03ae219810101d50e76379870a870b10f44df437d85be30aa19cc58305920bca0bfc17f087a113a0bfc9fd06c227da080c339132613d42338997099e13d41ad810106ae00543b7817f085611f41e183c107e61184003837d002e12bc243417f932e0d6c27a810106aa133c1ab80150ede05fc1a8c46106fa06940d184af048612120bfc407002a1dbc1f1846109aa0df4257410189ea03144cb84cf0ede118406280bf0186001400a837d034a068c2578237036e135412981e306a20e141328557085210ac080817f00fe01dc2b983010bae14ca1a8c1a506a20e74187807e86fb06a40d781ad0b7a080c10381bb030d0d460d2839d068301fc1a08076867313d43b7833908ea0cec19a82fd05f60efc19082b8866b0c2c19a433b86461eba19cc99309f20d4427a835b06ae0f541df8355080e1dbc1be82b906160bec19c833b04ee0e142448c608797066c0c24353835206bc2de8203040e32721a8c4f5099e00543b7835b06a20d4c1ea83cb077e136c15c849b0922123410d84d289b7001418582fb09860e1419e820700f606a42de435186a20df417e830d09b513e623384f5853e267a210c27d08410b9e17382d6873b0994099437b86f60e741aa44e58e1a123a26dc2ff09821492210c27f030d065e0cb820286db1084211836c832f08440cb8184845f035435280cd0c6d0406117810081ab036c06a861e892f0d5426d835888070a2c0ab42a385a2125c27240eb88660a8c20180ea89df074c05b44cf899e2692272c2d117ea115226dc3ed06d911d61bd82e505ad098e131807c88070e1c16b82d909ee111c1728491091a086c209870d0652147418683d506da0d4a151c9a5054610cc075847508ce100a26cc1710ba6150226ac365040606dc5f544c393be10f44f34385830a061c2248491091e0e1424cc28d09a5125e0ea8454890f121c15381b70e31121e05b8203035e01f2201c4cf1342265c201899c890b06dc10142a3890e10cc15180ea87230cf419542a388ea119c26782a3092a0e42233c0c5090903ae219849701d6267a221c5450ab21282075c0eb1349100e00a8c6d060615d424c8c3e81d7130c4c9836908ce133c00a84030aea15c42a2855917fa167c0b881730692120c0c481a906de061416b82070886078407589e48807005420144cf83f2265a233c015133a2684636857117fa0d2c1db84671321130e26189a4899b07e425044c39326130c2b88bfd06960d241d6836f05fa0bfc26082d7061a0c8c172876f0571130e00a8cb105860c0416d82fd05f60b5c190836f1342130c0a0899689871dbc10a846106fe07ac0f68187030a10ec13f800503ae01fa25fc1850892124224cc559093112e621e8a08896f0edc17a44b38a8612962ab84a1893205c224fc57117fa1c9a0a0c1f9002a0d240a085850a7a15ac0b9845d1961117e2b98bff08bd12660c48c8f03c1125e4cd8495887a268a243c9fd087a2842242c21503d911e61f282e90f7e066c1908183030a326c24484548097066c0254475938e10f44e7446b897603ea234c4470921119e10a80c103d9117e1a482cb0585114622889da88b700a420b445993a20d844e54451887e2842227ca1106c22822226c44d087e10f44e9444d889a2762151c2a307aa0bfc26084130655113622089fa87030b941c082d68867265421f89a2884b265420ec43f139d106620b858f0b35105e02c84f0880b0edc3854403933a31b44d043fd87fa0d1a200c0bf131d0ffe1268c5a87fb16142b58cb087ef06a438743e787aa147414182fe87cb0ba416b436b876e01645f742b583f20ad21b4c36b08520da21d5c3b718010e4600a89ff072227e21cdc2370366069a1cac36f040e125424843918976) (ReplayFast.packedGroup 6 0xdd44e0445f8baa00542eb85bf0186117c2fa805709f517d601e8a8c88bf005422f45d7888200f454980570be517562ea85d70be117562eb803d0baa009c016802b01d600542df84890ae62ba45538c6d017e0d8457545f1807a2c141648027005a0ef22ebc015018602ec2dd85d50a260d8416645d5802a172627685be8b7702ec2dd8027005a00ac2fb45bb807a2a4c164c01509e215d42c1830305e60b2437d45b38026252201ec03d07f5045e09b84eb022e14a411b8119034e0eb42ea45138056144a25ccb1708c712244e5404b953202fc513403d807a02fc0628463143600f4231804b004e00b40e5404b897200f405f80c30096118c0fc80110b1613b40288a14839702fc0e58400897300f405f8463144d00f601e8463097216be51180bd14d116462c880bb017a2bca2c8caab01822afa2b6ca23017628d2289c0271366122428944b980960044231803d144602ec2dd84fa8097118c01e804b12aa02fc4a24463807a118c25c85da8a0b10540a944b98972030c2318505002229f42df817f00a2013c22086108a0b118c2fd44b988c610f401e8ba488c70054015803d097215b42d980c30a0a13b402884628a0b16cc06285430b9201445358015000615ac2748505000a0c240d58c2b095a019c2d782db0b2223622e4c5b3018600f423145b3807a17242a185b28b93005427680510bc916ce2d9846300a20054001856b09d214140028a95061206ac61585c900ce16bc16d85908b670304534456d8a3a12e42b68599818600542df817f00a2013c2cbc9910912175a2b6c4b90a3a005401e84fd8b7e00540bf804f09f7110425ec99f0912296225cc4b9009612f4062894c897b012c01e86e712f112e601e804b08ca147400a804b0b7e251c00a855d009611042fa446581862552231c5e5018a28b21dec991091228aa1bac48915dd0dc613784b4807b00f426142cf86c20a3a165c3610e4d00f62f8803c83f707ec05e80c11352122455341fb83f602ec5718489137107ee5598489135d076e18480511095072e2448a188327265c2448a5081fb0144278403d8972184c220828f007a296c53581db144900f6009845f0b56150c1b0843d08820bb418485a3058a0dc41ba82cf059615b442584fd00a2051c52581ab08ca118c0b9816f097a12ec0e581fb077a16642cb84fb187a16cc0c980fd0f6600f225cc43d06f2184c00984b906122a7225cc4b90b45184e21e804b12b10b3616782cd0ef109b613681a48c232b9424489ba8c1f2b4c24489b68c1b2abc24489aa8c1728f424489928c130c240288c2a8c0b0d844ad45f18be2012c21e896f0c0a004c59444dd826e1372302c43d0be22ca42f8843d00962d0c4b783090c0314dc2d18379059e212c02885788bff212c27883010b1e31f417e45f18be2005400885fb809610f44c045f7936a122455d45f5926e12244a545f394be12244d2445f86c2117a2f8c43d14f610f455085ef86c2117c2df45e594d2030451a45e197ee024a2edca77018a298a2ebc4411455175617f85cd83660c5c286404b8096130a2cec59d00aa04dc18b84e917ba0bfc29381a9075a069411b811c82db10f457c404b809603140b685d5018602fc062816d14da1e845168a1b0882175c528459f836a14320b6c16d094f00541fd416d8bb6030c05f8441058e167c0b6843d094d167e2cf85cd0bc21e6451485d7149517862df855d0bbf10f451c45db818602fc5508a3b144e1ec42eb85d98882297a2ebc2c7091209dc0b681b3188d175600a8a3e8b3f285c2cf8a148ba7005451e45cd947a167c51545cb802a29322e4c4ad11c1171621e8b068b7f07e42c545bb953228d42cfc1f90b3d012e02584f88b6f0f6c17f459d80aa16722cfc55d0b15144e01685128b3b2f741fb850c8b23062405280488b17150c2ab84aa87e70e6c0f2407f800a0c3417e83f300fd15760138ca889bb08f426e404b887a012c53d4391804e14c2147ca27017a29ba0a0c055051d012e02582fd05f61024163849f0102050215eca1b017628b20a0c39100f5012e163849f004e0c040a080bd0aba14dc50b83790e4e161c2c285150ad60af425682db0882012a2aec0c1017a0054013855d142a289c02a8361109515761bc8015004e11042b283611476297c02a81371856139c164855c828305041fd4133833604ca2bcca170adf02ec51440f988820de4526836106922ff42c385710a2a0af416d82df0097001451e88d703360614025820701f2038a0a0c43d060215bc16586fb0aea15142ac801502822a822b7c43d060212e42b2ccaf1961107e20f80e101ca30f42b2455d97ee14542ae4565844203fa2aec0970f1e0392299c0bb144914b62a285590955144e0158ab6828329b40fc84aa82430d840a04045808e011416d81890a59044e08980e480db001417e82fb00f60cf405b81d9054e04840364133843a061203dc0050a2601ec03c826d026514960cd8c8e8a472cc421f8b128a3b10f45504513800a0bf409080788a2303ac4f744af89761bda24fc4af02d91066015837908310aae16f8361093e0b0a109c30f055502c605880050425143e12681a484e70edc02c828e842709cc109804889f310f454b44db801a236a26ac361151112be2578a87087e122452a44c3887a29ea25cc361154112be21e8441094f2974244c6970905)) (q (ReplayFast.packedGroup 6 0x24da2e5c5cb0c22251c192806d147211e421f8a2a8b97041c0608611129a0c940368a6d08f210fc52841b594de172c06081b48c9710fc58745ab969210fc5c04571828215c400a8ca107ca090430f45a3887e28f22b8c07b028216ac0da8361058a168c29d857106de2ff41f282d706960b6c17283ad0c9619443298657864a2a4421f85f08ca71dbc45d899d003a189c30489368ca3008c65a464b8c2223545148797064a189c4c88533128d06d63d88a9314761c5c1928aa1062e269428681b3036a09dc52f45ab820e03043088a6f147e1e8438b832506c200544cb85650c42008c1b784f105ae013c0a382e5129a0eb4313414180f600b454483610b560c0418481408c8f10fc5bd4141805a19245188a431502254400a82fd093e0eb401181408b5701ec016864914ca28c426a8a43150232c430c85710b562ff41a583a5075a2a2c287824d0c8d19260608a648c8f12d40d488128c8b047406d81e48c8714a408e463f836611ea31bc1e90dde15ec16d8c5080f701ec18186370c7e0d843218001189e0dbc1f28ca08c8701ec18186370c7e0d843158c6d0ae616fc525843f0c1518fe2e5862b0c7d1906377801d05d2243a31fc5f30c7b10fc5504637805a18dc00a8a428c6f01ec016863506c231b452185730b7d18d60168a888c5f0ba4377462b80ae3232313c2ff06820bf230ac137184d076630a82c480f701ec0ec4623864a0a5438b45cd8e2e173413b41d983be0762310c58f0aea117230ec43f166101ee1b0861d148a01ec30fca3d016f10fc525407b891205d40168a430f32182c23c82770e2e008c65081b7064217fc05b804f129201ec18083410b460b94639461d86c200b400a812106de16fc2b9861905860b6c16b8a808c3315cc5ff861799621856149834a83b30d0c06481d9020e031a307c0230a6112de4e7880b096d0fce106802900aa04dc27684e70aae0fcc23d45d7977e284445584b68bab124413dc2890e1907660168a4d152609ec3f78aff03b212dc4e041d984f602040168aff0fde2c34002843f14be11e42d788f70baa175c17d8321087607644b283090a65175e17c86ec8bab1fbc17f82fd06460c0419a853312c909ee0168a890f622a8421f8a5f08f212dc47289a50b5e17541e383d105720c8413d45d58f620bfc17e8301068214cc4ad45af85ca0dfc16b45338356171a173c37f05cd12de39583250e290e465108a25051e0b2450a4213885210c4109437594d6031454a41fb80b20edc5f341e980b212da016c02d03f614ca01ec5af018a0dd2016c1fb007a00b405e8a24807b07a4062803d03f62a520f4c1fb005b00b4535403d807a07ec53c8379005600541c881e90a5f0d8454f43918722117e0608a36872300b45c68b77005600b400a82cb0b1e11042788057032500f601e8a8f03f707ec1c88c1508be14bc0fd8591949a0b24520452f872203040fd8a2888bf07ec2ea439183f600b451f42c98606128a0dfc05906360e440df41538502054a0fdc02d059207ec166ca63017a28720fdc02d08be14bc18181fb09460b3406285ae859b0c0c0fd84a3005a0dd20fdc02d03f6164406180bf018a2aa20fdc015005a0d8422082cd0bae07ea297c03d0c1e02f4510445f805a0a3a1bac5af017e286a164c45f05920dd40628a77018200ac1638379145e166c297858f0636105c24f861486eb00b453142c986ea117c0168015060617ec1648617018a1792164c02b00b20b2230bc375002a117c18185fb005a184a2fdc37908590dd61ba85fa8c2b00444a7437586ea117a309c5e5018628b21bac02b0592016402b861301820dd2309c02b0592015c01684410325184653380c11465117e01e8441087a183c06280c11606117c5e18b9f002a00f41b087270b1e0e442f8460f887a00b401e8b808c03286405f8a588bf710f45d645f594b2030c515402d805a130a2f8ca57091226722f7ca8d017e28822ddca3301862a3207cca17017e291a016c02d002a03e4299456d952a02fc5124533887a2d0a289c0c3148d05fe54a80c3146d00b607c802d02fd129e253856d017e2852253c107018615b20bfca9f007a2a3c54a80c3017e28dc5128a4900b205fc2df402d81f22a7c1b084a70a2614cc51b82730396009c0168bff0b7e182a289c361068e1c9c02b8bff0b7e17d2253c03d151d03e625380f8894701641db8c1d03970d8425140f981f2144c2f783030be201642fd802d0056182c0e585bb097917ee16485f58882182a2f8c0270a620c6c2c18c368bdf01642f78a4d14be00b416445ef891229344d280270591144e28980150bab00f45224599887a2a42289c03d0a2612242cc843d1671166622f80f9007a16fc2ae899c8a2700f42208a5689fb10f45e544fb89122d7a07cc03d01f213ec27e8ad712ba0c0c02980130a260ce661584f10671144e013802d0c1d13f601e80c3148a0c0c52389490026180227dc0f909f6144c2dd84fd017e28542cc894689fb00542b684fd12c116ee00a85ee8a27144c2f8805312c9144e01e8b0489f700f418881df018602ec2dd81f906d208042ea83030dd60d8428984fb0baf015c16445d5802a00f42f78a8c8b77117c2dd805312b5117e01e8a9281f3117c07c8597887a2b7207cc45f018600f45228579148e0c0c01580f888bf117c2ea803d1466015c2cb43758882) (q (ReplayFast.packedGroup 6 0x197460b858b06be0d7404b809503ee07d409e813f015202ac2b3433b80da012c19d80f90c0201542e481b50036234c05f88e0808708741c78043036102de1a88015016d0d4631e83110c4601b41a88361022e188403d841c86a30cec02a80250b9203e219dc40109550c4603685ef05df29145498117802a184207ac62302c61c5c13b83231931010e0c2804301e902060da88f280f70094298406d822e01ec061806d05de02041818a3d0f3228a424482770c1601643db8a4b0366008c18e857c85df05d4036861e85c3083441742ad802625aa0a7c43f167d01ee036807b148d04c61068c66810302040368a3c822f01b45244081822e0204061806d148a1e64514860b0e2e09dc18b81b30a1a11e4650411780da00b45214081810201b403d84b900aa045a040c08100f601b458b408182620204036807b0972008c036807b029e003c0da8900829f09a459e4131810201ec098800f14b201b403d8b3708f22402098c06d00f62c5c040806d00f612e4036807b10062cdc38b8277062e06cc28681178a262b62036c2ad00f601b408b80c50979045e08b806d03be01ec0a78131055b01b4062807b032710fc54b4131802a04c408b806d018a01ec52c8a8d0f521732098c06d018a077c03d85e4822f01b4062808180f600b4541406d832600a40988117010201b400a807b02fe0164634830306e9064e098806d032505fe4cb862314cd04c608b806d00f604c40a7c65906e904c609880150102045c03687a114ce1c5c18b859f14d904c600a802301020154276854309ce04dc08b806d14a204c40c48be903520b8400a8081022e01b43d08a510b9a299a08bc06d005a2992040c06d00f6184a03fc5450ab21332036c06d022e0054040814f00fe05fc01485c900b20ab4547417f802a045c0a7807f010201b4188817e855b0144311865282ff296c00a85bf10f201fc24481b51199053e036807b02fd02060368117005a02040a78213887e2eea0a7c01500fe1982040c06d00f600b404080c315f902060168bb680db045c17781f9002a03240368029041a0ad42e485c30aa206ac29e8171031e10fc040814f020e01643298623125626241748212829f01b421f807b01072a5c0618a388103045c00a806d041a170c0d481a3034a09fc01485c902ea0bbc0fc807b0192020432c83f30b76070c15382ad0566074c11281ff0e2e180c191808302ae1a7a036c015022e16fc177806d00fe0cec0a7831180a2016418889950c4617c2188c4890ca5053e00a807f020e16fc1778879029e265431181fd12160a161c383e4829f00542df88790b920a1417781f9019212240a783510ca6017418481ab0622170c06b86a086a3122423c88ba867701ec19d805100b20d4431184fa86a314444a0433b80f621e419d89d50c4607f45af433b891206d4465407f804601542e4406d80f601b425e80c3077901b603d85f500f6045c17780810cb2005401185c9009e0d440fc807f0b7611d44a38479067601b43cb833480ff1f9c58089610e2e09dc1918321037606dc1a9807f0b5e0ae21a8c0c314b2030c00a81f908ca1ea41a842ef85de0054016865f041a170c0d5843f093e261a177c023002a01ec2e48055005a28c401680c31505045e537853b05de0d8c08b805500b20e4c3118397887e2f2a1c9ca05005a10fc2eb41178052005454f8117134a188c1348a9286c700b421f8bbe85df14ec31a81170be507f618182a2829f058c0a781bb04ed079e0f387d903f9045e08b8a9e85c3015400a802309d614a409b81a5034608dc0d9811d0a1a0bbc3154131830a060c103863e822f196402a8015004613ac28b80030a0604dc03d802d15261674251811703ee0fa41c983630b2a164c29a857702620c240d585330c12019c19982e087270e4c1cb80e08cc300b45ab848913f1197e0168a550912266a1fac2d909ee0c8c1fa453b8a7628ea32cc0150caf0c0c315453b80f6030c54c44ab951a188c4cf445f85b61bba114c0eb128501261148048840b0814162407b88be01ea15dc3b705750e761db805909e20aee2c785830b360dbc1ce407b857601ec32b84ab0182196429d83170e2228da255c6570cb2188403d8a4914d612ac54f465d89e2188232dc3db05f90aee22f82ba832f06dc0cb445f802a196a15dc6570576117c03d8a8e8c230d8431084ab83f214b222fc62300f6268215dc45f148a197422f865700f6188415d85450ab2184425581f9178d197622f807b06c22f1a22fc45f0cb701ec524445f8cb2128c03d845f00f6186453585bf153d19661b0807b153d195e03d802d15091926028893e8c6f10fc58a41978376065a2e5c58f0aea212c161830105b60bf416b83ad17ad16463f181848a7300a442544a38046015409b84eb109614a418082fd05f60eb418b811d07370e6c28643cf84de12c215dc60f0c41090618186368427084c05841418c4e0f3c1e2842a80f7050403d82bb002a090215dca3f0b220304514424180f605041818241057618ac29c84a3077a15c621f8a388a7328ec2f9802906d50aee12080c10c56064c21f8a6c848300b43248a89094628c20dac24107c9050603d8141068615c41b481b50b960d8400a8ca1057628fc52282e90f7e030429c83250f6e1afa2e5c07b028215c41848301036a0d84310853b0b96183c32b865381d6) (ReplayFast.packedGroup 6 0x1ec42e6411d82361dcc4608141003a057208bc0c903be047406e8623007a001c00481c906c21ec408b8b1c8393046c4e18773005205040aec4bd1271037631180dd036a11842d7815d06c21ec438b827706460c840db81bb0572080c1e286d9048a0dc20aec0150236036c3c888d10282007425e8942823b10c41bf82e509361244112871b043e11dc116845481bb005431185af01ba0d843d88a5f022f188c0a0871706460c8415c83c505fa0fe425a8237026202ec23c40dd802a046c06d89db0f22283c014814103b6250a048c0dd022e0d84599801506c221f424189fd00aa008c09b84eb0a2e02441d6834505fe1304072832b040e1344206849281230d844fe8055002a008c2748c1709da150c307858f026e21fc43d803d069a04741bb8237047608e40d381a5036606a4048850d17ba2fa419681c903ea0a3a08bc0dd02ba045a124c02313f1057601e80db0ff6120c4e38c210235045e599801510fa120c08d89fc81bb144c288852301b7005408b40bb80260144098400180022a8c00080db176a2f3459d8bc902420dbc05d40db820e0d0c06d824901ba057205dc2d7088e02ea0aec03d000e00240ae8361142622cc2e6424997822cd41b0801502b9037619283ef0675036e06e80db0b1e15d4124836106e509261a58349075a0dbc17e83e506020b14658800f120d0006000824917960c9c59c4249849209740da8623047a0ee401e8007001209f402a83eb08d60d8449a427d88de12da12ec35106c22efa124c23d08da0d845b68bbf168e0054311813100aa1142000c43f0002092408381df04fa0974161c3611525097611e83b907d603ec50284bb140509265b083271629000612e844f0c4608f41dc803d000e002416183a50b1200042e882490781113e11e83b9020e077c01e827d023a0d8419383eb138d097621f84a90c4608f421f83b90686135c12e844f06de015426e44d7847a0ee41f580fb08a212ec4eb44a996260c9c5ad446f864e28421a8c23d074a0fac2c789fb0ab20d42236c23d074a163c2ac81e5041a2d641f5862313b10fae11e83b900aa18521b9c43f16dd0b0e167829e823b27f402a8023026e04742938c2109d109761b0834316b60f9419d890f089e003c02a846a82bb077c083827d134e046e02a80230bfd037621f8b5c81b71564236862301b610fc58f40db802a14b430781f9142500061bb8373077208f41d282b101f616242c2858f09ae0974293856b0ab2079406e80db097a309c08d800107d60b14161832f02b911b65ae8b35056a2f021e0c3b9047a12a4236846f180a27441e089cc84930d242c781df002a14b430784ce83af272427d88fe83831a5c0de86bb0822068c124819903ad057e00a8778822b0454072415b843607040c340df82b6057c06f4567876a193c636453b887e2a1a29ac43d154514c62ba858f0c2d14a621e8a5c81fb004c07e451386c214465df843f16b509f60de86f90d76302c13e82528a072ec421f8b5489f7066c20844df87c20bf225ec01300a217fa25cc05709d901fe00a836100fe188223dc13708f512ae01184f0894f016402a8a008947003c2ee449f887e24ba23cc055128511d602a8131805204c2235c01d18de13ac61a85270aaa1912232c3b70839117e5828057138111761828c78883b13c461a85830f0110561b0845c88032f3c21f8b64864f0d8419343f3887e2a8a1f4c43f159d0ef622f83610eb6072a1c9c3b505ef015c17b4391876e2d8a1bac3f702dd0d8e10e8215018d02f62ba858301790d4e21f8b5e86a32f64605433b864a0b6213dc055004604dc13d84ea86230ee411e82cf80aa008c09b864309d50af62ea848c851f0d7c1ae856684f7145c072420586c211aa0fec23d180906e621f8a908343015c63d8ade82ff03240ef80c6827f080c0dc8247034104f621f8b1681f3090c0d781a0817b0c0c02c8c5681771244246827b05b102de18e8c368157006c29840438086073405b84df082a3262036c30300b2220a01ec02d007a2a14016806d007a02ac07c80bd14ca290c00a80bb15022a241b0811783f218642c540bb805a03e401e806d015602ec51882c9151103e6016803d00da287a055ca1f017e2a0a054c43f177102061db805906060812025c43f159500f6036804b007a0af405e80c1142900f6025806d007a041c05480bd059e0e44311898f00aa0204012801b143211e446940a9809629ac083804b00da00f414782cf0592299c31180ab02fe0154040802501522942055c04b00da00f4167828f0592299c31189af00aa0204012801b0156294207ac1a905e102de26f804301360732054c38f0086087405440818102005427885ca815711e44774081809601b450b80bd147d012e040804b0ade02ec03684a7022e28ea040c08100da012c2538117144d02060368a168097012c055811700da15b405580150096020402c81fd0b7d02ae040804b01560b2452440ab80da03e2025c081149a00540258241153d012e036804a81531c842494097870e0b5a040c0b7010200542af8095836a28f2040c0b70622188c19d862301020d8408b8621132628f423c8c110a610206040810714be03d4021408180da02041b081170c422abc30684790a62006c475408180da293455d85f700aa01b43e787cd0fa2020438b827700360c5c0d984e909da))))) (q (q (q (ReplayFast.packedGroup 6 0x1841ef83bf07fd00d612087bb1042007401a8811052e1f5c40a80591052003c13440358fe6090415782a103be087c41887bb1042058c154816703f207fc01a822f01aa0e1c40a803d104a04bc0f4823b10520c0c1fe419184820abc0b481630542059c0ef820d043e18a434785fd019e00dc36882d10c7105160a2819084fb0934614419182d2058c3428190829305a40b18685029109e61db87a884eb05a40b2801700f109ce3b080170e7a036441c426d863a101212ec01502e1036621a8439058e0bac06c425b83a2157c006873e849300340c78bde848b2fc40068c6484830904016824102c6059c077821d052109063d2847f047f00f43d14035801a05a40b386330c0600d426c4233847e21bc1198876847f0c6c18f888a845b08b440a423b904220941db87d6847305a40b2825a84670c6418e877e845b110442941e9884e058c0b2842f024a048c12883dc83030abc1598180807700f40f44039804600540b4816302ce015409b865109da150c5f48735007600e42f14045800a01143cc4229804a008c3dd4225802a05a40b38c2b00060b6c29e8cab0099088e15982a1089907a615482b303d216d400341f7801e05a40b181671856000c29e87c317d21dd43dd8039007604dc2f141f5887210bc18741e9988a07620f0c43f0f9507760a2881a811b110404641d98032001a0ebc01b004a1cea0eac0130ea907460078734839300841be404582d2059c02241c5830a07440c341ad87460e9c1aa418d80aa08fa05cc1dd0171054614380f302a10406115850f0202304a0c5c18b15c22b641da8ad683172d041dd83b9166d05f60be8b6915d60eec5af417d82fa0ee41da8ae882fb0e44578416b818a0d5a0aec26d0245050e529812f990a2962050c09d0a0a028208cc053060a0bd208ac59b183607a2089c409057103fe1dc82ce81cb073c0e440e3982e1fd206fc1ad0385016e089805a80e70d8408b405b888210fc02d800100522cc456e880b0b5e12dc0e2811b009e25ba034c0710625016e08c820d005210fc0ae8bbf00b60dbc1f2893480b7089c08c843f115a05d45df8623041a00a40ae800105da04541af835d03ae163c2ba834d075a0bf418082c100b608dc0d381a5039e01cc0e1829b0a7d016e106802903ca04c42a985570aa214542a485070a7a038c07280df00b60dd40be405b841a077c0648175031a062c13c83310666016c2de81a90346069413f81c303a60754112860680b703fc28f851b03ee05ac097872900d2050c02d41d7841a00a40ae851909e6156429680e301ca037c0f281f703ea09d411b80ff034e14840d98299031605f20b0c0570a1504ee0b0813a839304ac14581c2838b17fc1b0843f168d046e08d83d10c4d05760c7815d03ca08dc0d381a5036606a42a3817c82e710fc493415f85ca0cfa08dc627078e10aa08ac53102be159428c8559065e038c0f0822304f10006089800081b710f4471402f88221a5c0ad81990865000601781150002106405d848901b6106427e40db86c20aac1a38055119100be08a8001083202ec1bc802f03360f2c208820704f6075c20c87870f0611040158379068608cc5028727068e07e406d858e822b02ec000802b06f205cc2448115038a0d84155811a838b24144e882df00aa08b208ac02b06f2076c08a82df045a01540288228822b04541ae835f03b600ac1bc874f0e9a234402a813709d630d41168517076207620b9c0bb000200ac1bc803d03360f2c2088007040e005c13d829f097a24da08dc11b118104560ed83790236057c16f88d0817702ec089c009044d036e28c85450ab205c40b9811303c60714104820b04721532057c237015e2f7205dc0010176036c20c802b06f204541b082cb05560d1c2c3858f0392242a06dc0bb0002110411d83610556036c47c423b8bb20002116cc35052630aa0e4c5150ab20834089c11303c902ee0008419039202ec113801712a5089e01e8006822b10642208b6081771064015837900a213ac1a38c350a2e0d845b0820d022a02ea0e4c001007a072400341db86c2036a0ecc2dd083d07260158017039218144a480db088225ca0e4c4bd06c217620aec18f0aa615442a4853d02fa0fdc3e1411986c20ad42ac8530800300f46108119000205740e4801d073907260da81c9059201fc48141c9848224ca0aec00102ba016400e8c6f04e615fc1b081fb1779057608c800102ba0c0c164836b1252008c0cd841113f905765de892506c2066c13984110491046608c800102ba003c00a8013007a0724164896d0a9e240a0e4c62f1209057608c801500022ccc1648b2e823300040ae8119077a072420b858303f62d1208cc3b700b207641b081cb03f209cc2c485850b1e30042c685270a7a15ac2808559047605c40b98cb10902078411381c5060a035c2b4811883b30e740e4c0290c810576000815d16660d841398029162505761db805902ba0d840e581f904e616146008091003a14f4280823b0472206440e817102e6120411381c50a9905765ad802909aa09ca08ec07f1549024601482e08003000404882ef000202444378bb3165a0054281848313ea0154011860f09d6163c2e0855506c207e42408349072a078206ec43f1761024606e8090822f163c2ba81d881bb00f41a1862301ba045c0da85af000e002408e836108b2) (ReplayFast.packedGroup 6 0x6a40048031075a021414a812d09a6023c04f408d810e1e8c02281e1011a0a5c3ab87e50242035405680090e6e31ac018408d82c60594042819d010a01840b4816302ca1d5c3f2807d00ae067c0864087811a07ac043805300a21f92043c427085e02340f583e30f46004c05d804503c205a40b180cb0d0a021c3f287f10fae0c140148bef076a1f9c0b5835b0a71021e04681eb008a02ec3d180cb02d2058c3428427085e0f8c00981e102ce04ec04380d101a6045444f83b7019d04561dd8bee81a7109c21783e303c2059c014882502fa0454069864c81a305a40b18685018a0d640b5835b02b20e1c0684087808a02ec3d1808d03d6032c0b481630d0a021a067cc350d86033c326413b860a021a065c0cb060a1e9a065c427085e0f8c00981e1055e0aa415982a1019604ec3f287f10ee21fa41da81d68277059c0ee87850f2604ec1dd864c83bb07840ee888503fa227a0eec1e1059e03fc1db8890827707843c28789022a034c1b540cb884e10bc1f1801303c205a40b18167018a0d640b5836f06b6032c39888910fca1e1409b82cf0c1e09ec31285f907660ebc2ba8221057e0e6409d40cb884e10bc1f1816b06b6004c0f0816302ce07740f4877107761b0c32680cb17dd07a600981e883fb0eec16741dd802607840ee879283d70a5c02241e983c20776011884a811b011414b808c824f109c21784de811b02340228427085e0a840ee82fd07c207a426987ed011e049a0f4c42703d60bea0eec1e10f46004c05d82fd075a0b3c3b741818ee61f0c39941398ee61ce414a80d90ff504c618e876a81a30784014802b103502ee11b8045017604e462d40bb80c2109c0b18165085e30bc1f0404582c605940ee87a3008a08dc045c03d024501160ee8045011602ec3d3408b847e07743d187a90f4207a43cc81db0f6101163d181dd02c605940228085007a0492022c7a30116011400481210ea901160ee808b0f46011418187aa808b0bb40fe80d1008a081c3aa80d782d2059403e80d5033e0602022c16902c6034434281e103fe05a40b180d10d0a05943a9807d03520112045c1dd05da07f43d1816902c605940b38013060a0344098820701ae186c31285e700be18b40cf8045011618c206bc16902c6004c18280d10d0a078411180cb01ad088e0b4816300260c14068868503c205942fc865500be01140ffc02301af319c06b404582d2058c34281e102ca1ddc0f285570b02128c17a8733075a0114092413182d2058c0ee87a300260c1406882ed03fa07840b28131044603342fc865500be07fc34c422382d205940b3861b0bce017c31681ff833e061a06bc1e101ae1ddc255858281a3090415782a1043e03440f0881101ae00a45f6413183c2058c0b386a70c76032c274857f03fe035e42782f502c605941d683b5024a030c42140d183c2058c0b38131106a07fc11182f50b0613c406880d70c49088e0b18165075a0ed409280c3104907fe0f0816302ce0794353863b0aae032c27641fd884e058c0b2842f00c21cb409140e381c613a20f5c439065507760f0842702d2058c154842f0542094c03083ad07c60bec0d383170366077441c87df10d608f4602877b0d0a0a5411641dd85420aa41298427085e01841f181a703660bec18b81e102d2058c0ee87db03d6004c28687770d0a0a542d241eb83c205a40b2876101aa01e465082730a1a20f414a877683bb0a841548253084e10bc03083e305f607743da81a703660bec18b8061075a02340f580d519421e5c0f0850d0edd07ae0f0875703fa1d4a0eec1e105420aa41298061034e06cc18b808502d2058c00981dd0fde22cc286823d0f2204c4342883083bb004c0f082a10552094c213842f00c20f8c0d3808503d602343b8802309da150c2ab81dd0fae13343ea41dd85660a840ba81c2811b0a5404681dc83d7004c0f081b3062e14340f541dd82d2058c342829503b907ae0f0816902c61ed43b7823d0d0a04c43ce41d780462fba0cec0c1024902ee06180ba8323009c276412182d2059409040d5802e035413a41498022013c0d48bdc828b00445ee40bb82c6059405d412180f2035601d83aa81770f5c09240479826011c01a844b017608540c240bb85660a840e1404785ae00d412082af055210bc150836f099206440238207043e06d41c3848b0962318c12d823704a20eb40a480d4808f06441b78035008e025c090823704a2075c12080c7033a1e8461080ba824300d411140bb8176205423a87de817705141208229017604843d540bb900602ec3ea412197e204842ab8ca90fcd075e12087bd0f8a1f043dc87cf02421f2204fc1d7059e13b43eb87370faa150c3e14047884e10e416a8329008e061c0d983170796025c12d809f03c309043ca409f813e06763bb87710f1200043bd4191885e0aa4264803505660a841268c130962122c0e181f1061607aa06ac2410f7a03543bb414997f61ea206ac27b0fb5027e2868796808f09441ed8060806b00d40b481630d0a0774046803582d2058c01a868502ce0f9414a82e9008e013406a8009000a06241c381e90f3a1e8404f814584821fbc3e788670002226a04fc2410f2a1e6410681f909b100d60b481630d0a09040a48145052a027c01a81e1055e00d415981ff033a06440c7843f101507fe2d680d5884e0aa42178297049a)) (q (ReplayFast.packedGroup 6 0x6ec0b882d505ae01042a0836f0aaa0d340f183ad046e069413784b509c9029e10380c9007a00b45cc891f16a606140c381c5091216bc2308449089611140dd89f30206123c16a80410e1a045418b83650db2260c13780bf014e14cc06685e908ae17aa0c6c11f041a082c1048207007a00b45c98ba310b221745d38b27169e07e40da8185030e071423089190312112422581b3001a123c0cf82d502e2110c265828d062e150c2a085b1174a1264020855508e2127412a81e308e6158443c855b031a05fe24489ee823f047c01e802d14e606d40ea8a52823f00f40e9817f000a29e40eb81f910aa154429e88db001a170c0b881a90356063c0d181a5129e047c52941d7807a29f208fc489036e047c11841d5887e29ea0e9c03d1481074621f8b2882a305440f840f7843a03da0e4c3f10991008616f802082ab00440aa41138752044a09dc00f039102fe005813a808f02fc0234115882604520cfc491081e123a0cec43d12c505b601e816c832f0e1402b843d160500be07c802e83072c345d68bd300022b420c0c33706560dfc022417d82d62df42a58b2282d7290c0fc8a8882d310241e283210089002613e800907fd059e1db82f682cb086c108804082c715cc5ff841482c30c0c01d415f8ba6294a01fc0c10496017a010c021095a003c01f4127854a06bc093415d801a20fa096c12d000d05665348a6f06c2298a0abca47153207e4534406984d601a20a8c261084207140a84155861206ac2dc82c482a31f640204137867a04da0a5c8cb117a231400088be828f10fc471414180ae1b8a09fc40b193104ee027801b014e17842734115867a1c7c09b81d3051a045209cc24d00bf07bc02f81f0826f026427740b9863a0c1461b405f8456069c0d2871b00bd028e64c80f6813b027405c80a28263150c12e40e7824a039c094412d992a0f64178825104ae04a2093c1a50346091c121811a82430f6c27f4039871600e208dc1b70081045626981c306ca023a089c43107420b5c195411188120ca2086c31d00ae0442085c4c504de099a080c39f0089039e140815681c3052c62140d984ca098a06bc3db04a212d205cc33d017103560a8815481a714dc52340bb85d206c2023cc3304be0e240238381081202ec27b83c30089033e10e838f019d0346121815c819f0b5c0c284530921032e46c81f911c902ee1aa847d06b102d60f881ed08420984020400980120402056c00902bd027e004811a8127002409f408f8012065a046c0090281022e00483f4810f0024313408580120f9a03ec009066901e6004834080cb0024141406380121c5a030c00904ed017e00480e6808f00241e6404580120ae2020c009040500ee0a38361183d00e610e84be806f0ed4085403580120fb41b3838709ee044c16c4031816a158c2714009807600d401b803102c6059411f812505f20b5416d8035052a00c40b18165006e049417c87bf007202143d18301000e002461540378f2e1e8c01a842f087200c418a80d503a200ec14a8039008a0c0461582db09ce14542748c1703c201043b7813705aa011c18b80370125011e16d81e118e60382020c0310f4610e4217831501aa1cd201dc0310f4600ec21c842f062a017406a8041075501163cb805500a200d401887a300761d543b780d507560a54020c73501b21e9201cc09f03c100d60fa80318f4600c400481d502d2059403c4031806200e432d81e1084e10e417e82fb006a0eb41ea831700821e243b880010eee011c195404183c21e5c1cd82ce807300e4018879702c60594128808a807300c40228039006a1e9c182876f00a2078409b80410b8e1cd41128798808305a40b181650082195402f85f8808305a40b1816500ca018c2f64039806200d4020804503c2041c15782a905660a8401c87530eb2106c16784ed075a155c030824d0ec22fc43b64039806200d4020804500721dbc11c81e1059e0eb403080d7040e09ec1b787a706b209e201cc16902ca01f413a81a9006a0abc15482b30542021c02a80030a7a023c3cd805503c202343a283030071023612087c303ee0c0c410408784821e143b9878d0e66016418181f680830114018816902ca08dc0308085000614f401a808700821d4c3ba807d035209d40c0404180c20214001853d09e215d42c18427085e041c1ef816902ca023411c807d035209d40478c910081023e3a488070f8620a2046c1e1026e01841d687650eba05843b54087846e018404284e7000614f42788583075a021c3b2870b006a04c43a94087806a018404283ad02d2059403e81a904ea069c0d9808717d206243b781e10a1a08cc647847a810f1dcc3ff87390a56202a022c031006a0784011876e80630784213816902c60594217804501761e8c0438031020e02341f180610eaa01f409080d5033e002404e808f013f00740118732811f109c217810707c6023c04f805503ba05ac1ad884b0f4e0c0c1dd88a6813f1e141dd8792811f078416787850f1a01641818bee811b021c3aa80450f46021c018810703c20bf41d68127018a02ec0b4816500fa048406a8009059e04e4046802b003a1d0c14a8732811b00240d4808517ba000c0f9853d03de05bc0cf81890b521ccc3e181830ee900c60228297010e02343d180bb008a0784213816902ca0a840938757068601f409080d505fa) (q (ReplayFast.packedGroup 6 0x7e45d540d789d62ff412681ef03e6029e1a6836f07ca068c48d40a1860e0daa044c025173a06ac5ee81f3174207e40448b7280cb2e445ca83b7060e0bd2015c02b004a267c0128005126e00940328305076e1c744d24065804a2672015c02b00ca00ac050800500e213c42c1899f01722a5a050c005151900ae00280710142029c0158c18814f01c42758bfd05860d2a015c4f1005502861db80050371022612681ee80e3016402a86488063083413d40058882001403880310c3901c603b815a800b0014018814e80cb10fc4c6403181120f6c2db865b00ca00c41928005088202a2018c0a1000a00c405380710205029e05a808880cb030c032408980620014050810280e305d404440058882035c05385b701be0c940e3865b07b601c42db8325000a191c02d804a80e3310c03880e081bf05d406b80a701130f6c1288ca70112037a03ac65b024201d41784005800a30e20a2c01112a1035e05a80a7814e15c205acca705e202d406b40bf834e05240d240a7887e00c45254069802a136a018c4410342188c05380310342023405f81750702067c0148145028e01a44f989b113ba054c4634147801a051a0a2c175014e0684018808d070200a40cf8145017d029e04180318342188c018819703ba065c0ba818d014d077600f8025118d01a61c08343020e015421f84ed0aae01a45bc82b51585065e018814b807a07620a2c343020e05140a5818f032d051600a8343020e01540ee40318342188c0d080bf02ea06340188145004a075a0a2c031014f10fc4c08b79175a029c5d44031802a0f943df836f064200c40f08145060210b431e41e185d20f9400a8343020e0e041d1804d0312065c02a802503bb10fc278807300d1065e00a8343099e13d40cb817083af10fc4f841d383f2068a0e3c43f172d068605f843f033e2efc5bd81db172d067e03b8138832f151408b418d849a143c6098149839e070c14d8148817f10fc05f40a783f2029a0adc3d5021d02fe0508bb90c462f4c5048055004a01dc09c8bcf170e07e412480a7125e020c4c640a180ee0212041c0770a9d00ee00e841c804328bc0e38021007612245198015014210f458489bf0606056a01dc597004100ae2c18118804300ac010803d038e02fc51880cf1466122401d801500fe06d4041403b802a2aa457a8657137100ae010834314662b54015818b15b60c0c01d8ade805700840e38a3315b60c0c015415b804e0ce209dc01b00ae1072052c1f9001a0302041ca331616270422f8c8911ed00ae0e081a1136d008651a8a2f004200ac21e8082805706345184021838e0dec519803903a628c40158a37060600840cb40a180ae0e12010c15b037a104437a80a10312029401088d4805728c400a813b005603240cf413b955a0c0c064813b03ae13ec47441d386f6074a048c1f90121075e01580271351074e2cb8ad482f707e40bd84b2838f15c451541b185b61b720d1c01f0491067e21e8b08832307e41b08c00831b00f41bd4183842e0e3c23481b082f7015c0c8417983e6071a0b4c17902f61362081c43f160d03ce0fc810281df03bc38980f2817f085405f413186c200540fc84670261054e0fc815282bf150c0844153801a063c10684d88203101c080413596ae10f45b5412b89360af2078c1350255035606a80f082a3102c20141498a7e069a0a2c2fb02d20bf208dcca701a2046a022c4f7008a0b5a08fc0150559045600a800f1201040e0c7825c808b0b94022406983062e3a002c005049e169c32d83db00d204a2066c07706f5032627484f10afe15d464840bf82a207b205ac26f0a7d02be10a81c500ee02d43ec81ec805302fc01480ae817f02fc4d6801f117902fe0128023017d031611a87228183006c04840bf803623b2057c023003a230a053c051015d025e21f8b108123000c276853d0949022e21f8ba480ef00f40168a7300ee298c16680c1018a28bc0458a7500c6188c18b8a7b133210fc5298363030e06cc2868a41036a136a045c03d00ee298c0608a2f0bb60b340168a7305761bbc0488a5308b60ba40454091807a00b4539807714c6030451785db0dde03141b18bda80ef00f403b8a7a8117136c5204077807a00b4539843f14a6033c50e803d005a29cc05381d30186032401e8097088e0ba405f84db00ee0dbc1c182d114fa018c0fc85c30352022c47a891700b2069413d809102a6231c3408908811700745178a7500b220ba03bc2d9014e074c04b82e9088e02fc17180c309221234144841300ee1c340458489065101de06481df007a087c15280cd14fa00f426d81f909b2063c48d81f9007a00142e184d9035206ac0c788b700ee04dc0d140cd807a00140af8b5116a6170c0d481ab034625c409b8076817f081c3724097812e029e01e8a41031a047c1068207007a00b405383cb16962d4c1f281f906de02fc2c7815f0a5902fe0a18348815f06ac0a240a7831a047c1068207007a00b40538bab017e2e52053c18d023e0834103803d005a029c05f8915169600742308185030e071424480af089206ec4f5804f091e067c020897b06ca126205fc1f9007a02fc4848185030e07142448461089206ec463848f033e0104011849906ca1b640a488b6817f07e401e80bf14a502be00681f9015e091205fc00d0a5a163c0c28187038a0624224844b0332) (ReplayFast.packedGroup 6 0x10fc0668a5900620bb40ef8013003a03340bf401d807a00d400e40318066006c00680cd00622d3c5b38057019a13c42c180b706062d92018c0cd00620bb40ef8013003a00d4078403385da077c0098032806b00d40a58227019a267c20881bd18a603e40ca8041012601ac3a04035819a04540198057003609a40668a9480670334470401d819a01340788115004200d4019890d019a00745b24033819a013408a8033120225ac23180cd0156160c05c8b3e8067033408a805900a601ec0458059019a01b405e830318d214242a280990356042401980668133250420881bd181603b404e408b819a1224503407b819a232c45c8411060a062449682a302bd014e066811500b2014c05280ab017a03345e84053819a0454066892d019a02f422181f9126100d60668021006a296200ec059019a01b405e84f1003a03ca01ac0cd148e03340268115006a03344cf81c118162a6c54a8207047a037405e4035819a045402c803502ba150c2ab8157094100d602e80cd0069013601b8013036a16aa024c05700a624ea01bc013148a004c01b802b00920f941b7838f144208341618bf9152501260098a74806f004c0da8a568057033454640258b0212ca009c0250092004c015803d0a9e3064029843f006e2a8a012c02b019a064a009c02b0092004c010803d004a000c0ba8ca704a201ec2124025804a015c01e854f0006029c634830314910126045804d009203c404c8053129d02661f287bf06de0c5c3708a7e8093153c00b875f05ce0f9417487bf071a012405880b2811700ac00181d080cb033452c404d8026008201bc3b5060a026463a8036805701dc01581b50a9e01346418a5300ee153c066894b00a604bc63c404d80ee153c4ab805316a20c142978c78805703340da8a588027022c01585ab011600ac026808b00562dcc081803d0a9e25dc009810700862af4307858f0aea0192026c04d13c100ae05d808b005610fc59c402b811602ec0158015000601dc04581030a9e043c1b081f90c4205a415880fd1315043e04583968177040c04581b5169a000405d8ab48207022c0668bc3036a0d4a080c04103760862045c62f011501361f282e90f7e01341e5408b836a022c1f287bf071e0c5c066803d0a9e047c02c8401060602f4179857b0ad60b1407a845b07d103d60668142811703340458b4e81e70e3c55b40f1819a29da074c303016d039618380b6809b066c37a80e900990266009809881c325a40298b2481330c145f18118809b026402640df8642317206ec55903c9035e21f88f881ab28f40fc8a5e81a301a42af40c996560034490400f8192005400788fa81932c840068910817f10340c040a98846044a053c0150b65028611e85a10db5026e5f288f081130224462802311dd022600d801d135d0146061812c808b03d40104031807a29da001c077011200c41788ca7000609440228050811300c40018251194e01ec028c4410a750116003801900de014409481230792026c02282d505c6040203dc7bf0a9e026c06880f080a30f4c0a681248063308401840478b92247a018c44100a20dec028807b000a00840238059006204e4044891916ea035c5d34089893e007c02c84f1017a10fc5e7405180f60014010804700b2014409c8089122a2dc400f85c91731022602c8173003e0324109407b806214ec1f283870325014601880a8809713c42c1830518b20462023c0050062037421f837b178500c66108031008e001401081d50c7a0edc0fc81cb0322161411b853d10020692018c441008e0014010802b009603744a982c308ce150c01880f31525012e02880dd072e07e409881630b9205dc40f4047808e005409c8a62808f00140108343008e04e45318a6b02b20202023c13914cd000e03b8002806b022447040318a9e237a001c005000600840ba8251194e0bc405f8031039e06bc0e1828d039212c2018c251194e0394178400996f202f45c54003800600f40ea40038882000c00280090062003400f899d00b2266406489a08063002445d8009000600d44cd4009808e01a42208003000a00240dc80a700f6160c050836f071600c402540098012000c00280a7870e043c14e83550862044464b40a186b20eb40a08a86808f011c00880150a9e253a023c0470142000c220802500aa13ac2aa80a7006a035415a8b9901922a7a06acac101922b22053c1070716029c27040478142000c0028047002a29d2023c441008e288421f803106de0f945d84047808e2a02053c49706da06b406a40a18882028201ac10f070e0b9c01a83548143000c14280098006002453240898a9e2552001c003001a004400a843f1302153c48e402b887e2e7a001c4410112000c002802b094e04e42a78a0b13c6074c4654089800a000c2538139004a10fc5c385c917a5000e001802b000a022405380a081af007c2e440a783ae029c00f86ef087e0ba446740a786d610fc1818a0c814327e44fe82c913d502264fa81390a9e278450288c903f2063c0b8854302c627b2001c005014e022402a802509d62ff4001856b000a04e405085c91525029e02a802509e2160c06e826d177607ec5cb408980aa0222050cb7300cb10545c1402b800a00ac53b807100ca25f44bd893d0113009423240659332009427584f117fa160c0328089076e028406b8b77014e)))) (q (q (ReplayFast.packedGroup 6 0x8415b8950803b009405c401b863a149405040118002006c46e800d0062155c2a1816b0941003e0078001001600445418a81003a0054539401d876a2a1c0868133143d0046000803900120004545801b150600040088393150d00461da801103f224a200dc00100162a02008c927004a0502005c0010016006c0418011012628c2008c0550021006e0008a8300022a240ed8a72801700044a8804f00360f2c1038001028a04cc00585c90b86008c0d58ac880172b34011816b0015006e00d800112a1006e000804f00232a2405288dc801f00040048a8a801713b45ee8557069d000600089970016013400080cd001e2dfc489800d00b2033400d805718d20c0c5c2400f801601340088001001e005446c801d009a236400a839314cd003e008800b009a00045b9800f0055002e00581b500120184031813703ce018c1918061036e06ec06f85af08c2021c03e8041021610ec0d780d904e1002e0da8001005e052c031831700c206cc0058974805f00bc0ec402b806a244200ec03517010046000800914e100060008999019a00ca000c0090002004400a801d00562a440098053006a2f52015c03711c5007600880150002002400e803b00560e4c009402b80020044015807f152500ee066811d0075007600a8037003a237c00983b500fe033c08688f2803b00dc4734011800200dc066800900b2004448e800d175e00d45cf40118002033402c8037001200440068a7f072629d2008c9171242015c1da804300d21072000c1b50002004401e81b500c2018c0db8007037604dc00c85af08c201e40258040802303340da8919002225fc0238af700aa029400e4011836a0042000c009009200f4003807f0032011c0678a3b0002289a024c01100b601a4024894f0622011c517405b80c60c5c0308137036e06cc0648985008e2bec2868ac50702022c03c804b835e03640d2404780c206dc0dd80a700c50046031831700c206cc008804f0016010c0234049819e2872021c0cf00cd00e600688dc801301dc004402f807a2442004c02f14ca00bc01c800913ba03344f189e906c22784075893b00921172004c009019a29a2004c039009a003c0678461011200240108ca705e209440dd81b70236010412c83ce8013015402184f106de15d400482d7170606c45b940098b0609b4004404380aa13c42c7859b06922e0c1b08b728073001c0da85af011a0062017c077005200e401781b500c206dc0dd800700c600641b2808d008202a45fa809c805f00e4066802f133200ce4cf807f134900be01c8037005e07e454980cb006629f2017c03701a2010c060802e808701540308007004206dc00c82f104a20d94037808b02460544094402f819a236c01788e08073010c539808500ea00e4068899b1462015402e8a88808729cc01c80d11502266c46e8057003613a42bf8a8501d22a1a01cca890072012c6108a7300862a0a025c99b0096153c4a8404b80722a040fc80110886160c025802105e206a429285c280972a1c13680b9172500e62a7895113360214028807100b605140258039143d00ce0198303153d01760ed85c90036248a028c051010a008202dc05d019a0144042802100d627d40388ac7004600440488bb28097033430780230b06012c5cb80e5172901665cd801316e9010e0be84d50886045a01dcbc500262e22017c07f11c900a60028a4a803f10f45364005887e00140578a3c800b00a4243802f009a007c0028094805f28fc0178487003e00ec46b80131326015c06980d105da006c09d816709d60eb40108bfd04a20bc41a4836f05b21e2c2e784b4807700bc243801f0076291406f806100c606cc0dd81b7062e0264046836505ca02a40208c9b013500ee31b8005147900be24485a280530334243401f87f6007c0668a42803f28fc2d1803b149e00bc243801f009a00a4030806303660c5c523823d077201646028042805f121c017801f947e291c00f84870052293c01d85a301a208f402c80ff0087010c50b4059938a000402189aa807700a4514401f947e293c24380290c46062c010803b01a2016c31b805901ae007c51e405b847a302c10381e50ab20aec522403b80262cda014c029090e06d42d1402f8c460132014c0d1147e121c01485a3020e00ec0098a4f005e235c1da813b132500be0de802e8077006401d401f803e107201dc01305da089c0038b2b01c223f42bc83b5007500a60688487148a02ac32580ab027a00a404f80ab0c4610a403d84c700da016c069820106d210fc58c8b1d01aa12ba02dcb2b163e016c558406d80520e0404f4029815604f405586230032310c014807b015a0c8c04b80b1075a034c1a5858f00da13c2058c2fd0626039a056c0ab0c460064621802905f60bfc1d683d101620dbc05682d2816330d4036c43f00d902ae244806100c606cc18b809900c601840db81bb0912029e04f812701520104638809d85ca026e0cc84548133006411389c511fa25a4005c01b0015025e01e80968127030c1eb8c4d09820cac20683588117083c080407b85360a9c0e186f88017013c005407580ea02d2036c9c3009e259a035c38b039a01ac09f80f680d70e2c1ac400b8016038a033c8c70046026a029c057014900d61da813a8067005402b8768802703340098a468063006c25c401d819a2e9a009c0cd152e) (ReplayFast.packedGroup 4 0x4c5af400980160024032400b94ba10f452a400994be076c5294007888210fc003400189120002002c0051635001e0668a86800302bc00083fb0002001c00a84c2800f000424a800b001200040038027087a00340278959024e023c37a400d8b922a82003c0090002009c00385c90a39001e02a800d02da001a006c04f00aa005c0ce40098012003406d80008013000400f8011000200240bd800e801300242cc8000801300240008019058e024a00cc00f000200640ed84f88033130c0004011892a0002007c51d0001002e00f80008013000400f80010016000424a80010bbe002411e80010aba155c5f8851c8013000429a80010012002e00680da8013000424a800b001200042e2802d00a1002e00080090aba150c007800b046e069c0d281b7035205bc0c4818502ca09bc25a83ad037e1662007c055004e172401680851531002e2ae85570a8607941038187030a07140dd818902de06a436c800a8013002410e8077030e03bc062810508460e8c0514009800200242ef82370aba150c1a180c7000e06940d381a9036e00641b281650b210026000800906ca177c2ae855703ca081c0c38185038a06ec005c199008100261a180c703b10006014800114ca00044cd800100160024007801115022a2c5438a73002a2a240fc801d0036)) (q (ReplayFast.packedGroup 3 0x1401f80088017002c52c400d8002002c006800114b10036000801714a6003c0098005001a188c4ca824b002a297c03981831572183c576401780ee294c007813914c2004c002800d0c46092c11b801514be0d8425d848502aa03ec19183ad07720bf44af830d017e04ac03e400d80ee003c09c8a610026092c11b800514a6005452f800d097604d2006c36101f60eb41dc82fd15ce0c042fd800d02f22a9a009c00f002301dc02f400f80120012005c0cd001500361b08437190d00260008a510016002407a8a53001a0134438800f01aa295c52d830301020114620400f809a21c452d800d14ae159c530400d819a) (q (ReplayFast.packedGroup 2 0x10fc001800500522a8453681db14f5000e00280010052000c01f8011046e00245518aa114720ee454e820514f5001600281930001001e0048aa1001229ec0038005152e0ed40b08a9c801310fc0004007800200a400183f2800b001c000c0010a52003452b8a55001600240108a53000a00541de8a5e8013) (ReplayFast.packedGroup 0 0x1c00081b90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19634 : (runProg 6 (evenMask 217) (s19634,get4 s19634 0) p19634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h57 h67 h69 h74 h85 h114 h116 h119 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s19634 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6372 u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z7145,(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,(R u48 Z2405 48),Z4816⟩,⟨⟨Z300,(R Z6592 u122 122),Z300,Z300⟩,⟨(R u96 Z1601 96),(R (R Z7257 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2970 u50 50) u57 57),Z5147⟩,⟨⟨(R Z614 u74 74),(R Z6799 u82 82),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1924,Z7461,Z1924,Z1924⟩,Z3361,Z5712⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6997 u98 98) u119 119),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2224,(R Z7708 u119 119),Z2224,Z2224⟩,Z3668,Z6136⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6418,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1419 32),(R (R Z7180 u10 10) u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2472 112),Z4926⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z6652,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),(R (R (R (R Z7287 u10 10) u74 74) u119 119) u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3109,Z5238⟩,⟨⟨Z651,(R Z6847 u98 98),Z651,Z651⟩,⟨Z2004,(R (R Z7512 u82 82) u98 98),Z2004,Z2004⟩,Z3437,Z5833⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R (R Z7048 u10 10) u74 74) u118 118),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2274 112),(R (R Z7745 u98 98) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3760,(R (R Z6190 u10 10) u74 74)⟩⟩,⟨⟨⟨Z165,Z6504,Z165,Z165⟩,⟨(R u85 Z1497 85),(R (R (R (R Z7205 u10 10) u74 74) u82 82) u98 98),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u51 (R u49 Z2591 49) 51),Z5013⟩,⟨⟨(R u65 Z449 65),(R Z6734 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7353 u98 98),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3181,Z5272⟩,⟨⟨Z740,Z6894,Z740,Z740⟩,⟨(R u112 Z2071 112),(R Z7551 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3493,(R Z5992 u98 98)⟩,⟨⟨Z1191,(R Z7079 u122 122),Z1191,Z1191⟩,⟨Z2327,(R Z7795 u122 122),Z2327,Z2327⟩,Z3849,(R Z6254 u98 98)⟩⟩,⟨⟨⟨Z262,(R (R Z6552 u98 98) u118 118),Z262,Z262⟩,⟨(R u96 Z1546 96),(R (R Z7226 u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2756 u50 50) u53 53),Z5077⟩,⟨⟨(R Z534 u9 9),(R (R Z6757 u10 10) u74 74),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R Z1843 u52 52),(R Z7410 u82 82),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u112 (R u96 Z3309 96) 112),Z5558⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6939,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2144,(R Z7609 u122 122),Z2144,Z2144⟩,Z3615,Z6058⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7120,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2344,Z3886,Z6314⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6384 u82 82) u118 118),Z35,Z35⟩,⟨Z1363,(R Z7154 u119 119),Z1363,Z1363⟩,(R u112 Z2429 112),Z4854⟩,⟨⟨Z305,(R Z6612 u118 118),Z305,Z305⟩,⟨(R u96 Z1605 96),(R (R (R Z7262 u10 10) u74 74) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u123 Z3035 123),Z5184⟩,⟨⟨Z620,(R Z6808 u98 98),Z620,Z620⟩,⟨Z1943,(R (R Z7479 u118 118) u119 119),Z1943,Z1943⟩,Z3380,Z5745⟩,⟨⟨Z989,(R Z7012 u119 119),Z989,Z989⟩,⟨Z2230,Z7717,Z2230,Z2230⟩,Z3701,Z6142⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6430 u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1432 32),(R (R (R Z7188 u10 10) u74 74) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2477 112),Z4940⟩,⟨⟨Z359,(R Z6688 u118 118),Z359,Z359⟩,⟨(R u96 Z1650 96),Z7296,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z3131 u53 53) u57 57),Z5253⟩,⟨⟨(R Z669 u69 69),(R Z6853 u122 122),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z2027 u119 119),(R (R (R Z7527 u82 82) u98 98) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3446,Z5870⟩,⟨⟨Z1095,Z7053,Z1095,Z1095⟩,⟨(R u112 Z2285 112),(R (R (R Z7759 u98 98) u118 118) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3813,(R (R Z6206 u10 10) u74 74)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6518 u119 119),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1507 85),(R (R (R (R Z7210 u10 10) u74 74) u82 82) u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u116 (R u114 Z2669 114) 116),Z5019⟩,⟨⟨Z512,Z6740,Z512,Z512⟩,⟨(R u51 Z1771 51),(R Z7365 u118 118),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R (R Z3210 u118 118) u122 122),Z5304⟩,⟨⟨Z749,(R (R (R Z6903 u10 10) u74 74) u82 82),Z749,Z749⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7580,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3500,(R Z6010 u118 118)⟩,⟨⟨(R u32 Z1218 32),(R Z7087 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2331,(R Z7811 u118 118),Z2331,Z2331⟩,Z3863,(R Z6274 u118 118)⟩⟩,⟨⟨⟨Z273,(R (R Z6560 u98 98) u122 122),Z273,Z273⟩,⟨(R u96 Z1556 96),(R (R Z7241 u10 10) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u51 Z2794 51),Z5097⟩,⟨⟨Z548,Z6764,Z548,Z548⟩,⟨(R u116 Z1854 116),Z7415,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3321,Z5617⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6949 u82 82) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),Z7617,(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,Z3620,Z6076⟩,⟨⟨Z1286,(R Z7125 u122 122),Z1286,Z1286⟩,(R u48 Z2361 48),Z4747,Z6324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6406,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u123 Z1395 123),(R (R Z7167 u119 119) u122 122),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2434 112),Z4866⟩,⟨⟨Z321,Z6626,Z321,Z321⟩,⟨(R u32 Z1627 32),(R (R (R Z7268 u10 10) u74 74) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5197⟩,⟨⟨Z628,(R Z6829 u98 98),Z628,Z628⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7491 u82 82) u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3395,Z5800⟩,⟨⟨Z1001,(R (R Z7038 u10 10) u74 74),Z1001,Z1001⟩,⟨Z2237,(R Z7733 u98 98),Z2237,Z2237⟩,Z3710,(R Z6158 u122 122)⟩⟩,⟨⟨⟨Z146,(R Z6438 u122 122),Z146,Z146⟩,⟨(R u96 Z1450 96),(R (R Z7193 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2481 112),Z4970⟩,⟨⟨Z380,(R Z6700 u119 119),Z380,Z380⟩,⟨(R u96 Z1654 96),(R Z7319 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z3153 u117 117) u121 121),Z5262⟩,⟨⟨(R Z697 u10 10),(R Z6866 u122 122),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u48 Z2047 48),(R (R Z7535 u82 82) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3455,Z5923⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z7058 u98 98),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2308,(R Z7772 u119 119),Z2308,Z2308⟩,Z3825,(R (R (R Z6222 u10 10) u74 74) u122 122)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6532,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1512 85),(R (R Z7216 u10 10) u74 74),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u116 Z2673 116),Z5062⟩,⟨⟨Z520,(R Z6745 u122 122),Z520,Z520⟩,⟨Z1796,(R (R Z7392 u119 119) u122 122),Z1796,Z1796⟩,(R u123 Z3249 123),Z5357⟩,⟨⟨Z772,(R (R Z6908 u10 10) u74 74),Z772,Z772⟩,⟨Z2122,(R (R Z7592 u98 98) u118 118),Z2122,Z2122⟩,Z3553,Z6026⟩,⟨⟨(R u96 Z1232 96),(R (R Z7092 u82 82) u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2336,(R (R Z7824 u118 118) u122 122),Z2336,Z2336⟩,Z3869,(R Z6283 u122 122)⟩⟩,⟨⟨⟨Z291,Z6572,Z291,Z291⟩,⟨Z1570,(R (R Z7247 u10 10) u74 74),Z1570,Z1570⟩,(R Z2811 u53 53),Z5133⟩,⟨⟨(R Z560 u67 67),(R Z6769 u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7422,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3327,Z5624⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6961 u98 98),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z2191,(R Z7688 u98 98),Z2191,Z2191⟩,Z3637,Z6110⟩,⟨⟨(R (R Z1306 u81 81) u121 121),(R (R Z7133 u98 98) u119 119),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u112 Z2377 112),Z4758,Z6346⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z6413,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1403,(R (R Z7175 u10 10) u74 74),Z1403,Z1403⟩,(R u48 Z2457 48),Z4911⟩,⟨⟨Z336,(R Z6640 u119 119),Z336,Z336⟩,⟨(R u32 Z1642 32),(R (R (R Z7275 u10 10) u74 74) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3077 u52 52) u59 59),Z5213⟩,⟨⟨(R Z640 u9 9),(R Z6841 u98 98),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1989,(R (R Z7496 u82 82) u118 118),Z1989,Z1989⟩,Z3430,Z5815⟩,⟨⟨(R u116 Z1024 116),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2260 48),(R (R Z7738 u98 98) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3741,(R (R (R Z6178 u10 10) u74 74) u82 82)⟩⟩,⟨⟨⟨Z160,(R Z6494 u98 98),Z160,Z160⟩,⟨Z1472,(R (R (R Z7198 u10 10) u74 74) u119 119),Z1472,Z1472⟩,(R u112 Z2485 112),Z4992⟩,⟨⟨Z405,Z6724,Z405,Z405⟩,⟨(R u96 Z1658 96),(R Z7327 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3158,Z5266⟩,⟨⟨Z736,(R Z6887 u82 82),Z736,Z736⟩,⟨(R u112 Z2061 112),(R (R Z7542 u82 82) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3462,(R Z5974 u82 82)⟩,⟨⟨(R u85 Z1177 85),Z7071,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2314,(R Z7778 u119 119),Z2314,Z2314⟩,Z3842,(R Z6238 u82 82)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6541 u98 98),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1523 32),(R (R Z7220 u10 10) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2749,Z5069⟩,⟨⟨Z530,(R (R Z6753 u10 10) u74 74),Z530,Z530⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7404 u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u48 (R u32 Z3283 32) 48),Z5478⟩,⟨⟨Z777,(R (R (R Z6913 u10 10) u74 74) u119 119),Z777,Z777⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7601 u119 119),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3561,(R Z6046 u82 82)⟩,⟨⟨(R u96 Z1241 96),(R Z7103 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2340,Z3878,Z6300⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6588 u119 119),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1578 32),(R (R (R (R Z7252 u10 10) u74 74) u98 98) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2958,Z5143⟩,⟨⟨Z565,(R Z6793 u82 82),Z565,Z565⟩,⟨Z1899,(R (R Z7449 u98 98) u119 119),Z1899,Z1899⟩,Z3337,Z5648⟩,⟨⟨(R u51 Z946 51),Z6985,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z2204,(R (R Z7693 u98 98) u119 119),Z2204,Z2204⟩,Z3660,Z6128⟩,⟨⟨Z1316,(R Z7140 u118 118),Z1316,Z1316⟩,(R u112 Z2388 112),Z4775,(R (R Z6364 u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z6374 u82 82),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),(R Z7147 u118 118),(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,(R u48 Z2407 48),Z4826⟩,⟨⟨Z302,Z6600,Z302,Z302⟩,⟨(R u96 Z1602 96),(R (R Z7258 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2971 u50 50) u57 57),Z5152⟩,⟨⟨Z616,(R (R Z6801 u82 82) u118 118),Z616,Z616⟩,⟨Z1930,(R Z7464 u119 119),Z1930,Z1930⟩,Z3372,Z5720⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6998 u98 98) u122 122),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2226,(R Z7709 u122 122),Z2226,Z2226⟩,Z3670,Z6137⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6420,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1425 32),(R (R Z7181 u10 10) u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2473 112),Z4927⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6676 u118 118) u119 119),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),(R (R (R Z7289 u10 10) u74 74) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3115,Z5239⟩,⟨⟨(R Z665 u69 69),Z6849,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z2014,(R Z7513 u82 82),Z2014,Z2014⟩,Z3439,Z5848⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R (R Z7049 u10 10) u74 74) u119 119),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2275 112),(R (R Z7749 u98 98) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3762,(R (R (R Z6194 u10 10) u74 74) u98 98)⟩⟩,⟨⟨⟨Z187,Z6506,Z187,Z187⟩,⟨(R u85 Z1500 85),(R (R (R Z7206 u10 10) u74 74) u82 82),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u116 (R u114 Z2666 114) 116),Z5014⟩,⟨⟨(R u65 Z450 65),Z6735,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7358 u98 98) u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z3182,Z5280⟩,⟨⟨Z741,(R Z6898 u122 122),Z741,Z741⟩,⟨Z2083,(R (R (R Z7557 u82 82) u118 118) u119 119),Z2083,Z2083⟩,Z3495,Z5994⟩,⟨⟨(R Z1199 u119 119),(R Z7082 u82 82),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2328,(R Z7799 u119 119),Z2328,Z2328⟩,Z3854,Z6260⟩⟩,⟨⟨⟨Z263,(R (R Z6554 u98 98) u119 119),Z263,Z263⟩,⟨(R u96 Z1547 96),(R (R (R Z7238 u10 10) u74 74) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2757 u50 50) u53 53),Z5078⟩,⟨⟨(R Z536 u9 9),(R (R (R Z6760 u10 10) u74 74) u119 119),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u116 Z1850 116),Z7412,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u112 (R u96 Z3310 96) 112),Z5582⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6942 u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z2159 u10 10),Z7611,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3616,Z6066⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7121,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2345,Z4734,Z6316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6386 u82 82) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1372,(R Z7155 u122 122),Z1372,Z1372⟩,(R u112 Z2431 112),Z4861⟩,⟨⟨Z308,(R Z6614 u119 119),Z308,Z308⟩,⟨(R u96 Z1606 96),(R (R Z7264 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u123 Z3044 123),Z5185⟩,⟨⟨Z621,Z6810,Z621,Z621⟩,⟨Z1954,(R (R Z7480 u118 118) u122 122),Z1954,Z1954⟩,Z3384,Z5746⟩,⟨⟨Z990,Z7015,Z990,Z990⟩,⟨(R u123 Z2231 123),(R (R Z7723 u118 118) u119 119),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3703,Z6144⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6432 u118 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1440 96),(R (R Z7189 u10 10) u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2478 112),Z4956⟩,⟨⟨Z360,(R (R Z6690 u119 119) u122 122),Z360,Z360⟩,⟨(R u96 Z1651 96),Z7300,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3141,Z5258⟩,⟨⟨(R Z670 u69 69),(R Z6859 u119 119),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z2028 u119 119),(R (R Z7530 u82 82) u98 98),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3451,Z5871⟩,⟨⟨Z1114,(R Z7054 u82 82),Z1114,Z1114⟩,⟨(R u112 Z2286 112),(R (R (R Z7760 u98 98) u118 118) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3816,(R (R (R Z6214 u10 10) u74 74) u118 118)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6520 u119 119),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1509 85),(R (R (R (R Z7211 u10 10) u74 74) u82 82) u119 119),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u116 (R u114 Z2670 114) 116),Z5020⟩,⟨⟨Z517,Z6741,Z517,Z517⟩,⟨(R u51 Z1773 51),(R Z7366 u119 119),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z3211,Z5305⟩,⟨⟨Z761,(R (R Z6904 u10 10) u74 74),Z761,Z761⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7588 u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3506,(R Z6014 u119 119)⟩,⟨⟨(R u32 Z1219 32),(R Z7088 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2332,(R (R Z7812 u119 119) u122 122),Z2332,Z2332⟩,Z3864,(R Z6278 u119 119)⟩⟩,⟨⟨⟨Z285,(R Z6566 u98 98),Z285,Z285⟩,⟨(R u96 Z1557 96),(R (R (R Z7243 u10 10) u74 74) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2795,Z5105⟩,⟨⟨Z554,(R Z6765 u82 82),Z554,Z554⟩,⟨(R Z1866 u98 98),Z7416,(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3323,Z5618⟩,⟨⟨Z894,(R Z6952 u82 82),Z894,Z894⟩,⟨(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R Z7623 u118 118) u119 119),(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122)⟩,Z3632,(R Z6086 u119 119)⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z7128 u98 98),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2364 48),Z4749,(R Z6330 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6408,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1400,(R Z7171 u122 122),Z1400,Z1400⟩,(R u112 Z2435 112),Z4867⟩,⟨⟨Z322,Z6628,Z322,Z322⟩,⟨(R u32 Z1628 32),(R (R (R Z7269 u10 10) u74 74) u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5198⟩,⟨⟨Z632,Z6832,Z632,Z632⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z7492 u82 82),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z3397,Z5811⟩,⟨⟨(R Z1014 u52 52),(R (R (R Z7039 u10 10) u74 74) u82 82),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2243 48),(R Z7734 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3712,Z6166⟩⟩,⟨⟨⟨Z147,(R Z6440 u122 122),Z147,Z147⟩,⟨(R u96 Z1452 96),(R (R Z7194 u10 10) u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2482 112),Z4979⟩,⟨⟨Z392,(R Z6706 u122 122),Z392,Z392⟩,⟨(R u96 Z1655 96),Z7321,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z3155 u117 117),Z5263⟩,⟨⟨(R Z720 u74 74),(R (R Z6875 u118 118) u122 122),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u48 Z2048 48),(R (R Z7536 u82 82) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3456,Z5958⟩,⟨⟨Z1148,Z7061,Z1148,Z1148⟩,⟨Z2311,(R Z7773 u122 122),Z2311,Z2311⟩,Z3829,(R (R (R Z6224 u10 10) u74 74) u122 122)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6534 u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1515,(R (R (R Z7217 u10 10) u74 74) u98 98),Z1515,Z1515⟩,(R u116 Z2674 116),Z5063⟩,⟨⟨Z521,(R (R Z6748 u10 10) u74 74),Z521,Z521⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7398 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z3261 u119 119),Z5368⟩,⟨⟨Z773,(R (R Z6909 u10 10) u74 74),Z773,Z773⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7594 u98 98) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3555,Z6030⟩,⟨⟨(R u96 Z1235 96),Z7098,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2337,(R (R Z7827 u119 119) u122 122),Z2337,Z2337⟩,Z3872,Z6290⟩⟩,⟨⟨⟨Z292,Z6574,Z292,Z292⟩,⟨(R u32 Z1573 32),(R (R (R Z7248 u10 10) u74 74) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2844,Z5138⟩,⟨⟨(R Z562 u67 67),(R Z6776 u122 122),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1894 u33 33) u53 53),Z7437,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3328,Z5630⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6968 u122 122),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z2193,(R Z7689 u98 98),Z2193,Z2193⟩,Z3639,(R Z6114 u82 82)⟩,⟨⟨Z1307,(R (R Z7134 u98 98) u122 122),Z1307,Z1307⟩,(R u112 Z2378 112),Z4763,(R Z6350 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6414,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u123 Z1404 123),(R (R Z7177 u10 10) u74 74),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u48 Z2465 48),Z4912⟩,⟨⟨Z346,(R Z6642 u122 122),Z346,Z346⟩,⟨(R u96 Z1643 96),(R (R Z7277 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u123 (R u116 Z3086 116) 123),Z5217⟩,⟨⟨(R Z641 u9 9),(R (R Z6843 u98 98) u118 118),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1990,(R (R Z7497 u82 82) u119 119),Z1990,Z1990⟩,Z3432,Z5816⟩,⟨⟨(R u116 Z1025 116),(R (R Z7044 u10 10) u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2261 48),(R Z7741 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3756,(R (R (R Z6180 u10 10) u74 74) u82 82)⟩⟩,⟨⟨⟨Z161,(R Z6496 u98 98),Z161,Z161⟩,⟨Z1478,(R (R (R Z7199 u10 10) u74 74) u122 122),Z1478,Z1478⟩,(R u112 Z2487 112),Z4993⟩,⟨⟨(R u65 Z443 65),(R (R Z6731 u10 10) u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1725,(R Z7329 u122 122),Z1725,Z1725⟩,Z3163,Z5267⟩,⟨⟨Z737,Z6890,Z737,Z737⟩,⟨(R u112 Z2064 112),(R Z7545 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3463,Z5978⟩,⟨⟨(R u85 Z1185 85),(R Z7072 u98 98),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2315,(R (R Z7787 u118 118) u119 119),Z2315,Z2315⟩,Z3845,Z6242⟩⟩,⟨⟨⟨(R Z218 u21 21),(R Z6542 u98 98),(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u32 Z1531 32),(R (R (R Z7222 u10 10) u74 74) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2750,Z5070⟩,⟨⟨Z531,(R (R (R Z6754 u10 10) u74 74) u98 98),Z531,Z531⟩,⟨Z1818,(R (R Z7406 u82 82) u118 118),Z1818,Z1818⟩,(R u48 (R u32 Z3284 32) 48),Z5501⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6914 u10 10) u74 74) u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2136,(R Z7602 u122 122),Z2136,Z2136⟩,Z3591,(R Z6048 u82 82)⟩,⟨⟨(R u96 Z1242 96),(R Z7104 u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2341,Z3880,Z6306⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6589 u122 122),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1582 32),(R (R (R (R Z7253 u10 10) u74 74) u98 98) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2959,Z5144⟩,⟨⟨Z573,(R Z6795 u82 82),Z573,Z573⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7452 u98 98),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3339,Z5649⟩,⟨⟨(R u51 Z956 51),(R Z6992 u98 98),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z2217,(R Z7701 u119 119),Z2217,Z2217⟩,Z3661,(R Z6130 u98 98)⟩,⟨⟨Z1322,(R Z7141 u119 119),Z1322,Z1322⟩,(R u112 Z2389 112),Z4779,(R Z6366 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6376 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z7149 u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,(R u48 Z2411 48),Z4839⟩,⟨⟨Z303,Z6602,Z303,Z303⟩,⟨(R u96 Z1603 96),(R (R (R Z7260 u10 10) u74 74) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u123 Z3031 123),Z5160⟩,⟨⟨(R Z617 u74 74),(R (R Z6803 u82 82) u122 122),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1931,(R Z7465 u122 122),Z1931,Z1931⟩,Z3375,Z5743⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7000 u98 98),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u123 Z2227 123),(R Z7713 u118 118),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3697,Z6138⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6422,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1430 32),(R (R (R Z7183 u10 10) u74 74) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2475 112),Z4928⟩,⟨⟨Z353,(R (R Z6680 u118 118) u122 122),Z353,Z353⟩,⟨(R u96 Z1648 96),(R (R (R Z7291 u10 10) u74 74) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3121,Z5241⟩,⟨⟨(R Z666 u69 69),(R Z6851 u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z2016,(R (R Z7523 u82 82) u98 98),Z2016,Z2016⟩,Z3443,Z5852⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R (R Z7050 u10 10) u74 74) u122 122),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2279 112),(R (R Z7750 u98 98) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3763,(R (R Z6198 u10 10) u74 74)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6508,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1501 85),(R (R (R Z7207 u10 10) u74 74) u82 82),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u116 (R u114 Z2667 114) 116),Z5015⟩,⟨⟨(R u65 Z452 65),Z6737,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7361 u98 98),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R (R Z3206 u118 118) u122 122),Z5298⟩,⟨⟨Z747,(R (R Z6901 u10 10) u74 74),Z747,Z747⟩,⟨Z2084,(R (R (R Z7558 u82 82) u118 118) u122 122),Z2084,Z2084⟩,Z3496,Z5998⟩,⟨⟨(R u32 Z1212 32),(R (R Z7085 u82 82) u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2329,Z7802,Z2329,Z2329⟩,Z3860,Z6266⟩⟩,⟨⟨⟨Z267,(R (R Z6556 u98 98) u119 119),Z267,Z267⟩,⟨(R u96 Z1548 96),(R (R Z7239 u10 10) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2759 u50 50) u53 53),Z5083⟩,⟨⟨(R Z538 u9 9),(R (R (R Z6761 u10 10) u74 74) u122 122),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u116 Z1852 116),(R Z7413 u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3317,Z5583⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6943 u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7613 u118 118),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3618,Z6070⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7123 u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2351 48),Z4741,Z6318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6388 u82 82) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1374,(R (R Z7163 u118 118) u119 119),Z1374,Z1374⟩,(R u112 Z2432 112),Z4862⟩,⟨⟨Z309,(R Z6616 u119 119),Z309,Z309⟩,⟨(R u96 Z1607 96),(R (R Z7265 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5186⟩,⟨⟨Z622,Z6811,Z622,Z622⟩,⟨Z1959,(R (R Z7483 u119 119) u122 122),Z1959,Z1959⟩,Z3385,Z5748⟩,⟨⟨Z991,(R Z7018 u119 119),Z991,Z991⟩,⟨(R u123 Z2232 123),(R (R Z7724 u118 118) u122 122),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3704,(R Z6150 u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6434 u119 119),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1444 96),(R (R Z7191 u10 10) u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2479 112),Z4957⟩,⟨⟨Z377,(R (R Z6691 u119 119) u122 122),Z377,Z377⟩,⟨(R u96 Z1652 96),(R Z7302 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3147,Z5259⟩,⟨⟨(R Z693 u10 10),(R Z6864 u118 118),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u48 Z2039 48),(R Z7531 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3452,Z5872⟩,⟨⟨(R u85 Z1124 85),Z7055,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2295,(R (R (R Z7763 u98 98) u119 119) u122 122),Z2295,Z2295⟩,Z3817,(R (R (R Z6218 u10 10) u74 74) u119 119)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6524 u122 122),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1510 85),(R (R (R (R Z7212 u10 10) u74 74) u82 82) u122 122),(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u116 Z2671 116),Z5024⟩,⟨⟨Z518,(R Z6743 u118 118),Z518,Z518⟩,⟨(R u51 Z1775 51),(R Z7367 u122 122),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R Z3234 u59 59),Z5306⟩,⟨⟨Z765,(R (R Z6906 u10 10) u74 74),Z765,Z765⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7589 u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3510,(R Z6017 u122 122)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7090 u82 82) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2333,(R Z7816 u122 122),Z2333,Z2333⟩,Z3866,(R Z6281 u122 122)⟩⟩,⟨⟨⟨Z288,(R Z6568 u98 98),Z288,Z288⟩,⟨(R u96 Z1559 96),(R (R (R Z7244 u10 10) u74 74) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u51 Z2804 51),Z5127⟩,⟨⟨Z557,Z6766,Z557,Z557⟩,⟨Z1871,(R Z7418 u118 118),Z1871,Z1871⟩,Z3325,Z5621⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6954 u82 82) u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R Z7627 u119 119) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3633,(R Z6090 u122 122)⟩,⟨⟨(R (R Z1304 u81 81) u121 121),(R Z7129 u98 98),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u112 Z2375 112),Z4751,(R Z6334 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6410 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u123 Z1401 123),(R (R Z7173 u10 10) u74 74),(R u123 Z1401 123),(R u123 Z1401 123)⟩,(R u112 Z2436 112),Z4904⟩,⟨⟨Z323,(R Z6634 u118 118),Z323,Z323⟩,⟨(R u32 Z1629 32),(R (R (R Z7273 u10 10) u74 74) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3052,Z5203⟩,⟨⟨Z634,(R Z6839 u98 98),Z634,Z634⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z7493 u82 82),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3424,Z5812⟩,⟨⟨(R u116 Z1022 116),(R (R Z7040 u10 10) u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2249 48),(R (R Z7736 u98 98) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3715,(R (R Z6170 u10 10) u74 74)⟩⟩,⟨⟨⟨Z158,Z6446,Z158,Z158⟩,⟨(R u96 Z1456 96),(R (R Z7195 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2483 112),Z4981⟩,⟨⟨Z403,(R Z6708 u122 122),Z403,Z403⟩,⟨(R u96 Z1656 96),Z7324,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3156 u117 117) u121 121),Z5264⟩,⟨⟨(R Z723 u74 74),(R (R Z6878 u119 119) u122 122),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u48 Z2050 48),(R Z7538 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3458,(R (R Z5962 u10 10) u74 74)⟩,⟨⟨Z1167,(R Z7065 u122 122),Z1167,Z1167⟩,⟨Z2312,Z7775,Z2312,Z2312⟩,Z3830,(R (R Z6230 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6536 u98 98),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1519,(R (R Z7218 u10 10) u74 74),Z1519,Z1519⟩,(R u116 (R Z2679 u115 115) 116),Z5064⟩,⟨⟨Z522,(R (R Z6749 u10 10) u74 74),Z522,Z522⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7402 u82 82),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u48 (R u32 Z3274 32) 48),Z5436⟩,⟨⟨Z774,(R (R Z6910 u10 10) u74 74),Z774,Z774⟩,⟨(R (R Z2133 u97 97) u121 121),Z7597,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3559,(R (R Z6034 u10 10) u74 74)⟩,⟨⟨(R u96 Z1236 96),Z7100,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2338,(R (R Z7850 u119 119) u122 122),Z2338,Z2338⟩,Z3874,(R Z6294 u82 82)⟩⟩,⟨⟨⟨Z293,(R Z6584 u118 118),Z293,Z293⟩,⟨(R u32 Z1575 32),(R (R (R Z7249 u10 10) u74 74) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2865 u52 52),Z5139⟩,⟨⟨(R Z563 u67 67),(R Z6783 u98 98),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7439 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3333,Z5634⟩,⟨⟨Z936,(R Z6982 u98 98),Z936,Z936⟩,⟨Z2200,(R Z7690 u98 98),Z2200,Z2200⟩,Z3641,Z6118⟩,⟨⟨Z1309,Z7137,Z1309,Z1309⟩,(R u112 Z2385 112),Z4773,(R Z6352 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z6415,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u123 Z1406 123),(R (R (R Z7178 u10 10) u74 74) u98 98),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u48 Z2466 48),Z4916⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z6644 u122 122),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1644 96),(R (R (R (R Z7283 u10 10) u74 74) u118 118) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3105,Z5225⟩,⟨⟨(R Z644 u9 9),(R (R Z6844 u98 98) u119 119),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1993,(R (R Z7498 u82 82) u122 122),Z1993,Z1993⟩,Z3433,Z5819⟩,⟨⟨(R Z1036 u82 82),(R (R Z7045 u10 10) u74 74),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u112 Z2269 112),(R (R Z7743 u98 98) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3758,(R (R Z6182 u10 10) u74 74)⟩⟩,⟨⟨⟨Z163,Z6498,Z163,Z163⟩,⟨Z1485,(R (R (R Z7202 u10 10) u74 74) u82 82),Z1485,Z1485⟩,(R u51 (R u49 Z2587 49) 51),Z5002⟩,⟨⟨(R u65 Z446 65),Z6732,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7345,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3175,Z5269⟩,⟨⟨Z738,(R Z6891 u98 98),Z738,Z738⟩,⟨(R u112 Z2065 112),(R (R Z7547 u82 82) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3488,Z5986⟩,⟨⟨(R u85 Z1186 85),Z7073,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2319,(R (R Z7788 u118 118) u122 122),Z2319,Z2319⟩,Z3847,Z6250⟩⟩,⟨⟨⟨Z247,(R Z6543 u98 98),Z247,Z247⟩,⟨(R u32 Z1532 32),(R (R (R Z7223 u10 10) u74 74) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2754,Z5071⟩,⟨⟨Z532,(R (R Z6755 u10 10) u74 74),Z532,Z532⟩,⟨Z1819,(R (R Z7407 u82 82) u119 119),Z1819,Z1819⟩,(R u112 (R u96 Z3300 96) 112),Z5504⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6932 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2138,Z7604,Z2138,Z2138⟩,Z3613,Z6050⟩,⟨⟨(R u96 Z1244 96),(R Z7118 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2342,Z3881,Z6308⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6590 u122 122),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1599 96),(R (R (R (R Z7254 u10 10) u74 74) u98 98) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2962,Z5145⟩,⟨⟨(R Z588 u10 10),(R (R Z6796 u82 82) u98 98),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7456 u118 118),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3352,Z5652⟩,⟨⟨(R Z957 u17 17),(R Z6993 u98 98),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u123 Z2218 123),(R Z7702 u122 122),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3663,(R Z6132 u98 98)⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z7142 u122 122),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R u48 Z2402 48),Z4787,(R Z6368 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R Z6382 u82 82) u118 118),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1360,(R Z7153 u118 118),Z1360,Z1360⟩,(R u112 Z2428 112),Z4845⟩,⟨⟨Z304,Z6604,Z304,Z304⟩,⟨(R u96 Z1604 96),(R (R (R Z7261 u10 10) u74 74) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u123 Z3032 123),Z5183⟩,⟨⟨Z618,(R Z6805 u82 82),Z618,Z618⟩,⟨Z1934,(R Z7470 u119 119),Z1934,Z1934⟩,Z3378,Z5744⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7005 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u123 Z2229 123),(R Z7714 u119 119),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3699,Z6139⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6424,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1431 32),(R (R (R Z7185 u10 10) u74 74) u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2476 112),Z4932⟩,⟨⟨Z354,(R Z6686 u118 118),Z354,Z354⟩,⟨(R u96 Z1649 96),Z7294,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z3130 u53 53) u57 57),Z5249⟩,⟨⟨(R Z668 u69 69),(R Z6852 u119 119),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z2024 u119 119),(R (R Z7524 u82 82) u98 98),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3445,Z5869⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7052 u10 10) u74 74),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2281 112),(R (R Z7751 u98 98) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3764,(R (R Z6202 u10 10) u74 74)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6516 u118 118),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1506 85),(R (R (R Z7208 u10 10) u74 74) u82 82),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u116 (R u114 Z2668 114) 116),Z5016⟩,⟨⟨(R Z455 u74 74),(R Z6738 u98 98),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1765,Z7362,Z1765,Z1765⟩,(R Z3207 u122 122),Z5303⟩,⟨⟨Z748,(R (R Z6902 u10 10) u74 74),Z748,Z748⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7561 u82 82) u119 119) u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3498,Z6002⟩,⟨⟨(R u32 Z1215 32),(R Z7086 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2330,(R (R Z7809 u118 118) u122 122),Z2330,Z2330⟩,Z3861,Z6268⟩⟩,⟨⟨⟨Z270,(R (R Z6558 u98 98) u122 122),Z270,Z270⟩,⟨(R u96 Z1549 96),(R (R Z7240 u10 10) u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u51 Z2792 51),Z5091⟩,⟨⟨Z542,(R (R Z6763 u10 10) u74 74),Z542,Z542⟩,⟨Z1853,Z7414,Z1853,Z1853⟩,Z3319,Z5586⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6946 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7614 u119 119),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3619,Z6074⟩,⟨⟨Z1283,(R Z7124 u119 119),Z1283,Z1283⟩,(R u48 Z2352 48),Z4742,Z6322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6400 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R (R Z7164 u118 118) u122 122),Z1394,Z1394⟩,(R u112 Z2433 112),Z4863⟩,⟨⟨Z314,(R Z6620 u122 122),Z314,Z314⟩,⟨(R u96 Z1608 96),(R (R (R Z7267 u10 10) u74 74) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5196⟩,⟨⟨Z627,(R Z6815 u122 122),Z627,Z627⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z7490 u82 82),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z3394,Z5792⟩,⟨⟨Z992,(R (R Z7037 u10 10) u74 74),Z992,Z992⟩,⟨(R u123 Z2235 123),(R (R Z7727 u119 119) u122 122),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3706,(R Z6156 u119 119)⟩⟩,⟨⟨⟨Z141,(R Z6436 u119 119),Z141,Z141⟩,⟨(R u96 Z1445 96),(R (R (R Z7192 u10 10) u74 74) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2480 112),Z4969⟩,⟨⟨Z379,(R (R Z6692 u119 119) u122 122),Z379,Z379⟩,⟨(R u96 Z1653 96),(R Z7307 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z3152 u117 117) u121 121),Z5260⟩,⟨⟨(R Z694 u10 10),(R Z6865 u119 119),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u48 Z2041 48),(R (R Z7534 u82 82) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3454,(R (R Z5887 u10 10) u74 74)⟩,⟨⟨(R u85 Z1129 85),Z7057,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2305,(R (R Z7765 u98 98) u119 119),Z2305,Z2305⟩,Z3823,(R (R (R Z6220 u10 10) u74 74) u119 119)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6530,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1511,(R (R (R Z7214 u10 10) u74 74) u82 82),Z1511,Z1511⟩,(R u116 Z2672 116),Z5058⟩,⟨⟨Z519,(R Z6744 u119 119),Z519,Z519⟩,⟨(R u51 Z1785 51),(R Z7379 u119 119),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R Z3236 u59 59),Z5353⟩,⟨⟨Z771,(R (R (R Z6907 u10 10) u74 74) u98 98),Z771,Z771⟩,⟨Z2110,(R Z7590 u98 98),Z2110,Z2110⟩,Z3515,(R Z6019 u122 122)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7091 u82 82) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2335,(R (R Z7823 u118 118) u119 119),Z2335,Z2335⟩,Z3868,(R Z6282 u122 122)⟩⟩,⟨⟨⟨Z290,Z6570,Z290,Z290⟩,⟨(R u96 Z1560 96),(R (R (R Z7245 u10 10) u74 74) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u51 Z2805 51),Z5128⟩,⟨⟨(R Z559 u67 67),Z6768,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1873,(R Z7420 u122 122),Z1873,Z1873⟩,Z3326,Z5623⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6955 u82 82) u119 119),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z2189,(R Z7631 u122 122),Z2189,Z2189⟩,Z3635,(R (R Z6102 u10 10) u74 74)⟩,⟨⟨(R (R Z1305 u81 81) u121 121),(R Z7130 u98 98),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u112 Z2376 112),Z4757,(R Z6338 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6412 u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u123 Z1402 123),(R (R (R Z7174 u10 10) u74 74) u82 82),(R u123 Z1402 123),(R u123 Z1402 123)⟩,(R u112 Z2437 112),Z4910⟩,⟨⟨Z326,(R Z6636 u118 118),Z326,Z326⟩,⟨(R u32 Z1632 32),(R (R (R Z7274 u10 10) u74 74) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z3075 u59 59),Z5211⟩,⟨⟨(R Z639 u9 9),(R Z6840 u98 98),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1977,(R Z7494 u82 82),Z1977,Z1977⟩,Z3427,Z5814⟩,⟨⟨Z1023,(R (R Z7042 u10 10) u74 74),Z1023,Z1023⟩,⟨(R u48 Z2255 48),(R (R Z7737 u98 98) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3738,(R (R Z6174 u10 10) u74 74)⟩⟩,⟨⟨⟨Z159,Z6448,Z159,Z159⟩,⟨Z1466,(R (R (R Z7197 u10 10) u74 74) u118 118),Z1466,Z1466⟩,(R u112 Z2484 112),Z4985⟩,⟨⟨Z404,(R Z6721 u98 98),Z404,Z404⟩,⟨(R u96 Z1657 96),Z7325,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3157 u117 117) u121 121),Z5265⟩,⟨⟨Z735,(R (R Z6884 u10 10) u74 74),Z735,Z735⟩,⟨(R u112 Z2058 112),(R Z7539 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3460,Z5970⟩,⟨⟨(R u85 Z1175 85),(R Z7068 u82 82),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2313,(R Z7777 u118 118),Z2313,Z2313⟩,Z3831,(R (R Z6232 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6540 u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1522 32),(R (R Z7219 u10 10) u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2748,Z5068⟩,⟨⟨Z529,(R (R (R Z6750 u10 10) u74 74) u82 82),Z529,Z529⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7403 u82 82),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u48 (R u32 Z3280 32) 48),Z5459⟩,⟨⟨Z775,(R (R (R Z6912 u10 10) u74 74) u118 118),Z775,Z775⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7600 u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3560,Z6042⟩,⟨⟨(R u96 Z1238 96),(R Z7102 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2339,Z3875,Z6298⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6586 u119 119),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1576 32),(R (R (R Z7250 u10 10) u74 74) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2890 u118 118) u119 119),Z5142⟩,⟨⟨(R Z564 u67 67),(R Z6790 u122 122),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7446 u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3335,Z5636⟩,⟨⟨Z944,Z6984,Z944,Z944⟩,⟨Z2202,(R (R Z7692 u98 98) u118 118),Z2202,Z2202⟩,Z3656,Z6126⟩,⟨⟨Z1312,Z7138,Z1312,Z1312⟩,(R u112 Z2387 112),Z4774,(R (R Z6362 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6416,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R (R Z7179 u10 10) u74 74),Z1407,Z1407⟩,(R u48 Z2471 48),Z4924⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z6650,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1645 96),(R (R (R (R Z7284 u10 10) u74 74) u118 118) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3108,Z5235⟩,⟨⟨Z650,(R (R Z6845 u98 98) u122 122),Z650,Z650⟩,⟨Z1996,(R Z7500 u82 82),Z1996,Z1996⟩,Z3434,Z5832⟩,⟨⟨(R u85 Z1070 85),(R (R Z7046 u10 10) u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2273 112),(R (R Z7744 u98 98) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3759,(R (R Z6184 u10 10) u74 74)⟩⟩,⟨⟨⟨Z164,Z6500,Z164,Z164⟩,⟨(R Z1490 u21 21),(R (R (R Z7204 u10 10) u74 74) u82 82),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u51 (R u49 Z2588 49) 51),Z5007⟩,⟨⟨(R u65 Z447 65),Z6733,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1734 u33 33),Z7346,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z3176,Z5270⟩,⟨⟨Z739,Z6893,Z739,Z739⟩,⟨(R u112 Z2067 112),(R (R Z7548 u82 82) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3491,(R Z5990 u98 98)⟩,⟨⟨(R u85 Z1188 85),(R Z7078 u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2326,(R (R Z7791 u119 119) u122 122),Z2326,Z2326⟩,Z3848,Z6252⟩⟩,⟨⟨⟨Z261,(R Z6544 u98 98),Z261,Z261⟩,⟨(R u32 Z1535 32),(R (R (R Z7224 u10 10) u74 74) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2755 u50 50) u53 53),Z5072⟩,⟨⟨(R Z533 u9 9),(R (R Z6756 u10 10) u74 74),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1822,(R (R Z7408 u82 82) u122 122),Z1822,Z1822⟩,(R u112 (R u96 Z3306 96) 112),Z5555⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6933,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2141,Z7605,Z2141,Z2141⟩,Z3614,Z6052⟩,⟨⟨Z1254,Z7119,Z1254,Z1254⟩,Z2343,Z3885,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6591 u122 122),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1600 96),(R (R (R Z7256 u10 10) u74 74) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2965,Z5146⟩,⟨⟨(R Z591 u10 10),(R Z6798 u82 82),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7458 u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3359,Z5658⟩,⟨⟨Z967,(R Z6994 u98 98),Z967,Z967⟩,⟨(R u123 Z2223 123),Z7705,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3665,Z6134⟩,⟨⟨(R (R Z1355 u82 82) u122 122),Z7144,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,(R u48 Z2404 48),Z4789,(R Z6370 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19634 ok19634)
