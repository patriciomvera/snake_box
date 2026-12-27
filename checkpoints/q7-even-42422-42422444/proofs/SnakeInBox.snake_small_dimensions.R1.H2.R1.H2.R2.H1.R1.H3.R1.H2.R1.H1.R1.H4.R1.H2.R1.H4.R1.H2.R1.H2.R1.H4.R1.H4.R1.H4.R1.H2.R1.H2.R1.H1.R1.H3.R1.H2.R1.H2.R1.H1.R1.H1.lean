import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38998 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3375445) (lf 15570141288) (lf 1138823)) (node (lf 59926403964965) (lf 918813497277120528) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314784459) (lf 9150666037728258162766) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594314408012) (lf 7305793433487435923464) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 918828891648401546) (lf 3473789) (lf 8560054952304818077732) (lf 918828891648401546)) (node (lf 942139) (lf 8043555127638289121320) (lf 942139) (lf 942139)) (node (lf 16443449557) (lf 141297580097550) (lf 16443449557) (lf 16443449557)) (node (lf 69826975031351) (lf 7231889365801174908940) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194837147) (lf 927831144039825438) (lf 9224480030123436720196) (lf 120407194837147)) (node (lf 1126003273486385306) (lf 7896044227642150830124) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16846119115) (lf 1157552658589745188) (lf 16846119115) (lf 16846119115)) (node (lf 1153060609606975708) (lf 8560199055398266290190) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368103) (lf 1135007172595253302) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 954863185017077814) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925283) (lf 6124949611188743929864) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 1126010967450140746) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989885655154697) (lf 3539297) (lf 90170289127460) (lf 1188989885655154697)) (node (lf 846773498580123788) (lf 7600815248872875294748) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939109294114897932) (lf 9298276025712291807322) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380161132188991568) (lf 6272532573176966791180) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 113810124972175) (lf 810737552788455440) (lf 9224281854147646013476) (lf 113810124972175)) (node (lf 1098979476296204436) (lf 8043618178033072422952) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 141298251235364) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 1125976880844734476) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386186389) (lf 963862690173468712) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 9298140892434703007788) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 1157559255793827878) (lf 16980353243) (lf 16980353243)) (node (lf 1056881) (lf 13557203018) (lf 1056881) (lf 1056881))) (node (node (lf 26940786663461) (lf 1135017068199903304) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630687899719) (lf 9298077849736501100602) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 84672328564744) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 16375824500) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294652502150) (lf 3375473) (lf 1125993375666749482) (lf 900812294652502150)) (node (lf 12819226791) (lf 9297996768450533867548) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720623630) (lf 1157518571849728008) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727597867061) (lf 1125981280099319820) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82208726765350394861289480) (lf 819744752580083736) (lf 1044926380263669798) (lf 82208726765350394861289480)) (node (lf 3825655849) (lf 8855401018067335692328) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 13557309514) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 127552879132686) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592731) (lf 1116987276527599660) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325111) (lf 9150666020136072118318) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 1157552660737228868) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 765702106538917924) (lf 3293449) (lf 3293449))) (node (node (lf 128104447402121) (lf 1135026963804553306) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 9298077857433082495048) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 111059801817096) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408193) (lf 111061815083046) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217805837) (lf 3375481) (lf 1126027460527210600) (lf 42334217805837)) (node (lf 11879702697) (lf 7895963155152276619294) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 1157515273583230988) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982748852) (lf 1044919785341386764) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 954862087519273109) (lf 900809546141335580) (lf 909820590465564714) (lf 954862087519273109)) (node (lf 12416524441) (lf 7379508371979579588652) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 141298653937706) (lf 1794139) (lf 1794139)) (node (lf 138555311341754) (lf 8560027918612425900046) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 1400995) (lf 918833290969448500) (lf 1400995) (lf 1400995)) (node (lf 1564833) (lf 981883683269722164) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 1157560357721391178) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 1125993375264096298) (lf 3375385) (lf 3375385))) (node (node (lf 1342130966160048171) (lf 8043537100045640073232) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128107668906121) (lf 8043735291414593568844) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742795) (lf 7305649318299359805448) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 127556503011396) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 9597689991) (lf 3424599) (lf 16375513196) (lf 9597689991)) (node (lf 59927477723173) (lf 1134986279391297552) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053955576194228362) (lf 9298239993616737894484) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175161551) (lf 9224263824355973709832) (lf 16175161551) (lf 16175161551))) (node (node (lf 25840603766799) (lf 3383707) (lf 9224137738959569895460) (lf 25840603766799)) (node (lf 7852236853) (lf 8043564134837543878696) (lf 7852236853) (lf 7852236853)) (node (lf 14832803989) (lf 1157518572252381198) (lf 14832803989) (lf 14832803989)) (node (lf 16645021910) (lf 9002776796880513089548) (lf 16645021910) (lf 16645021910))) (node (node (lf 837756402579759242) (lf 1116982328389730334) (lf 1126008766681940038) (lf 837756402579759242)) (node (lf 4094124077) (lf 9298059827641410191404) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1157560355171254308) (lf 1810525) (lf 1810525)) (node (lf 1153060609204125884) (lf 1044913186124136462) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1324087980348211239) (lf 927843788759089210) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9298140897932261146678) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 78074452492296) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 134150351650924) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454791) (lf 3260771) (lf 882796796765044774) (lf 92918464454791)) (node (lf 26941189349415) (lf 7527046286976412385308) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 1117024657439916144) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279994892218925104) (lf 8559928838321111941132) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955783) (lf 918823943845543952) (lf 1125990074984267812) (lf 113810124955783)) (node (lf 3825655847) (lf 7600959370658021179432) (lf 3825655847) (lf 3825655847)) (node (lf 16577667287) (lf 1319066) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456473) (lf 765693310043242510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914386137229) (lf 1134999476013858856) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 9298276000423524368428) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 891806193365336106) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 16509993078) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 1080976071694614604) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468229559387750471) (lf 8855419042361449857082) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 66527500754985) (lf 882786899952435208) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391789) (lf 93469494558756) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 107762475171908) (lf 11476770955)) (node (lf 1450033) (lf 8043699236229295472668) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1157552656710696968) (lf 14966972619) (lf 14966972619)) (node (lf 13724936103172250681396) (lf 93467883945996) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 82209907429036952849055752) (lf 927831143637172248) (lf 7453367404769078444074) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 9298239969427482083368) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 15570313320) (lf 5973286937) (lf 5973286937)) (node (lf 68727732068443) (lf 137448483930126) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 8191210140627843104910) (lf 819750800632234030) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 1135002772065714222) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 1157562556342026308) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 1044925283436396580) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160357) (lf 131952335110256) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 8855401035659521736776) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 135249057988616) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522881) (lf 135251071254566) (lf 3522881) (lf 3522881)))) (node (node (node (lf 86321394720907) (lf 3473785) (lf 1126035157108605046) (lf 86321394720907)) (node (lf 11879686289) (lf 7600833264370896437278) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 1157532865769537548) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040562678857908) (lf 6125057699778824273932) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1261056277933719577) (lf 1080953531236483100) (lf 1098971775352274986) (lf 1261056277933719577)) (node (lf 1531963) (lf 7896017206044386557996) (lf 1531963) (lf 1531963)) (node (lf 1558312547588472923) (lf 17248239724) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 2072701) (lf 7231889366900686536718) (lf 2072701) (lf 2072701))) (node (node (lf 160531650773029) (lf 981883685752750132) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548449) (lf 9297996782744185028662) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 1157560359734657128) (lf 1810649) (lf 1810649)) (node (lf 3490073) (lf 107762072518724) (lf 3490073) (lf 3490073))) (node (node (lf 96218878664843) (lf 7527046280379342618640) (lf 96218878664843) (lf 96218878664843)) (node (lf 1044953874296258696) (lf 9298122895628379537484) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7181262891) (lf 9224110701968642834440) (lf 7181262891) (lf 7181262891)) (node (lf 3539273) (lf 137452107808836) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13355835527) (lf 3539291) (lf 137455329034356) (lf 13355835527)) (node (lf 97318390292645) (lf 819738703521300504) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 8855419057754612645974) (lf 44535388921925) (lf 44535388921925)) (node (lf 16108044494) (lf 1044909887589253128) (lf 16108044494) (lf 16108044494))) (node (node (lf 1216014783430656015) (lf 3506559) (lf 9224254832549881741348) (lf 1216014783430656015)) (node (lf 101716973625493) (lf 810740300359565352) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 1157552657113350158) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577642678) (lf 9002893890470824935436) (lf 16577642678) (lf 16577642678))) (node (node (lf 981886983952621706) (lf 783718705078321192) (lf 1098989367538319434) (lf 981886983952621706)) (node (lf 8389107765) (lf 8855355984270085161004) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1157518573862993958) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893577470014) (lf 9224470993237368012814) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 100617059377319) (lf 1116994973108994106) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964864197) (lf 1080963974583681078) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1099005867796758692) (lf 6272532570977943535624) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162407) (lf 11007115300) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261111943) (lf 3211625) (lf 1098969578879221798) (lf 110512261111943)) (node (lf 11142112670088899641358) (lf 7527082315773431414812) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 120960038027404) (lf 141300800765985) (lf 120960038027404) (lf 120960038027404)) (node (lf 8255348851) (lf 738671712144752652) (lf 8255348851) (lf 8255348851))) (node (node (lf 7600770206283894702214) (lf 1116982327450206224) (lf 7453250308979743342630) (lf 7600770206283894702214)) (node (lf 104465954168998) (lf 7600977385056530694184) (lf 104465954168998) (lf 104465954168998)) (node (lf 16577650887) (lf 11141390374) (lf 16577650887) (lf 16577650887)) (node (lf 136905641238713) (lf 1125981280233537550) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 819749701120606252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 819750798149206062) (lf 4228341807) (lf 4228341807)) (node (lf 9298154428528259072156) (lf 1157552658992398378) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3350935) (lf 93468824338474) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678582280) (lf 113260637438030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118210990497927) (lf 9150666026733141884986) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 1107966881321369608) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 127554355527716) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624270987) (lf 3228021) (lf 108861986799686) (lf 13624270987)) (node (lf 7583703087) (lf 8043735265026314502172) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 1157562552315494408) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028053) (lf 127552744914956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 792721505079378056) (lf 1134996726496591896) (lf 9076680883258471776298) (lf 792721505079378056)) (node (lf 8120639513) (lf 1134999473530830888) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 16375881844) (lf 16711885015) (lf 16711885015)) (node (lf 69827243696187) (lf 891797398144729102) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 270361) (lf 927837191689322542) (lf 270361) (lf 270361)) (node (lf 516153) (lf 7527172400960118521908) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 1157552660871446598) (lf 14966972575) (lf 14966972575)) (node (lf 3293455) (lf 91269398102054) (lf 3293455) (lf 3293455))) (node (node (lf 6789194545579406164104) (lf 7526956208386795044880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 9298140907827865796680) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621449416) (lf 882790198487318536) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227973) (lf 111062083518506) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112710479093899) (lf 3187075) (lf 7453232293481722200100) (lf 112710479093899)) (node (lf 16174686353) (lf 9150666011339979096094) (lf 16174686353) (lf 16174686353)) (node (lf 1786068) (lf 1157552656979132428) (lf 1786068) (lf 1786068)) (node (lf 69827109511271) (lf 8560027917512914272268) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 119307280490633) (lf 756694358199435294) (lf 8560181070686570725444) (lf 119307280490633)) (node (lf 11585104751533025091626) (lf 810742499382820908) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832853147) (lf 1157516374705487908) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419772) (lf 765690009226657806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905692598437) (lf 98966986276916) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105529) (lf 900819989488533558) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 141304022384748) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 909835986312708166) (lf 3440925) (lf 3440925))) (node (node (lf 8633859947400709554314) (lf 819734305474789392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829174317131) (lf 9298140910026889052236) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250187) (lf 9224119709167897591816) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 134153707094086) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 22541666230281) (lf 3440993) (lf 882795697253416996) (lf 22541666230281)) (node (lf 103915460010125) (lf 1134990677437808664) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 9298276023513268551766) (lf 59929625469003) (lf 59929625469003)) (node (lf 15705161902) (lf 9224479997138087886856) (lf 15705161902) (lf 15705161902))) (node (node (lf 87420906365063) (lf 734173610343907344) (lf 9224263839749136498724) (lf 87420906365063)) (node (lf 134702322458773) (lf 9150404808059149271080) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 1157562552718147598) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077785) (lf 909804097791148044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1279072875734892573) (lf 900812295390167080) (lf 1126035154961088620) (lf 1279072875734892573)) (node (lf 12685107381) (lf 8043708252224643252268) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 1157533967026012198) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 11141283878) (lf 2105473) (lf 2105473))) (node (node (lf 783718705347707014) (lf 927851485340483656) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125358554316997) (lf 7600977394952135344186) (lf 125358554316997) (lf 125358554316997)) (node (lf 7986798663) (lf 639585921125171208) (lf 7986798663) (lf 7986798663)) (node (lf 3424553) (lf 13288816710) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 891806195043057706) (lf 110512261243017)) (node (lf 96218744414351) (lf 7527109337371195686940) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 10805641224) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007731) (lf 891794099475628044) (lf 1007731) (lf 1007731))) (node (node (lf 7600842271574514024582) (lf 756694357796782104) (lf 7305793449980110340134) (lf 7600842271574514024582)) (node (lf 1107989974287311014) (lf 7896134297435675148328) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401685) (lf 17248370730) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 93468018163726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1288081174635479071) (lf 954857689941966892) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 4228309023) (lf 900815591442022446) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 1157562554597195818) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 10335977580) (lf 3514795) (lf 3514795))) (node (node (lf 92919941079177) (lf 116559172321364) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661167575174) (lf 1116994970625966138) (lf 117661167575174) (lf 117661167575174)) (node (lf 13282160193960348811304) (lf 91268592222216) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424565) (lf 137449960325156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3211639) (lf 1098989370088521802) (lf 1155085)) (node (lf 3288670225) (lf 9150666010240467468316) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 17248124940) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461525) (lf 137448349712396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 774708756574732316) (lf 891806191956049962) (lf 117110136316053)) (node (lf 16711622839) (lf 9297942734051098345516) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 16778535034) (lf 14564368537) (lf 14564368537)) (node (lf 114248065300118170422165562) (lf 1107970180258906126) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1319065) (lf 95668451393582) (lf 1319065) (lf 1319065)) (node (lf 96718788214909369626001440) (lf 9298077846437966217268) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 1157562556476244038) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 891806194640404522) (lf 3440913) (lf 3440913))) (node (node (lf 8560118009301034123400) (lf 7526974222785304559632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502125705) (lf 1080973870188331080) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621220008) (lf 1125984578365767688) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162439) (lf 135251339690026) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 3309947) (lf 9224119724561060380708) (lf 112711552868493)) (node (lf 7718002741) (lf 6420241649148895789096) (lf 7718002741) (lf 7718002741)) (node (lf 64327672045637) (lf 1157560353560641548) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440279095) (lf 7231871351402665394188) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 972878685320454280) (lf 819744752982736926) (lf 9224416979728653418564) (lf 972878685320454280)) (node (lf 855787295844155546) (lf 819749698637578284) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070923) (lf 1157532867380150308) (lf 14967070923) (lf 14967070923)) (node (lf 139105067245789) (lf 9076680867865308987406) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8412526040113757855906) (lf 954863187500105782) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445588753034933305504) (lf 918834387998048310) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 942187) (lf 5239505895649074839560) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 1107994369917370438) (lf 3359007) (lf 3359007))) (node (node (lf 26941055131685) (lf 9297996761853464100880) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486246157188956235) (lf 1080976069211586636) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 68727060930637) (lf 8560054936911655288840) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490125) (lf 13556875338) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1335431) (lf 3391829) (lf 134155988795496) (lf 1335431)) (node (lf 59927477723179) (lf 8043708236831480463376) (lf 59927477723179) (lf 59927477723179)) (node (lf 129206375243915) (lf 1080977168723214414) (lf 129206375243915) (lf 129206375243915)) (node (lf 13429788193594314407980) (lf 8560172030501967134728) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 918828892453707914) (lf 3506557) (lf 765702103854563364) (lf 918828892453707914)) (node (lf 1378164162030911540) (lf 9297933724652820332584) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 14564368533) (lf 738678859104550926) (lf 14564368533) (lf 14564368533)) (node (lf 65427854778423) (lf 7305676342096147333132) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 102814874558603) (lf 954852741804097566) (lf 909835983628353606) (lf 102814874558603)) (node (lf 1126004372998013082) (lf 8043618180232095678508) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14698504347) (lf 90167201529889) (lf 14698504347) (lf 14698504347)) (node (lf 1153060609606975676) (lf 909805197302775822) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 30239724216359) (lf 100066497904694) (lf 30239724216359) (lf 30239724216359)) (node (lf 178125984563269) (lf 8855401025763917086774) (lf 178125984563269) (lf 178125984563269)) (node (lf 15705342114) (lf 6272523563778688778248) (lf 15705342114) (lf 15705342114)) (node (lf 3522847) (lf 1099005862360285288) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188989886728896521) (lf 3162467) (lf 1098968479367594020) (lf 1188989886728896521)) (node (lf 846771849111306380) (lf 8043537106642709839900) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849541) (lf 1117012562812010586) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132188991536) (lf 7231763265011608305676) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 113811198713999) (lf 819744752043212816) (lf 1044925280752042020) (lf 113811198713999)) (node (lf 1098981675319459988) (lf 9297996775047603634216) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1540295950055702615) (lf 141302814638184) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 136905775554793) (lf 9076897039547911536652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572230805) (lf 981877088682983464) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058205) (lf 9150666019036560490540) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1157560355305472038) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 15570468968) (lf 2105597) (lf 2105597))) (node (node (lf 31338833174565) (lf 109962102554696) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504854519879) (lf 918836587021303866) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129454243913) (lf 738671711876317192) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244331) (lf 16510042230) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652559497) (lf 3408241) (lf 891820488694218820) (lf 900812294652559497)) (node (lf 11745419407) (lf 9150485866255372320796) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720590862) (lf 1157532865501102088) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 66528305913909) (lf 10335911948) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907356971112272592904) (lf 837759151089598488) (lf 9003056034351061729318) (lf 82209907356971112272592904)) (node (lf 3825655833) (lf 9150548923247225389096) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 17248632906) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979507) (lf 9530343438) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 855771900802187406) (lf 1135001675037114412) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325103) (lf 9298239972726016966702) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 141300398391364) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 882795696850763812) (lf 3326217) (lf 3326217))) (node (node (lf 97318121808009) (lf 119857707204698) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 918844283602698312) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 127552476479496) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 127554489745446) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1207006483456327693) (lf 3408249) (lf 134150754304108) (lf 1207006483456327693)) (node (lf 11879702673) (lf 6420241643651337650206) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 1157516373094875148) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982617780) (lf 84671791464460) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 116560313385109) (lf 918823944650850332) (lf 9002920928561263624234) (lf 116560313385109)) (node (lf 16711622825) (lf 7527082324569524437036) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978123) (lf 141300398768196) (lf 67626206978123) (lf 67626206978123)) (node (lf 138555311210682) (lf 738668411462385678) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1351717) (lf 927840490224205876) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 1080962875072053300) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 1157562556744679498) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 891820488291565636) (lf 3408153) (lf 3408153))) (node (node (lf 1342130966965354539) (lf 6420241635954756255760) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1044953874296258756) (lf 9298113888429124780108) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742763) (lf 8560027915313891016712) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 13154222148) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 11208302727) (lf 3539287) (lf 16509747308) (lf 11208302727)) (node (lf 59926403915789) (lf 6862891440528599253016) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173263995018) (lf 1080980467258097748) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175161519) (lf 8560199052099731406856) (lf 16175161519) (lf 16175161519))) (node (node (lf 43432789811215) (lf 3408255) (lf 7305793448880598712356) (lf 43432789811215)) (node (lf 7852171301) (lf 8855220874082240544808) (lf 7852171301) (lf 7852171301)) (node (lf 16443416773) (lf 882794047180668942) (lf 16443416773) (lf 16443416773)) (node (lf 16645021878) (lf 9224137725765430362124) (lf 16645021878) (lf 16645021878))) (node (node (lf 981871590655615114) (lf 1134996726899245086) (lf 9224471024023693590598) (lf 981871590655615114)) (node (lf 4094124061) (lf 900814491930394668) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1125990077601628196) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728991) (lf 9076842997451894620174) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1324114368627277863) (lf 954865386523361338) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 125907840344261) (lf 981884782781349942) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 693632417067548680) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 137448886583404) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110510650499207) (lf 3309923) (lf 891803996019802150) (lf 110510650499207)) (node (lf 34637770743847) (lf 8043555121041219354652) (lf 34637770743847) (lf 34637770743847)) (node (lf 120960038027460) (lf 1135039055949430896) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175145137) (lf 639588120148426764) (lf 16175145137) (lf 16175145137))) (node (node (lf 113811198697607) (lf 927831143100301328) (lf 9224471005331995918372) (lf 113811198697607)) (node (lf 4228309031) (lf 7896107275837910876200) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415303) (lf 2105498) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 882786900355088398) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 92369916510248) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 1135001672554086444) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 1157533967294447658) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 16778428538) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241161) (lf 1117004868713644108) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468229559387799623) (lf 9150566947541339553850) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 57731273269289) (lf 891794099207192584) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522863) (lf 107763145932836) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13624254603) (lf 3506545) (lf 1098986071553638468) (lf 13624254603)) (node (lf 3288719405) (lf 9298077833243826683932) (lf 3288719405) (lf 3288719405)) (node (lf 13893197967) (lf 141296371859464) (lf 13893197967) (lf 13893197967)) (node (lf 13724918087124272185396) (lf 107761535320076) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 79724190736521) (lf 954852741401444376) (lf 8560172049193664806954) (lf 79724190736521)) (node (lf 8120639541) (lf 1080956278002286632) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 17248878696) (lf 8120901657) (lf 8120901657)) (node (lf 68727732068411) (lf 738675010813853710) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 999903581619609742) (lf 837765199141748782) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 819754096684089396) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 1157536168196784198) (lf 14967070879) (lf 14967070879)) (node (lf 3326221) (lf 90169886474276) (lf 3326221) (lf 3326221))) (node (node (lf 128104447385737) (lf 1135043456478969976) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 9150548940839411433544) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 137448081276936) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 137450094542886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95117487743115) (lf 3506553) (lf 6272640672762163413028) (lf 95117487743115)) (node (lf 16174686381) (lf 9150404802561591132190) (lf 16174686381) (lf 16174686381)) (node (lf 14698602709) (lf 1157533965281181708) (lf 14698602709) (lf 14698602709)) (node (lf 2023543) (lf 7231862344203410636812) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028833030774792) (lf 1116982328255512604) (lf 1107978974741233706) (lf 10330573028833030774792)) (node (lf 4228341803) (lf 8043591158634331406380) (lf 4228341803) (lf 4228341803)) (node (lf 12765696389844770185290) (lf 141303619993716) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 68727732084845) (lf 7305676343195658960910) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 160532187643941) (lf 1080962877555081268) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105533) (lf 837769594705231926) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 1157562558757945448) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 1098986071150985284) (lf 3522841) (lf 3522841))) (node (node (lf 129205167038635) (lf 774698309201002512) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044953874296242312) (lf 963882478899740748) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2056427) (lf 7231871349203642138632) (lf 2056427) (lf 2056427)) (node (lf 3162443) (lf 111063962566726) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 13356032135) (lf 3318163) (lf 137455463252086) (lf 13356032135)) (node (lf 103915460059301) (lf 918817895323631640) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458688581) (lf 9150666042126304673878) (lf 51132458688581) (lf 51132458688581)) (node (lf 16108044462) (lf 9003056017858387312648) (lf 16108044462) (lf 16108044462))) (node (node (lf 1216014783430770703) (lf 3539327) (lf 8560181053094384680996) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 7379517376979811090472) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 141296774512654) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 9224254819355742208012) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 810740302842593320) (lf 1126010965705195594) (lf 1286173)) (node (lf 4094009373) (lf 9150503889449974857772) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 882796797234806822) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 9224480000436622770190) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 96218610196615) (lf 1135009371618508858) (lf 96218610196615) (lf 96218610196615)) (node (lf 116561924391109) (lf 1116992771602710582) (lf 116561924391109) (lf 116561924391109)) (node (lf 7986815079) (lf 7231763262812585050120) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 11141333030) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001391241) (lf 3309929) (lf 1107976778133979174) (lf 92919001391241)) (node (lf 11879702699) (lf 7600869292068403839004) (lf 11879702699) (lf 11879702699)) (node (lf 120960037978252) (lf 141302814277665) (lf 120960037978252) (lf 120960037978252)) (node (lf 958579) (lf 747678911399510028) (lf 958579) (lf 958579))) (node (node (lf 7600842263877932630150) (lf 1134996725959720976) (lf 8560054953404329705510) (lf 7600842263877932630150)) (node (lf 1107989974287311014) (lf 8043699242826365239336) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 17248337958) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641107641) (lf 10335928334) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8117414157133615890572) (lf 837764099630121004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341791) (lf 8043618181331607306286) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 141298653560874) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 107762475499588) (lf 3416479) (lf 3416479))) (node (node (lf 89464347826477860678565896) (lf 1080980469741125716) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393151111) (lf 9298239979323086733370) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500509225) (lf 1125981279830884360) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 11006738468) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476885643) (lf 3277173) (lf 1098987171065266246) (lf 11476885643)) (node (lf 3288703017) (lf 9298113862040845713436) (lf 3288703017) (lf 3288703017)) (node (lf 14966972559) (lf 1157503178955145228) (lf 14966972559) (lf 14966972559)) (node (lf 139104933028021) (lf 9396125708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 792721505079361672) (lf 89620399243288) (lf 9224254835848416624682) (lf 792721505079361672)) (node (lf 12416639157) (lf 6862972516317008347180) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 17248977012) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 909811796654243854) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270353) (lf 954858789453594670) (lf 270353) (lf 270353)) (node (lf 516145) (lf 7600977391653600460852) (lf 516145) (lf 516145)) (node (lf 1004422578034032798) (lf 141300532609094) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326223) (lf 1098969578476568614) (lf 3326223) (lf 3326223))) (node (node (lf 8560118009301034123428) (lf 6198808649475800924176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 981894678385999944) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449384) (lf 891797397742075912) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3260741) (lf 127554758180906) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112711552835723) (lf 3219847) (lf 8560036937906308562980) (lf 112711552835723)) (node (lf 3959873589) (lf 9298239963929923944478) (lf 3959873589) (lf 3959873589)) (node (lf 1786070) (lf 76973061971980) (lf 1786070) (lf 1786070)) (node (lf 69827109511255) (lf 738667311950757900) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 828750302635262088) (lf 774708756708950046) (lf 909834884116725828) (lf 828750302635262088)) (node (lf 103916399583387) (lf 6863008545114027376684) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139083) (lf 765702099425329185) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 9224137726864941989902) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229469349) (lf 837769597188259894) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 8855355989767643299894) (lf 1450145) (lf 1450145)) (node (lf 1153043565163249824) (lf 1157560360539963508) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3473693) (lf 1044943975134068806) (lf 3473693) (lf 3473693))) (node (node (lf 8633913990596238000266) (lf 7527109330774125920272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328519692063703115) (lf 981896877409255500) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16846250155) (lf 7231889363602151653384) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 135253218738246) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 40133852274697) (lf 3473761) (lf 891802896508174372) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 6862900449926877265948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 1135024762298269782) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387271) (lf 756694357259911184) (lf 8560199067492894195748) (lf 96216999387271)) (node (lf 846777897163456660) (lf 819747499614322728) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134705007206549) (lf 1319060) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943320) (lf 9002920912068589207564) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164998020239958028) (lf 918826693899681832) (lf 9224480056511715786868) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 8855364991469339918380) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 1044926383820439590) (lf 8389369885) (lf 8389369885)) (node (lf 1056895) (lf 11409719338) (lf 1056895) (lf 1056895))) (node (node (lf 819747502366670982) (lf 954873083104755784) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 9002650693891923230728) (lf 7986798631) (lf 7986798631)) (node (lf 3457321) (lf 13557252170) (lf 3457321) (lf 3457321)))) (node (node (node (lf 756688309946753158) (lf 3309933) (lf 1044928582373933098) (lf 756688309946753158)) (node (lf 11745452199) (lf 7600896313666168111132) (lf 11745452199) (lf 11745452199)) (node (lf 43435743043599) (lf 17248092168) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 909808497985142796) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 774708756306296856) (lf 8560172046994641551398) (lf 1187857)) (node (lf 135252682399910) (lf 8043708250025619996712) (lf 135252682399910) (lf 135252682399910)) (node (lf 5973401673) (lf 13154656324) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 107761669537806) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960982613844549646) (lf 963864889196724268) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341879) (lf 9298077843139431333934) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 1157533969039278148) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 134150754566260) (lf 3547567) (lf 3547567))) (node (node (lf 128104447402149) (lf 1117010366271782998) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661570228358) (lf 7600977402648716738632) (lf 117661570228358) (lf 117661570228358)) (node (lf 13282196222757367775272) (lf 93467615510536) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391803) (lf 93469628776486) (lf 3391803) (lf 3391803)))) (node (node (node (lf 24740957921293) (lf 3252619) (lf 1126010967852793930) (lf 24740957921293)) (node (lf 7583703081) (lf 1080949680932519964) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 141297580081164) (lf 7583965263) (lf 7583965263)) (node (lf 139104664330421) (lf 738675010679635980) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 810737553593761820) (lf 9076689890457726533674) (lf 117110136348821)) (node (lf 12416622761) (lf 783720901618548780) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 17249026170) (lf 16711885001) (lf 16711885001)) (node (lf 139105067163867) (lf 6125057700878335901710) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319057) (lf 819754099167117364) (lf 1319057) (lf 1319057)) (node (lf 1564861) (lf 918833288486420532) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 1157552661139882058) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 909820593149919274) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034107016) (lf 702640715162943504) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 9298276015816687157320) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 6125057697579801018376) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 137450362978346) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112711552966797) (lf 3375485) (lf 7231889378995314442276) (lf 112711552966797)) (node (lf 942133) (lf 6641602578033813061672) (lf 942133) (lf 942133)) (node (lf 1531287651155116117) (lf 1157562552583929868) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 66528440148023) (lf 7453232280287582666764) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7969822190145161560200) (lf 837759151492251678) (lf 1098986069003436100) (lf 7969822190145161560200)) (node (lf 1126004373065261226) (lf 7527109346167288709164) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16846151899) (lf 1157533966891794468) (lf 16846151899) (lf 16846151899)) (node (lf 139105067245757) (lf 9224254820455253835790) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1026915284316102818) (lf 963870386754863158) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 8855364996966898057270) (lf 1613893) (lf 1613893)) (node (lf 194621209395302) (lf 666609719791681544) (lf 194621209395302) (lf 194621209395302)) (node (lf 3408159) (lf 1126008768426885190) (lf 3408159) (lf 3408159))) (node (node (lf 59926672416811) (lf 9150485859658302554128) (lf 59926672416811) (lf 59926672416811)) (node (lf 1486246157188972619) (lf 9298276018015710412876) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68727060930605) (lf 765686710691774472) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359055) (lf 134153975529546) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 1335435) (lf 3490133) (lf 135255500439656) (lf 1335435)) (node (lf 59926403964941) (lf 9298239956233342550032) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173398221003) (lf 9298276019115222040654) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13429734148749316948012) (lf 7453376393276635529224) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 918828892453732493) (lf 3539325) (lf 9002776810074652622884) (lf 918828892453732493)) (node (lf 1482805) (lf 7379481348182792060968) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 1157515273717448718) (lf 14832804037) (lf 14832804037)) (node (lf 113038991888536552793096246) (lf 7453250294686092181516) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 120409073885339) (lf 963859941058854942) (lf 9224281872839343685702) (lf 120409073885339)) (node (lf 1548349) (lf 7527172396562072010796) (lf 1548349) (lf 1548349)) (node (lf 16846119067) (lf 141298250907684) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345000124) (lf 9002920913168100835342) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 56628540153895) (lf 900822190994817082) (lf 56628540153895) (lf 56628540153895)) (node (lf 178126521434181) (lf 963870384271835190) (lf 178126521434181) (lf 178126521434181)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1108013061615042664) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989886728962057) (lf 3195235) (lf 1125990077131866148) (lf 1188989886728962057)) (node (lf 846773498580074636) (lf 6641602571436743295004) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 1135026961321525338) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132188794928) (lf 7305550241306580729868) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198697611) (lf 837759150552727568) (lf 9076843009546522525732) (lf 113811198697611)) (node (lf 9002857885867424645268) (lf 837761898123837480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856315822150) (lf 17248190572) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775554777) (lf 9933275150) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 103914386186381) (lf 1080956280485314600) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 9298239971626505338924) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1157562554328760358) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 1212524) (lf 2105593) (lf 2105593))) (node (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757857351) (lf 8855392020763685584954) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129454243881) (lf 747678911131074568) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309867) (lf 16778477690) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597722763) (lf 3441009) (lf 909834887203733572) (lf 9597722763)) (node (lf 12819226767) (lf 7600977378459460927516) (lf 12819226767) (lf 12819226767)) (node (lf 13893198023) (lf 1157533965012746248) (lf 13893198023) (lf 13893198023)) (node (lf 68727329169461) (lf 90169349013516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 900809545872900120) (lf 9224480013630762303526) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 9298140890235679752232) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 15570108449) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 134149948997646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 999887088878043278) (lf 94568939765804) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819325087) (lf 1080959576537169966) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 1157559257807093828) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 891802896105521188) (lf 3178765) (lf 3178765))) (node (node (lf 128104984289445) (lf 1117024659922944112) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745221) (lf 8855365006862502707272) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899561) (lf 9127690248) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473729) (lf 11140956198) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1207006484530069517) (lf 3424633) (lf 137449289236588) (lf 1207006484530069517)) (node (lf 16174686383) (lf 6641602572536254922782) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 1157518572118163468) (lf 7583965257) (lf 7583965257)) (node (lf 1117027413064843444) (lf 1098962980869931020) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 116560313417877) (lf 954852741669879836) (lf 9224281857446180896810) (lf 116560313417877)) (node (lf 16711622809) (lf 7600869300864496861228) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195851) (lf 141300801421386) (lf 67626341195851) (lf 67626341195851)) (node (lf 1135045110511911098) (lf 8560036925811680657422) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 29140078370853) (lf 954862087988478004) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548473) (lf 1135006070600597556) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 141302814310504) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 909834886801080388) (lf 3424537) (lf 3424537))) (node (node (lf 1342130966965370923) (lf 6641602564839673528336) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 972888033719779464) (lf 954875279644983372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8255266891) (lf 9002749773083725561864) (lf 8255266891) (lf 8255266891)) (node (lf 3457353) (lf 134153572876356) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 13355786375) (lf 3359067) (lf 16778215532) (lf 13355786375)) (node (lf 59927477723149) (lf 7822176175558769311768) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053962173398212746) (lf 9298276022413756923988) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16174932143) (lf 909801898767892488) (lf 16174932143) (lf 16174932143))) (node (node (lf 43433863553039) (lf 3441023) (lf 7453367401470543560740) (lf 43433863553039)) (node (lf 64325255864357) (lf 9150368779262130241576) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295802005) (lf 1157532865903755278) (lf 14295802005) (lf 14295802005)) (node (lf 136356019486902) (lf 7453367388276404027404) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 981886983952629915) (lf 89620801896478) (lf 1044946171472969802) (lf 981886983952629915)) (node (lf 4094074925) (lf 7600977387255553949740) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 1157562554194542628) (lf 6241869901) (lf 6241869901)) (node (lf 69827243728959) (lf 1125977980356362254) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1324114369164148775) (lf 963872585778118714) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 125908377215173) (lf 9150666024534118629430) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 6051171642093026263048) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 1108019658684809332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001325703) (lf 3342691) (lf 1044926383350677542) (lf 92919001325703)) (node (lf 25841409253391) (lf 774704906270769180) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 1135043453995942008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663492272) (lf 9933258764) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 113811198828687) (lf 954852740864573456) (lf 9224480012531250675748) (lf 113811198828687)) (node (lf 7986405415) (lf 9298059825442386935848) (lf 7986405415) (lf 7986405415)) (node (lf 14967038151) (lf 11007172644) (lf 14967038151) (lf 14967038151)) (node (lf 136905775325369) (lf 891794099609845774) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117288054694580748428) (lf 783720904101576748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 8043591159733843034158) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 909820591874850858) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 90170289455140) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 1135019267223158860) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 1044916486538067976) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 108862657576996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403045515) (lf 3539313) (lf 1126007669317910596) (lf 10403045515)) (node (lf 3288719401) (lf 918820094346887196) (lf 3288719401) (lf 3288719401)) (node (lf 14966972615) (lf 1157559253780561928) (lf 14966972615) (lf 14966972615)) (node (lf 13724936101522781667380) (lf 108861046964236) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 720655664502898824) (lf 981874339165716504) (lf 882798992701292586) (lf 720655664502898824)) (node (lf 3825541145) (lf 9298275998224501112872) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 1319020) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 765696608578125838) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 900815593925050414) (lf 270367) (lf 270367)) (node (lf 860289795624386718) (lf 7527109350565335220276) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967038159) (lf 1044943972181000225) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 1098968478964940836) (lf 3211535) (lf 3211535))) (node (node (lf 128104984289417) (lf 136350381621368) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 8855419050058031251528) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 738675010411200520) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178821) (lf 107763548586026) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112709673787531) (lf 3539321) (lf 7231871364596804927524) (lf 112709673787531)) (node (lf 11879653521) (lf 9150485867354883948574) (lf 11879653521) (lf 11879653521)) (node (lf 14631485652) (lf 1157536164304470028) (lf 14631485652) (lf 14631485652)) (node (lf 69827109511283) (lf 7305649320498383061004) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10330573028833030774792) (lf 1134996726765027356) (lf 1125993373519151146) (lf 10330573028833030774792)) (node (lf 8254906427) (lf 8855247897879028072492) (lf 8254906427) (lf 8254906427)) (node (lf 14832853195) (lf 141303754211446) (lf 14832853195) (lf 14832853195)) (node (lf 68727732019293) (lf 7453250295785603809294) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 160532187676709) (lf 1116991674574110772) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515697) (lf 8855337975369133785142) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 141303619682412) (lf 1810593) (lf 1810593)) (node (lf 3375389) (lf 1107993270405742660) (lf 3375389) (lf 3375389))) (node (node (lf 6862972516324592599178) (lf 8043591143241168617488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 7305658325498614562824) (lf 1925323) (lf 1925323)) (node (lf 3195211) (lf 127556637229126) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 891803995215036551) (lf 3375457) (lf 747687708432056356) (lf 891803995215036551)) (node (lf 95119232770189) (lf 1080947481909264408) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 9298239994716249522262) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957100495022) (lf 9076842994153359736840) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 96216999387275) (lf 734170311808974864) (lf 891802893421166628) (lf 96216999387275)) (node (lf 134702591025301) (lf 7600878305864728363048) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 1157559254183215118) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528440393833) (lf 7453376395475658784780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1279055281669775372) (lf 819747502097350696) (lf 9224471026222716846154) (lf 1279055281669775372)) (node (lf 8389107757) (lf 9298077842039919706156) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1157532867514368038) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893577273406) (lf 1261716) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 100617059360903) (lf 102265521160250) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358017413317) (lf 1135007170112225334) (lf 125358017413317) (lf 125358017413317)) (node (lf 7047274567) (lf 7305550239107557474312) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 11409768490) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187435657) (lf 3342697) (lf 1125991176643493926) (lf 110511187435657)) (node (lf 11879702695) (lf 8043591149838238384156) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 17247862817) (lf 1695823) (lf 1695823)) (node (lf 8255365235) (lf 765693309909024780) (lf 8255365235) (lf 8255365235))) (node (node (lf 7600842271574581174410) (lf 734172511369134104) (lf 765703203366191142) (lf 7600842271574581174410)) (node (lf 135252682408119) (lf 9298077839840896450600) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568621101254) (lf 11408850977) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136904835801273) (lf 90169483231246) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302559) (lf 900814494413422636) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8855337970971087274030) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 1157559256062263338) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 108861987127366) (lf 3449251) (lf 3449251))) (node (node (lf 97318121824421) (lf 1117009266760155220) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661570236615) (lf 1080966173606936634) (lf 117661570236615) (lf 117661570236615)) (node (lf 13282196226605860044872) (lf 10335879176) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326259) (lf 134151425392676) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624369291) (lf 3309941) (lf 1126008768829538374) (lf 13624369291)) (node (lf 3288702993) (lf 8855401011470265925660) (lf 3288702993) (lf 3288702993)) (node (lf 999912930287337614) (lf 81373256753164) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641205973) (lf 134149814779916) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99516339658901) (lf 734173611149213724) (lf 7453376411968333201450) (lf 99516339658901)) (node (lf 12416639145) (lf 7527055302971760164908) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 16509747233) (lf 14564368585) (lf 14564368585)) (node (lf 114248139091603013227069530) (lf 1044919785475604494) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 1319071) (lf 981880387217866798) (lf 1319071) (lf 1319071)) (node (lf 1056831) (lf 8043699249423435006004) (lf 1056831) (lf 1056831)) (node (lf 778333) (lf 1157559257941311558) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 1125991176240840742) (lf 3375377) (lf 3375377))) (node (node (lf 8560081976655523119240) (lf 6641530507245635469328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 9150666034429723279432) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992018976014504) (lf 1044919785072951304) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293509) (lf 11409391658) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95118293082253) (lf 3244411) (lf 747687705345048612) (lf 95118293082253)) (node (lf 450613) (lf 1080950780444147742) (lf 450613) (lf 450613)) (node (lf 1744981) (lf 141296640294924) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 9224110704167666089996) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972865490711117960) (lf 783715955963707422) (lf 9002920942854914785348) (lf 972865490711117960)) (node (lf 105015911211163) (lf 7527091331768779194412) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 1157518573728776228) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 8560172033800502018062) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125906229502117) (lf 900819991971561526) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105521) (lf 9150503894947532996662) (lf 2105521) (lf 2105521)) (node (lf 876647) (lf 1157562559563251828) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 108861584146502) (lf 3490077) (lf 3490077))) (node (node (lf 8633913991695749628042) (lf 7600896307069098344464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1486237360290627659) (lf 9150666036628746534988) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15772246187) (lf 7305676339897124077576) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 137452242026566) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 40134926016521) (lf 3490145) (lf 909817295017689124) (lf 40134926016521)) (node (lf 846773498580123812) (lf 7526983236581629083676) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59929625468997) (lf 9150666044325327929434) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722695761) (lf 693632417335984140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113809185431687) (lf 774708755769425936) (lf 909817291930681380) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 7527109343968265453608) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704470204565) (lf 2105492) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950812216) (lf 1044912086612508684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958028) (lf 927833893154439208) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 9298086849239174463532) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1157552658723962918) (lf 14832853205) (lf 14832853205)) (node (lf 1056893) (lf 13154549828) (lf 1056893) (lf 1056893))) (node (node (lf 819750800901554310) (lf 1080973872671359048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834058006599) (lf 8855355991966666555450) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 9224011622776840503304) (lf 6912794663) (lf 6912794663)) (node (lf 3522857) (lf 15570518120) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900803498022609030) (lf 3342701) (lf 93468824010794) (lf 900803498022609030)) (node (lf 12819226795) (lf 8043618171436002656284) (lf 12819226795) (lf 12819226795)) (node (lf 52232104534031) (lf 1157515273314795528) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727597867123) (lf 81373256581132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9346855575561) (lf 783715955561054232) (lf 8560181054193896308774) (lf 9346855575561)) (node (lf 1515577) (lf 8855364989270316662824) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 13288874054) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 108861181181966) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10551960982613844549646) (lf 981879287706239020) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341871) (lf 8855401021365870575662) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1157536168062566468) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 137449289449594) (lf 3178761) (lf 3178761))) (node (node (lf 128104984289447) (lf 117658683949142) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 107761266884616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3277175) (lf 127553684471912) (lf 42333143965709)) (node (lf 7583703057) (lf 1134992876461064220) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 738667307118895116) (lf 5436465169) (lf 5436465169)) (node (lf 134705544077493) (lf 765696608443908108) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 98966516727957) (lf 819744752848519196) (lf 9224263843047671382058) (lf 98966516727957)) (node (lf 12416622745) (lf 6715425585324827770924) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 141298251284516) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 6272631653468280750094) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1351843) (lf 837768497676632116) (lf 1351843) (lf 1351843)) (node (lf 1564857) (lf 8043708256622689763380) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 141300801044554) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 93468421357610) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 6346436645261274316816) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1117002667207360584) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 108864805060676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 774704907479523466) (lf 3391869) (lf 7305676355290286866468) (lf 774704907479523466)) (node (lf 483383) (lf 6862963506918730334248) (lf 483383) (lf 483383)) (node (lf 12544308438262711230532) (lf 10805690382) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 65428660084791) (lf 8560036924712169029644) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 87421711769739) (lf 900809546275553310) (lf 1126007667170312260) (lf 87421711769739)) (node (lf 1126004373065261210) (lf 7600896322462261133356) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070875) (lf 1157536165915082788) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 7453376396575170412558) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1026919682362613922) (lf 981884785264377910) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 46734412161093) (lf 9150512902146787754038) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 76974940848136) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 111060607402058) (lf 3440927) (lf 3440927))) (node (node (lf 33538124898341) (lf 8043699229632225706000) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 1117004866230616140) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 9076563770976462258184) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408207) (lf 135253487173706) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 10872766598) (lf 3359063) (lf 137454523727976) (lf 10872766598)) (node (lf 59926672416805) (lf 1080943083862753296) (lf 59926672416805) (lf 59926672416805)) (node (lf 981897982156300426) (lf 1135020364251758670) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13429788191944845393964) (lf 8560181037701221892104) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1171471) (lf 3359103) (lf 9076563786369625047076) (lf 1171471)) (node (lf 4094074917) (lf 7895990182247599030312) (lf 4094074917) (lf 4094074917)) (node (lf 16443482325) (lf 1157516373229092878) (lf 16443482325) (lf 16443482325)) (node (lf 136905775308983) (lf 765688909715030028) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073901723) (lf 981874339568369694) (lf 1044943972449714246) (lf 120409073901723)) (node (lf 4094124085) (lf 9150485875051465343020) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 1157559255659610148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 9224281842053018107918) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 56628540203047) (lf 918836589504331834) (lf 56628540203047) (lf 56628540203047)) (node (lf 178126521466949) (lf 8855419040162426601526) (lf 178126521466949) (lf 178126521466949)) (node (lf 15638241477) (lf 666610819303325704) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 1126027460124557416) (lf 3195173) (lf 3195173)))) (node (node (node (lf 84122371432583) (lf 3228003) (lf 765703206453198886) (lf 84122371432583)) (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9298276037806919712880) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161131920359472) (lf 7453124193896525578252) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 96217938911367) (lf 900809545336029200) (lf 9224416962136467374116) (lf 96217938911367)) (node (lf 1499191) (lf 7527172394363048755240) (lf 1499191) (lf 1499191)) (node (lf 14564384967) (lf 141303619944564) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554745) (lf 738671712278970382) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230797) (lf 1116985077504344104) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 1080958477025542188) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 1157532867782803498) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 16375775348) (lf 2105585) (lf 2105585))) (node (node (lf 57727112241189) (lf 981896879892283468) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468229558850879559) (lf 8855401027962940342330) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 66527500755017) (lf 765693309640589320) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326251) (lf 91270471270436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 1044942876025094212) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 7822338307344378200092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 1157536164036034568) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681428) (lf 91268860657676) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82209907429036952849072136) (lf 918823944382414872) (lf 7305793452179133595690) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 981877086199955496) (lf 3825639465) (lf 3825639465)) (node (lf 8120901705) (lf 15570575464) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 135249460641806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999903581619609754) (lf 810743601377476654) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819292335) (lf 1116988373556199470) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1157560357318737988) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 909817294615035940) (lf 3244301) (lf 3244301))) (node (node (lf 101716168319113) (lf 1135039058432458864) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 9150512912042392404040) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 134149546344456) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506497) (lf 134151559610406) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1207006484530167821) (lf 3449251) (lf 1126034057596977268) (lf 1207006484530167821)) (node (lf 11879686313) (lf 7527046288075924013086) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 882794047046451212) (lf 5436416017) (lf 5436416017)) (node (lf 1135041811574325428) (lf 1125984578634203148) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1253401) (lf 981874339434151964) (lf 9224416965435002257450) (lf 1253401)) (node (lf 9150418326558640242840) (lf 7822230229749414133804) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1558297154291458122) (lf 141302814687336) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 138004414546106) (lf 9076545759876487626766) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 1315079681447624741) (lf 963869287243235380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548465) (lf 8043618185729653817398) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 1157559260223012968) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 1044942875622441028) (lf 3473689) (lf 3473689))) (node (node (lf 102816082665643) (lf 6862963493724590800912) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044945627757707400) (lf 8855401037858544992332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255266859) (lf 9076536749378697986056) (lf 8255266859) (lf 8255266859)) (node (lf 3490121) (lf 135253084520516) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 11208351879) (lf 3391835) (lf 135256305746036) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 6641602569237720039448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 1135023662786642004) (lf 1679437) (lf 1679437)) (node (lf 15772278959) (lf 9224281838754483224584) (lf 15772278959) (lf 15772278959))) (node (node (lf 43433863667727) (lf 3473791) (lf 8560172045895129923620) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 783718702595293224) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416725) (lf 1157533965415399438) (lf 16443416725) (lf 16443416725)) (node (lf 136356019486902) (lf 8560172032700990390284) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 981886983818403978) (lf 774711505823563816) (lf 9224416983027188301898) (lf 981886983818403978)) (node (lf 4094074909) (lf 8043699245025388494892) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 765703206922960934) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577470046) (lf 9076897040647423164430) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1324114369164197927) (lf 981886984287633466) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 125908377247941) (lf 9298239977124063477814) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 6124958618387998687240) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 1126034057194324084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110511187370119) (lf 3178857) (lf 91269800755238) (lf 110511187370119)) (node (lf 34637770711055) (lf 783712105525526556) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713499443340) (lf 141300398063649) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986913395) (lf 84672328597516) (lf 7986913395) (lf 7986913395))) (node (node (lf 6420178585566483398790) (lf 981874338628845584) (lf 7231889380094826070054) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 900812292907139112) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716439) (lf 17248321572) (lf 16577716439) (lf 16577716439)) (node (lf 136905641238745) (lf 1107966881724022798) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117414157133615939732) (lf 810742501865848876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 810743598894448686) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 1157536166317735978) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 91269801082918) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128457) (lf 112161125810252) (lf 57727649128457) (lf 57727649128457)) (node (lf 113812943986823) (lf 981886981804605498) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642281) (lf 1098959682066612232) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 111061680865316) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11476787339) (lf 3178869) (lf 1044943975536721990) (lf 11476787339)) (node (lf 3288719377) (lf 8043708243428550230044) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1157560353292206088) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028069) (lf 111060070252556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 792721505079378060) (lf 1116982327987077144) (lf 9002893906963499352106) (lf 792721505079378060)) (node (lf 8120639529) (lf 1116985075021316136) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 2105452) (lf 14564384969) (lf 14564384969)) (node (lf 69827243696219) (lf 882790198889971726) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 270365) (lf 918829992434565166) (lf 270365) (lf 270365)) (node (lf 516157) (lf 7600896326860307644468) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 1044943973859000390) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 1044926382948024358) (lf 3244303) (lf 3244303))) (node (node (lf 128105521160329) (lf 138549404876924) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 9150566955237920948296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 765696608175472648) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 108863060230186) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95118293049483) (lf 3162491) (lf 7305658340891777351716) (lf 95118293049483)) (node (lf 16174686377) (lf 9298077834343338311710) (lf 16174686377) (lf 16174686377)) (node (lf 1753300) (lf 1044923633632083980) (lf 1753300) (lf 1753300)) (node (lf 66528440377431) (lf 7453223273088327909388) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 101715094446217) (lf 89620667678748) (lf 9224471008630530801706) (lf 101715094446217)) (node (lf 8254873643) (lf 9150395803058917769260) (lf 8254873643) (lf 8254873643)) (node (lf 16846135515) (lf 141304022646906) (lf 16846135515) (lf 16846135515)) (node (lf 68727732019261) (lf 8560054940210190172174) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 99517413531813) (lf 1135006073083625524) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9150485880549023481910) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 141303753916524) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 1126007668915257412) (lf 3391773) (lf 3391773))) (node (node (lf 8633913991695816810658) (lf 9150404794865009737744) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033081294923) (lf 9150566957436944203852) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925291) (lf 8560036922513145774088) (lf 1925291) (lf 1925291)) (node (lf 3244363) (lf 13288439878) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1122313) (lf 3408225) (lf 765702106941571108) (lf 1122313)) (node (lf 103915460059277) (lf 1116976278928293912) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 1080981566769725526) (lf 42336231399437) (lf 42336231399437)) (node (lf 16107815086) (lf 9224416946743304585224) (lf 16107815086) (lf 16107815086))) (node (node (lf 113809185431691) (lf 734172510832263184) (lf 9076689887159191650340) (lf 113809185431691)) (node (lf 103915996881045) (lf 8855256902879259574312) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 1157560353694859278) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393785) (lf 891789699281633292) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1279072873855819788) (lf 837761900606865448) (lf 1126034055449444460) (lf 1279072873855819788)) (node (lf 8389107741) (lf 918828890439909420) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 891803996489564198) (lf 8389369933) (lf 8389369933)) (node (lf 14093889002893308837950) (lf 11007066148) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 819750800968704162) (lf 918844286085726280) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 125358554284229) (lf 8043681238323460374586) (lf 125358554284229) (lf 125358554284229)) (node (lf 7047274535) (lf 8559928836122088685576) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 13154598980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 882798995788300330) (lf 110512261177481)) (node (lf 11879702671) (lf 819740902544556060) (lf 11879702671) (lf 11879702671)) (node (lf 44535523139599) (lf 1157503178686709768) (lf 44535523139599) (lf 44535523139599)) (node (lf 974963) (lf 882786900220870668) (lf 974963) (lf 974963))) (node (node (lf 7600842271574581174406) (lf 734173610880778264) (lf 9076563787469136674854) (lf 7600842271574581174406)) (node (lf 135252279746726) (lf 918826691416653864) (lf 135252279746726) (lf 135252279746726)) (node (lf 1777753) (lf 11409825834) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 91268994875406) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1288063580436160526) (lf 918828892922937388) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 4228309039) (lf 9150485876150976970798) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 1157560355573907498) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 111061010382922) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335525) (lf 1135023665269669972) (lf 101716168335525) (lf 101716168335525)) (node (lf 113263121064070) (lf 9298276008120105762874) (lf 113263121064070) (lf 113263121064070)) (node (lf 13282196226605860044840) (lf 90169080578056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391797) (lf 135250937036836) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624500363) (lf 3342709) (lf 111061010055242) (lf 13624500363)) (node (lf 7583703085) (lf 8855419025868775440412) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 10805673996) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 135249326424076) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108525703317) (lf 756694358065217564) (lf 8560181056392919564330) (lf 117108525703317)) (node (lf 12416639129) (lf 8855220876281263800364) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 17248993398) (lf 16711885013) (lf 16711885013)) (node (lf 114248139091603013227069498) (lf 84671925682190) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 1319069) (lf 1116988376039227438) (lf 1319069) (lf 1319069)) (node (lf 466993) (lf 8855355988668131672116) (lf 466993) (lf 466993)) (node (lf 778329) (lf 1157560357452955718) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 882798995385647146) (lf 3408145) (lf 3408145))) (node (node (lf 8560118005452542083208) (lf 6862891436130552741904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 9298239987019668127816) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020815994978472) (lf 84671523029000) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342661) (lf 134151828045866) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112710479126669) (lf 3277179) (lf 9076545771971115532324) (lf 112710479126669)) (node (lf 483381) (lf 1134993975972691998) (lf 483381) (lf 483381)) (node (lf 64327403610181) (lf 1157559254048997388) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440279127) (lf 6272640659568023879692) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 972878685320454292) (lf 810737553727979550) (lf 9224281871739832057924) (lf 972878685320454292)) (node (lf 138001260044443) (lf 7600878308063751618604) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139035) (lf 882795697723179044) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792886373586534460) (lf 882783599538503694) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 810742502202319010) (lf 927841589735833654) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 2105505) (lf 9298077847537477845046) (lf 2105505) (lf 2105505)) (node (lf 942183) (lf 1157562559697469558) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 1098987170662613062) (lf 3522845) (lf 3522845))) (node (node (lf 1417261) (lf 8043618164838932889616) (lf 1417261) (lf 1417261)) (node (lf 1486246156383649867) (lf 9298239989218691383372) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 68727060930667) (lf 7453250292487068925960) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391821) (lf 127556905664586) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 40134926082057) (lf 3514795) (lf 1044925283839049764) (lf 40134926082057)) (node (lf 792728653582860428) (lf 7527028272577902870556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551661581) (lf 9298239996915272777818) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 6051171644292049518604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938927759) (lf 783715955024183312) (lf 9076707901557701165092) (lf 96217938927759)) (node (lf 1098981675520925844) (lf 7600896320263237877800) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9003002018649834291348) (lf 10805788820) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445145505848) (lf 1098955282677858316) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86322065875085) (lf 954855490918711336) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 927836089694666796) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 141298385125414) (lf 14832853197) (lf 14832853197)) (node (lf 1056889) (lf 13288767558) (lf 1056889) (lf 1056889))) (node (node (lf 1384489) (lf 1117002669690388552) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 9150503897146556252218) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 9933225992) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 1261676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294115631238) (lf 3285391) (lf 1098971777902477354) (lf 900812294115631238)) (node (lf 11745452175) (lf 9150422815860589019164) (lf 11745452175) (lf 11745452175)) (node (lf 52232104501263) (lf 1157516372826439688) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727597867093) (lf 1098959682335047692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898509) (lf 810737553325326360) (lf 9002902911963730853926) (lf 44531361898509)) (node (lf 3825655861) (lf 9150512894450206359592) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 17248600134) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 111060204470286) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 122606218076303) (lf 1080958479508570156) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 9150548926545760272430) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 1044942876494856260) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 747687708029403172) (lf 3211529) (lf 3211529))) (node (node (lf 128105521160359) (lf 1080983768276009050) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 108860778528776) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375425) (lf 108862791794726) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217707533) (lf 3342711) (lf 1099005862762938472) (lf 42334217707533)) (node (lf 11879702701) (lf 6346436652957855711262) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 738678858970333196) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982748884) (lf 882790198755753996) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558702772373) (lf 837759151358033948) (lf 8560199070791429079082) (lf 116558702772373)) (node (lf 16711622837) (lf 6862999537914772619308) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 141298385502246) (lf 16711884953) (lf 16711884953)) (node (lf 138555311341786) (lf 7231862345302922264590) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 1368227) (lf 900818892459933748) (lf 1368227) (lf 1368227)) (node (lf 1564849) (lf 927840487741177908) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 1157559258209747018) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 1098971777499824170) (lf 3522833) (lf 3522833))) (node (node (lf 32438747504683) (lf 7895963147455695224848) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 1135017065716875336) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255283307) (lf 7231862342004387381256) (lf 8255283307) (lf 8255283307)) (node (lf 3293511) (lf 111063828348996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918820095555379338) (lf 3416479) (lf 7453250307880231714852) (lf 918820095555379338)) (node (lf 942135) (lf 7527046293573482151976) (lf 942135) (lf 942135)) (node (lf 14564368581) (lf 17248141326) (lf 14564368581) (lf 14564368581)) (node (lf 69826975162455) (lf 747674511205515276) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 102815008792731) (lf 918823944785068062) (lf 9224471022924181962820) (lf 102815008792731)) (node (lf 9224227824150619963546) (lf 7822257251347178405932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 1044925284308811812) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104664395965) (lf 8560181040999756775438) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1026919682631049378) (lf 1116992774085738550) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1459212463857270853) (lf 927841587252805686) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1876131) (lf 6051162634893771505672) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 1098989369685868618) (lf 3473695) (lf 3473695))) (node (node (lf 24741897609229) (lf 9298077826646756917264) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455051) (lf 1135019264740130892) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792233005) (lf 9224137723566407106568) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457359) (lf 137452510462026) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p38998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de4944879924f610cc02c807900f627c451b815304ba146c18b86230eae046e399876f02354a263928b930ade0dc4168928124ff471c508527980e6001a3ccc72517262e043918b950c7e1e646248c4d0b0a197a3ccc72517262e042618723172a18fc38c86a110d21cdc3cd88650e6a1d643938b91036217e45bc85fb15f215ac1ba836b24fa188c219822507160f7c0b18d67036619a40b78a9a8c47016403c89f102a649e20d8c72517261c9c5c88723172a1c64625927d0c46211439a8865250206c45c0863f09861a820d8c7251726312c9408d6507b60f7c3938b9124fa188c42287350f32350c6a983bd08ea49fc25e84cb142200e454d81b10b3a4a1e1d49285870a4a0e8a487d8a5030b3c1688a9b0072284293fcc4b1aca0f7c3938b9124fa188c422873510ca1d9461a872517261c8c5ca87190ade15ac350863b0c82127c5a580eb01b22842311c72717221c64311527d84b6097454d803713e149ee3938b910e462e541c48b790bf2312c1ef8d64a4f311a4064527784ba11a4314527586221bda939c3170a361a8437b927190c649be43f887ca4db44c40f1526b86ee0dd403c80d2a4d318fc26185130d4211ec8f98862a4cf498c1c352658e521e140b652638fae49368c2816ca33346240c647d58f1a1e3e40987d482cf34046a081670f1e46641c351e38e462e543928b93170218fc3938b910b5a2dc42d78a9b006200e492691e301c6329a3b5c73b0ed549861c4865ea4bf00c4003525d8afa1c9439182990cc1496e24e865ea4b3146c08e5257870649562bd87cd24a721c441152519a6631d40ff8d04a49f15bc1bb837101ed49364c1924719d5492e0278006a4930884923c053000d4916393872517de17e460e5243809a0442920c7250d1148fe0238006a47b48a4674523b8b5e29fa39ec8710e79463639186df0a0a32aa3cbc797231a0ea291cc37506c6004c0088246a46f013400352358e4e15f430852338b961afa907d20d241d48c6133816f03a148be8fc811ca40f1594903522d86c615940a4522b8206001a914c047010147d62af91f508f9489638d850b0da6157c9128712a44f157c8db9225910e2052911c7b7051d48868f691b8a3ff0d1c8ff512186da0d74890521f8b1205f290ec25f0441486e1c483e4a433064c0e84c6798ce31a41bc462d8e4e18b290bc51d0a3e0e6290ac3fd08a9484e2f78612a417482c2b9521187fa10c2907c19d03a147b68f68358a41b05740af81d0a4170f4422a5209875e001a903c4550bda184a902c04700f9480e38d871f142d480639d8820a3ff064415851fd8e361c7c56751fb8e6a21928fcc55f0ede21fc40b51d7a3ae04528fbc1570a5a01ec09851f5902e47ce43f8802903b1ce440e855ea3e3158c22a51ef875e00523fcc81f0ff147b63df88879112221a8f5c87f0f6d47a60ec801307d1479e26d86bca3cb161c1cb51e384ce0c840b7821a9a17342c6868378a3c305648e3856f06f1477e08e828f0ee2219c3dc51dd8be6160a8edc321053947662c7842a81e70564079414382aa050a8ebc77506b21ce43e34d118a561c22687cd0f1a220de28eac34105f1474e0098006a3a3057414881b702f9473e06e80e509b2471a8e6c5e90bc23d728e5c3f722bb45740f151c982b2137407c51c782b203e28e2c5e32139470e40988788f2715ec3c9818aa383449c3f651bf8bde160a3a7c85b0e9d46f62fa840c8e2f1c6c29e8716a37717ac2c151b98e36150438b51b78e361c5a8dac87f0edd46ce390862706b2211c42487c4a34346843f551b1891a11c28d7c87f108521d642d8874a35b0f4c1da51ab8092085403e51a98b1a160a8d3c84111121fea8d2c79f106f21c441b51a3a2ba0fe28d0c729106e181a56bc29902fd1f7e3918ad716751e8e40987de8e5b1cb43d1519f844e07928cec22d03c946268b987908f4f1c9c39291888e631cc43d3519b8f4e0e0c8ccc7310fad465e2f4919587f645740f25193a2a20e9a8c8c7310f2d463e3cb83ab231b1cc43f0474d90e61d328c3c43b230d462e2ce87270e4a17442e983bd033e0e9c0c587df10261e525c6c7270e4a16c42d98b8ca31316c42d98c12a30f178456ccad90af51fbe42d87eea30b1cc43c75183840246060b6917fa2e61e7a8bec05f18e945ee2bd87938f2621cc41251798e4a45de1b8836305621a2a8bac48b0cbd45ce4388784a2e31c94391837106d619848b4829a8e8b21c43a2516f891a03928b6c5e122d71cbc1fc512da25a1fba8b4c7250e46459e247865e8f6320fc3d85165805603428b1c0cb001201140594ad99056456c1fd4ad78e4e1c8c56c8ad6a2c310541fc915fa2960e0a8aec7a522b7204c3f95159882a0fe2397c7f30af61cbc4155157808a45560088006a2a70eac8a8c7db0fd9453e20a914d87f20e1c8a5c7eb229321c43e651478e4a12c43445145808a032c0594b43833e062a56cc7270e4617f42ff8b4295af2b642fc8ad6a28716048a0c045227f0024003513d808a001a89dc415070d44e62bd83ab226f20943edc8730fb51e8e3d181e2a25f15ec89781e4a26b216c3d151338b3a44aa413c8270af544c62bd912f8f4644b642d8826a257063c894c7a1224f21cc3c951258e4e08ec30951239a62069c67a512182be0584123511f88ca096c2d88626a23b0dd41b8819103a5) (ReplayFast.packedGroup 6 0x48c63ea8168a4471c945fe872317fe0dc41b5863b0c8218fc5ad8be5054a036c06c8a4d1426053c28d8317023a132c16880ed18871dbc43f876297e71cdc4234b93813a001a5c8c00f01a12e06360872317fe15ac2b2836b06c60bfc2838ba30d9a2fca5b8c37706ea0dac0038a9b02de00fc03580cf009e088254dc37506d60894024821c946f044c0fb85fb00b6021463a4a118e4e1c942e980390ba127c6392868a8c47311462183bf1891176e0b381b1801e001a0b3c37506e244fc0ec411b8e4e2e440d88b7108ca1c945c985ad0e462e540b38af90bf61c6412b8629108a1cd43b2811b14220b440a884c701d1059e08d8a1102ce2e043938b910e4a2e4c0d88b710b5a1c8c5ca898306ee0dd41b8836b244619045a5862316f217e46b285db054a087411280db009227c4003807f002e007c0688a9b001e48c22edc7270e4a05d40b785da93e31c9c5c88723172a17e43928b9303622dc42d6811b14220b4426384650e3218840a887998f322112311c7251726046c50882d102a206c45b884c70e4e2e4451b926b00f227c412e927b0c4549ae51b872517261c8c5ca92230c822d2c08d8a1105a21c9c5c881b116e216b426384650ad60dd41b58433044a0dec0b1816f079e2a6c3f4825b03661cec3ce52238e4a2e4c08d8a1105a2059c3938b9103622dc42d684c708ca1c8c5ca87190ad635b435085f910d22de439b87e5146e0f3c939837b086528de08d8a1103622dc400b801b24d627c208dcb810e4e2e443928b9303622dc42d684c70e462e5438c837506d64a0493f924f01b2035c5a58a3706220b2c350811b10c608943998163244549fe5c0872517261c8c5ca864124fe2d2a940c16717021c9c5c88725172606c45b885ad0e462e544c1856f0ad60ddc1b8836b15f217ec6b28d6d0c822d2c06c849f054a03ec2c381cb02f5059e0b385850e4a1c9c0d885d0a4ff0364927527380b21c9c5c88725172606c45b885ad098e119438c82d10d42219439a811b02a21d6451b807513e20974064411b80b21c9c5c88725172606c45b885ad098e1c8c5ca871924e6046c2fc89f100f22de20b3c63b170211d43938b910e4a2e4c0d88b710b5a131c3918b950ad635942fd85f915f22de493f843300b201e403d89f1146e046c16782cb15362d2c0b78166a4ff2e0424e872717221c945c981b116e249262d68ca297031c9c5c88725172606c45b885ad0e462e545c0863f24920e5c8f2858b1acd49263918b950e4a2e4c5c0863f0e4e2e440d88b710b5a260c2b7856b06e249fc5bc842b0866012c02c92810e5635b42fd8af900f201ec4f88a3724920b3c1688a9b1422001c01691c6a50315ac3918b950e4e2e440d88b7124fe2de421980590856012c3928b930b5a260c1ba83711aca17ec57c807900f627c451b9249059e0b441658a9b14222d2c0b781db005a001a93fc5f906fa350a93cc7250e46478e2c5865e970b0ddc1ba80d10136027430b4669a27a03420d8c72717221c8c5ca81b116f217e466741b18362005c4c1856f0ad60ddc1ba837106d60d8c3348a9b170a0e2490d842b0866012c003801101a247844f8801914212e163938b910cd22a6c0d880170e462e542b78371170a17ec57c926b13e2006493f4b858e462e543928b93170218fc3938b910cd22a6c2d78d651ada1cae2c292788cd306c400b87250e4615bc1ba8371170a478c6b6872b0b3e0fac0ed8389071619a493ec29919491cae5c291e31ada15ac6b285c724f20e243958432a4f31c94391865e8e572e140cf840f0362005c1de856f0ad611d41c4921b1a8610ac1c0804b0f9a1f3c394872b0f221cfc93c8983000d49e60d883bd0022004c1d780231926347c5bf808d0311478e0d880170e4a2e4c3918b95130615bc2b5837706ea0dc431d863f0c822e045a583892436127c06d842b0866012c003801100260344918807c970b06c400b872517261c9c5c88723172a260c2b7856b06e217ec9448af924d627c48f1842b08660fac1f2804b00b201ec2cf8a37170a046c3208b4b23a648c25c2c7251726260c25e8b850762001a08dc723172a0c5c28d81530e4a2e4c38c811aa4931c8c5ca83170a36054c3928b930e3218fc261811b8d42046c43151e38e462e54944872517261c641bd8389170218fc261851323c6167c35088630e66200c23e51e38e462e543938b910362005c2fd8af9130615bc1ba837106d60fa40ec8013033a08ec93c822083631c945c9872717221c8c5ca856f06ea0dc40d8859f0b5e2a6c8f18c4b07d6076c2fd85f90b1e2be45bc816f07122d2c33486411899478e3938b910e4a2e4c0d885af15361c8c5ca871924fa00e40188037142227c40a8846923c62de42fc924900b203243ae873910961892924c72717221c8c5ca85f9130615ac1bb837506d631d402e805f146e2be49248130a3c71c9c5c88725172606c42d78a9b006e27c401c8a1100624a0493e89830ad60ddc1b5928d086610c41c4838b251e478c57c805b146e4a4e098929180aa001a8f1c72717221c945c985af15361c8c1ba836b044a478c0b78668a51f1c8c5ca872517262e0431f872717220dd41b58c7518ee17ec3348af902de0892946c727172211a43928b930996054402c928b819249ee3ac87998e6a1d9407541b18e4e2e443918b950ad606c42fd85f915f2)) (q (ReplayFast.packedGroup 6 0x1c8c50b8c2b185a2fac56885af19962fac5c28bc30e461c9c50b8c2b0002083c392837506d61764015807f044a333c5fcc5fd16552fae5c28bc300161c9c392837506e2074c01885850ba12f0e00182990b1a0374016817c970b285c1b88b850532473a5c2c001041e2e1403f8b16970b1c9c5c24b178e461c9c615837706ea0dac069822514122cac02f85fd18e9285e1ba837106d60d8c24780df01ca0a648f08001041e0dd41b5802700fe0894667828f8e4e0a3a43ec5ad0c46350433bc3c11aa119be39387250ade0f942ec8bdd142e2b3c00f86228bef1c9c39285d9185228545658bd90b66007c624428f8bf217fc593420f8e4e1c943918bf917fe26bc107828f10fa2f0c2fd8b17153617dc2c28677000e174c337807f0e57161439287230e56036c3304be58e4e1c942b783e50ba12e4624e92788f9b0974394c4690c4d19de1b58371041e17dc392828f0b0a1c8c14d86608cdf0ddc1ba837100522e440e845f78e4e2fe43918bff178617ec147859f041e1c945fe871906e20dac14e8b5b0c820b2c6838ca70bee067c9348be5091a351491883868bef1c943918bff041e0a3c3938bf9178617ec58b8a9b135e17642e985870bee44fc00345f7841e0dc41b5829d16b61c945fe872317fe1904393828f0bb20ef45fc8bc30ba6161c6a283830f9a1ca441185f70d122fac6b9866f0cee15ea89fc56f0aca0ec41f2800b186745e425a4bc3841e1c945fe872317fe0dc41b58bc3053a49fc6b64bc3851e083c2c29170970329341c14ab787be0e52526c7d502d5284e39387250382174a43ec20f0e462ffc3938bf906ea0dac1128b170bf6333a3dbc04f227d0a3e43e820f051e2a6c4d7836b06ea0894003872517fa1c9c5fc87b7156e16bc619825b059e01643918bff0e320ddc655811f149a01fc18b91d71426002c5c84a1386e20d8c68e82ab0562046a500c019189121f63928bfd0e4e2fe450987b7841e0a3c54d8375135e0dc40ed81d30de3002c003428f841e26bc3928bfd0e462ffc3938bf90ad60ddc1ba837106d62c5c2fd8d650b5a16bc5e18ab723d2076c00b8037140228dc526828f24a2491c098428f8e4e2fe450084690e462ffc58b85fb186a0c5412b820f0e32016404092230192012402580470eae2e04399887d0de1083e4d7872517fa1c8c5ff872717f2083c55b85af051e2c5c0bd85fb0b123592147c28f041e1c9439381750ba61eda675d1370af51ede14787b705321c945fe872717f2083c509cab70b5e328a3dbc28f02ea1c945fe872717f2083c55b85af135e1c8c5ff87b71426359437591bb1ad5284e392828f02ea1c9c10785d28f6f0a3c0ba872517fa1c9c5fc820f156e16bc2e98d66851f1c945fe872717f2083c55b85af135e1c8c5ff8b5b02fa19042c685891acd083e8f5805902c61c945fe872317fe1c9c5fc8719051e2f0c23285ad041e2c5c0b7817116b619043d485d11acd1ea639287230cc1083e12b85fb062a083c31491af0f510a3e8f5805902c61c8c5ff872717f20a3c00b80371402054c12e846901921d5c39987a90f6e2d6c0b78b170bf60c5410747b7851e00e4509803714021c945fe872317fe19043db428fa3d61c945fe872317fe1c9c5fc828f0c8218fc5ad8be502de2c5c2fd873501b6329239ac37706ea0214041804501a10a3e8f5805902c61c945fe872317fe0ddc1ba828f140203440228735149a020c28d831702de2d6c16587b9829e477a39ad1eb135e1c8c5ff872717f201d458b85fb1ada163493e817e851f47ac3918bff0e4e2fe42b5837706d602ec147816f162e021404085fb008e35b414c812e851f054c8f5805902c61c945fe872317fe15bc1bb837116b60c4416587b7142603ec14787b90e6a1dc46759259149933ae3928723023e035c3318cea8f6f1c945fe84cb05961c8c5ff831102a6058c14787b70e661d8c07451eb82c61c945fe872317fe1c9c5fc837506e20dac939859f0b5a16bc5e18ab7250228049478153252a08840b78b5b06224a6c16580170072284c26580ed051e47ac3b1529d899603b294dc1d9224b17bc89251e98ade0dd41b8803123d14a6600981d8a52b4a3c3928bfd0e4e2fe493985ad178616bc55b9281140226bc3918bff0ad60ddc1b58b170bf631d46b6805b0b1a293456b8132a51f1c945fe872717f249cc2d68bc30b5e2adc9408a010e462ffc2b5837706d6190431f8b5b17ca05bc58b8a37149a036c099528186ee0dd401b80d2a4e71c945fe872317fe1c9c5fc856b06ee0dac9408b5b252a49cc0b7928f162e29342fd81331ada036c31f8be4a4e749cc3938589252f1c942e95295a4e64a045ad85890e4a1c9c2b5837706d60a640998a4d0ba64a3e9408b5b24e61c8c5ff872717f20ddc1ba816f03962c5c0698a3714014a362c487270e4a06ec2e95281a4e616243928bfd0e462ffc142864125024a263308d6ca5031c94391828524e6162433092730e4a2ff43918bff0c820dac1ba872717f217ec58b822118ee1624393872506ee0dd42e981cb01a6313450080bd192a17bc11f8612a4e71c945fe872317fe1c9c5fc8d650bf62c5c939858d02ea359c93fc64116b549ce1b583750e4e2fe43918bff1aca17ec58b822124e6359c3758d6b0be61c8c37082f719cd49ce39187250cc20a64651512d8af644b41fb526b8706) (q (ReplayFast.packedGroup 6 0x1cce392872718520dac39c856b06ee1dbc52d813318564aa406a8a1502a217dc00b871909964a9c335856f0aca0dc41b1800b057212d460b45f7a5522c9c39c87270ede296c1b5856b06ee04cc39187250bee198c24e84328bef1c9c3b78a5b06d61ce42b583770266035459389c901b61ccc2fb927d086117de3938a1506ea0ddc39c80d3140e29d456585f700321f02399c72706d61ce42b583770ede296c09980db18164aec3928c2901aa285416884cb164e30ac38c856f08660dec2c5847d072e200c1f487330b3e218c35052a99856334a593c72706ea0ddc39c80d3140e30ac2b5836b0ede296c099856f06e219bc6268b27159600649544b278e720ddc3938c2b06ea034c50392c7164d30ae1b587390ad60ddc393876f14b604cc3918c2b0e4a30a431f8641255d45560269154a58f15ac39c836b06ee1c9c3b78a5b026619bc63b820f06ea35b4112841f02e235148bec48d07312c9e10787390e4e2c9c147917ca58b0a3c63a52c399ca106c62d4c43829e310a960c4c3257f053c1688c4381da310c08c522d8116324a8f1c36b06ea086c107828f24a145d62c59174a3c3163c1cb4b458ad60dd41b5805300aa0884218828f041d1dbe5a287330ede1c8c3938c2b062e146c62cc14f02312d8e0288006968b1c9c0a7872518521d8c5a28a1509960b440744b458e4e4afc5b1886313921c9461487230ade0ddc1ba837106d60d8c07b91e1168a03646698c0b053219bc2618c59059e2b2c016800723c648b262cc37706e215bc07b8b450e7231641ba836306d64784392872718521c6435092c1140e016c1128b26a58300cc01a8a16a57f1c943938c290ec64afc50a92c1249d305e60b867b02354b06391872718561c946148641050a334c2478662a57f0b2c0a784cb01d14af63b3879b90921e6a92cc15124b14aee39187271856146c2898a5b01b6302a8bac7250e4645d295cc8670ec94ade1bb83750146034295ac29b0f511f0e3e183588e731ce439389c9000e011c65552ab8b0e1742909c7272425486639392070c2d3276393872506ea0dc42e8857d0b1248643094c038e4e0dd41b18193048e17bc3084a7580021c9c4e487250aca0ddc1ba837106c60044009814b03b2074453a85890ba248246018bd9811631fa3e0c0010e4e27242b2837706c648240088c03186e052c0458a748e733274392872718521f0450a82d1099601643918c2b0e324aac2ad851b0a26145c52d8c0b041e036c03d807716c62c9c503864104aa1ce4350859f2566006c00c8bd923d22b2a959c15125154ac6265873982a221ac39c876901d14abe60580db16c54ab62b5866f22d2162c21552ab8e4a1c9c61487c1142a0b44265815100b21c8c61580e90ec61ccc3b7927514b6047c65548058e7220128eac5ed08192ed62c485d0968b1c8c3938c2b0e4a30a431f8641181603645b147c186ea0dc41b5836323c21c9c4e4872518521f04003802d005e176450b8cca8f830ddc1b8856f01ee1c8c3938c2b0e4a30a42b28363008a052c53a87c114b6035c06a807100de302c1078b270c7e17fc6b647c1829a011c02480590e461c9c615872518521c641b5851b062e49d43b787330f822d1459392ab15960b3c129835906720ccc08d91d517694aae393803900662f64503825525552d1639187271856146c0a6805924ea1dbc3998757008a012400b837506d60d8c0358073140e083c23180c9049e09645a28acb048e06e410e52ab8e4e119c0a787570ade0dc4064801700364aa68e38a14a45b15ac640804b08553206393856b06ee0dd4216805100aa0ffc067922d1806281c53a808b19014a9e168869d254b03b4951c86b2543207c3b441b180a206c28efc5b123bd4a7e39382430c254a6e10d929582ba001a949c68b1aad49d618b811c8cef190493a46238cee188c69d83c31a814a3e3938725033e16bc2ec8d66a3d7174401885d2942f1c9c8f585ad142d47ae39391eb17b128062d78a00a4ff1ccc401847aa4fb15ac1bb836b2526037a93cc76510ce206239bc7370eb520462b7856506ee0dc41b191c70012052a273c77709ce1cec4085273908249764448778a463015c003466f999e123c39187250cc60a643379231041d49660768c43023921664398858a4630a3c54dc37506d62a6c10e8161000d44fe1b8836305612fe639287230afe19825f5c06b000d19de31183c90ced0a3e3938723051e2fe46154b91850a1982557c04b000d1f563ea8384942f16cc565472b82ba16340be466f841e15bc1ba83711722285c5f5913f0e560fac06a866f002607642fb85f91aca350c6258d1f03560f24557466f97222fac3958a1701aa44fc001820f06ea0dc433781db24ba46a2911cd6f10fb351c20a8d608cdf15bc1f585f70cde17e443e8d6523d716bc55740d58e4a1c8c06b80d50cc5477e00e8c488e571cac50b513f8e4615bc1bb837506e244fc00880d1238e282450c872b235f1c8c3928c2d0e4e30ac2b783eb17be16b400d8c48a27f1c8c3928c2d0e4e30ac2b783e50e5621f45ef4beb841e1c942b7856506e20d8c005800d0562046c3458beb19ae2ff625a8bc297d7333c393872517d617e46144beb801a002c39387250ade15941b883630562333c08d868b0bf2335c25a867b182d2f0e3928723185a19ec60d4b8581b6197a50bc7270e4a) (ReplayFast.packedGroup 6 0x176204dc65d00b21c8c3928c2d0c76139c0f4924f14320b44334859f0e32132c350886510ce21143ac815101aa021c3948a09013602745a48c0704a2116c313472984ba11a4062465d8e4607a432e8a0901aa097438c87230e4a30b431d84e7249e286416886690b3e132c350886510ce2114394465d86ee0dd40698009019d07a6334859f0cba139c31d87230e4a30b4393871906ee15ac1b581e9140e1fec0998a5d1422286416884cb0d4221944338759142a4a042e94a15829e005c06a872306ea0dac504803b04ba11a40e58a150191284633481e90cba28423fdc66903d2281c00b859f0e46035438c80590ff6286401a8a0902a6097423480c925361d723fdc7230e4a30b426582d103d2005c0a8863b0cd2167c3fd4a018e4a280250ac05b044a2caa0f4ca070e461c94616863b06ee0dc4273856f01f6286416886690b3e1c6426586a110ca219c40c81510cba273c06a856b06d628540f48a75075a301c22d865f08d630940038535008e157c097850f14b929d650a81e90e4619744e7856b0aca160c00384730096011c2f58506942b281c2b7917507c9281e39286690cba280639385d08eb701b400346698eb60dac273856b06ee19a4099812f008e204639189cf000d1d6e3918725185a03543aa875b001a28523adc72309ce493c50c8725185a03541bb856f06ea281c5ef91e907d22b440088a0101a22822334c4e70e461c9461680d506ee0dd4334924f14322044503875b17be034c8f48a0914022b42408c7230e4a30b4273866901aa00344088a158ade1de68ba83e28eb71c8c2738669249e286400083770ade0dd43bc8a0717be0fa43ad801101a201fa503c72309ce1c94616924901a91de639183770ade0dd41f591af17be2824311801101a119a639184e7139e0ddc2b7837506e245d43bc80fb07d628645ef91af0c46282433481e88ef345d43918a5d029e1c9461680d50ade005c3bc82d10996281c2d685af17be2b441f1803703d2282402c825d08d24a2a503c7230e4a30b43bc84cb05a2005c52e814f0c761fee38c92a50d411de639184e706ee15bc1b880f714311d6e32e87250e46498239ac2cf05a22b4401c8a188cbb139c391858b0b1a161432e8b2b15361c8c3928c2d01aa15bc65185ad0b5e2f7c568803107d519be281840a8cbb1c8c337865d16ca16342c2875b0b16139c3928c2d139e0ddc2b7856b06ea0dc41b587fb0e6a04bc0238007001a002c1f181d30ef11fee3918725185a15bc1ba837103b60fac3bccad1142e1de239ac75b0b0a07dc2c5856b0e6a10ac025807d0e46139c3928c2d01aa1fec408d24917bd1fee2c685850e461c9461680d5006e19bc568865d0b5e2d943bcc1651a011cd60fb87230e4a30b406a8bff0e6a02142fe8d650b5a16bc5ef803715a11d6e2c584e70e460ddc2b5836b140e30a40998b2b17fe30ac0308a5c8cdf1c8c1b584e706e21634392829b0cc5139e39189cf0ad619bc3ad84e70afa162c50a8aaf0855139e2738723139e2b5c8b8475b89ce1c8c4e7837706ea0dc456b875b0026004400681d101a22824670858514e91d6e3918725185a03542b791690b1616141f1875597be16b466544e78e4a1c8c2738a0722cd1a365ca868d182d139e3378723139e01cc27380068a7316142c144e78cde4ab43918079141201ec52e8059139e0dd41b5875b07da054c391881114ee1d5460383fd184a143c29c84e7022d1d5606a846904ba054c0458543018a1d5444487fb08811d6e06e80df0532197410e834f8bea160a09dc7270e4a159422a83af0ba104560a9808b0a8603143aa875b111221243bc877302760d3c08a529b903e4a5e4258626a4b7022c53b51df81aa1c8c2b7837506e2076c1f48ad123be2f7a670c7230e4a30b406a83770ade0dd41b88013001a074c07c8ad114022862640c2011a012b5e2c68ad683d31c9439181e90cde30a42c5925a98574b141074bf986e20dac0ae829b17f107a61b5856b06ee04cc0f44a5b81aa1c8c2fd805b14b927ae1ea839483d3296c65581e90aca0ddc1b191751852083c1478c751a86105c6ae8503021627ac0a54c298ad610ca60bcbc319ad296e0f4837506d6296c94d4c0b82a20b4426580e925461a82593c51b062e1bdc08c8acb91061dd640f877494eb1c9c94b4a5b82c207a40034a2d86e20dac95a4a158ad6160c2c58432940f0dd41b5858d044927ae39287230ad6111c203840d0afa0edc32f85f7871210ca0f4c37506d607a402782210bed1e0e11386168e771cec3c147c199c20bbc67745f783d215ac1b583770bee04c4201c04f00a215ac1bb83750862083c3b7828f01a6025c6ae8c75076e105c1ea8d4283d315ac1b583770bee04c41ba80cf03d21f0402b876f07fe100c399476f841e0a3c3b747c18ad610c4107828f19d107a63e081e92425276e1ea803e939303543928bb90b5e2a92401c58b0b051f061ba836b04411cce39386108bef15ac1bb837506d62d1402a804d00a6033c2fb81330e66083c3b7c37506d631d411087398e72276c03089ea8e73017402f8a2c8e6715ac3e045f78ad610c433740d58e4e15ac1bb837506d6272439c876f14b604cc09885f7255203543378733001a001c0268c81019e0f5401e473386d61ce42b583770e4e1dbc52d8133255219bc09889c90e66001c3e0c0550861)))) (q (q (ReplayFast.packedGroup 6 0x1bc04e8725185a273c06a871906e207040038a9b05722cac5ca8257058a0ce43148359051e0834189820917fe29740388c60822b1c8c5ef83770ade0dd41b8801701a2282400d80f9143103f664a8c910d2a325a037c06f0e460dd41bb811501a228240a98069073615bc2b2837106c603e40a58a1914ee006c5ef80fd075a2f6460340fd8e461c9461684cb05a2026c1b88363183614fc66980e90ec2222440384a50cd61a545e18ccb172a4a3415c406f822a1c8c3928c2d06ee15bc1b880f91432132c16880d50e460dd41bb811501a22824234825d02a602743928c2d01ce03b49598769103e212c037859f0b5a16bc8d78bdf03d22b42037c0d50e460dd41bb811501a22824234825d00d2027438c8c490c5201bc1e980fc822b058c3918725185a035400b81150f9a157401b803515a228642d782cf0eaa054426592bd01d9157608a806907aa15743e68017013a1c8c3928c2d01aa1c6450481530eb616bc568803914320b4426580ed25661da440f884b0c4a03f602c8723139e15ac07e843314ba01745ff475b8e4628240a981150aba1f3400b81630e4a30b406a87190c4e211c42688490f961d9c3ce875515a200e450c82d125391d5616781b2822b01bc06a87230e4a1d54616406f8e4e1c945da406ba28e351a034c06f0e460dd41bb806901a228243938725022a477c2c385d10e4e1c8c1ba837700d20344504811523be01bc2c387250eb6174c2cf806b01aa11a412e8c2d0e3215bc2b2836b2432449431381910436211c5ca8b2b10920b148f188692436303c261869f0cd62ff23adc06f0e460dd41bb806901a228248ef85870e4e1c941b8875983a2174a08ac72306ea01a404e89cf0e4e15bc2b28363022a0fa49469219048e17bc308923108a90456035872306ea0ddc03480d114121c9461680d517be16b408a8c91189202f4638411580de163c500406f80d61c8c03487270e4a15bc1f2806f17be2ed4311406f8e4615ac2198b1717fd01ae04e8723139e0ddc2b2836300d601bc53b406b813a1c8c4e78aaf0e4601ac52e805901aa0dd41bb806901a22824234825d0aca115408a8c068e6b1094025807e854b1d7c3e587e880d7027439189cf054a29dc0358006854b027439189cf06ee15941b1806fa47e0522035c72306ea0ddc03480d1141203542b2804b00de01c422a8b2b17fe301c2fe922c80d31c8c3928c2d01aa005c03485ad0b5e2f7c56887cd007200dc50c8a0905a2132c23492b30e4603543928c2d00d216b45ef85af15a200dc50480390ade167c1f187cd002e027403581e980b2035423487230e4a30b450c84cb05a2054404d89cf0e3203b43b4881f1096189407e8a5d14b601745958bff02de0e245b280e3181e190c65340fd86ee15ac1b58131168a001a035c05901aa1c8c3928c2d00d216b45ef85af15a200dc50484690072286426582d102a215bc2cf83e30f9a005c04e89cf06ee15ac2b2836b01da1d944338759018e01ac0f4800701be49f4098845501fa496c60341e980b21c8c4e783770ad60dd41b5838917fe017402f8a5d165604c4923821a80d7026c391837106d6329c1528ca105162d92034c7230e4a30b40f4873503d21f3466583df0aba1c8c0348a0902a6005c035881f0eba03243fd884d0f961e743b48725185a1d6c5688039253a28623fdc0d50e32189a3adc0590e4615ac1ba836b0366058c219822517fe017c595406b83d215743e680d50e324a5a034c1e9002e02743918725185a0ddc1ba80cf006e00d45688a19059e1c8c3ad8bff0e4a30b42658059139e001c034806b14ba2cac28c87fa8eb71c8c4e7875a908b145492c455d802e1c8c3928c2d01aa0ddc1ba855d0ab611a42308a0917fe033c01b803500f201dc02c8ad114322cac52e82cf0ff70c4c92c47cd81aa1c8c12d825d15a200dc50441e999961c8c0f4809d139e1c9c39285d9038200f4003837506ee033c393856506c6012c024879988aa091c30b41e98e4615941b18377029629dc04e89cf0e4e1c9466585d90382072c0198a09000e07a4334cc85013a1c8c4e7800715362cac649820b0402314c0248c8883d31c8c2b2837506c6022c0448c071692115402b8246813b1c8c3928c2d01aa07a45ef85ad19961c8c2b2836306ee19a40a58a77029a005c06a8725185a07a45ef85ad08ca1c9c38c809d0bb22824016825d1432189c3918725185a0b4426387988cd303543918725185a07a45ef85ad06ee15bc1ba837101a2282407c8a190036312432ec7270e4a32742ec41e98e4e1c8c2b281e91412197421a83af08aa1f3433492068f9b035439181e9141211a412e81530e4a30b438c8017006200bc5688a190b5e0b3c26587990c4d19a611381e90e4e1c942b7837506e20d8c1f483e50b0e174c0c981d1048e19a43e687fb231630fc05e8c628ff7311405e8c6a8f9b000410a8425010119a6647918b190d19763918c070cba07a4504872706ee15bc2b2837106c603e40a58a1914ee022c61b80190c2e300c568465d81aa116c39181e9141209740a98725185a1c641bb856506c6005c018814b15a229dc2d7808b0c4e031c273c84b103e1d720f4c37706ea459204dc7230e4a30b406a87190c76139c334859f03d2493c50c82d109961a844328867108a026c04e87cd14110276393872506ee0dd4068802b0052) (ReplayFast.packedGroup 6 0x5e20bfc15d02fd05160aa8144829305540a441f382c207ca0fac16103e907c60b081f08e0f1c8c38347058e461c12381c7230e051c0639187008ed3056c3b4409b82b2026a5efc32723ed2f6602b91bc979f2adc6954bcb8dd21b925e4c61b086a18523e4c3590abe48043e447bf8f7e0d625e3c3590f961f225e2c451178700441dd4bb5808a032c0404ba98bd61b9a5cec1a703192e6e2f285e70bbe43825cac41507052e3623a83848f6f05843db4b898c6e2b025c1ca1317c92dbe3c281689047208c2bd411582c2013c08a472f8e5e0fec2708b6f08e51fce8e187f296df128489c4b6da2a20fea5b4c1a71a152d9e94283a696cb4a0c1c14a5b952e296a55bd12522f232ac39385ef0c221594309823f08aa140c55b4b498e4a1a2c34482a709422b223a9c7bd0ea51d464098750959316745644aab9556285a5a2c7250e462f6c3628bce94d70bdc37049ef94d6022c4f74b418d2a1a12536ca6d011627ea546c727151a2d042d985af17892d063938725180216c45e34aab95561e9a59fc1ab03192bee281840c90bb20fc42e4877907e21da555c68115252aa60068006950b1c945424a8d8e4e1c945544a8ba2624672542ca8b15f62a342d68a848f4f1c943d38aaa958708040f14ac1882a45b23d3c72515821e9c5614aab95822f2c2d78aaa967b05b43c2c57b24a61e12563c72501aa308c2d78ac694b7296c36887230236296c3638b88966f1c9c39180d5183e1b1c5d44b3585ee32aa595d1270f9d2c8692a8386962f06ac6284a8b8e4e1c945454b0f8e4e1c94609867517052b063938ac08f0710d43c14acf95262a5e54b8cb294eb1c9c392872314e92b0656087a71791285e39280d5142e2b3c2d88bdc950f1c9c3928a8695f716bc2d88b3695172d0454585b316692a662818472950f2cfc54385af167920a6414857a95271c9c3928a93171a2db42d78b6e952f0ab466b4a938e4e1c9454b8a990b5a2a4a55fd17b03192af636386c523292aa655e8abf0b5a2aa2567c725142e2b3a568c43507f52b268c7818e958716b45614ab78ade159425a8472953735cc8ba8d46905b20b42bd4825904a15ea53bc7270e4a1c8c2ff85fd14eb309c56485b317ad297668f82ad1add296e391811b16ce1b145b446d18da61b3403446cb8da21b2c0344a37881e45aa50cc723041e2e843628b9a942b10546714a118bd2472a432cc63040a347a201c3ed0ad60dac1bb8131080610c4393872306c60bfc4328a11141227cc51c8b9d146e2e82508c86507da15ac218872303be282459d86c719dd21961f6886507da15ac2b285070862273c6774a0987da2192503c3bf070528068d181e4939f2bec3698b0e90cb4b0c674484796061b1c590481198f6106c6b84807a2ea35d23fdcbf117da17ec58747e98af644dc1d340ed829e0b3407647e78036095402d92b28fcb19642c147cd84d2033a3cec0ef01c503e608884730a9e052a016c02d01f11da613880d08ecb0cac383475f8a3e15ca313c7210c4d1d7632d85270e0904ce0ab81328eb7079c90e4755862e1bd234bd25d0ec11a362c38ab681370b5c04d4669899e15342b9442186fa117c2104119829e0c2c08c465d897e03a2314c14f0626016c08e455d891e11c2162c2d1099602762af927901d1026e26980f680d301a404d8009013a013c408409b80d202740278723139e001c04d80690e461c9c392856f06ea0dc4008800f07ca2f7c31185d9176a074204ec09b00d21c8c2b7809d001200441f28bdf0cba188a04ec09d00d20114408409d8ad6026c162842d00d2014404e800910210b16034809d00121c8c4e783770ad60dd41b58bff04422cac615806114ba48dc098409d8e460ddc1ba836b01a6282404e82210e462ffc595805f18550276614809b80d20ddc2b5837506d6026c04e8045009a013c0288131058a034c201c56b06ea0dac11084310edd0b162c383df08620e5204ec723139e0274003428f8b3a1e5c0c6409d8e460ddc1b880690ade002407c8a19001e026c2cf8725185a0d8c1588b9509960b440a8871901d232cc3b482ad103e21ac34f409b8e461c9461689cf01aa15bc04e809b051e026c04e8723139e001c034872306ee15bc1ba83710012003c62483e903b203e45ef8ad1003e2862147c5ad0b5e2f7c568925f07d1026e04e8069010e1c8c3928c2d01aa0ddc2b7856b06d60114026813114ba053c04d85ad0b5e2f7c56883e9006e005c3e680391412286423482d1099649ec063420d88620e4a08ac23903e9027603480110e46273c1bb856b06ea0dac89e8007009a013c09882210805026e034804d19cd01be393872507a64aaa034c06900de19a2034c06906ee15bc1b8809b013a0f6c07c811483d3012400341158e462864391837506ee01a404d809d07b60344504856506e20d8c0a58a770112022c5a48c07075a490460b8c3b172a006415c819115a1027604d806f00d21c8c3928c2d01aa0ddc2b2837506e20d8c66585af15a2076c01b8a09029629dc044808b1692301c88e83ad0d19026e08a80d50e461c946168bdf0b5a332c392872700d2027439183b90bb203545ef8465185a131c1cd85ad079a1f9442487670fce207c42587c701360ddc2b7856506e20d8c0a58a77029a12c40f48c4d01f2313c50c869701d907a6391856506c60ddc0a58a77029a)) (q (ReplayFast.packedGroup 6 0x2b42971c37306d2055c0ad821d01092b462f58d1b104e44d43f7820103c6078411382e915a14b8623f92df899e11ba85ec43507f613845d44d1b8b32164c85e4d138dd2185c30d8602878f0f1c68d8d130f4a44d48ad88270b363ef4955c58707a60edc21a92aa9a2708040f181e105d2089c689859b1739344e17484ad094e17ac96f92e11a26345497152e1895a129c03791e508d6121424586e50e120da42b952df895a129c2f583ad07a61ccc68992e29a370f1c2f592e1076e1ccc26792e9226a209c2cd859325ce346c25692dea5d30f1c97085eb040207841138618a5c715cc27786e50a4e11c2970c435075a153497087a5226a456c41383f70b36164c973840f1a3a129c97152e18a9a10d42f5820103c607841748227094e4b849738b9d904e1fbc5ce52e78b36164c85d52e18402078c17492e107f64b9627086e6a5c7166c2c98d1b0ae612141c952e18fde209c2cd85931a36347496fc57309de4af62428470878f08041dd83b9086a0f1c95e92de878f0eec1f683c7086a209c3f7920aa5bf0f5c1ed92df0f4a456c90552df83c6078417485eb089a114496e8d131a2a15cc277846d0a4e1b9296ec59b045a208c6c9917325914b6e245846ea4170fec8fcc4e108e50f1e2cd859307760ee468e8d1b21761134228920b09de12142364295852a199211ac3c723f106f611a81bd0331318e100911d07ee10d42f591c30f1205a40cf8199044e07843cf883718c6181296cc10b02ae049c2b947518ea21e9296bc6bb0ba5478e41391e310454b561ef91e4a5a7161c1e98394a5a30e0c032874b0fad4b3e39881e0a59b0f541cb52cb85a21f22964c1a502d12f2e1008bcaa58f1e041ac52c58fb647fc1d552c3a3f62232960c22d031d20663ff8818a57b0f4c1dc52bb99d60ea285fd2a7217d4ad620a912ca55f49545ca52ad89a21aea955cc2b07ed4aa65f286f324de210a953c28b02d94a962c38582a53b10541c1929ba3861f428a5d14b07ed4a5e008800d1d6a36dc11681ab0f254a2e008800d1f623b046e1822d034a1e4a942c20508362f2e5e5927d89c20fe293dc22d03c149e66508714a4ef0f0c1d44bcb83c6181c1748bcaa4d3163c0fb926924eb067c0bd5269881e17f41ca83bd0b7149861e48dd2a4bf1a5432551538876454c1fb525b852606dc3955259886a44b2929c58f02fd493e26f80e2a4930a5c0bf52338c8a181a917c86324de1bca0dac235036a0662916c429073148961428176a43f02f4032521b8402479a90acecb164e406a900c19923ee184a8ffc4350c3147de137862ca3d3078c0f082e9044e2e725e4c3f7179218128f3c1ad02d1478e89a91731a21477e3a487a4a3af090c0cc51cb876e0ef41c151c3a26a1fbc41781e107ee18141138bc8a37b0ca438451a3833a066c113819f234546be1de91a9886a0eda8d1c1e122e345fc0b4516783c21814113861b0c2945963c687a51a2144e620a9137a2be0fda898c201082a44741fb511f8fa220bc303511d8fd61fd48b98d2b8e6234460b481e119c7067c113819899c31a54669c82510b21a12653c5eb1851328640e8890993b1ba430d8600991f16d4631c61b0c21314e102841b0c0d311621d83a922a20fda61bc3f7077a30ae2078394985305748d44c25808e047c0874c1b87aa003401e4c0b88360fda5cec5eb15a32ea430c84e115a12c9e21d83aa961f047c0724afb8c4a22265f9881888070774201487f829e48ba439c14f23ad21c619a922490cf165c5ce47e788ce1f9a162c15105891ee618787b890b71c7c953485385aa47fa422c4c51089213e28a92c09093053c593483f8e3a49a241cc05515f503b626280ec805b0b84016481f961e0352409c71f181519760a8865c8843144421047558e3a1d5233bc71f0ced1f2e0a792748f7b1c9491946a18e3e1a8234fc71f0d3d1a6e38f869a822f053c08b411d829e0472389c71b0e251c5638d87148e1f1c6c38747118e361c42060c1530181030e0a980c28d3b1c7c34e40c982a60322062c15301891886390862081d3054407440eb82a203aa379c71d0de51bde38e86f68deb1c7437a46258e4218923d5c7cb0f551dde3e587768f03207c3c047b58f7a1ed23a5c7bd0e951d0e3de87428e93204c3a4474190261d023ffc8490ffd202643388088fc7219c3f1480f90fe203a3fbc87f0fed1eee43f87ba901b22244064831907e214a417c85b10711d1e42d8746905721cc418473f90e61cfa410c871109d206e438882e8af720ac2bd455f9042157a40cc81b0abd205e40c855e902b205c2af47c7902a157a1acc7c706b11f163e283588273053409c4137829a04da063c153018d04f60a6813c982f152490a4c138b3a063a3aec7230eb9303e39291e68ecb1c8c3b247cd82b61f32603c15d243d1d6e18d875a8e53054c39441198a1e0462600c72124ed2ffe3918d1081a7056c06940cd82b60332068c15b01a104be0ab812e819f056c067412d82ae04b2098c1570261052e0aa814a828f05540a341ef82c207ba0f6c16103d92ff62f483f897cb1c8488f40fb82b203ea07ac15901e903de0ac80f68333057c0cc47098e461c2235fc7250d7d066e0af819a833b057c0ce419782be065a35ec7250d791aee39286ba8d731c9435c46b78e4a1ada0bdc15d02f505f60ae817c82ef05740bb417982ba) (q (ReplayFast.packedGroup 6 0x18342ec45c780ce08041c5911d0cd6171c6c98e0189c211ac1fd84350775364e033815f0bd6160c1c585bf08e60eb43084d8787b607041db83b90332066c253860d0bb2318e16c86ba8b8f080488e8c630402468c0af85eb0b060f5c2e38199048217ac238846f075a1ccc973836f0569318e1db8435179746bc1fd438b8bd6019c10086c10cd60e2c00780130016318c43388270af6208c89a87ef105e1e8c8b98bcb081e361c878921b1c0237446c950f19dea37448784d878f4631bc24691312436361c6e88daaa2631e8c7608dd11fd931be238846f072613ec9754c638b32164c7f6438b80ce08048f1838b00ce16642c98c6f21e210546314c6f8b2616641c580670402447463791310726103c1fc91af89c211c2898c48d1ee534fe207927c98df17ac0af85830cd60e3423884fb25d611ba1c5c201235e019c0af85eb0b06164c1c585911a7e0ef46378fe09a7f080488e83b7077210d422684a722620fec6a08d3f09c215cc8a2c48708e131be100929c8717057c2f585830402077488e838b076e10d41fb83fb081e106c2709296871717ac0ee914507a20e2c1c6873308e213849738bfd25c6106c6375297a5164b8c637528b8bd6344c39186dea1870f045ca4c8f8332173430a4c37877a067c935474f88761d3a15dc72d0f110ade15d835d056d1d3e61b83a680cf430c2cd88270fde019c20a83f909c2166c2bd878f191d019e0338fab2186019c3a7859b104e44d43f7882f250a209494b82ad18be17ac8c6928b094211bc239847f25cd4a5e15685eb0b36077441387ef104a463494584a108de11cc23f84e117fa103c97192e6a517449c2cd928b18251d3e3a780671f594a162f59284a517089c962520b89420ea23a7d0c30b361d3c8fcc41523d3209c2bd87ef23971e3c6f2c3f91af71384647c471190711d41c3474f80ce3eac033874f2185210624583968e9f1d3c64185eb1081320e2cd92969083000c952859b25151d3e7d5859b104e1fbc89a882f0bd64a148c6882510564aac3a783f707f210d427083b707760ef41e884ad1082323c34a8e4519060e242384c8383ba4b8c2b984850732162c7da474f8b36209c3f785eb255646343a7840f108235ec1db8435190608b43c98091033e06ac05d89db1b6d320e1db84511906344a6bdc59b104e1fbc2f592ab081e2104412882b077a0f548a28c8f0d2a472c2fe85b9035635ec6f251cb8b3646be41387ef226a47a28a2c435075a482a420c5eb231a33fc4208f48a187019c7d350bda56a15ec21a878f239542e62828470a05712242384d7b8b16122c1cc4d13876e11341c9848508fe15ca420c48d100b11bc23884a725cd019e360820100ce219c2c986c104021054402878d0f121e3c8ad9135105e0e0c1c383f707f2078430284590a6a142c128862710822f9640684e8900b080420a816d02d2344c3d2879f0f1e456c41b8383070e0fe430386050982142c3228be508f620144254d13840205b4568c27703c5219e20a88270af6208c3f7882f0f1e45cc1fc86070c0a0e0c1c3816d02d2142c188864525510f1e3d283318f1e456c1c191af07ed019e10083c710ce2b442cd882710461d1c89a87ef105e45cc0f181e1066208b411480671af6344c0048eba9a27166c4119173259236f2568c3c710ce2b440018d1322e6208c2cc8d172171344e1e3886715a2344a433d02b0402166c413913503c208b44129127217a00244338ec0a17b166c100882322e64b2441291271b86219e1568866a0572b4468d882322e615ec3d18d1b205600247df8dd11d6d40ae6dc921b1f85374621d9187217e0eaa568c003040200440068ad11ba2166c413913503c2345c96e4dd195a23ef468bc5eb25492b461008ad10b36209c411913522e607849648b9d845a3622568cad122e62e744114ad19a2e2b4485d921b1bd5345e89a8827173b164c7e14ad18402078411381e305d217ac4018ad10b262e72568d2a721850f1e10083c715a237443c6878922e6456c89a882f1046078c2cc859b05d242e468c8d170bd6161c5e5840f073211fc85e4dd195a20804815859b104e1d1c89a87ef105e078c0f083310452019c6bd8dd0a17f12848fc4dd18b36209c3a387ef105e080489a81e303c20cc41148067045a089c17492c91752138428283fb086a45146e84d7b8b0e08040f182e9259207742f5918d1796103c346839507320f742468d7b25c642f697386e6a0570f1c5688d138402344c85c8599104e44d40f182e9175214148144d138b0e08042f58583000a344c41e88370e62208c0f1859905d242fc8158505021e11c4372832b09162ffa689c20125c2344c89a88270b3242fc20783f909c242f423850bf8b0e0e6485ec48b217d344e970820103c607841748227217a344a970c2010fea1fbc398882703c61664174902b0a0a2ea2568d2e115a1019e100841b00ce0194629816907ee18140a7831708ba069c0d191b2a5d7133c25a52e18402166c413913503c208b411381e305d2208c8b9882f0fde17ac5e59285081e4b8497584e10a0a0fec21a92ed228b3b3c8a28e5ea5db08049648dd09a2717ac68986e0a5d7166c41391350402078c1748ba8a5c317ac8c68227175213841fd84350c2a4b841c9847f0c5a0dcc97352e18c5a0dcc97092e6a5d3069c6c252e789de13ec2b94ad1878e) (ReplayFast.packedGroup 6 0x31240d38c3ea38706940d68d1ca353083c36283f894df0cb419f8a6f015a052a096c12d02620c8c071516789b2134c23751598a3a141a85ec3270441411e009819ca0870d2c0a4502d89aa13341da4c8d905e209a645cc8b191a15ca76fc0b901623a3e13180d29cfb1fbc1fb4cc79996331c1bc4e7988ea46ba730c22d1685388e10283c703c5346e25085b788ea11ba05fc06702ba17ac05f85890b0502fe71190bd017e019c2f58593104e1fbc412882b1046208489a81e103ca0ba42db882f250a05746148e611a3516de0fb85930d2a1b9c2708bfd0bfa17fc2db8edf1d4d398620a92e507f1353e2508d4d88ea11b268dce91247e412a5e4c4a11113141423940bf817e166c7118825224e166c156818e817f388c85e80671cf2105405f8827256a44d43f7882f03ca0fe494284e1086a17ac20a82e90dca1ba4300861b1cc2185205fce79082a17ac71185991cfa08140f0929d23860f1c3d2879f17921f4468d8d4d1a9e1d248ad8837070e090c40283f707f21814260850b1dfe02fc12e85351112189a73ece79082a019c85e8e231cfa3a3c3d2915b2395398620a85eb05d21b943748e610c0d3a3e0f081e51cc307dc17485eb1d1e398428286e69d1f057491f902d048606d417485eb18520fb482186e70dc205dc27781b90e120cac068842b010939f673c84150bd63a3c5e481f71cf93a3e711915903c939e685e8fe09c473a3c73c822d0b26209c3f7857b0f1e37947114e5f83ee49d2711c06702ba42f42c988270fde44d441792851c463b3c89e8e5e9c4748dc91f8e229cf3089c73c501986ce18b273cc593104e1fbc89a882f250a42f42f5806702ba48048238e79247e40a2747ce8f2031430e18c82f89d1f42f411680670b36209c89a87ef105e4a142bd878f02ba3a3c6f2c4151bc93a3e747913d1de9411e8ff92b4a033089c82381f7040a39f6033815d0bd6160c73e8173218539f60bb815d0cd639f40da819d036e18b480c82b4a08f42f403382270bd605748b381e31792106c20a8e8f247e411a5e4c79f106e1e948ad8bc8a2cf089c8acc067194e0ba42f586130dce1b84277862d06ce1c22861c1991cfb40b491f8e7ca17b019c0ae85eb0b1e160a845c32104be0de2821c6e70dc2148489850198bd609043094edf833e4892753c6950c912d0e4138825226a449c0f081f7168605ea700c3d503b137462b6815702b610ac03f4d87904e15ec3f787a30e9d34fe76783c11b15344e21d83f699ff0f046ea4cf783760662657d1ed0e29323e1e48b948527185413880b283930724149872a98df1fac8a4913a98bf07dc0bd4805840a019232cc58903960f6c2ea45c7840a487a27dd2cf0fe90e2e20a90bc837b46a41fd40678716019c33581bd001e004c00585c70af61e8c3c784fb1f5a374476f90c31b1913ee2bd87a3104e1fbc27d848d1e8a374475344fb88e234fc63741bd837a019c2f5838b09f6171c2bd88250f461e3c32c8c5f09c211c42398475094220146e8913b1dbe090c9624c5f82be17ac2c1857b0f46209c3f783f907f6105421a908b1ba23b7c121819910cf170430a46598af61e3c32c847522763eaa402d13b211519662f5857b0f46209c3f7847109c20fe490084150486422c6e88ede8b8f16647d644fb837a019c0af85eb07164a9427d88270af644d43f7882f0f464a142e3848d1e8a38c46e8913d1d4d171e033815f0bd60e2c0de92a509f615ec238846f0a0a128490082430f46485227dc5990b26424a0dec067071606f4413857b0fde1e3c27d85c70cb211d489d8cae8cb311c443384e122b1171e033815f0bd6160c27d8591037a209c3f791350716171c32c8e010dca0ba40f282272401171e41387ef08e2138428283f9082a406227dc06702be17ac2c181bd104e44d43f7882f250a0e2c0ee85c7071e0e3470084fb2515171e2f5847109c20fe41fd840f086a1ccc40284fba5c6317a0dec06702be17ac1c585c70a7206f423a8caf082a0e1c1e387d10fde38041fb8473086a129c39983b7191e089c0f282e90dca149c27d83690e1132be2f5815f254a33dc67c8f430912120c27d41bd8cd6019c2e385eb02be14e46c381bd254a0e2c1f6847109c213bc2158867082a0fe41e387eb229220dc1c183bd076e11440688cff03ee08146578157010a317a657ccaf100933fe2f581e30c0e0ba437486e090cf33dc67c88048b8f164c033815f0bd6160c1c588670b22171c2478f4890cf164c67f8d0110ce0e3c1c68d1290cf164c2e3ccff1a02201227dd2e70ae612b4239438b8402019c0af86c10cd617ac2c1838b0b0e14e42e3800f0026459c43388270fde13ec970847309c214141fd904308763b3a27dd1670af61e8c23884fb0a0a374476751678bd619ac2cc84fb08ea4b8494d84730a0a410a27dc5eb04020fb423884e10a0a13ec22a9043082a2ff43f587f5106e1cc48b345c780ce0e2c10085c723c617ac0af85390cd64a5c93e92e18bd611ac26684b50ac24b7637392ab8dbe4aa618f8708a4fb49f4239529b8402105494d8386a4fb1664100815f0bd6160c2c3911d24f94a5e2cc8201223a17ac0af85830b0e11c493ec4e10a0a0fe420a9042a1e31e7c8b992a68b8f19ac033838b0bd6057c29c85830402171c1db83b9094e468c63190f1032217043095131864a1c22878c1991b27))))) (q (q (q (ReplayFast.packedGroup 6 0x1b141de87270ade15941b8836306a2040c08289bf072a21f433a8673170e304415c91d309690d462078aa101fa1bac0de80d50d8a1b1c1de87270e4a1c8c59b839510fa19cc5d3846b0cbe2e941be8d4483b721ac44880d50cd61a741a891b681fb1c8c39381bd138e160c2f787230e4e06f4360836b06c603f417d8bb281fb1c8c39381bd138e160c360859f15420ef453a8725184e169c60485df0ad615941b186cb0da220944118c1f105620dc28386010c06103c0fb8b8f03b600341dc83b708d61144307865f02964a743ef80fd14e6022450241db83ee103c1de859f06ea0dc40ec81db002649a41db8c410c1e077c3ef4b8f8e461c943938c270b4e0ef453a859f06ea0dc45c7862324d2076a5c7c7270e46271c60a8b8f1897002491b4b8f8e461c943938c2701aa0dd41b19219019e091c502819100be2e3c33a8c78982b15948a1923f243211546014c098e461c9c4e385df0d820ef4392856f0ad615948a386890b0630545d986cb0da2208c60f883708d618041cb8c0906fa356c3118d3b0836461c8e59143191530568a38ab7173f0dac1b182fa954306f4393872315422e7c60f86d117661b041b583630ff20bea5cfc7230e4a1c9c0de8aa1184e03545cf8d6f0d2a19cc6b68c15176f11ac32f4b9f877a1c948a38d530d120efc23583971a852a866ae81bd01aa1c2c1e2884b8ff234ca385c5950b262b346a943c58d861b1c2f2872723fe20b421a8731176d06f631c8aa1077a168c38587f9173e34cc61a85e508ca1c642bd915b233e103c28b930704ae18944258c691aa60e546a183c9078a312c40e800d09ca06f2634c3bd077e31a28cfc5e5177315ec8ad882d0e6230825cfc5ad0b4617ec37585f91772467c3638c2d0d820dac1b182fb0e4a15ac5cf9209a2ea10aa8cfc56b041e10ac8ba8c2da60e34d25dcc6c10e4a0dac1b186cb0d860bec5dc4c0d8c6a2b368a38d6e8ff305848df470b954216b42d885a3077a1c94391856b159a303438585fd17f610ac1cb84750ad61c8c3928bfb08560dec2f291750ff24bc44168823104e208439887ef0c8e308469a9213224a089c3c98d209843179439383f717fa10d43688bb7a33e185a3fcc6c10e4a1c8c1b58363228e2adc344846b18421b4417d8bb68e171c9439185ad13962a842f285a3077a48243858d6f228e354c2c18689077e0f0c2508d4318960e548a1840f22a6324a385c3bd0b5a2a84566920900b2168c60682570e4a1c8c61685e508ca15ac31a870b10521894418884b0ff22fec215839722ea11d43238d6c8ff31fe461a87190842191c6b691751a860f14209881ca4131c94391856b086231d49448bfa98d30e546a14c0d8e4a1c8c2cf8b29181a48245fd8c6918ea4a261ca84171a8548263918725165215ac2188c698e4a1c8c1ba836b24120874699816f260e18c49444c0d8e4a1c8c2f2859f0ad630345fd8607085620bc1bd8397104e1b249788c2108d61a22606c40f082a106c1ca87230e4a2ca41ba836b18d23034904821d1a4e4c1c0b786310cc63512983c5e5105a209c39887ef16732ce43c1520986ea0dc410a92088f071c9c0f0878307f54c1621a8616981b179423a8c0d1a8a18c432392459042208a606c7230e4a2ca44e5837506d6160c33085ef16e305bc10e4aa18b5a16c42d186c1077a167c39287230ad60dac1b18d5d0bbe2a846ad8d3d08560f24623800d07722dc45fd85fd06fa107c5948c0d18da11ac61086c90da220b45db918502d233f410a82fa96e3357439287230bf61bac2fc8b131abe26ac10786c5248a11ac5b886629543357498293071aba177c2d685a3077a20a4418839708ea191c55053078c622a82982c6eb15414c0e1568ac8a6030bbc0f252ff801a00fa97ed14725ed46562f48723232929ae39186c314d64b1297dc1a70315465636f86e109c20ba48ca4c419a4e0f246204acd877a1c943918a750b6216b456652f9837205ea97bcd690b36449468e5209a24a074a567d147156d2b1e1b8836305660ebc5674ac5a4aa0dfa27dc5e909f520d68c8883489f713ec1fb4aa1a2ea357a4e4caa113912a8e9048732939327243688ac695071c9c3918a830b5e2c92550c7270e4a1c8c55086d10d8a2ecc5db85af15452a863918b37175616bc56286c715412eae392872318421b1c5d552f18c624bc297ad23f0a0d4bce2c985971a6e449469145a58e4e1c942d485a517a92f4e2c98826972f1c8c5cb8bd30d8e2f42978c63515354bbe2c985951aad4bb6393837506c6091c2258610a4171c949058688a5d72adc5e785951a614b960af8582a5c7498c1c14b418c5e2d02970c00d07714b166ba862f25894b3e31b92c5a28e35da8b8d17103c52d1e0b4878d168e1e2294ec375019e03440238aa89803300427387289c0349541c24b47a2b644d41fd8b398da2078a547c06f0e4a2d1c06a837506e216bc2d68a8f1c022ce294dc05305ee07d294bc01303a14a2e44391b6a50b46640b4527d904a20ac2dd5193a3260fda93acd391a6a18c43f4522589c20ba437152158372470a8ffc6c30d8a2b626adcd5b1a960efc69e463da26a18f441351e39ab235241df8d6a8d9f1b0c41346c98d921b3c03451cb86ea0dc41b5836318e231ac1df8c66a387002c0cc4b6f83fe2dba0b3c00f02cd2d965b283a6989316543f44c3fa386) (ReplayFast.packedGroup 6 0x3f46aa85950bb6167c2b7860307d20dfc03d8d550b2a0e8c3bc85e1081e106c63b8ab71a6a3554391861f104e209489a87ef0fb61d3c64a8045019602040fb8c2d03c61e0c9128d748c3f2adc2b2837506d6187c22a8009008a1c3e0658081043a1b8e0ae913c8c3f1c9c30885eb0c7235d2301c07b1aaa16541d1837f0ef2178407e8c2b0bb72adc69a85db156e34d46aa8603086a464a301c7270c2e184411385eb1aea1b2c3648a008bb71c9c413912d226a1fbc21a8c210c2217ac6ba43a386fe1de403d80fd0b3e1c942b7856b08560f8c1d184a10bb6351420a820f177e19cc9208d728bb715ac215856f0b3e0f8c55b87250c3a105430f8d3b1a4e16542ed862f0d1221f22edc5e10e46209c301913509c2078c17486d10dc607aa1d1c0fd0ef215ac215856f0b3e0f8c03d837f156e176c30e84151a76349c30f86330b2a0e8a30fc7270e461c3a1d1c5e1104a180c3ed83ef0745187639387250e460dd41b58bbd17822efc30e86410b5e2c1430f8b508bb715bc2cf83e30bc22adc393872506ea0dac6aa8d450b2a10545de8bbf132e187462285af160a32545538221008a176a3bcc07b06fe03f46b68779156e34cc2f48d530b2a0ea43ed863310491de62b7859f0ef20f8c03d8d6d06fe2adc6998d530b2a03f4392872309421a246b78695133e2f745ed8583078a21ea3bcc07b1ada0dfc6a9859501fa18cc3bc84a1194a2206246846e90f717ac6b84779956e34cc2f492bb1aa501ee03d9169194901ee1bf8ab701fa167c39387250e4615bc2b5837506d601ec3bc91750856349c1f18415177a2efc58285af043a2a9c0b786608ef3167c2b7877900f60dfc55b80fd22ea15ac2158d27082a187203dc0fd0b3e1c9c391856f0ad601ec8ba842b07c61874387c5fd0bfe2f5a30ec7270e462ef42fd8bc08b6b17ac8ca85a5844e184a03dc37f01fa167c39287230ade15ac330807b22d245d45fc842b07c6160c2da85950b4a34ec20a8a2d154e05bc58245b58bc2209c89a81e1044e178439385eb260e185c0f5925880f7167c2b7877901fa1c9c392872300f616d45ed870f17ad16d639280fd06fe16d438785f90c3a2efa2dac7270ad645d42158d3b082a2ef203dc0fd156e1c9439186610b6a29c431d837f0e4e01ec3878bd70d861c9c4ce85830c3a2ef42f58a568e1f03f455b87250e4619841ba836b0b5e1c3c5848b7115591c3e39287230cc22adc1ba836b0bf21874582861f96e22a9a30ec56b241101ee2bb85e10e4e1c94391837506d62f545838bdb0c3a187c11086c30bf201645df807b00f2290c4fd851b062e1bcc43d8881110e1cdc38780c50a7a3112538c7270e4a1c8c2b5866d17aa2f6c2fc917508562efa2dac37506d6285c5b88b0a86ff29cc6b0863701fa2adc6978d5d0bc6352c2ca8a71086a29cc6b087250e460dd41b58825105220ac41887330bd6358c1bf8d5f0dd61a5432485bb050a067c0be821d19fa0804594437f81fa352c5398d611aba2adc69785950bc620943ed882b14e210d439386170b6a1ccc2f58d630af61e3c41391350e4a1c8c32f847514ea01a42fc837f22ea34f253ac2271ac2352c53a8ab71a5e35742f187250e4615ac0f281e10d8e17f48ba842b17f529d62ca8a748b6b165406a85b514eb19cc1d44a739a96165407e920b156e34bc6ae85e30fb21f6c8a488250e4a1c8c3198d5f22ea197c5c68d3c94e3352c2ca80fd156e34bc6a58d5d0bc629646b183a70fb618e441240fd81fa29662f5918c900f46545e740fd94b203f41de859f0ad6358c8f18d5914ae16541e18c51072a10c455b8d391ae217846ac8727100e209c8969135086a10ec30b87331932089c2c0800903ca48fc3e048078c66201a52cc0fd0fbe336a52bcd71081e0e540f54a5580260ee250ac21502f51f7e08185eb25ca1f7a502c59f037a2a323efc7270bd61f7c30849c7867e1c523efc72706ea0d8c22885eb048e184a377c37506e20dac1b18d711a16080469c46eda4a21bb467a820518c11bb6100820b18c9183e43088870e2506f61ba83710379180e416857b0e62456c3c141eb9ac610546a441bd876e003494c410382c2477207ec7250e461b040de80d51542177c07e86c70d8a1b0c37686ef0dd6040c0f585a70c06183c8b5865f1abd183e393856b0856208c8a48bed01aa1c9423a846b0d122f9c33983871a8d180e8ba916b1abd07ae06a87270e4a15ac2b28c1d17622fd42838105020e10c452c8a7100b20cfc2a2811d03b71db492e813882072a8407e81bd01aa1b1c36087270e4a17fc0818bb116461c9439389c506d60d8c2c181eb05f5040e1de81bd081e03f455083950b4e1bac2ef80d50e4a1c8c08185410c0610540ed8b911abd180e06a91ff1a79076e550859f077a06f420780fd0bfe0e5406a83510b4e1b0c2ef83c9082a107c6ad8c6d188e2cf4023800d252a33f2081caa1077a103c07e839506a2180c263845f0dda1c6440a8103236a076a301cc2f082a30c21a8ca1519c9076e1de81bd1542035407e86c50dda1bbc0ed86eb0b3e1c943918351079210546ad8d5f188e197c006846b07710d4606a87270e4a1c8c69e8d450836197c08e846b0d122954339887c83b7103c3938a57072a047420f841b1a79040e55080fd0dda131c38c845f103a1bac0de81db01fa2a8420781bd01aa)) (q (ReplayFast.packedGroup 6 0x29ac37691250c3a1bbc6b2461d8c6203e42b5843116121872535c63101f215ac218857d0e4e184c1138611086a1c8c58a84fb0dd63594699912516110fce07c856b0862083c1b5837502e608942be87270c26089c30884350e460fcc31e85e514d635946808c7104160fdc58a84fb0fde1b0c6988827159e4bda535c36b06ea089407c856b086215f43938611086a1c942c385851ada341c6a28c7704160fdc5888b130fd645cc8a4816907060ef494743f386d60dd40b9822501f215ac21887270e4a0dc41b1859f0c3a0fcc6b88d0b18f62da4105912516222c4c0e9923a8c3b167c1b58375044a1c8c1b88a71162a074c89286ec87e7179407c856b0862083c2be87270c26089c30884350d8a1b0c55e83f30fd645cc1b58375044a03e42b584310e4e1c9430e8cf50dda2c4458985af02d118762be87270c2210d43929125225a45dc979417381f215ac218857d0e4e184c1138611086a163c2c6858916ae083c0b9861d1ada359c6ba85e114e21b0c55e8d35224a2ab4690461d8b1e2d5c2c4857d0e4e184421a8a6b1aca35ac30e85e10dd607dc8d083f694d705cc07c856b0862163c5ab820f0afa1c9c30982270c2210d45388a6b16d22e6c3758abd1a652da62be87270c26089c30884351ae234e463d820509f529ae0b980f90ad610c42c78b5714e2083c2c6857d0e4e184421a8ab7224a29ac5848d711a4a17845564b098afa1c9c30884350bca1bac68f8aad8b2e44b230ec58f16ae162407c856b086215f43938611086a1c8c6b28c711ad617843758631162a08148968d3125fa4baa0b9c58f16ae16242c680f90ad610c4391817102e635946b38c711ad61bac5b88b15224a0814698417382e605c42c78b570b1203e42b584310afa1c9c30987250ade2da45b89125037206441f5868b16122e6c318861d15592d5e1ba837106d60d8c5ab841b170e319a30ec57d0e4e184421a861d1ade164c8964b09902235c4556861d8c3a16b45844b87882a2d5a5b8c57d0e4e184c3088b710156029494a4b718b120dd41b881d901f215f439386130c2215fc2b28363048e11540298aa896d3067c2c6858f0afa1c9c30982270c2210d46b68d450bc210541fb87ed0fd6449c8a48c8f189a06e4690859703152d5e6a1841718e92d4620a926a968701240404b2382d20f361fb915b0f190a9615283cc962f2af46b84b0b9a0a1c9439186ed18ea05a420b878d162a2c4c3c7863f070d2c26392872317f617ec5894b07882e44b2556c7270e4a1c8c5fb8bf50c822d5a553cd6d040234d2550c2cf0d412a3689e8c7094eb47ec40b4a738026066a538c7270e4a1c8c5fb8ab50b5e2fea52bc047023e020a521c37506e2003494b4a2d8b6205a2500c64124c927ee6408d648fd335bc1008d088ef316541d34751877e3122387c05703e6102c17484e10db11bbe680820b18e119be06a85f900d118f66b585851ae90ffe0d2828e86ef15fc00340f98afa03e4655819580aa19ba07cd2351956112c91a83fd08e60ffc2bf857d0e4e1c941bb856f0aca0d8c0a580f9021648ac1d98ab7096a481c345819525d9024e0f287510125180e02b81f28bb733a41008cdc8b4b012c2128408874717f42fd8ba086ff006c959407b81fa167c393856f156e0dfc3bc85e1074601ec2d285db0b2a18f430b8611044e17ac387840f072a180c1f487e91a72326421d83a70fb21f7440d913503c249a437747e98e4e185c1ba8363048e178431889fb08761fa24fdcc89260e07dc10092f919091c3e39386110bd6185c11385950bc22adc38789971912187c64c49978876464a387c7270c2217ac30b82270b2a178455b859f0e4a090c387861f1a4a265c3178d7724821a2c25082a722862c5c147499786ea0dc41b5836316862da43c9470f86ea0dc41b583631a72343c31886eb104e1e4c417819f2246317c303463d8bb616542d283a306fe1de42f080fd0b3e159421a84550c06103c8c94603808a2adc2b7837506d60e541f480090e1d176e1d185a500f61de41bf8ab70b3e15bc2b2837506d62f3c301840f072a0fa431e843508aa01142ed80cb1ab2020431881f7043a4c1c2cb8d19100f090c90a463d979e178439386110c7a17ac6ac8631104a4c1c415820124d233ea301cbcf0b4a01ec1bf87790bc21c9c30186110bd635643188bb90c7b1c9c30885eb1ab2160430b8ab70e4a15ac2b2836b06c6165c9778d190d1606540c882fb25ea2722301cbcf00f60dfc3bc85e101fa167c39287230ade10d41fb87eb0fde20dc2ed8d590c621bac41386010c0e165c2d081f7040234645ed8cfb25f20fa22edc7270bd6184c11388068b4b01ec1d1877906fe2adc07e87270ad610c430184350c7a2f3c63585db083608142f585a509f518f62f08595232616d6393841b18ca18f42da8c7a90f7089c8ca463d883631942f0863c8c07178455b87270c2e184411385eb0bb61654301841b1022319431ec631104a4c1c41592690dd9180e2ed85950bc22adc2cf856f0c3a0fa43018c6518f6187e318882722d644d436881e48c0716541ba836b0442178439286030dd634e41028b130c7a0782301c59506ea0dac11087270e4a1c8c1b8836317f62c545fb85af040a1bb469c92f90c621e4c68745db956e0dd41b582210e462f3c6358d59040a106c3758b1480f70dfc3bc85e100f6) (q (ReplayFast.packedGroup 6 0x7dc66185e901561c9c392807b0326089c0f087a1224e0ddc68c8d510ba6067c0c581890b360a9c949437786ea0dc41b58363198e07dc2f481e10f42449c05587270e4a174c0cf87191965064e1c780ab00f6059c0188cc30e4e064c30986170bd602a438587dd197e02ac39387250f0617441de83770b3a0e9a3c1c37506e20dac1b18cc68e17077401881f7198617a489a87ef03c61e0c17484e124861f021bbc1dd06d60dd410e81f701561c9c39287231a3a34942e9816f0cc2348431893070b3245e469141938e4e4c120b3c1dd06d60dd4018821d03ee330c055856f0026002c007928d00f635441f48c911aca10ec90c822709f6103c20a83951a8100c605581670062004c1bb819302f50dde0558031002601ec0b383770e4e1c944fd863d8ba6064e0c992188063059c1bb81dd01561c9c392837506e20d8c123870b094218f401885d313f601ec92082b90fd22aac3acc3af0c2d00c605587270e4a0dd41b881d10062074a385c63d02ce0ddc05587270e4a1c2c03d875923d627ea018c0310ba11c2e0ee837506c6091c393800d14861d6430b83b323de1e9a336ca8507622a1a31ec1dd02ce0dd41b1824701561c9c1b8817b0c7a07740b3837506c60a3e123921882cf0ddc66185e90006000405587270e4a15bc2b2800f0022002403d875902f6067c0b3870b0ba20ef461987250e460dc41b1924105721f7c40f8cbf0b320ea414787a31a3e17ec2bd80690cda30623efcd231aae0a3e54b828e8eb302ac393872506ea0dc43ac89fa8eb735bc1028c788e17004425080090ade02ac39387250002000c0bd81670ba20f948ba817f06e20dac3ad846e86ef1c2c00480110ade02ac39387250002000c1bb817b02ce17441f2800f02fe45e42b7856506e20dac25a846f22ea1d6e246829e8ea71cc40f147198b3a062a385c0ab06ee05ec0ee872706ea0dc41c78013247218f600681d90bb304ec30b437783ba02ac393872506ee17641c78c85002648e40068a4319e230f42e9822d1a0206ac53c45d981561c9c392837506e2003c008800900f607442e98d0086ef02ac393872506ea0dc41b583630bb2003c008800900f607441bb45d983ba02ac39387250aca0dd41b1838f002648e40068a43029603442e98c3f14be277453c808918fd0e3e0ee80ab0e4e1c941ba837106d60d8c03d9219048e064c1bbc5d3198d0c36177912e83d702ac3ef41e78c6a15ea0b9c5f3253503e689e9280817705848df80ab81f2330c0f3830d017605cc05580490afa1c9c308843501f21c8c1ba837106d60d8c37081f31ae2342c0fb85e106ee18f46b5858703d635241fb87eb22e6452441b816d24660e1a1bbc0bb1ae217842be87270c2602ac8928d25061a0dd41b8836b06c6342c55b82270c2210d407c8597034e4bec3c98795258a456c2c581eb07ed079e18680bb0afa1c9c30980ab224a2adc11380f90ad60dd41b8836b06c6079c21585870b162cd46928d71258a35ac6858597034e17843c9430d82e602ac02480f90afa15ac18640bb82e602ac02480f90afa15ac05d830da3b208540f381f2817717942be872701562adc30884350e4a0e3c05d8377075e0ecc52181e70bb21a241868d651a824bdc6b4863525691bbe2838470817705cc0558049156e15f439386110afe1c9405d86890766001a05dc38f03ce02ac892837506e2161c0e9837b0bca15f43938613047e2adc1138611086a4bc41868d1d1922340497b882d0f261d4c61f8091001a02ec4ed430d8d8202ac8928ab702e615f4393861113922b1c18641e782e602ac0248ab70afa1c9c30986110afe079c5a18aa9256d0e3e2be872701562adc30880f90ad610ac1c78377076611ba1bbc0ab02e601241bb45b5a47e33a20f5c1eb1ae10c3607c857f0ad6159497a40ab82e632ac2bf923f0afa1c9c309861101f2159491c80ab08a9095e391820f17e21b1c50c42258bfa211a0b9c57d231a05cc67482570ad6159407c81730a0e10c42f085b5044a1bbc1f94225844a095c1868b688ddf08942c480f90ad610c412b820f02e615f43938611086a1c943918ce70d921b145fb8bfb0c3b168489645b5844a162412b856b0aca03e40b985070afa1c9c309836b02e21d6c90e830d1392339a186d125156e16242be87270c2210d46b592cf155a3492112c2570ad6159407c81730a0e0dac2188375044a0c341f98cef06d60dd4112820f0e461b1466e8b150416316a1f9c7270e461fea186c17319d1095e504817382e6095c4088b570b160c346b6841b18ed0c365ab85870bca18c41868d051aca0fcc69986ed0e164c1a1f9c57d0e4e184c11391251a3e069c2cb8792861b2d5c2c3836b06ea08942be87270c2210d4392872306e21bac20d8c71061a2c945948a830b42074c89285b4861b15f42bf837506e21bb455b912500a62a8c0e98a7684af0dac1ba8173044a03e42b584310afa1c9c30884350e4a1c8c1b8836307e6095c6b88d0b18f6178410583f7162a2c4c50087ea84af18ec07c856b0862083c2be87270c26089c30884350bca18c430e859f04ae1bac55e8d33156e449468f912d0b362b3212bc0f90ad610c4107836b06ea08942be87270c26184439287230e3215941b88bf7162a2fec12b86ed047e033c4ff815308d20a743138b59109a0b2c1868a6f178d18761b58375044a) (ReplayFast.packedGroup 6 0x1c8c1fc87eb106e339c8a391751ad2359c375916d18a601a43388c71139648fa08dd14725e1029607c803100f6029421a83b7077a359466185e522c2350207cc03100f6029421a83b71aca330c2f287230ad613841f786d119ce451c07c842b1a82083c3628e23135a48fc63840f99ad235942f287270e4a1c8c8ba8d670dd601a430b822708e2187c1c4867117f502966b28cc303ba179436080310e460dac1b180a507ee0fec673866f08361b443628c71247e0bec4c940a58fea1cc43f588210fde359466185e500f61c9439191471ad218d441380f922ea02946b386eb00d219c460240f99aca330c2f287270e4a1c8c2b5842b1a821054107867117f62fd436385fb03c5029603d91471ad218d46b280ab0e4a1c8c8ba8d670dd601a4338867f1832191c1d68475072d01ee05280f900f502960528181156e1c9c2b2837506c61e6203dcab706d60dd410e80a5030202ac03d8cc30e4e1c942b58371010e04ec0b385d30ba2046c0e8801707be10ac5da8b570dda2b544f48b1104a211a431384e7018d059e09d8ab7015601ec3938d3113f64c1405280ab00f635442ce8a591ad62adc6988cc30e4e184c98385810d96059c508413b94b20294055807b156e330c113813b031234c46a88d6513f635ac2ce84fb260e10545a492f0831302ac39387250ba6462c0cf8d53179e33ec6ac85e104022d1a09dc0310e4e10d43088581246e32aa08dc0ab0e4e1c941ba83710ba6174401b81d081f332ac026815d0062001a052cab719861c9c2b2837506e20dac1b1811b086a115405285eb253e184c43d8d0e814b02940c987250e4e02ac0c485d3033e159408d8455086a2adc0188cc31a4a34e40af928d0bd2343489e8811164502960c980ab0e4e1c940c485d10ba6159408d8455156e00c41ba836b0d8202940af928d01f2087489e92370ad610c43608cc30aca0dac1b182ff0a0e04c43b78a09139d029605587270e4a06242e885d30aca046c22a8ab70062330c1ba837106d60d8c687813b02ba03e489e8007044202940268402832706242b2811b08aa2adc0188cc306ea0dc41b583630326343c43286e30275064e55b815f251a44f437641898aca046c22a80ab00f62adc0188d1d1a6235940af8189040a2a320c4c0ab00f6159422a929f0bd635ac6618ab71a62057c21a816705de28420b3cd650062330c20d8a8c823702ac03d811b1a3a06240c98167015601ec6b28ab71a62330c2b7856b06ea0dac21583e31a82105458684fb17760884113862322c648620b3c1930312057c055807b1aca2adc698803119861c9c391856b06ea0dac0b3821d163a2c6c2fc8b0d09f610c4113913d2431064e055807b1aa2330c393843b0c2e090c64841678312057c055807b156e00c41ba836b03264be40b38220832702ac03d8d51156e34c40188cc30ade15ac1f48395081e10c489e8c91243210ec11384fa8313057c055807b1aca2adc6988031040a31c40b3d23f19cd046e08d8cc306c60dc41b58375156e343c09d815d02ce00c491b8cde82cf0d8c1ba8ab7051d04ee68f80ab0e4e1c942e883bd0ba6067c1ba837119e2074410083df16a2345208dc0ab0e4e1c942e883bd0ba62adc6618a13251a2e0c30b87330bd6089c12181910bba1a2c08d8bcf191234dc2cc843b22ea49d208dc37501a22adc1b5821d02be330c08d86ed0fd204ec1008d53192616644cb840f247904ee018923f19b9046e55b836b06ea0874661811b0e4e1c8c27d8b1b163e2c742fc8b168237330c01891a319f610ec642403181561c9c392837506e20dac1b18031023604ec55b807b1a1e34c4007863c8277046c018837506e20dac1b180131a1e04ec92083b3031104ee08d80130022321c1ba800d01a215941b1814b01561c9c39283710572348c09d83b3076217440de8d1d01fa281450b8a930cea29b209dc11b00260dc41b182b900620dac1ba8d0f01561c9c392813b0ba6064c1d781888277004c1b88011001a02ac393837503b204ec1bb411b81561c9c392811b0ba617440b38011075e0dde601861682cf00c455b8cb8823700c4055811b156e01ec698411b830200c4661856506ea0dc41b1800d0022052c06881d902ce0ef41d783b10f0631fc920811b06ee06ac61d437794c22ae404589de8237165c1b8836303020ae408d8ccf1876335c2f081ab0cfa19ec93e411b8e4e1c9408d8b7b152a16bc5be411b82361c944f786731a6e06262f7873282cf06040b3924107660dd4008800301561c9c1b185830c2e17bc123416786ea0dc40c0800d03b200440688031000602ac1b182b902ce0ecc3c180fd140a285c5498583031217bc69b41898aca0d8c0a587250cea29b463f416786ea0dc40c0800d03b200c400180ab02ce46fc698416786e20d8c0c082b91556335a018c0ab0e4e0dd41b8836303ba059c0c49239001a0044018861702760ecc8f781d924820ae40c9822d19222aac64b41939a3a2aac6914031831200340ee923902ce00c40fb8cc30bd21c9c1ba837103c21e943c7819306ee34740ec875915090dde68f80ab0e4e1c942e8806f077a2e5468a4193998600c40fb85e903c21e848938189001a077491c816706ea15bc1b8819303b2332c3368a850b2e12841f5818b031e490454781ab0d02313a0c9c1890022077491c80ab0e4e17620c4c1670062)))) (q (q (ReplayFast.packedGroup 6 0x330c2f28031023633e48928d27040205a43c4911d226a2ce208dc6350e4a1c9c05580a50ba201ec05d856b00de10ac1de8cc30bca1c8c20a820f02362fec3389256823701ec05287250e4e02ac2e983750ba20f6c1b8806903a2449407cc0a500d21c9439380ab0ba60dd42e8807b07b60dc40e88cc30176105437580f90ad601bc215820f0d8a0ef42f280310e460dac10e83f30cbe11d4235838107761f4421a8e7c81f302ac39387250ba20ef42e9819f1a0e49ac8928aa680d302ec05280ab0e4e1c942e883bd1986179494680f9027618d4034811b0dd634845ca859b24a9046e2b5807b014a01bc2158cc3082a083c31a80ab0e4e1c942e883bd0bca1c8c5fd8671255d01a631a87250e4e02ac05285d3033e174403d806f198617943918d451a2a1bac2cd8069104a1e4c8938227031a185c3408675023504ee052807b00de01ac66180a50b3e01ec03780ab0e4e1c942e885d3033e0ef42b5842b017604ec03d80a501561c9c39285d107b6451c627413b882a17945ca87cf0fa21cfc3f78025004646a439387250e462fdc09d8bfa81fb0b4426580fc82770b44265846904ba03f634f862717e621a207cc0bb00f60294946913f13e215ac037842b01561c9c39285d107b60dd41b885d3241a1b040188cc30e4615941b583630276160c0b785ef05f603e4283923f152e2d5c5b98b770bf62bd207cd13f13e2296a05dc07b014a01bc6a180ab0e4e1c942e883bd0ba6067c66191471ade02ec07c859b1a3e4a3468280fd050a05ac3c6878f07060e145ab847501561c9c39280a50ba201ec1ed837506e2174c90686c1006215ac2b2923f0ddd03f61b58375014a01ec8a38d6f0b36347c946821d198601bc05587270e4a350c2b5842b0ba6067c09d8d6d01fa2c2a09dc0ab0f5103f6052807b01561c9c39285d107b60dd41b885d3241a00c42da40f99986029403d806f181a02ac39387250ba2451c05d8d331ade350c61a83bd0ba6067c2cf85e50e46209c2bd882510464c1c89a87ef0f1e449c8b98c21070a104423a80f9251a34140fc81fd02d60a143318d6d0c8a190c1468069184e1c348d940f9833e347c52e818c814b02ac052884b014a01ec8a380ab01f21fe469b40f98276029403d914701f24bcc05580fd1986179439287230c6a02ec69a91750cbe349c23a84151589059e0d5818a8277029403d914701f24bcc05580fd1986179431886eb017634dc34a8825105220ac41885bb1d4e067c142817d0e4a1c8c1ba836b043a33d40b28b2882370eb460c40f9814a02ec69840d582c207a2052c0a50236164c06a81dd00f61c8c2b5837506d6451c676813b01f210c4110875b041e1b1458a40f981aa029408d859300f6451c67681dd09c203e4018923e8237029466180d503ba138407c86c90da202ac07e85e50d8200c40b38827104a44d43f7882b03c6062408d89c9033e16e42da85fd1841062606a856b086201ec05589eb03120dd406981dd06d60884376817f0732064c3b780db0265064e0ee836b0ad610c436886c106c61b1417d87270e4627e45d9805f074631d20c4c1dd06d61b4427086c106c60bec50c416781aa1b2466185e502ce2d5c5dc41678ad610ac0ee80a501aa138407c86d10d8200c408d8a19247e0d44674411b80620dac1b1816681f31b041ba837106d60d8c0ae815f05f6074c4e440d5814a330c2f286c100f600c42b5856501aa141c8a380f9023604ec31a88270fde0fec21a818916ae48fc2c0873283130354360807b0062330c2f280a50ad61594283914701f2046c09d8635104e1fbc1fd8435077611ac20780ab073104ee08d840f1986179403d8031015635bc20d841510fa31e497889eb247e208c627815d22e6486c684411b8062330c2cb85931a4635bc0af841b247e31e207cc07b228e02ac07e8cc30bca00c41fc87eb229220dc31c916b0b2e164c6918d6f02be0e0c54d86eb247e314c63c40d5814a330c2f287270e4a1c8c2b580d5085603e41fc820f17de2fb45f887ef0b421b3a07cc0d5014a01ec8a380f90b26488a07cc0a500621b040ee8cc301aa2d5c05580fd173e27245cb856f07d600dc59b807b228e15ac21580f902ba48fc67484150bfa4bc498340f996ae07741ba836b043a48a431c85db260d035605281dd00f6330c055856b06ea0dac1bd80d5081e27ac8a392f102360884069818905d211c424680f9026604ec3b740f98bca106c07c859318f106261ba807b0156035420789eb0236034c0ee836b04421c8c2b58b3707321234099876f044a04ea08dc07b0156035420789eb014a077436080310e460dd41b88b9f13922cdc906923f0f822ebc5d685f9027503560ee86c100620dd41b5836301aa04ec08d83f304ae269c0b382208237029406a818903ba1b042b5836b06c610c41c4811b05f627220c4c0ab01fa330c2f2807b00621c9c39183b717a22d145e684350d86187208dc0d5014a330c0ee85e50d8201ec01880ab06ea0dc41b58363072e0f54906863922d6046c0b3d23f05fd03560528cc30bca1c9406a8c230b4218e48b5413b814a01ec6618c0d05de077409d85e5104e0f1443a86d881f303e4413413b8d820dac1b182fb02372cdc2d08baa81f321d489a81e30bfe1b62052c0ab014a03e42078399091a328a07cc07b014a0dec08d80f91aca330c2f280310e4a) (q (ReplayFast.packedGroup 6 0x1a3a213c42704ad2d1e8e391c909a60ed25a2c265048d2d062f48e60958705445614a9782a22a5a387c5f50e1d2ce62ba911c958b054c56247c382a61f0a543c595150d0e3e132838e817f178405f4b378bc24ad2151c047054521c629b887095f7054c57d4a7582a229d253cc45914f1090630f82408fbf163c3ef43a38b2e0e8a3c1c0570f0519f633e9046966b18bc7534b298c5e497a033c5e100cd2c962f08c528fcf13243f342c58e3e0b1242dc15110b511a612e846894b3057452c4b23859219721f9c31507e515ce2f085729627164c5a048498e3a2122584c653162527be2658b0883af146c4f741d583ae0db40ea4a198bd618421eec3dd143121f6265887c8e170b5c07b4115822a1c2a2d0c5f10b411b462c486d08c3b013c30e43c5840a0f12311c5890c452c762f483f6963716741d4402d82b200b23aac51b0ea91f2e28d87ca8f7b0b8c3de4a8386922a0a426c61f10991596268856480d3014c03447658a5e1d9256bc15d15ad2c5e1e483848c4b0ca4293870689cf0d7c1b682b088d311a406284e70c492c5626385ad0d3d2c4e19282df0e0a15a435f4b1184be091a128c2510c4d2c2e1b6836705352c26168869e95f70c2412a8bc688fb03ac23e8af5a3e61d8a567c04b081529be0278a6e959b12c42394ac788964752312c25d0c492b1612e846915f52b0e26592ca957b122c238410d82aa055c0868ca8957318dc5e94ab7839605ea3e1c2cd0f852ab62c286a30ba12aae2c286a30ba527fe2ef89fe954f089c05749c78a8a271a551d22f0d4117ce2f986e48f87006412c87c301d529d638f82d1099629d434f4a9b8b9618b23e2c7370f892a5e1618a95a58e04f2549c6550d7d2a3e2ce818c951b148c0974a87877e4aea542c5270656035c0994a838a9e051a53cc4bb0a76157a53bc04101a1125e13480d28923124424b825694e3178c5614a6f8bde08fc0fa4a6d87760a3c1db4a6b8af206f2530c0f509a613642364a5f879206b48f385b910561e1a52ec58f22f9296e1ea92e094b3058410f8936949b0f441cb45d986c611cc2ec8470948715d41c183f1074d286623f91e4942f06ec2ea4a13841605a2504cc39034a32b2502c6a30cc12806001858293ff1bac31889fb991a181a4fccbfd0bd245720edc1db18b11f0e95c87c293e3151419f813c93df0c5c37949e98b0a277e35185d693bb10d4058483385b60b4c0cd40b787921a541c288330b7502d605a8001016d276e291813284470f6c00683b6843f087c1b38222939f105c96849c98082133c12b487d85a21a7243dc4d5099a0ee23aec3250eb920ce3c788328fbf0eb43ef83950a4a4782434c00f23ad21962f6844b081120d639e80228483002c0dc92f9242a06d40be8241106a00c2426c1b90016162467b817d25f2212e0cd834705a600c2423c58f02f920d6005883505ae066a41ac0cf00751d7e290870686eb08540f881f306ea1d7a40fc2630146033a408c6110ff718643f4c2650c591f7e146854d23c2133412b428f8a8e0a3a3e0c41707051ea616b82b08ebf085450a87270ebe05fa3d3c05303e51dbe00081f303e205ec0bf875906321dba3afc3190ebd1e662f781f08f0717d430181f10edf0d0c3afc26104491d6e29681328eb305fc16d817a8ea7071c0be473387920e0a393c215142a0b6c0bf472580260eda391c0bd00451c360dc86e28e17003c121819c8deb04a404146ef8a4a095a376c29707011b8e0bd832102f91b460dd817a8cff0f041c142398a9215342394115809e08e400785ef0cfe0452367c50108e51b2e11d81f08d9317bc0f946c38382470a147c4cf051d19f600981990cfa07d233fc1990cfb07c41a082d50c7919be1a4866d8a9e052a2fdc5ef047619a42fd8663868a052a2fdc5ef047619a42fd81f50692198a334c5510c31198e02981488c0717d4301463d84ce0c6c11246238376175a30fc15b02b2002c0dc803a8c3b056c0aa8239015d17f617d81088bf708ec0fa80010339176e2a781448bb313342dac54d04ad1686280840a8ae710541fb456f868a152c08381468ad7184405186128acb1a1c631440389a21af21f9c51b00c217fc08e8acb0de90f162f181e0875f09c406943a3835616ec41a818c871f0e3c3058582871f16fc3164381825203721bcc205100a477c0f043778a0211c21bac04903e20d0c0f943718a460dae294847086c7147c292847086a3020c03f834f84d20342181c56902560c0624482bb81ca037c16e91c6806300c484542a380624b62150c03125cd0a3e018875e851b00c43344257806215ca112c03106f1083e180835b060507ae1518365054107a62078435081102ae9228648806300c405581e902c20d3a0f4c03101561c9c2f686130b06057c97641bd857605b20c9c753107906263c7885480f729341c24031806201ec66d413b925224942fd890e8237141408540f9840a284203dc1eb00f502ee53389e9014b022c04484fa80df160436f81070dc101ae065803c80d317cc17b81f2806301ec05280ab0e4e1c942e885d307b60dd41b8806903a2449466180bb00d6105401880690ad601ec052806f08561c8c1ba836b043a03e458a811b228e1fa208dc03100f6451c69b406b8062029403d806f00d500c63928727015602942e983750ba201ec1ed837100d2074405d819f00de) (ReplayFast.packedGroup 6 0x70c0bd50bd84ce42f2616c2d71859448e16b91c6a23b05ac13a818c97f30b4c5fc472b83761caa845c1a502d6462438c423d81b203da119c23d046537965dc8de49e17147c1fe85069dcf0c1c7734ef38a5a04c2773c2c70f7d3a9e0b092468f571eac4494e7d84e2033a73bc46f0b160a3a711c34704ca0892603c1bb180d37a634491bb0d220b642c386be9bcb13342da4d938bd61b7a6bbc3870416498a6bac51d099a151c12b428f851e0e5a6b9d24f0cc935c620b83f89adf175c2e8826f24190ace1a482b29adb083c6b5c2fb068a042a6b4c59507510a3e1cc828f08e1359e16a81d09acb15fc16d82df0bad358e4af8963073a259a377c397072a13343774c3b98762e526b0c1090a96043a6afc15f1f75357621283948de3057c3784d5b85321caa6a4c5971a91350608f8c20970f107c5c343ff87820ffa54bc339152d02de2c980b6958b1c8456243798bc60de269bc59b1a8106e600581b88b4317c42d04a058b0a281259fc597167d349e2c28d3699d3178c6934c05802233a25f7c049180918760af8bee84a3116c128406b801201aa08ac115001e18726acd1c701c5307660e85d69aaf047c0844d5585ba0a726a9c5e3181113fe27f840c9aa305849184d4b888a0eda6a4c1a72509351e22283ba9a8b133c1f240e7850a039c071484b8b12212a1bac04906e9207e009881e9a871534348481f84460f6c0e0881e8363057c0d84bc3888e2f0a6a0c2ad258134f6266868e8daf1c6c38e86d69a7717b42c14d3990ee1e2a69bc6a30cbd30562ef8c149a6b34d488285e921b934d62f385e521a9277e0cf89de903f066440f803e9a6717a42f28fda9a63010401e826d03a534be6938b9b21d9349e2f385e92225349620b81ff13f1348e20b8e529a4318dc7e44d1f84d230ca68ec28b16d131e61428c789a330bbc6f4461f842649220dcc61f037119f611d85ef0cf934568db813d0e76224a685c6a30cc90dd668583749a23126c3334d0f883e181a686c21502fd20ce35186888c4b199431286608e1b0bd40f641b98e1a48540dc92f9033605f412f83471066089267bc4510445212e67b81bb02fa212c0bd4031906600c21bac5ef06e9342e10a8c268487114412186169a13199c32f82df080529b62f68a6c9a0f17c42c14d058b2e3efa680c5e1229d33762f18cdc99fb40042c48fb299f740242c68fb298c3107c1058c6099f33f1c2c28fc299eb0c6414f4afb85822bea676c5e919da31c2678c20103c131be637857299df10542f0833099db1054198444f889e095a674c4b3089e0eea673c3310f1933961af821c99bf11341dd4cdd8402344266dc5e10bc63d6a50cd149070620dc8b98a1895971bcc56587ca97a72f4c5d24cd7868e091a667c6930d11332e16c86be96db0d140a34b2788762db45934cc38ac6052a65fc1c110d132e665c85890b1a400a65ccfb10b0a3ed2659c9ef254603aa655d1fb13dd329680085852011328e2ca8c7a993308140f14c97840a31fa64acfa10b0a3e72649c20b24993246722858f1c95323672a858b1c9531ee63d8822991709ac31648858ed62212644c41f140d321e1458f5e990b42d41058e7699031bac8034c7f8bc6078a0bbc1d902ed31ee8a48a0698f31ba46044c778bc6179c8544c75a082177c81e4c7184024592636cfe50b0e400a635c0cb00f9071e0e3829102ed31a60d38a8e98cf0efc6f148678afa090c433886898cb18dc31c90ac972f06b45cb4c6387820e9a61bc03d186e00ea630c57b104e208c3c7882f22e628641c14c5b8b2a49da629c59d0b2a41ca079c0f3007528b61318224943328b430247fb8afa1fec50c4c51877a0e4a627c34b028d313611d819c81e703cc07b84dd007d01ee23a807a989315248ac4c47877a10d43924bd38026088c0e091c3033615945e94c45877a128452a4c419882166c2cb8f0a98833b942c98ee6987f11a42dc4c3d823e037a61dc5e124a930d62bf8aa89847308c14e4c3386420872618c29d0646037a617c2dd185b134c8e34c2ba4aa2c5a5becb7d1e0e179c7764c2782ae056c03e4bbf877e2efa611c36706460c84610c0d100f9307e18c829c983b067c0b54c1986420c643014bb1853a0b7406f4baf975e17845d84c158dd61b62608c5e5150d303609580de981305b4303882f0f1108ce1198224980b04a410b807c980704145fb4bf9868208925fbc31d025d2fd6253887b08dd2fc62f083c1255d16d62da840c893f15842b1849e828b152c0a24bef801648fa5f6c34b02952f9e96191b697bb04ac0724bdb82b2055c06e4bd78a4a147c2364bd584c603425e9c3ad1b252f4625383d714a92f3e3eb8386979b067c153819690db1cec4364bc18a421c025dfc3c11b2d2e365c6816c977b08ec0cc4a6d888a1034536840897770f041c24bb98a3a14942054bb581de01025d9c5e907f52ec62f48ef0975f3c0c2f18eec8b7f15f42df45d9894e11ba2dfc5bf0c21168628085a10bb210325d6c4d708dd2eae28e8256974f17942bd4ba5801a0f6c1dc4b9f896211ba5cbc16b0c8616ea5c8c78f22b62e3e2f08de4971b07dc52b4b878dd6181a5c1c5e123f12df62f285e91de52dee2f0841516412dce2ca83bf1c012dc65b885e50bbe3c0a5b8cf070bc23c325b4c2ef14e12d5e17781e294e308048c08a7096a312841538b498d26))) (q (ReplayFast.packedGroup 6 0x31262a4851d187311fc12b4c2783fe4a9a60dc1ff02d92fe6085831d05f52fae2ca91be97b74444145909c9757200c3844b9b8a5e0cac0974b299b462b1e1458dae954f384c1458de2952715343774a6d88de31242394a69801a057455b81cb17d6299e1ed92fe94c733a4516cb9b1a5e17848724093845a024a50eca1d22ea204c4c84a1d943a31cc0ef88131281287645e881312ad28664e4840b00ee037a039c07308dd28262ca918693c716748c78718851f06ac05b407380e60a3a018c073006127760398a2c846701cc11946ef80e61bba249c07309252766039919293a301cc71149c980e637922dac0730b6921960398e76909701cc6ba47df80e62fe23c1c073109519f6039867c889f01cc22745a180e61682213c073084d1dbe0398a6c892301cc248473580e6272231ec0730fbd17f603987828b8701cc31e456d80e61dba150c07305410a36039828c84af01cc12b422580e608922b3c0730a3a095c2a486910d120ed416c85c31525125e03983bb0a9211bc5fa8baa87eb177c3758631105220c4667864686e70144563436f80f2125a1b4c04d027e3b7a1b0c59316410bfe2f0912c854713f42394191896222220adc631182905662be868b0322184a0abc8a30306227a0aac05110c9043620b8bfc814b11d48a64073814a01cc668848b2425029665e8cc1014a32ec20a8ccc814b029465e8cc0817708ec3cc40a580e633440ad815707da0fd42fe8159014a021408685eb017504360028c26817715b4401842a814b043417f815907da0fd42fe8cb700e633440ad81550ada31f42f580a502be200c21680ba814b31f41f683f50bfa32dc0ad815506e60d846588247045a278c0528a62821b0a8c0b182ff07da0fd42fe836f0ada0dcc086800f001232c40e88a09086229fa151c3ed07ea17f403982a319a104361fa8cb702b605541b4810d09c22ff43fa8731195244a40268aa686d3056c0aa836906c20ba417c8a11009a277217fcc5707ea32dc1f685fd00e633440ff82a3995a2b5c64d415987ea0da41b0815905f604320acc3f507da0bfc65b85fd0ace056c0aa81570ada05642708bfd0fd61fd43a287310e6a04249038001231a31f462b82a303fe44a490f8065187202940468b2914ce29a465d8c1b182d0a8e0398cd1195a0a8c64d473586d20d8417d43f58e6a0fd41fc87eb0ff233341fa83ed00e633441b7815b02ae0da42b6837306c216142c6858b198e32b465d842b143207dc105808518ad1cd627091e319510fd62f08ccc80e70dbc0ad815706d218ec5ed83f518ae01cc8d5829c80e70fd462b80730096056c0ab85fd010a15b439a91e108551cd61fa8c5700e6011c64f407382b6055c0398c270e6a32ea1fac3f518fa32a48ec84e1009a2f6c31d836f02aa055c1b48159053e037c90491e1023611d46608cbb243233621fad21d24160fd450e805917b60a140ad81570ada056406f8633195212348ff8cbb198210b421e8437082e27644e883870fa620c4326864b0a360b1290ec47524250fd65ed863b06de0da414f83f51951486620b85e522990fd68ff921308ea0fd43f5914924320e1c2468cbaa433486466043f599820fd490cc41b1999484e0ab8159242548563fa8b1ca427037c64d4a1d82ae056490580df143a32f68ff8ca8943b482c2468cc108ea01642b68cbb085a105c1c387d1226a1fbc65480bd187205540ab83f50876022c0468cbd11fe2874554805b00a644a465b43f587ea2c7427091e3196d482e5ed863b06de0da414f51ff82aa055c8ff520782aa055c90352098a064762903c04d021147fe281805502151cd639a85fc8d2f1a5c09b51f38bc2302a8f5c62d0c2506362cd818c8f2f304c2ce8796a3b305540ab91d89ba337448ce4a6b83fe29aa039c15b02ae309c039807ea3cf0a141748282a3c705540ab8053021547860ab8159091a037a8eec3d323c933862c98ce0a3b3013408551d780264a525edcbdb193544a62f481e087471a541d14dd1a2524b026a5c10b05f117f68eb85fd05fe05742f5858302ea2f6c64f42ff8ace0da42b6836105fd17f61b483730bfa011c11045fd82aa055c1b48361023617f217fc2ff0a0e04325b2c1d10ba910061e0859d16c90a8e14c8bda80e701cc0aa815706d20d842008d4b021a0a8c2b8c11b05f10a8e08685710ace05541b483610545352e1bd8dd10a06327a200c07323ae0dec6e8840102ba2f6c0ba8582986f004c6a544018ae2159c0aa836906c210042f88c36a3af0da41b9821c986f0434151c2a305fd2ca60ad8159186d124e249849904ad06260c48b28a3a70b8c8e5c26703b12d8e0048b62a37f0efc94351b3a2ce03da8d4c4e10ab946862a3847088071af42018baca33f1c0c3af91450e0d08f626c823ca32b09b4069416f82de05c43334ab78b122ada8c9c4cd0a4e095a8c6c0470096141a8c5c35d06b60a6a152c3250e09031e263801d0b660a94063518987de143440a917d901e13aa8bbc54b08e5340e445880f09d131ce8bb800698bb317468181ff18e545e60af82b0a2ef22ec0ef88bca2eb230c003516987de13aa516c34714594596134821a85730d0415c51619206001a8aec8fd000d3176100820518b945662c7817aa28f23ec0035143863a0be2779c0771de544fe93886a0a27b01dc2968430a24b123c07141c38422) (q (ReplayFast.packedGroup 6 0x19dc320913e88c3052446d86f311da0c4447480930a12057c0ae8cbd0a4a238c421846106ce0d940e9859f0dee188265ec57f0cce239e07281349087052446d86f311da32f4072849b0a3a239c42184f511be1b341459116997b052446d86f30afe160409a86670a3a1b7c28e800509ea21260878f3881271bcc049470b86521be60ae816104d60872379c52706b3148423842eb8df204d61458f8881830a2c7c7409382921424002858102c21bcc3858bb90a4a147417582e906b225bc46d891312c225a418b81a1034a210c10784f502160c6c09a8083125e298c0ff8e99023a0fbc3b9809312c61cdc0608e2b01422282421c5810dbd0d66175870b0a4a0d640b28cbb11b221244a146f7908649bc14586f6997700140ae816106361ca403f871d84d2087227ac00502c235b2175c70b0de60524175891306b30a2c27a42eb834606840a485090e3a25bc46d895d062e0bac1ac471d8e3a264c46f88498516212238ec0050a3a043c2c086e505160bbc833849b1e790d6638e814f06b132b68da8c5898d7115c1f784408e170524635870b05162592385cc6b029203942bf86670de61424145896f11b6244c18b863f034606944b68cad12b615944b384b9029215a42848c430e1622fa656c1a30342053c18b871d05560d62635c14901ca15fc3338f88954307fc73f43f3829225844b783170a121b041f98755125e220c394877500b204724e0c4f10a611bce0a4815f0de63d42477d0f103c522be24386668de71224072414986c6052227ac9291092235a279c00518d50b060028161063235b20a4c8af197a052465d82850afe00141cc85310106270447789371286236449982c100ba227427984f50bf224fc1388d7489eb13cc0b086f3082e2a8487084f520792a86177906509ea444a379c1611a5d13ce27984f70de6412420b90568de7107c20d90448583052465e88ef128622bc46c8317138224cc65d89370afe0014041853107320b0431d85090de61b0456546f3862e142468f8e13023a1dd444182ef0de5297e1778e6691df27042bf8149197a00144578083197614c41cc88ef11da26b44c9806114be303427a8aa0981b05740b08c0d04023a0420a8e84981b39ac20a8e6e954305740b08cc11cb5297e68f84f719a123be4e088af0a1232f4160863b000a052404183150b021b8455085ff0dee220c3ba8a5f181a23bc4ca80611a3d303618a86c711be018408e4a5f94be3a8403088de954305740b08987135e1b1c52f8de5041608148444a5f82ba058468f8cad21510bc608e82f1040a07fc85449c1997a22bc65d853102c22704278820e938332f465d88af09de14c2457ccbb065d0b0665d82c1065f148c23842c182ba07ac65e8cbb0b02037c16e829d06320b0427786e48583297c666815d197607ac06f82dd053a0c64182836706b632f40a485090afe0cbc90b922d138224f44c7871d058222bc02d86291a3e1dd46f2888318190cbe1b18aa08583053c284815f01a600cc158892312fa094c19782c106b30d643ba8c589543297c0ae8cbb03d6037c16e829d06320c1465e8149000a0584298808319b22a8471b8e2300c2082c10289ad210a1bac8444e238a1204746f287751106388a71bc9930bfe261a711c509181a26b41778e1382c23a0420a8e8509ea3972606c6eb181937960ae81611cea08047454c0d82c21bcc1778e88954333640a48cbd000a020c52f815d197607ac06f82dd053a0c141b382850a1224dc4a189390bf224fc316859f1aea04743b891fb1bca0df449a8c0d0b92243c4a084c30c7e2a826f2ce910dd63a4a6bac93702ba058402e841f08362274067815521ee43245b4908c99b30524002808314be057465d81eb01be0b7414e831906ce058466c8937127224cc68f805d113a034c01a893506fa34be87e82ef219933660a48cbd000a020c65d8cd90a61347e0b08ea105de3a1a52fcccd197a052400288d911ce147c0418a5f19b313c4668c15d02c233048104ccd997646ba663c993132218fc4c54cbd8a4232f2660ccc1041607fc81e4cc19cc6080472e4c0d807248324dfc4151c6d255602d805d126d05260ae816112aa0524295852f198d25561908cbb02ba05840f591db06da0b74606821a8f97160430a4149997646bc0a487cb0a5a147c47347cb82ba0c8465d857f0cbe0b7c14d8729025633020a4c63b022605244e0851f19821ca60ae8161043d05260898ccd06421584002815d02c21f2c3b98775043e30cc39b888319820d7c134825f04d6075c28f88af12aa26fc360872905f6021c044810f0292241a666c16100b2057410f4cc79982087a29ac53508ae4622660c00502ba058403f8d1f010532f60ae902b228a07aa65dc15d090e12240f54cb1a1c2105c8664cad83fe43b2585c15d1615297e47685ff11c51e761a290c28b53000c2bf815f02ba15a42b1887b127216a426884cf09a612ac4a0893511760adc4988cad0e6a00f413681d305b61e7449786651277190c79345a98afe000c43d8a4d02be057449d83b909b60f644a081d5121e32ec3478931196219ec2d785a91fce372452f8fb69977000c1dc84db02be32de34482b69963136c4a0893b0d1e24c433d9004995b057c0ae81d5121e16cc00f8ca99bde327e1568e1499370d9c1b6829e98fb12340394c738a92095a62bc0052375) (ReplayFast.packedGroup 6 0x25ba197c15f02ba3cfc7a18da31e920f240d58918862f249449385ad12310bae133920c8293000c01e857f02be05740b08c33043a03741b2832903a222cc4d0866112de24a400e8b2881830c7c17d40938182024c0ae8161029212247a04149862e0304049815d029212247a5414985d605242c0800501822ee4292809302ba081419789370932106c7a3432f85d605242c0800501822ee4292809302ba081449b841f0836423218bc0050182149429482eb0292020c244831685d7030428e8489000a14a4087809302ba3cb20a4c0c10a52149465d40c186b205740a4857f0cce024c7da82eb0182024c0b0847109e213bc10783f3132619144c543178126057471842eb8292024c0ae81611e820cbc07240c1812605242bf80050b0205740b086f305d60dc4060852d0a4614a44b08399081641ec20a907e81831bcc1758149012605740b080c101ca3d02060c6f305d6052428e80c1062d0bae175832f05d60f3c24384ef05d611c2249cf4b040a38c2243c161041e13c423843cf8292024c4ae83cf09de13c41f9c2ef02ba40921e7c14912ba25bc04980050b0205744b4810f0dca1b3481242eb81260524002858102ba147429480c112ba043c37282ef204903060a4896f029214a446d852512c2024c002815d197624bc04185ff00c239ca049c149000a16040ae81610126030424382eb040224bc10f83cf0a3a14942948bb912c201fc134821d0636257408786e505de416c20a904d09323cf21e7c0c102920fcc2bf816102ba024c0608149090e0bac100892f043e48b44b2866700b225bc2b4850902be103c2fc896b04d618b410e859f060a0c9c18d88db12ba0bbc08e87710eea1f8c44181d70c7e25b43de85c91226257c1be84c108be0f3c0d289c12051121e0608093029215fc002858102ba058429585210a4e124c4b0840b0732087c497820b18190bae060814905d60fce1b1896085d70524060896f012615fc0ae81610bf217fc4b5892f04d618b410e832706360c5c28e92170cce25941f9837d12be17244b6863f05d50fce86786eb09de434a060c093029215fc0b0828b0182121c24d83f309ee14bc333849d09ea3a22297c48909ef126c06081490afe05844578c868937121c06080930292058429585270a5e124c07284f51c69121e0608149000a16040b084870a561484293852f081603947ad448781820a2c0a4857f000a16040b083f3090e2ee420586670a4603946434487829215fc0b08f5b1a22438a1f9c0c1029215fc0b0852d0a4a03943338c8681830d8c0498201051605242bf849b092619dc1f983990cce12747b5841508e213844fc82ef1e7613dc06043f38cee024c24d849300b2178c143828b0a1200140ae816108ea1474294808300fe09a410e831b090e10541f989ad1596238a243c487000a14a428e810f05161214825467789360a2c002858102ba058433b851d0a522ee4041807f04d2087418d810f090e416233bc49b09260a2c0a4857f0b02199c24e8f7f09da2b3a24ec14917b9126e0498201051605242bf80050b0205740b0821f14b21bdc4a185f9127e1c7424d83990cce19dc20f90f5093a3daa33bc149000a160474d8e3f093b102c29180e4893729640028581177212741bd841f0cee126c74d449d82c2057410f852911b216040028bb914b212744aa889d04e20ebc316868d0cee126c87a449d9d363a3424e8e3a8e3b05840ae8093043e080452c86f712860a1c14581490a1213d420a871d0a3a14a449e88d9023a1dd444181d70d8a251238ec57f0732199c74846f7812605242bf80050b021484293852f08160e64072867709ea26fa33bce3b083e3d9227ac20b08362962249c00502ba0584297808300fe0ca438e43f38402105489d89ad134e1f44366872c81270fcc24483f301260dc40b08487190d0fce04983f302c23d721f9c09306e205242bf816101ca14bc333828b21d10dc60a4857f000a16040b0837107e60394095852d0a4625841cc840b19623a1a1f9c37102c211c42788f3086e3052400281610a4a149c294851d12c2236c18b83f3125e020c0308e86862f25a44b780050b0205844ae86e5021e1b3482042eb82c213c481f409386e205242bf800502ba058404986f309260bac0728965062e099c10f821d245a0d9418d920d09ea147c4b0807f006e257c1be8f68862f052424982eb01ca24bc0ff8363000a020c71e42eb85d61bcc0a4849312de0c5c28485250a3a25a427a83f3125e07fc08e877511061d54362897089eb25a44b780050b022574372810f0d9a41921f9c31b07e613d2310c15d02c20c6c10d44938292124c06e86f301261584002858102ba058465e81351772149428e84910cee020c133821d06362122249c6f3012605242b0857f000a16042498667093612445dc85250c4219de7b48f7d0cee38f2249c6f3012605242b080050b02057465e813517721494249862105162f6c87d8e9f0cef07fc20b8a588c430b84002808300fe099c019920c88c30a2c7c142eb8126052428488db08c20bac47686770b3e172c2e688eb11c2131c3104677812647dc23042eb8126118433b814911b6001429085270a561c2c072808311b20bac0ff84f5021e297c46f467784de052446d850902be05741b281d30b3e172c2e688eb11c2131c31088ed0a4e1bfc47346218596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec2cf83e30936057416f82bd06ca0db422e87cb0b9211044ad8949011a366c1458d8c888309640ae81610882060c4a684c901d64acc3b380590f36086c4a281b28d5b25dc0c189508967212446043e38712126c049800305ca005c1f9825707c61ab444a801d118a248c25946ad81260fcc12b83e3002e0e2424d80030b0200645fc84b38d6e0fa425983ba87e713445d643e387c6186c4904311860e0c444c943e38ac60db400b80d10712126c16c82e507e61adc356866b07c6234400f862d1339234604388c111a6232419d91b9116e1ef6448878113e10fce299836d002e034404383f30712126c049815d02c20b6417282bd06ca1ef446088d30e360cec46488b7029a1c2410e88d111760c441298a948f7b0db400b80d107e60e2424d82e305b2054400f89210b9224f44d1833b0e36000c29980050f7a02e4464c54f22ed1ef60438093000600140ae8161057a0d941b6809f22ba1c2410e813d134224d492e831104a61efa1f9c0170712126c04982df05b20b941b688bf07e6007c450895f01a2136c12b86ad0b3e1ef42e4896a8f7b14cc4b1895b0b02186c12d845b0c2a021c04f88f70c4e0ce4939813c8d5b136c35b8c0507d1110645089630006057c00289470166060c0468d8e87c7232400f899887130b8c3de838909361ab435b844105ca0b7c48983e31247172449043e380060f8a3dec6ad05be0b8c489849b05b22b42356c44105be0b8c489849b00060b9426d83e380822f721c4c2df05c6244c24d82d90d5a2b44356809305ca000c1718c0d0082095c48e86ab05be244c16c849b000a16040ae892b0d2212cc2a383e3081a248c61983ef12361ef41c489290dbe038c3628f2a98673fec1458fae981b110416f82e31226126c5ee4bff895e095a5eec15d15f736dc1458dc692431604308444185be0b8c48982d9122a126c0ae8bdd12422bec24d8bdd0d6e0b8c17282d905be244c568809304ae14cc45c89150b02153c2a388f11256248c19c844112322fe62e4861088831c6c478891d002e05442bf83bd0992006c22c85d511361da4043813d0efe49743c087ff0f8e22444e384e308812f7617282d905c62bec04982570a66005c45c891506da19ac35586910966153c1f4892b11e2246419d801b113603445edc0871a292b4604982571a862b4257dc01705c6000c2bf84d109b6135c35a891907720e5c47683c107863f82568c9150126057412b854d124324ac490868115973edc145900e94bf006c48c4a5982be057452c8dc2937f057c0ae89bf133629666db81a71b7126fe0af815d137e3e9c4e5c1ad1f8526fe0d289be938308e412b49bf83560ab485249b7803a23124d3cf3f03563d224cdc15f195125be0d38deb077e37b24b4c1a71b4922be6f08c671bbd1ac648e8919073a248200cc019003e229a24dc2df05ca44943598093000600142c0816105be0b64172836506ba126c46088bf115e194412b827322ea0be417d84fd0dbd126e0ae816106ca0db410e849a893b1314264899a89371acc358849d09361a9c2c0816105c60b7c16c836506ba25a44b782f90a0a42e432886de92df0d741b282d905be0b8c35886a7093a1acc24d89690b0225bc28290b90ca21b924b4c16105f625a44ad891312ba257c00f89a7135a069c64f49ad82be05846af82ef1be125a64b4815f02ba26b44998973130a059400f8de7055a376a4d6c9ad04e624f24d6c9a702ca09cc49849a782ba058468c8ddc92df1acc358849d09360b8c16f82d912dd126e049849b07d125be4d3832f12de244c4af801f1b41269e2bf884092df25a40b2893104e624ca4b4c91504e6245a4a2c91102ca24b24a1c2ad1e5124f648a801f12e923b67ee8fed079236fa459c1a51b3d127635886b300060b8c17280411166127424583e291d3028c89048e78a9a1862459c6b3115f024c441c52f04ad212645c81831179210e498807511b91f8e1858313061e2b7a3eac1650f711ef61b28bfe8eab024c396c4d304ad14fe29f8545137919de32182cb0d3913ce11c84f305463e8a279c003000a1cb42a780b90a8e16043aa86e705d219dc2798003000a02e411381e50f42449c89a8371076e3fcc2ce8c1304fe209a3aac54f0a8e1d543bac00502c2083c1a18bf88eab153c2a380050ea91cb60af80050b02058439685470a9e1c743088265048e0d0c3aac1111f451cb6396800307763fca396c59d0e3a1d54763872d08e51d560b0815f09e600142c084a10a8e153c3088265048e0d0c37381111db210ec59389b113121b4c834472d8876089c299867709e6057c270854b232e2ecc4d8890106661fb43fa871b236e0adc3a691270e62224c4bb80910e322bec93d471d8b02186237bc48308dd1bce85c81468cef05847ec45ff92f60e744ba45f984c2091a27bc09300060ee41db84f58a9a095a279c5e902c2178487543718816024c12b852f09ee05847ec85e90816024c27a82570a5e11d40af8fc91fe616740ae8fb7056e0ef41bd83e5070a2d9c1b8878f087607dc0ff857b1d8e395c13f84f31e52036c13d895a8a5f46842374371870a0dc43e8913515a113de7f3848d1e5113d6205849d8126126e12b8003093312b466f4487895a095a205c4d525bd0fce0af815d002e006c00c895f1226173c0ea43cf845a11a21b8c7d502d90d664e589b70c86) (ReplayFast.packedGroup 6 0x27bc4308863110e46d48dc8119023a2b9457580592421038601c84bb04ae0ccc1948325059a2bbc01a8ae1065628941828367081e13a42a285410a7a29945728ae913b2134c5738a0f01c20df429a8add0cea3db41c885870c5914d633780a113ca006c42744e986520c9401a8ae108be0b3457784c7097a0cac512814f060a1292076c45f029e1b4c29a853713422b942af80870eee1cec076811d14ca017405089e489770ca418f832515be0cd401a8ae1059a2bbc26384bd065628940a7852b0a422b8c575845f0da614dc93c433386520c9401a8ae1059a2bbc2638039065628940a7831f15be19ac25d82570a56149c290833289770b3401c8325203212ec2c28d0b13b21a2225dc59f0ad219ac194831f064a2b7c19a8aef0e021b04344871109a622346558a0e859b0d9c166862c88bb1dac07442cd86ce076c01c84bd06520c9401a8ae1125e172c53d8af10b0618242f58ae508ba0b3437f86af04ad11762a08329063e0c9456f8335007219ac35486a32372095c5e0888b0a562bac4078ae30da645a2199cae315ce2bac22f8870859b0ca418f832515be0cd41958a25029e0d9418292ad0d760b9457484b709ae283c29e8ae7003e0b343e1884501d6279402c92b9075e294440b41db8b7a18b201cc32506520c7c56f832b144a14cc01a8ae1029e0c1401c89e503b62994199845d112612ec25e855f08b22b942a4877a897b0c94194871b15e112ee2b1853306520c7c1928adf06ca130426384bb15ce2bbc5748a730a8e19ac5758af10da61c4a22ec30506ce1ddc39d811d01da016404380ce83b7053c2a8854f15e22b94574871b14f21ddc62c4039864a0ca418f832b144a00d45708305007231620a1c5e906c100e62338adf144a14cc0a7876d0eee117444384bd14ca022c572854d15e22ba438d84bb0abd00d61958329064a289418f8305007200d44f2814318b22b7c12b85330eda221c406845d097a29940458ae50a92076a25ec5330a962bac57883350bed11763b6880d24ba2b7c29980ed14ca152c0edcaeb15e21b4c2744143864a0ca426e8a0f09b62bbc16884cf15d20cac51283050286316201bd2b901d100d61958329064a28941828367006a283c01b84b709b6133c5778ae905a24afc00b80d300b204740a1c7712572197201bc325065200d4507803906560c7c182836704ae050c06780d3010e005c01b8a7b059a28946218c59097e1db4574925d08b9050e01c8257064a0ca4497805903b600ac065923f06520c94182832b144a0d6c08e876d24ba12f40a18a64897b14cc194831f064a12f20edc03904ae14cc19283290656289418f8adf060a0d9c06885590132299419981da8ab30114497800688bb14cc56f854f14ca03b6199813c806b0d9401a91c880730cac1948325144a0d9418283670ad214ac37e85270a4231643b88773236a4ae439b803901da00d407280fa81db28945738a0f01da034c0688045010503b600b803701da29ea01cca2515c62bac573814f010a279402e8463007203845078e2f1c823154262881509ca38ec2f681948073472400b80390192096453d413986520c9422e8ae5063e2b7c199832b144a24bc1b385090ab2145428c850f15ce2b8c575854904ae136426a8a0f15c20b4409c877d257203ac00b801b13ca034c068806d172512f656f833302711296656881488bb0ca418f832515be0ccc1958a250e3e053c182836708ba2ba425e84a50eda46d4443925d027a021c04589e501a2005c3e38ae70986213c40a8a0f08b200d457047c786520c7c1928adf0666212c3bdcaeb15e217de3698714897b0c94194845d15d20cac5128515152a133457344a5864a0ca41958a25060a316222ec329063e0c9456f83330656289438f814f060a0d9c25e81390ef6497439d91b5094a047453c87c700b22b8422e845b08ae27945768ae301a626dc29585f6894b0c94194832b144a0c7c56f833302721df440484bd0a2a2b9c54a84d515c20e74252867315e12a561948325065628942878aeb0a12095c194831f064a2b7c199854715d22bc433991b911221e0409c4a738ca21aea528c329064a0d9c22f846515c62bb44dbc52b0c5a4b5421949a188be20548da811d00b2017406789e492d725ac4d08a470a1629224d0c50d0a2229424b5c5150a32143c5f04963858603aa33bc4c30ced00be01791c8928b149412b4929872a00fc6ae913c85cb137c17286ba92471a0438948d19246234486c820b1d05248e84a8e6d040a41f2468c20103fe3a5a432c6bb109312bc239484386321f2e1a182248063004c0cc8a73108e45641a380308f37014c33e4767985e037a35ac01317a2126624c82568d5b0814592849b8d9a078a171c48b10c900ee01d823905c50f8e0af83e307e712cc6dc43e382ba2bec4ad438989b6095a171c09305b30fcc12b41b394b2006600c89b7112900ee01d892102af0db4316403b87c60e2424d800302ba0b8c16f82d905ca0af41b6859f0d5600ec0ab89210b92010406984b31182256c4ba8b290992037407581130ece210c3cd816504a606ca259c2ad1b91110612d8253127d055e1f1800305c60b940ab89230081055e0af8db880770f8c001815f05c60b9401d8db90006024c35a8257000a055c46480b082af0e2416c912102ae0b641c491210d5a0b9417184b30006)) (q (ReplayFast.packedGroup 6 0x1dde7948f190ee712c43b7c0130d37125c239462790462cf48b9820b02d638b40d68047186a367a2d5c5590b2a16ac78e8f270b1e18cc78b8f25051617844118b3d22e6082c0b58e2d034e06b40238f190de2367a2d5c5590b8a16ac7f18595091a46c423790b909c2128480685e50af645ac3d1840f18a235a22e2c6390c663f94808848d217116ae2f085950afe15ec3d1915b0b56189c7258c0b0b8a10ec2708ebb08e648dc25080091ad20f0c6de46278b8a13848d845c58b5617842ca882322e615fc504916b083632346488e1b051605ac91b81a7035a00240078d808b5716542f0882710ea15ec3d185590afe047c2d5858f091a46c458780df09c20b748b591db081e295a2d5c11f247e011c7f285ab08e6042c61284a10a9e35a43bb86628b57011c2f0859509c21414504916b1fd23aec2078c1500fe0ba404c81088ab315fc31d858b0ab212842e2869b0b561dbc3b985e11e3a157424784e10a0a3fa431c86271fba1654593857b22d63aec3d1841b1ad232343bbc3c3228236f2313c5e10afe12c47f3859322d6106c3138c8c8ee715643b785350b56162c7ef47718b6635a23b7c5ab0b163e5a2d5c69b0b8a156425085ab0ede10542f085bd1e2a3e642ae84b109c23e8c1fc87ef15711dbe2d5869b0b8a15642508f151f36157427c84ed0a023e943b68f990ed7129c12b45ab8d3617142ac84a10a6a16ac3b583bf1ad21f648a4838508ea42e47ff876d8c72177c543476b8b56156429a869b0b8a1cec2c986371fd614d42c6857f1e423ebc2ae848f0a0a3ffc2ef8c610c4e393a39dcffd0e2712c47f545ab8d3617142ac84a1082a16ac31c86370b7a1c4c2588f1f0dfe3fd2389d0130dfe3ca22dec3bf0b7a281a37fc48f217116ae2f084a1150e2e0c2f084150b1a164c2cb86ff09623eb478f8fbf0aba13841fc87eb22e6452464783831b7e16ac30e81690416393237fc5e1082a3edc7f98fc900261e6c1988c711fb11a6e2e285590b0a16342c5863b0d3612c47f08f23192a3ec4802855d0a6a18dc2708ff7082a178456083f90b36456c7e1801318e21bf63cd8fd28d3716142c58fe10b0a1a6c7ce412d825a037a34dc5590b0a14d47fb85850d36123c791469b8b8a16142c684712172138437e869b15811bf631c90068d3710542f0847109c20fe43f5914922b63fb47d8867f0b3a370c7e186f1001631c40298fd28cbb08ec90045c58c7632942ac858b0afe17142588f251f3e3f8c805855d091e14d485c85930c6e13847fc900d0bca45ac20b8e530c4f011c08f8b0f15521d9a2e2c5c51f3d183e1778d248b8b162c2e28fe28bef15ec1e187a31ad117162c58559094217147f790b90ab214d47fc85590942403431c8c108b8b11d42478f6917d63dd229ac57d0a06015429a45c1877e32242ded2831ad116b626980de8ab7165c0d38d4902d245cc13f88228ab3162c239846f04b6138423a85ad0ab2156c7998f3d0d9e340479b45ad84b63c94239825b0b16177c2d685031e3a11bc23a847309c2096c8a78f208b5b096c78a455b89c222242818f6f1a023e022accf3911123e2a2aac549182e0e4c22a846f09da0a322a8c4730a6b27242384509883627fa221c53d12450c2e29b871b029e0c2c22144e984de2a6a22dc5eb0c2502760a88515013903b632180ec88871b4c6574231a36e1eac118425188b609448d38442897b14dc19d86750e264b0c34f44bb84c6033a252c2fd041e0d0c0f8449192863c621c8c6eb0327178410282ef03262c92199c58318ae000c3b742cd899e095a165c3410b850ad623384c900360b24959425d8af215dc8a9425b891e11ba09cc4c106fa47d208ec5c9181d03b616586a081c3194435f405d9a061c4a01cc05d10fd00d61928329125e0cac512831f15be0d941b380350aaa156c28a850f15ce2bac578833500722bbc26b865114e61afc335859f01c22bb48db888f17e6189c12d8bc114f61b6c2e2858281c3076c8dd8bc080730ca418f832515be2bc419a832b144a00d42878aeb0a2a2b9c4258ae90a322b8c2aa8509125e0d9c09c867314ca152c12b84d509b2283c0708aed0c5a00e42cf86c10c1e27ba070c2d115c22ba43398adf066a2f9c58a403997821f9424885ed085500d6194832515e200e4076825706520c9401a8ae101c22bb423284bd06562894182825d15de16b408e425d896e053c2688ae90a7a1292076c4bd06520c9401a8ae10656289418f8adf060a0d9c29585270a422b8c5738aeb098203b208ec329064a00d457084c7007212f41958a25063e2b7c1828367023a095c295852115c603b4575411d86520c9408e8ae7063e2b7c19a803515c2131c0708aed08ca12f41958a25029e0c141b38569056a2ba42698a0f04ba15042a28ae514ca14d456e867513de32b4431425d85a2053c40b8ac310fe4ae412e805901d6279400b80d2856b14f4339881d112221ac389869b0d8218ec380411d86520c9401a8ae101c22bb423280390a4e276412b8ae909b214f43398a75141d04663608be481c30ca41928af106ce0ca419280e115c618b42cf80390976095c199831f15be0cd401a8ae1059a2bbc263892f02322ba429e8673236e22348fd869f0d360b3c31d8a7b0e0217048dd411986520c9418f8adf065628941b2830506b6134c50781190cea0ad456e4119866a) (q (ReplayFast.packedGroup 6 0x12bc00787c7908a11ac324467980261f1a1a8c47308de138423a8d00860716241818fad0b3e33f420a85e10b120d4421a87d30fa21fbc1fc84e108e640ac25886b50cf11f4e20a913b070611d41de846f0e4a1f1e25886799f4e166c7db43518bc2302c3f59149227611d43e384708607167c67e84150bc216242ce8fa70606302c3f591490cfe36dc37886c300a6089c1e28fa88607162421a843b10ce3ad2034c7770ab201a431c86370c6640448078889217212bc254848904ad01a63bb82ed0ab201a41a8859f194a2e0c5c8878d0f4a0c0c72a820b02da05a413b819f18fe3f5c02986791fe2167467c88690de23b146e380bd0782273a33cc053194a082c2bf8aa91b8e4b243cd8cf8860714d41bd857f008e48fc33c8ff1186a004c6e3830319f24b240fb842b14ad19e665284150bc2167467c861d001e371c762867f0876452a1a8c16305da0dec2ac859080d31ddc1a8847108e640ac24180690c97011c08f810b0a9e095a034c2ed05160d44238847510c60e1c3e988310c9a01a43748e530dd6364c72c406985da0d44238847510c60e1c239877705161f5c8c2816d03ee1f4c418864b0f6a4524241902b0afa082c0ff8fd500a601a40f98257201a0ba425785e50506402c33c882290c7105469146498216198c087439f808e047c61291570cc6042a1a8c77705da138428286491a0240342f2914d081e105c1cf857f1ca6011c08f8c3522ae0d421cfc2ed09c219243bb85051a02403427884fd073e2184427c48304ad192628284e105161ddc176847510c2192472c8863201a1784427486388ea11bc258850509c240342f088628c931ddc23a886108de138414582ed0bca0e7c25888631ca6395c5c18b910dd6215443c864890c7105c8f483f90fd645cc0b6820b03fe402c7ea859b00a619f47e2486189e213f408f80df0f4f459c12b439f85da0a2c2f2884f0afa394c7268b83082a2e443758b69073e21e436c8e4903ee0ba43d3484f882e47a41fc87eb22e645240b68383041607fc7f78fd50b3a0f040298fc50de23712422c11f161e18743b347778a6a0bb42ac8f211e4e18cc3bb8f1705163c9429a8f210eee3c5c2be8b910f1a215443c816d03ee082c1008e2d1e36011c03481f31e560ba43758c151cf219323bbc5891e4a3c8c5c186270b2e164c3bb8f1e8dab1f942bd467183fe2d5a324c6d50ce2192240ec6390c664452397c43b0e5d0fc644490b9094211d41f885bc902f01340298bae87e30efc54383f116cd205631c863322350e8e15683a280f70f240d6807a8fcb1e8c3c783a90f1312842db83848ee3178c365c20524d9029623784e101490f361b3836d05390e7e971816d073e0f32313c5e1082a328a2f9c415132d17161e481ad170107a63d1878f074e07a41c144c38f2a1e443d187410f1e206c1d38d69004600941c183850b7616e429d84cb0a222b12176c2ed0ab214d426185c50c4e177c36585df19b617cc7c046cba36214147ff45c58a6a0bb47ef44c385da14d42618fdf0b0e3fda261c53505da15643658fdf0b1e3fec6198ff91e4217148d8848d0a0a11bc7ff84c30e751b2e313853505da3c8429a82ed0d9646c47ef46cb8a6a0bb4365846f091a3f7a365c53505da3f7c25085050b2a14d417685590b1e3fec6198faf0b8a3ffc411857b0dd645cc41087a30c921dc40b546278a6a0bb47fc45358a0614d423945f3a172141403482f7090a46f42f945ab8c7218cc87f44c38dd610662c9924516690bfe2ca843b05fd0bb62ac857d0b5631b431385870b1e3c8c6648cc51f62400424691b1051642e4270900716d23f4c02982ed02da07dc10581f31ca20bcc0828bb1161d0bb637585e10c661e343c4878b22e6456c43a883110460fec1fc8c150daa193432484570a82106417684c30ce2489a313c5590b5631b431983ed1e3a3f842c48fe31f56178414586271fce1b2c0b69173104616642cd8fdd1f7a1eae35a877b89e240aa365cfe303ee082c7258a5706c610aa313c5590b5631b43198f1d1fc23f8c2c48fab0516189c25784a90d961dec23846cb8ab216ac63686331e3a3f847f185891f560a2c31384b11fba11d423586cb1fd21eac0b6878b106219343748d928f5707dc10080691f991b2e2ac85ab18da18cc7f08fe30b123eac14585e10afa1bac5b4864d1f9a215c4188053230a20a40b6859d03ee1b2c7de46278bc22224239846f1fd2138423a86eb0c9a215442b915b230a0fe40b6840f083607dc52b8e4a8b5716ac31387ab1fc61f947f747ab8ab2189c2d587ab1fca1f947f847ab8bc2156431385c50b561eac2c78fdd102a164c2cb8fe70ee63ef240ac823104a209c410885910ea20547f384b1111211bc7f4847507e9205634a881508ea192c32382750dd61a145e48fe8902b11bc23890b9094213847f48b1304fa30523d5c59f0ab216443d58fad0fcb12348d887c788de13f4278876a8f57178414587ab10462cf48b9820b040205ac0d381ad0f8e1f94009880d801a36e23f2c57f247e001c0298e488f8f3efc726861d1b7d1eae145857d0b26165c3d58fbf091a46c485c84e11fea2da47e78053047607c40fa81f705d205b469c8c148f571eac7e487c3891a2e7a3d5c01323622fd427e877b89e2095a313c5ab0ab23c7478f8f270b1e18cc78b8f250516178431385930b2e) (ReplayFast.packedGroup 6 0x3a231ec3430b85181618c87de8c07136c35d45c18b0e2e9496a89eb0446133429284f48b7b0f4c25883b523ba312423944bb8b1205742c1409589ae34f2036d1c300160f7c346803f0de2025403684ba8b4f0d6c1b382468b47107c10286068ab710ec1d342958d66125414a455988e211bc27685018952095a261c54f1531125e088810b063a1d6a213c41f0cfd10760518bd4883309840e8835d048d0fde2c9862f0d2a49f21fac1ff22510fc61568b3e87031d64119879886ef18e42ef830c86c3069c186835184fe09ec0ba430d834e0c0e4128823224e45cc88e42ed90122232162c0bd08360de2098c7250c7a2952038cbdf0a5a4a540bf8071026106d62ca83bf0f2a1e443d187410f1e206c3bc8d69004a281c2dd84570a76130c20e82c482630c8c09841138c720c3203fc07f077e33fa03fd261209d01a602b85a0806b30c4071402b80d2156478a8fa10c6600d47cd807f1f2e161c2c791b1091a3e747c88f9f09c211bc145802b0b261654089402b8bc245b44118b3d081e106c8b981f704020e4c721816b1f2a03540d68b43005636d203fc06900fe3e7a0c4c1a7055a05d68cc816a80ff01a401a8f9b0ab23e84319857d17220d445c1878d0f6601fc7ce85891f220a2c0b6816b03ee082c1008e431f2a01240f881f305d20a0c0c2823b1f2501fe3138593022500d62ac80691f4218cc03f8f97006a11cc23786cf09c211d47d281751f2216247cf8f9d0dd6177c0c4864d0c8e09dc34a86d91f4621e41fa878f0b4e0e120c4c85510621e3c41483850b2e16541de8f93186e3e620bac0691f3e15640348fa1051601fc7cb80350d9e3e9478a846f090611d423984f90c661bac5b485df0c9a3e540ac885110ae390c43a9185084e05b40fb870e80ff15640348fa10c663c542be85870b1e46c47ce8f911f3e14041458fa516d2177c7ca8d5100fe156c59e8f930b2a004c7cc407f80ae07dc10586031c86129421286f4806b15640348fa10c663c542be807f1f3a3e7c2c48f91051600d47ca80570b423e9437585df02b2390c06a817503ee180c252836518320e045f79167004e471a0bac4a102da30243c3878b081e1f6c41884090c9a10d41d9837d074a3e6201ac55900d23e847ce85891f220a2c7cf8f150afa08045b48a711f4a0ba428086e5205600d4384407f80d23e7c250855900d23e8431981751f4a1bac2ef876d00fe3e6413a84b108323e8a0bac4a10b420ddc025805708ea390c7ca841f0b82178c1b081139f3212c47d1407f894215640348fa10c66177c3b68f99096233847d140698ab20bb41bd85350eee01a47fd8633022616247fc8ff702ea09dc13a8189094201fc2178e4f083e17047f587130e76129c35b85930d2a2dd43b882b70f363f420c4c535111211cc2378fff09c211d437585df182a21e443788750f1e208441383850b4e191a0bac5350b123fdc7fc8ffb02ea22242378fff08ea1bac2ef864d10aa20c43c78829070a165c2ca83bd1f8229547f541758a6a16247fb8ff91ff60dec250807f085e393c20f85c103123fac389873b08ea129c35b869508e242e45e08fff0dd62fea03fc5350b123fdc2bf8047247e047c03f846b161e037c0ba8c2f004e01f203fc11f008e1284612810b0a9e198c04c839f00fe3fac20785bc8313128420f85c1070e062439d41138a6a1564034877705da3ebc6198113036a11d42448483060611ac3258e4f083e35da181c0690a6a15641768777022606d4244848308e60a3e27e8256836b30cc7d78ffb08e242e44308fff1c9e1bac2ef8159883e082c60441138a6a3fe2034c2ed00d2044c67e8cfb0c6605647f7859507e20efc80687e5174d0566034811319fa0bb40ac900b09622224239846f092e11d4009800d201a3f146e285e50b2e30aa0acc069022633f417685590b2605647da83031f4e06d4250847308de125c23a800d051e36da181c57f002648fc722841723d217a43cd8fa8836b164c1568b1310be21748c88829031e17a42f282271f5205cc7dc415980d2044c67e859305da15648048159002600347e28dc502e30f241d141598afe48fc94a886300a647a42f48fd482270c0c03482ed06f615642bf8b9106a2164441d8113096205c45c18159197240142cd8fc300261e6c91f8fd31ca22c9405f8c8082e318dc319900e82b30d442588b9110761e9420a85e10a6a0dec2bf857d1706165c2c98fc900261e6c91f81b51fb210bc72b862d078a08141138605033218542d18171075a2c12089c2ed06a2128420a85e1060601a42ac81590c662e0c1fb81130cf2328c2c98ff28cf33fb42cc900487ef0fdc7f6859d1f850fde6518d0482b332e42de8ff082270bb41a884af0eee0dec2ac83030b222e443d285e10afe044c91f9295246e014c0ac8e510fa63f4c637820503c611d417790b9200d05663bb82ed06f61564181859106a212bc089929500a615fc91f8b9110761e9420a85e1194639347e783c5040a089c3028199033a186c2b281588227128420a85e10002002c00786790f8e1f443a387ef07f20fdc270864902261f4c6518e4d1b7e3af405e80628fa73fb421d8ec08f8f0dec1c188ed150e19fc6e14679801e000408f87c6860701a43bb82ed0afe167c2c48cb919fa18cc5c18b910f4a0c0c7228047247e047c1a886791f5a16642ce8fb71f4e)))) (q (q (ReplayFast.packedGroup 6 0xadc22d84430c8e19cc34085b70c76075c36e865112fa25e425c850b0232200423d41d782be0adc22d84430ce61a0440782850b6e18ec01d80930afe160436086df0cce260426b825b01ee300c46088dd03ae2214591480f8d020cfc22d8443007614fc0ae86c112b61eec16f86570c7626044bc880f11161c52407c4b90a2649fa339c15f056e116c221803b13060ab43398971100b1eec32b846e8ce705740af8fa70516124412d8fc68c8f08f401c815f056e116c221858102ba1b8416f86471306265413989708c8f08f401c815f056e116c221858102ba1b8416f868112e618f613b895a8b6f00ec5d686ba89e73d141458f7688b719cc33d898288872734340897e85c30b6c3dd428780060a1a15fc4f31ff90a1e1dc84dd100908f601c88891f45068601c815f0d82241448682b711f20cec221888d2572068445b84bf0c8d068601c890d0b6e240c22d89050d82057c15b88f90676110c44986810e3608f447b815f056e23e415f815d02c233547e48fb7050e2f1c7ec822903f2068447a88f311e20b8431e445b920a243401c815f056e23e434085b71206160422d86e0900b024c0018c730775116e0028003228e057c15b88f902ba09cc47b8fa30cb607ac06d81088573057c15c40398d1200ec3488039068e45e201cc68900761a4401c835b22f100e634488050126116c01c86a30e1120261be87b8900b1a2401d86910b021b843f1c34122f11f560b08105228504d60ae81351e951eee0ae8c1e8e431c8438f89c48f7305740af82f10f7206b40d290ba8f73057c0ae87451c051d9e1a186e08e8b25bc457445f9e3222cc78b41db83b6117c4d347398a8a04e228fc51f0a8e095a2e2cdc91f6e40142e28fe68e6f3fcc7fe843b1d8d0176340805d010903860708256858f007c1638e03034e37aa392d2b113dd1c5e6938c9d15591c0e25883b48d730a3c3bc466d8a8e12d42b485068ca713c4244846c8c9f0f0458d46298ece11ba295ce1f040a3b8a28dce3f051638c211ec2dd0479146614c80e48a2f47cc20d80bd0fd61d1440244eb80220eda274c0130331118e08f9204831b0ab40c642f787a61c920b9c0b1189e02ca053c16100a60bdc0b980070222029c23144c1840244a2231c34b0cd9117e0d281ad1e9d0216340808485930b2423d8af501d10cd619a845f0a261454525445f866a291c28d8be2866b144428b851914a50c3e295842a85bf0c9416f40e189a211ba01cc039061e2eb4187803b01c211ba187c03b012613440708882861709bc0e942f1858e22bc1e483c121250bb60048040858f377c84781ab20d9076e6d689691b45065e1be851108f904e622f8511027105e638d8cae82af13042648a0c829f06940d38df8818b18cc14580aa807303141b3836d00721afc2b48708807300e432791ba818b00e40ed91ba810b0cec38b405d85da128a01cc0390c5a0d9c38140399612055c335863b0c9e194431684e90b060d7c124836704d60994138865302f21d943af87f91a76182404281970e3600e402e8ad515c628a453f8b0d067a053c18782c7244101764b5866b018a0bec02e82f0818b25ac5248b5515661ce44fe405d80ba0312178cb4d153a28e439c89f280bb1c6c19a86d32372222c44391b50f760bc450f805d146103165588a4516a62e641638335061500e6042896b02f219ac17d8039018a13ac1f7862913ea2d3c51d8463153d18a61f785370e360cd436991b71116221c8da87bb05e21ee402e8a3285e30c2417844eb83be018402f89d713aa274c36981652141031627580c5066a0cf459940c58e3646e444580c5236a28f431489f689d7280c5278b5d1576118e02f86b8818b223c39b888708ae118c02e8a2313c20314544446388ae28d44f68b2d018b018404680c480bb05947738c5d19e500e638d866b007228ac5818aeb15022c640a783350a824a2c77340398cd614dc01c868700ba279c57e8af314fa2b4c046833b030608c202ec537066a1b4c8db888b101e13ac1f78ae504e62bda01cc5370e3600e419a86d300b900e658089e7144e2bfc25c84630fc600e23dcca2307de28820cbc1970d0e11b20efc1df1d091ce6163816500b61ee235cc2c70fa9077e74c82011cdd065e0cb82fb0d7202144048b6b16f22e2c57c8b7f1662077c39c83ef1d092026404827315492026042896b101209cc5d14809857e1ce441081831cd2202413981651605208656d87d5145d202673d8e6907de059458f46b9810a2a445ad8b6116962cbc5af873903060fbc73d41578d72055c35e85690b0618b41b385eb0e0d1f9600f80ea8d73193c0ed836d0d71194e295870685bf0b7c329829c87cf37d41bd8ddd1abe057c6fc81d507ce069c3efc3bf12311f4e2cb81a702e91f1e29a8c7c8f67015427c85610866101a0f3c59903cd1e5614c8ad71ab6474c33247878b0e31f23bcc47308e21dde256848504ad1db62f68d4700022514204475b8afa199223ec4c508f91d1e1ae836505f51c961dc83b70b0e2a4a389c58b10811c3e1e08a43074a0fec25084e11a9a0e1237ac5030aa1198e2a786628d9f13f442446b7889a095a359c58513bd0abe2a38506836f06dc15781968be717842f9406d838201b234dc25f043919e62a590428c9b12c434d464b8776152428e887b04ad083626e84d90ad2083421646478586) (q (ReplayFast.packedGroup 6 0x95a249c9c70e22242433a88f888cb024c210c23704ad0ca62c086df0faa1b8215ac6ef085908de01c85810a8e1b7a044c08b120222ac0448950822f08f46cb405b846e141402d40ed8ec64a848da886b022e236c47580ed11c9016e01c805b0bb5099e12b84d3019e033413687348493057c0b085b6846f016c01c85810cc61b9a02dc05b0142027c38e40c38126095a02dc0390a9e024c396805a80df030c6008757133a26cc4d487f70841016e01c854f0126016c0378249019208da124c3230126057406d812f03d6196c2e5423790de057c001803d02ba01bc10f81d510aa016c191828510ae15fc1cb823706ba0d7c14d81a10d161ba43168249122a0c5c4cd42498b5e06ca11bc0390a9e1bca10fc57f1aca35ba0d9c15d02c237e46f18e031c22178c0ac8d85023e37520a4c15f02ba075445c8915124e0c5c16882371bdd01be0a490b90072153c4ec806e8293016c03780390b022e6c0a480e308d61b9a037c05b0072153c04985cb056a01ba0a4c093068a21845fb406f812616040718bf70dc1016e001886f007a215c01c854f012615fc002815d02c2016c02c807d00de06cc10f8667029209ac10e862d04ae0d9426882eb0bad052606e86bf0492099c0a4421f8072024c15a41b380de001402d807d00b221bc42b80390a9e05740b0870b06520874124826713b205262bf85d501ba000c01e815f02ba076c45c8915124a246444d8157058611941bf406f800a016c03e886f0126057403786e905be05248de8871161501be01c854f012606cc03782b501fb15fc0ae80fc836700e42a780930afe16040ae84bd0dca095c42584d101fb037c32f81ea80b700e4049858102ba016c24984bd01fa07ac09681b308d61b920d9c093092644c407ec05b092621bc001803d043e215c2bf815d03660b7c32d80fd0bae037c585862c836700e42a7805b092612f42bf85810dca06cc5db44bd82c21e72249c4bd02ba058406e845b09263d741058f408d7f000c01e857f02be057435f85d1098e075417346bf8afe057c0ae803b09a22d9435f44c7800600f42bf815f02ba217c2eb81db10a112f6394805b000621bc01e80390a9e024c49a87c51b4204b415ac4cd04ad087e049815f02ba0b6c42f81d1079a2c2c32b812c80b7087c02d4293800600f40ae8935125e1f14594421f8072153c0d9c0930193134412b405b800621bc01e885702be05740b082930366032442f81d504de0d9416d859f0442037410f82b5133e23144ba88e1114e016c4098e32856b215c437829303660324001803d10be0b6c0af815d03aa167c0b0826f06ca088410f84bd119e22c4407896d04aa0ad225ec857000621bc01e86c1052606cc064885f057a0b6c0af815d03aa167c0b0826f06ca088410f87e701ba131c43a88bf04e6230c08388cd097a234a43ac15f02ba05844098d5f1c6607fc79f4813855a1c923f3c8c111461f9c46e42ab82be05740b08d5f1bb607fc6c04237855a32ca10fc0dd000600f40ae8941126a24bc45d87c51b460a2c40940c9800600f411b815d02c2249c48a89191172226c46b871f05a2006c23380c9043e243a064c15f0626095402d80c905563602407c15d02c222c4475805b043e2502220c97f0b6625d20d9c00310de00f42bf819f0bae06ca149c86f10ae03f60af8003007a05742bf85d103aa058410f80fd123222e4487889b062e235c00d805b1b0903f60b0815d043e15fc2e88003007a057c00c8441101e0a4c2d78def1bf238441028941126a24fc4988465055a03f2407c15f02ba203a037c15d05be01ba438c65b01bd21be01c854f10cf024c16640f581ae03d242bc03902be0adc2a781478126140201cc8890126215c12b80390b0211bc240814716da0d6c38486e090c3058417c831d0632037242fc57f02be057490681d504de174242ec57f02ba07ac14d86fb0cbd0a4e45a88bb00b6225211bc15302a2225209dc003000a160411b8292826b244c09d81348567057c1594857a2ee00e242ac0191136297c45c48518afe175c001804102ba22e44898919062e226c00d8aa69083057c0ae81da90631a3c418897f12b625e43218f8c9063057c4a18fc890433fcc5658d629033120412b480f9b024ba46bf48018b02170c13386e1065208922d8c15d02c20d6c672405f80be200449b445b82ba05842498e348887116c22189ba88b7116c4de867512f516be2d789c50b62267a2d7c5af0b662672392c2d10e49202600180051439200602f880111b120167818ef7082e38aa02fc05f00b6201202fc89700be238a249c49303fe080471e43998afe0e6445488a7101222b22e5c5810202172a402c8a910032554030889c8f8b227400d88ba8ce738441008df88b9703fc37242ab85561f12047cc6b0a1a2062045c08b11ea023444c408b811e022c44f430b8076057c0ae85cb0615191e0af81611fb23f241168ec68b6f098c123453f855a403a1b8c3711ff912e6001815f02ba34c223dc15f14b211ec0d289ca88f7057c0ae8a591f4e06ac7d8423d82be057411e81ab035a3b6a11ec15f02ba3b840d28ee483af05846af82ad1fb106862bf815d06460a6c5c2829c82333e4c1568fa28073057c2c0815d007208f408c89bd056e25ec33a89bb007606844b382df100a1b820d0c15f056e09d44bd4119847a068429f803902be) (ReplayFast.packedGroup 6 0xa4e02d800502c201f61b2857080c3133c26884cd0126000c002807d007a0a4c42f82d50d1610cc03081791349097e0af816104bd0b3e039803904a61d5212fc3430bf1094e01c85810a9a0d3c1738316846f01cc0498039046e160423592aa846f037c07282dd0f7504f626685ac80e700e409e84d300e6133406f4073807204f42c086e70dc201bc2358073000a168209ec075018501ce2bf807309a212a4187815f056e05740f58179027a262a0bcc005010605740f5825f00c2250449d892e80c3057c15b815d03d612444ad88dd00c2146a09ec96504e625e2074c005010624e447289a500c2116a06dc15d03d60db4136826f098d022e01c815d011607ac06d8581053a0c943dd86e501d2134c11b80c281d311ac01a40db8006022c11b809300720b7439a805b059e00ec34582bd0d82036c2ab80e911e2242448688f9116e19d42a0833b0e222404446828d25721f9447e40e98126150c2a289b11256260c1468d65137d036e045809300720d740ae83cd02be16040b080db010e091c3098619051a359431640db8d82022c16782bd00760b74074808b05ba016c16782bd02ba07ac03786c111e623c448688f9116e094c19d815102f20c541848313121623ec46a86dd01b611c2074c0e9027a27c419c898281d31df43c092b91122271c4e688d3099603a211bc093226208da047c08f02af23fc4d787bd138d022e049832f0115023e0ab808f027a1dfc3c087ff11221c544d88c6b1385055e48089070a1a31ac1f7917d0ff9023e0a68355067e0ce44d889cd1386260c22b808f05ae132c469408b8072219c045412f883e0de204dc64506b1022e049809b02ae0d9c1b68709046e095c01c809302ba158c26684d3011600d409741578072055c2698395069e030a1cac09b02ae00e426984f7000615fc1ca835d00761a2c25a8547046e0c5c2978a8501ae127c4948a60862f016c01c800502c2151c18b43958072160406182250a9a01d4173c3430c31055e04d80390b0205741738157006a1334061854d00ea0d3c3e5861882af055c04d82e7044a00e41a780030186022c195857f09a2175c020806f02be057431681db02690d3e11b831f00e90ca6195832885cf00ec173432f846e4aa403a41578072024c2c0835b02ae11ac38486de82af0d6c04d80390126055c34584d105d7095c384823682af0d741ad805b0072024c36092ad02ae04be85c812e8137016c01c80930b0205743608565065e0d6c1ae83410dc201d437382eb1096026c0ab90b915190cbe01c832f072a30b41a780e2872b000c0af87a900810d3e01c84cd065e448c06e846b0126364c1958708865f00e4049815f065e13345ff82b6865f000c01c809b00820d3c2bf85650bae0a9c250815f02ba0e5c4208913124e247c5948643065e3d4c7bb83ff1ed50d3e0af84f709560ada0abc57f072e000c02085d702be05740ed832f12262464478892b23fa247c46b8ac708c20f2c0ab814d0a8a271c28a8ca0862f352c03a42eb84ae27642698034859f16040ae83cd05a6181414e83250dc1097e0ae81eb12c224ec4d5421d8e5a1cd2045c4cd09a6057406f84d10126000c2bf815f0e6a175c25481db0922245203ac0390b02151c373406f8072024c2c0806f051a133c12b86bf046d01be037826902ba058403a808b04be12e41b2821c84bf1ca40378075019600e4049858109a6095c2a682370de61c2c30a408b8afe00e4049858101161744268825984ae05262a68610811701d42bf803901261c2c11b825709a2175c0e785b1100101d603a82eb0b6e022a03ac039012615fc03a85d50bae1c2c268842080eb01bc03a841d0de609a4316806f0b0215aa03ac06f069e1ca4037807500f2016c01c8093000615fc0af800502ba02e42a68257099a134426980df0b96175c0ed80df0afe0e5448f891912360df47b38da9078611447b1408b8afe057c0ae81d505d600ec2e8406f80b6000c002806f044e02bc01c8465099e134c01e857f09a205842e585d710aa022c0a48c8b029d05266fc822d1b2d022e01c846509a6133c001803d0b9621542bf84d10bae057c6f7814f00721194267857f09a2000c269803d0b96175c645406f800600e423284cf09a600f4268805b0afe057c002806f0b96022c2eb8855029237ba0a7c5af062d01be001803908ca133c269803d09a2016c00285cb011601bc0a4c65b0b6616bc30680b10de501be045803908ca134c2678003007a172c42a857f09a2175c0a785630dde133425b872900b207dc02d84a1000a380c12c8149010e02c422584510c1a382c70384fb13c6103c208841500de0e620a4c25f000600e423284cf09a600f42e588550afe13442eb84b702be05843798cd70c1a11ec0a4425990aa227c4a68957117a244412c8467059e4aca045c03908ca133c2bf84d10006134c01e85cb0bae016c002843501621bcc488808b0b66045a379c15f0b02058458887670d7f1c2c30845b3929a255c2d98910829f000c26784d3007a158c2bf86ef09a205740b085cb029e175c42a84351be60edc1f3414f8006133c269803d09a215fc0ae81610b96175c42a8df90cb6053c6ee465b923a244430683168b97133c268857f02be05740ea82eb0ba216de1b286f888cb1194385805b0126000c0af80050b0205842d884bd1622184a25ec0b108a6))) (q (ReplayFast.packedGroup 6 0xa2c16142cf8c56174a165c6a30b0a0b261f285d6858f12348f242c3835a05aa118c33d046101c62c78070813b131404e41898b360622155c57d17550a5624a8d72852718bc67040a78a0a029a138c4450ed9017629e805c84c7131416441138bce044a12cc59706ed09562cb830c84a7004492540c788ce031a03ec47500f9092e2f18cf08493143c62c42478bc6168a120c807048108f602a8816846f18dc40a420b89ae29ca101c5491e1507ee2c28d0a83670b54165419788a213aa0bcc4d51289059e08a85fa8293178c638408f8d46161432f83251a1501de116843b0e32470458e407584021e3495340618b2a20a202dc59702cd00e60b0815d02be15fc00180930072128403080750ac6133426884d3099e1994047843500b6089c03b8b0b23162174306824705b623a46b282d30d16053c228873510aa38546f793031c0d01de02d808f00c200e403a84d10afe133432f86e90cca158c26786ef09a60a5409e8139083a217c42a8076827315fc25c808b8c1a174203bc285043e217c3f4814f036501be00b801b003e107442f889a80b7023c030803900ea13442bf84cd0cbe1bec332806f0ac6133c37784d3096e024c002858102ba016c4968957117a25341688077129e10ac21983fd00b2022c14d8a19113e119c12a837e8117253445e8093000605740b082db1aca1cd448885b3003e05e203bc03900ea133c02d894d09a622f4266895309a215fc03086650ac61bbc049800302be05741be807710ba0b6c6b28735058e244203bc03900ea133402d89530a22133c4a6837d09a622f4268895705a2018431d857f052a11f400b801f10be244202dc061007201d4268857f099a197c37d805b09a6022c332806f0ac6133c37784b70c76024c001815d0d82052416d829b10be04f400b803d097209b42cf8225065a01dc0fe81fb068204e449b88ff135626bc4c3824b138e1c7c10141398272268c4e68197137104e638d813911fa24d44cf8985138e092c101c2d1061247b209cc1391212240c0cbc2d1032d04e638d8545138e04e444689b523f60b4435041fd811622dc46288cb2406234c39c88c680ef01dc21941fb82a203ac3b092a1110e21ac24986a11399054616182d112fd05260a88148831707f45e341798ce6378a0a8c15101b5055e2eb847a82a301d401c84ab02be0adc03784d10afe133c2eb85a90006134c2b180930e6a01842668665050a197c37486ef000a1604316833304e22c2c2158855027a020415581b30966110448a4149807201d4268857f099e175c047805b0006001406d862d04e202bc2d091f081b71604309408f8e3a000c049803900ea016c03780610ac613442bf84cd0cca197c37486fb011e036c0438267099e0edc14284d3094200140ae8161044e448413189dd053629dc345813d023e067c2d081491abe05443c8917302d605840ae8fa882a31c640c5859b21b505260af81490bc6055a0a4c15f02ba055c0a4901b203a054480a4157a0a2415c81781518876278a0a4ccf122fe05aa06dc03900b601bc03a80610ac613442bf84cd0cca197c37486fb011e133c00186ef09a6024c002858102ba1b0406d85d10bae3594137829b044a04f430c8843048a1b9c13385a10a0a01dc7618ecf1da610540ab40db850a15fc37784a10126000c06d873505b612e206dc003076e057c002815d03aa036c05c82270fd21c840a78149220e3844860908b214505260af815d03aa000c1db81610292243c49a893911761ee4178837d003e354c1f3414982ba000c1db815f02c205248498de320e64204847820303f60f0447e8999118a1e5c2a18a96829305841008d5f21ae422c6fc40db82be05740ea81610ed2036c0a78eef1e120804770408f899e000c1db85630afe1bbc26984d102be00140ae8161016200f410f81d510aa023c04480db1b3236441008d8c811f057c0ae84cf09a2087c0ea82850ac615fc37787e92242053c14d81b3027901d60a4808f010e00e4049858104ae01d4473811782be058408b408f8072024c27a805b0072024c001815f000a16040b0808f0292095c28f807504a6239c2da8343227a099425e8246829300e4049858104b1023e002805b0006052405c8245012604ec01c86c104ae14cc2a3834f044a00ec04741498072024c0af858102c2095c03a814911ce045e1a18b4481d314ac0ff82011c55036e0af815d121e24d408b823d0e89030e0ff820b1de1026e31b8066811705340a888b680c3018404d809301160baa04dc35b0651022e04987090072134c26680610116024c2c086df0dc2300c17080e280fb026c1ac863f12d901ce266847080c301cc045807d0686018416a917880c301f401c805b00de022c03982e1046e0b3c12980c3099e15fc37780610686092426880db099a024c00281610b42046c17c8365241a01ac216817901d101f602d8073000a0584149835d00f90a4e2c086190526112c01c806f011601cc11b82cf04a6030c267857f0dde134406d84cd01264834035842d01d21f8c0bcc68b02f10a4e2c08619007201bc045807305c208dc16782530186133c2bf86ef00c2134406d8093000a033c041829306b61c24187429380de0014045803900e6094c06184cf059e08dc26880db05c215fc3778061019e020c2c0861901260a4c112831f061f1b7c173c3fd0855) (q (ReplayFast.packedGroup 6 0x35c30c844b01b225cc5418a6c81b300e40b0820f00de26542c080d70c32017422584f7131e14dc4a580a1114a093c0a980930cd2095c25b833d0c261c6c0af815d01b20ab41548183236e245c4468893061609bc8fd8bc713221a7c34e859f0512074c16d895c81b300e40b0820f00de26542c080d70c32017422584f7131e14dc4a580a1114a093c3348087012608c433a82d91321035e037805d015a027c001800502e62324037c03902c2083c4ca803902c2083c0af80d700de001401c8161041e000c8a3833f0a8a017404380930d0219d44f8898d13221e04268803b1122095c2a3812881af001401c8161041e000c8a3833f0a8a2f6c02e4085807645e2037c2b712e5017604280030072058410780050a3645d406c80f712e60174049828d130a15340af825709a2035c4a59121027201bc34583f281af00e40b0820f0a360364049805d0a9a035c12b84cd131613442bf828d152603dc4b9898502be1a2c323850d055a080c7de837d130d03de04280030072058410780050a3645d402e809301b20a344c284c90bb6451c2a6815f09220adc3438995129619ac4c8833d0a8a0b448db8257111a13348fd898b0d3a19dc31d8cc7054a257206cc0d700ba112406b803902c2083c06c846f0822146c4c6898501ee00e40af8f991d663e947c983a1023318e41ca40f782c23e5206cc0031a8e035e02e8039012608e4536876b08a9021606b805d010a143206bc05d0472024c001825708aa134c26e83b8810b1524042405d8a36160402e8618810b024c3d3405d8b02001406b840d081201741a7803902c2083c4c680050006160406b840d0cf2451c0a6815d02be169c34d8933132a046438d833f12e61a44340808503ae3f247db889303f20aa40c540d780720584107898900ba035c2658287131a265438e811912e61a44340873681af017423984d300720584107898f131200140018145228e150c049815f132a1c7419f85a7224204644b98129111646d407b84710aba036406b870512ba237c1888248825300e40b0820f131e1c548db86c50cd619d44c98991041611c208cc15f0b0205842d3912113a2184202ec129007205841078003000a160428d91750232263c265898d132a12fc30c849100ba25ca290ceb91f9e10ec7e841198072058410789890e3a138401c8161041e12444b9815f1f360464759843b159a3e62248c15f02c2124228dc03902c23e5427cc2ef1f49132e01c8093055d12462738cd6828b05142ed847282531604002840d012613e40948256825b057c0ae81db1b5a36ac3ef8da88253160400284090126000c20584910dee04f4241812d01c613440948ef3007a087c40844918b02001420680390afe1244240846f09a2199432f83250ebd12460b0800308160edc01c84cb093e057c0ae81eb092211bc6b184d704e632dc27ac5ff12ed124626584a902be0adc0ae81eb092218f2265c00308160edc01c8161041e057c4c28989099613d41ce898d0952146a265c03902c2083c0af84810996146e15b8515892225ca287cbad04ad022e2bf808a882300142c084108a1b00142c0855089ef00e404985490a0d13d60ae81eb00720584107849f09e62572276d03d05de4192275c68919961a42265c55909f211c21e8c48d11020e4c1ea83d1091a12b41c983ad0ef2095c29180e8898f114430c43d188fe0f441c944c58a962122255c52518710be623f82f8894b3dd47bd86eb1eed127e81c82ef20a9125e1908220892b0284054803c8927494c3ac8cf488fb109402a87c7092d09c6253877704e1101e02882f904ae0d8c20344659ff63fe43758ffe87d3162c684852115790c3e12b8465061e161c1f4430f890a0c3a233c15d02be0752232c48524590ebe1e9871281a7034c8ca83af06da4b5a230d2bd04ad0d563fa8354814b12c40528acc885b10b41dc40e981ca03a406f445b8b9a47da1e2c41f078911162c48374880b2cac399427185f211c20bcc405088a40b40bc800123aa13e42358270880b101423842f989f20be2202c4f909da176412b4179888a17b41db8d47095a11ac0bc8404878b466c1e24457a19643441d190ce888306ac2cb85b881d30b745a340c381d238840618edc885b0f5c12b4429845a016a210c1ff230a34aa20ec3d3032d00760ff8417003a0fd21fbc3f7188a0a4a0fdc1fb18f2349a032c4150c0d00763d2879f0e921e3c8b98065070600740b442ed819e0bb406941af899647ec95c89ef035e03aa208cbb909aa095a1ffc1a7157d0ff62f1820122e102de40d91730b260f240d68b97016d0fbe31a85e510590f9e27c84ed187211ba1f2c5e70bca3a121e5c5e12276105488f43998bda20e21cac5e715150e3e2f382ad05de37421bfc0550b410de696d8abd06ef12842708b2686df00e48dd43558fae2e3a07ac4d901e90d3e269851e86772444003423f85b6210a019c033005222fc0034217842e0124364407980f21f3205cc04d017106fe1778ef0836f3c34884843b222505560df857d0d56174c2c081b7071e188a05ac05706e605542258a6f047e15bc3cc836f01690cce2cd917b25810cbe0238d56865b0f2439143298afa4b7218bc5870ff50c561e884a707710c3e2148392861b179c2f490f683e712940f943098c52039217cc4ed04ad0bc620a913b070611d41de871685d7) (ReplayFast.packedGroup 6 0x1a9435782b30972119c00f407d80ba00e404980050e0a0cac18f8109021e152c16c406f80fa01bc4b2408385aa217a040c35f06ce0bea037c07d06b219044da401981262704205801880d7057c15f8fc88037000c01e895b12be22fc450801b01150066035801908de08e401c809302be05740b0825709021a2415b8443201e3f648098fb71a3a402a035c019012608e428740378b3a00ce17781188033017401c8093000615fc2a68019006e095c26884d3099a175c020803304ce03443b48c3d06ce09a458586650e0a11ec09a4033803200dc00180930a9a095c26980410afe13442eb816110aa00cc3068dc30b6636ec0af8b9d1b7100ce42a8003008215fc2eb8032806f1534049872d0a9a024c12b80190a9a0174049800309a2133401b8c3d01c6099c16d803d10bd00de26684d1003215fc2a6805d0126000c002806f10be12e401e85d104ce00dc0a5835b00d6192404086f9010501ae094805c806f00e42a6857f09a201bc42f84b901260064001803d04ce01640e6859f0272005c266803702ba01ac042835b0536199438280a1180611c2050c4cd09a212dc02e80050216020419a80af01da0544075408580ba001411285c3063a042c0418081894e305a035c05d000a04241a6806a80df00642bf8a930a9a0174049800506ba0db41b280f70296044408489db00de03442e582e7010101be890836d0b02073c8f540378a9a024c0af8501056d00660af8019015a0ada00cc54d0126032434580188067053c6e1401980de0064043857f0a9a024c12b84b709a2134c019885f0bae021405080c7066e00dc23d88b8806f217c2bf85d702a211ec4788137006e1df2063c93d118102862bf85d70116296448a408580de024c2a6825709a200cc42f84d30032021c2bf8a9301422154042839b01162454126897512fe245406388a2810b13442bf885f0bae133402e8471020204f4096406b824a0892019c0930a9a095c269806f0032089c24a8033069a0d6c2bf809304ae134426984b90ba2000c02081cd0b3e01ac00b84cd096e021c04282e10c76197c4db81fd02a203ac3b092a124ba21ac35089cd13e22422042c09304ae133426984d1096e021c02e80390afe0014071866502661c140858503056a036405740338126153412b84d30006010403784b9039a167c0358495002e133426884b7010e01742bf8005044a0c140198319063e0c740858503056a0cd404280af919601f40fe408582a202bc621808511b900ce03780930a9a095c2698003008212e40e682250b3e125400b84cd09a212dc043805d000a0424191832b006603660a880af010a25fc4bc883f130102be00180051212458441f890a8067000c01e8041000a230c4608273006501be2a6805d0126000c002836501ee01bc12b84d3099a1254020806b02120b6c071813280df036407b803b06da0064113854d00ba024c001857f000a01bc2eb80ad04ae133400f813d187a0bb40578129820211c200fc15f02ba076c48b89151286007a056c54d028d022e0af83f280df036407b803b0a9a024c23382db0b3e095c34584b7099a038c037894301260d9401c857f0076199438280f7057a25fc4b9895b130625e44c083070c861b1c2898aa280df057c28a801f82c2357c01c815f05de3f2a00cc019129a01bc04580d9117a02b44a4801f02520b6c07b894704e6252a00fc54d0126032400f41298072000c0ae8161241e0d7c1b3826d05f6227c4a5801b135902b60af815d056e139c3438d67003f2534001857f02be001419d85d70b66007c6f740a381ee1f8a045c019129a021c001815f002e036424a8041117a23d42648085129204a41a082d50561021619c869712c501be037854d094210d4049800313c6067c10e84a1086a01bc4f1819f0a9a024c2bf825709a2055a00cc06f0a9a128421a80930006028c0428ac913c60a9c0cf803f01b2006425980c90d150216051815f015a036404288551b7102160af815d08ce0984045803b03a101be228808500de000c0ae8161015a252c06c8041007a01ac136862111a224b207bc03902c21d1a056c0930006001405680a3007a134c25e40858a9a024c12b84a70126153412b84cd09a6134403780f71296028c04240f78126153412b84cd08e2134c268857f152601740af815d020a04f40a281d5029a028c07b414d91da25320a2c57f02ba087c045866509e6251a07bc8550c1a03da094c15f09ce0adc34380d90cd6021c02e800302ba1254020924310a60b540e9884b12ae22f44ac88f50b3e127416889f110da1a7a06cc54d0ea901be03780d881ef053c70340d9807205847e780d785de3fd2042c0030afe057401e8dbf10aa119c10f808b128e038c33284f280df024c253844e80bb146c02e806f0d161a44268809317fd0176037866b00ba00e40b0820f0006057c00280d906a60d5c042899101ee2a0c4ca914701ae15144a591b7048a2234158885305ae245c0d7917481ef333c03740d980720584107899500de19ac02e803902c2083c001815f000a1c6c06b894b048a02144c886891506451c0a68545067e46dc446888723f60ac415e82d705a61efc8ba895d051221f2042c05d0072058410780d71296091404240d780ba024c2c082270c32114c16c805d0126114c12b806f09521a22037c05d00720584107858100de))))) (q (q (q (ReplayFast.packedGroup 6 0x17625884ad094e122c1f48256807b0a443a9403b80062aa201cc595077e17ca01ac003155d007e2f0801b882a029200cc68909ae13aa003c003000d001621d91968007020c00d8005000644848d94005803e000c00d801902be16040b080ef0106169c002834b0c22099411240058126007c00d80f104ae001400c805d09fa154a00fc01b0126007c26c825709b203d48e380f70139007e237800580ba024c00d84d304ae153c0028547022200642c080390159000e00d801900ba00e40498003000a007c26982570a9e151c05c87750221007e02e801f0036024c002916704ae04fc27e8110803f00d401e80f70036007c00c805d0072024c2bf80050b020584051868f0c32110c1a1884305f6198418e831b0076041c09f809f081a095c90284d9041a01bc02f8ea2807700e400c85810c32006c02e80930eea459c14740358036006402e80390126000c26f8257027e02e43ba805d0126006c26f828e8037024c00d803b061600d403e806a806b006c01d803500320c2c2c0825f0c2900f601c8161010100ee00d809300d6000c01e804100320edc01a801b007615fc2c0856300e60ae435e85d5010a045c3b48855011625dc4518949011a365447384f4810b00d4001801900ba00e409f80b909fa1dd203ec01900ba000c0028581027e15ac058403d803600ec04984db04ae00f403986bc807b00f400d4035803600ec049800300fa022412b80730d7a00d4020803d8b92021201ac01b006a01f4044803b00ba0014088809304ae01cc35e813f0282043c00185cf039a00f41128125019d022600c80030b02136c020830b0c2101f600d803b00fa0c2c906826101b501f602e8005006a044400c801b007600e4049800300fa095c0a0813f0a9e01cc8bc83bb010a04743b488550116260c4be897309ea1b4c70440858032248203ec03500361344239403580ba01f4080801b0126152c12b8085006a007c00c80030776160430c84d701be136c2bf839700760064001815f02ba2fb404f813b007a074442a808903d61abc096408981be15fc3338dae80fb024c00d80850076006402e8003000a1604084808922f2025434886190c220c2c132811d0082089403e812506d10256049801b00d7095c26b806a81130174001801901420d7c049801b010a00642c08083068e01f430840858a8e032203ec01b061600ec0018691023a29dc020885500f9020e00c871c80e71b3c02e4035803618ec01a806b80ba024c23884fd01c100d601d809309ae00d44328256806b017404984d7051d006e00f805d0126000c2bf815f02ba006c03580350692028c15b82b105aa0b4c3308073027e095c042806f099a13542eb804103b6020a042c4b70afe1984335803902be05740b08f5f1ea63e3c7a682ef1322230c48b81a510b501ce0af82b70cde1a2201ac06b0036007c049857f00e6152c12b80950cc2022404a809300d601cc2a582570ade006c00f80351096021201ac57f0cc2110c41884d500690256049806b00e6152c12b805d0202006c00f815d03d6120407e407380d601cc2a784728113025404440738126095c039847280d7006402e8039000a160403580ad022101ae035884b003e057400d857f0cbe07ac044c06f1e4d0216345815d0afe197c0f58039010a250c4bf898112e6260c4ad86410d8e3e3a042c57f0cbe00e40af81611abe3d4c7aa82ef198d01ae0af8cb700d5020e0ae81eb0032000c1dd89130d6213ca035c01b0d1e110c79440358032000c1dd815d1041006e00f805d012615fc0ae8161010a048408f80af0182006c035865f01c600d41e682d30436020c2a382cc80d7006c060809309aa212c03582568037017404280c10202047c00f8019000615fc002801b0082175c06380b110aa033404491210342038c330884b09221a3c1f140cd8072057c0ae81611b2235e46c68d9d1b1e365c0ff81a70bce0bbc8b840c78032017400180cd1d1e02e200dc05d010a030408080af023e048400f8019000615fc0ae8161003609b48b280cf0172031c425865f01c60b6c01a40c790a6020e3478443018d006e02e808501820404057811f02420064001815f000a05740b080b1007a020c20c885f03aa02241b682db0b3e086c071884b0d1e3ad475c88090516006a060c0af0126030412b80730ded031e01c815d02c2404c7ec8fb71cae0bbc0ff89328183017400288c9022102be02e8085003200e42c080ff020a02b63ba8618810b00e404980dd010a095c04e82c10a8e01aa04ec05d000a3582042c48301bd007e00f80930182031c04280ad0a9e095c26784d300ba11c408080af01be0064345894312ee23044bf898312f225d446e845902a21c7c2a0809c815f037c0af8f18815b11bc042c0c7003e030406884430032000c1dd80390eba1a2c05680af02ba05848098fd91fe60bbc4c6898912ba0e74565898501b202141b840d981262062063c0c1015a007c0af9179018e32dc068c54f13b1031e01c80930afe0d9416986650e0903060568039000a01740578765021102be01c8161018102b601c809306b61c1a035c15f0d120adc3458085088601aa050c2450171007e0498039003e1c1a042c01900ba00142c084fe80fb000c00c83b7011613d46df401f80fa19440ae82df00760174049800506560c7c0728109021e152c12b84db09be) (ReplayFast.packedGroup 6 0x36c07584751f3a3e9431a8b7b16e64142049cf9b00ce0284049809f8026027a049c0931f21027e2f7865c80f301e47d1409d8056028a04ac4ef205501e604a80a100ce3e6c09a8079013e027404d8f9e81832e440a4409f813e04542c980c0826b405c04d9020822b40ec096905c815f16642c9904e81433e5c050805f1f22019c7d18f9b015e036c7d28f9903ce1e8c3c7915b026a10541c18d13047604543618d3e826b166411d81150d863b5c09a8dd6815f3e6c057813b0c6a04f409f859903ce0fbc3d191850e621ed40a0800b001e04e20a0c78f0e8202bc66e84ed2602089c361819d0332375c153819f07822eec1418383004a14441458262827f414479a849f1a3a10541009053235227e209ed039207a079c20a878f22b619fc6898dcf197e3b3209dd04120ca415431b80750b322b0483384e10aba3cf209ccdb51d6604d621d8c62825b004c67640f58bca004c17780f5054e0a0c3d687af22e644d40b58ce3260103d62f280130336411c0cf822702d645fc98040a19f2e019c009805f1f223e6c06d812d01ea04d420a867d04762ef42f780490142184c0cf878d1076186c50986011cce1bac73241358026418c145867d177a01240cf8e6302d6105c673412d9f36024e0098f9519da3e7a03cc6370125019e00c8f92808301e4237401b8fba11d43f78bca8033019c00d8041003203bc0924019825a006c020813500323e647cd80db1e2a12348d8846f094212bc283836307260ef41d487db026e209208cc78505d5006600d8041026a019c09c8485003211ac5d48d9306de0c7c08c413988de11c425482a0826b0b8c00d412d8036010403380ef80ba12c4067c01908dd03263988c7e80cf006c2c3801f98fa3c5200dcf9700363e6c02f80db00823e447cf812900fa04948fc812d026a0d5200dc05f0082006c00f80f5026d007e00f8f9b01b63e7c7cc859d01dd007e258847308de29b481685670ff1006e7cd801f0036032409680cf0402019c09bc6390c66419a09ac201230a1cc40b6827918fd033e31c90648193033c2ce80db23f2036c4139135104645cc41487b1104a449c832903d01924c0413a818302d5033e82a90512072080468e806720a5006e7cd80db00363e7a00fcf9b01b6409480b9021003e406c2ce86392036408459b8ac11046209c21d9149106e44d406786ad1cb504b631c9040825312c4239846f14da192c381902d001a0faa092c59d0b2e413a001c00322a904860018c4a823b000c1cf411980060aaa08bc0031a75041e0018de8820b000c12940fd80062d8a073c0032521038e0018d0681c3000c8a040d1800648da066c0031005031e001923e8147000c2c140978402019a03cc6550d11019e20a85e103f611d41e592670dd20a145024043800616142c1848f0aba1b6c69340418082031c7cd806700863cba033d033205e01e4818862f00ce02548134079a05e162c08180a2808301047d1404380f2038a020c105012e031c02080431f3603f406d80e7019a166c4129127055a038406883ff0af6456c41687b5104a1f6c827905f00560a2c3a782831daa0bbc3db903a81cf0ab407340fd9f3603f408c802b020103f67cd82ad01ce36d41e88a5b001a2fd4256851f08c1039e066859b0242179404640e3891a038c8d8407987a212348d8836308de12b42834043812e031c082810700833e6c08e81171f36039c02083df1b69010607381250b3618dc1f787312322161c16381190d1a0f7420782ad0252067c2eb82e50d760104021835d06ca0004004807905fa063c11381ed1f3e03f47ca4129951e3cd2092cdd907be0b1c79e40e78b36005c0d28119058e12341de812107de1d0c8c2802501ce05aa090c1a50b36419c156828b02e9045e0018587091631f495292d50bba368431b8116823b17041e982c7023318dc79e8da10bca045e2cd82ad011903f62f2857b22b603f45fe411183562afa082c097204a3e6c2f280c7020a407c156810720460a4c25088811e59041e24592db157a0fa41574105818e161c63e8f2c812f025c7d14101801a296c1ea8a93076d025e08080971f21040607f80c680bb017496d40ff8006345a063c0c71f2d03f6100849b13f503de20b8330818f031c7d140f58bde020a063c0c700fb000c2f7807c81df208c2bd914922b62e3c7cd40ed882e344a075c47101c719b423740dd85160372070cdd518d2374a06ec28302da0ba40fb81ee81b717942f0906481b3098c01240d1a0aa31a483040c780be3e6c0639015206a409c817841504020bbc68e89f9206246a479740cf8006406c8108ecb082a450433f8dcc819b18bc31a9066819313b40649050816310541008ac1016227ea064c283151e05940f140c79f3602bc2cd80c18c6e15ec8ad8823229202e65c78f9e81631b3493640af8bca17a482040ad882e47a2051c09b204d02860008cee813f17842f4903c813b40f481d90390c6e189a04bcf9b012a025c31b85e900ce095482e40978b3640f481d82ad0c6e17841ff4075972201d204ac02b0205024e8248067206d02360d28abe811706ec2748aab0c16020a044c1cb044629a432c8a67012e39f2042c365239d020e00185388103000c2c7858318fa06ec0aa88470dc60b8c14f407d8056160a039c58d037206ec17182ca80df3514311406b8a46141a02fc02b06dd)) (q (ReplayFast.packedGroup 6 0x37e32680b7816e028c2588ba5159a11bc28e80df23de1adc30486a90ba1037e25880b70ff21c0c34486910b92139c66b8616816f12c4566846f0a3a060c35b86a90d1102862b48563094e10b2038d1dd049a087a033cbd70855017607781288063017c018403b9852123c92d829908061d6a018c02b02361dcc00980a107da03d4033803b00ba040418a8031003e3c548e8848d07a2471c03880de806304043b980f50026031c05b81411e523a946cf8e2d1e4e164c05e81191e2e208c01881310e7a05720a0c013062a04040a040678056046c00980a100ce3e74791814303720c540a0c48d0272088a07ac6370c72404a01dc773002600ec7d18f970b26055c7cf403b8056004c01d80c701ea3fa472591d700a63f3417787731fce164c07bc7711fc503d60dc80b70ee6004c8eb80c700a603d476390131cae3f646e4841705de0f1c39981e30f9e07dc39f817b033e0cb207ac59310c6208c8a4912d188e0e0a01dc0b70ee6004c01d8fe71fd23eac2c980c71c9603643cd8fcc81b30bbc0ff926c816f17a42f2879b1fb500ee3b9801300763ca478b8593104615ec39e917322920cc420984171c5a18746cf80b7035a0f2416180d9162d00ee00980c70ee600ec2ae84e101ea164c7db8e570f3605047ec40f590c645aa01dc013018e1dcc07b90131596395c07a841700a600ec2e240f78b2615ec416879b157244d42c98013032203dc0cc8227022607847dc81ff1cb10666009819d03320a9c0cf83f681ef03dc72441919f6a3f5c2108e548287046c00980a100ce401c7ce8fe1252a179406380531ca23f4c20b83c705de39442f281e3040a400208dc20f023606447c9411b841e02840158f191f923f0c7c98d2118fa046c85c80a71f7a391c23a8fbb082e050a107c20f09622b3423784e11e3211d43e1821a84c3003432983bb07720f6435b420f841e00ac0808f191f26097e2468139149a088e243846e841f083c0818fc91f7a3f2c2c985e5104645247e28157191e2032107c0a11f85083631b86331e1d073e2f48dfe81eb3edc7ec8acb01e905760cf815c81571794375841b0c010286050812d041a02ac2588acd08de138423a820e81570284096820d0b120dbc0e780a1082a0dec2f083ed025a022478c82b704a63f2c7e48d211f8e1bac7c981390e02088c2158b7717d209d433d86830155094e2c482990392123c14a8d58841b3c647de83d3058d073e0508fc5025b004c3c141038c6e18e48624089801a022400340a18b3e0834129876f095a0fb407f802b0206007c0508f1b1e2e3c740968f24814302845e881ce82d308043c687a502d2338c26042538b3e083407f802b1e323ef47e28fa702063e4c37f8fbb00ea3f1a037c84d00dd07f62c78492827315a40fe408b8b2a04e2039c08b00e5093e0238d40849b11fc3bb424b8a0611f2124c59b071d09162f39300826b162c09a42438b12285a11fc261047d08e62f286ac846316343ca415f83f2057a111c4a7090d019e106806707da3f0c37e801e843f46b4969844d09564772106c067041a087603e8fba84373ef4107cd011f89082e105801e841b0fb400f879b17a2028435a8561039e3c6a091c6b909e21de2033c3ed003e019c7d38fb117a2028435a8561039e3c5a033c0670245080e0638e56839f07f412b4067802617a403381cf018e01748038e51200607be17781ff11dd073e7f0812d2001019e03381cf1fd204b480641cf839e07e435a41cf97a21ad409381cf103e07f20e7c6391e4e0a2c07a41239f8607bc09183b907760f5c35b86531e31048e0f784ad094e095c09182230405048e25684a704ae13c48a2812707da0eb410582031e32048c24481cf01ca0a74192842f0a61082e27892bc8407129c78c81fd82460c020f7c1ef000207f41da83d7054607ee0fd825683fb000422681fb0d6e1bdc78c41fb89e211b4294864883df000425384ad03dd07e6278914483df095c278836b0c9102c62f480b0828307fc59c810c824f011c2b0812709e2192202dc1ab0792323c02d8141088107b68af8b1c83d700ac63e41cf839e2ed20f3c3510605075e197809908c507562ce8825225e449c13e818e83a7089c89741d18e762f120e6cc7d1e4106be029803a8237047c02385051112046c3318c24834344340d090de814f029c44441a1a30604fa0cdcebb1d8e2e24761418b85163b120c1c5bf0e0505d635b8702828b05147e641738bc23c920b2c4a10fd611bc8a48c8282c3105c5e74095812a00340afcbf50931041e2f5836f019a041c8f8831682bb0ef401141578bc20e2a0aacfe3028a1cc40a9c5e31059054641a87d8829f0f0c220414d83560cb20a3c3c103d105167f1813f1d7505061e78022827f08b4125413d8c72413209dc13b04f609fc3e9413b8bd2095209cc5e90af61e8c411881b22e61cf40d683c32436008c5b7855b187d04d624592cc822b18dc156833280370f0400d406780260bda00fc01f00cd03ae234802281b70ebc02e401f8056007a057cfa31f3a0a4c7d040a183821b0c5e983db0446161430685d480f3065c121845b10d1019e0338f9680372d9c00d83a680cf01f402f807900ce3e6c7c880a11f2a3e9417780af1d6610ec7cf841504022842057c8691f3e067c1fe40a18ee63e62049c73106a901e67d18f9700f2028404980af1f36) (q (ReplayFast.packedGroup 6 0x9847cd40718076000400c8ca701563fec7fb8171012a3c8201dc0191f821dcc00c8ffd0032017c7e0866b007608dc04f80191ffe3fdc7fd8fd105de179c03d403b8cd6000400c803b1e41004e00c8ebe800301c404180191f5e01c404180710026017c00080c580323ff2009c0710026087c25384ad0416095a009c01300e2006406d8ff718660622041c27107ce11ca009c179003e00647e080710026020a05bc50300aa154203dc59303a60662038c01902f23afc0bc80191f5e006403880d900be03140bc839b1fbe3f040158f2102021cec7fe826104b61fe43268dc1186611bc05b807b034104060bc82490ff23f4206cc071020218e43b9879b002600640bc8fd11ffa3c842f380c71c9e03642c987ab1fed04060bc801900560dbc7ff40c582f23ffa04ac179012a3702055c1791fbd01c60bc801e80d70a2c375815880cf179c06c405da13e41c408a907e800316f402e84b10c9a2b34237800109fa11fc0fd4065891e08c2018d12b048900660328019006201040388ebb00ce01aa038c0650032163c63e8ea48063019400c8031030201c41b78ca70b12163c75d8ec3188208341aa9191023101c6032807101b63aec76180f5018a2b04270855d1d4901c603283ed16e20064018823700e202ac080859b046e0fb45b8882d23220e6c08c859f07da2dc411b8827105e3aec7618ec91d8a066c75c8415166e1bac27282ef225e0944300410180ca3b1a038c58f00e204040c08c411d8e3b046c480e9855a0442055c23700ca0fb45b8803101d220b48c880ab02333b1c760811907e200346c440ab80ca03a400c80310736167c22283ed16e208dc413882f105a46447638ebb1d863b24762819b1c360ab459b84e5015609440c741199d76055c76140e980ca0312052c58f18f901062f584bb008102260be91cb02fd019602f80650962022406d825b1e3a019e0a084b1159a11bc28e84810d6e1c0c1de8067096211bc23a8141014a0e1420a878f201a039631c857a80cf00c42cb8066811300640328031023601ac044859701ca163c63e87f916823c6a072c11b00561fe45a08fcc81130064044858f18fa16f479140898062060406f8fe080d7046c0a084b100621934052846f00ce003420a84750b2e30ac6e240678062060432680a5016e10548004065806200641f680670b1a1fe4074825b0532123c2ae8065095a01ac07240658b1a096c14c848f00ca033c0724067846e019c04440e99e363cac1248f288113006401880e900560fb40448fe71f4604c47944089828200ac156811901120472098c101091a0f4409c846f00ca10c208ec2ad104a0ccc8938fcd020201c46dd83f11fa504667d28f9707de040403891911b6a0fc47ce4089805617bc029882510522afc89387b1033e063c113808881d303a4018406780620064033802b046e05044118827104a20a48a487ef224e1ec408c8b8f201504660188019055a063469b818f033e089c5c78f9f1faa17bc029808982fa479c0fa40678b360dec0c083ed056e050c8058fa31e52404c8078089082a1bac09c8701023210bc032806682332ddc13a827d030e06145ac8ba1167608fc55a40e98b36050c0388fe6819f05f485e817e80830dbc2588041019d006602f801881bb17a42f290d281631794873408d8bd217948444065895a031c08e811f001a0ecc23580e88033006403284b104b600c40468f17016215e42bb83611e4502c6791817304a90236258883281070c54091401980323ad40328019018a0fb45b8808d0062020c0d38825224e063476340838106023631b86391e25020e062803107da2dc47648ec11d8e3b0c04182ad0bde023475c8d89016204d40aa40c58062166c7634019806200640628fb7028204c2062c0f50282095200cc06501ea00647d88031013a020c2f78fb7022a3ea200cc019013b177404e4019806206041f680dd018a006206ec0650062020c2f780dd0b360ab408a857b104e02343c7915b226a36ec7ea8b8f026a051206ec58520163f64794813f18fa1cc41aa8fe6818b050c12a81e7200a069415683331b8606bc7e9406581ba00c41f6806502321fe40628ec51d863ad47648d1d1d7103160a0811b018a165c12a8fb900663ea2062d0072002400c7d88d1d1fa5019606e803103020fb40328c4116e23b047638ec51d863ad476486950dd60312032c0dd006208dc0a0814303020fb44138825105e449c015801902ba0634032810104be076a0aed0051f6e402c12c901280cb0ab40c6818f045e01947d88fb31f562cfc0ab800d1b6d019612a81a3200e40048018fe1198a332437580648287166c2cb9004823718e4319901080cb2dec0328b371582142c23b8209040e10dc21e87c881bb00c40c080df006203741568fb700620374156853f2026402c68e811a81bb08dc06e83ed16e23ad40188ec70b36208c0469173028612846698ec51b121a4c145802b07b630720a1cba51b11037606e81418bc2179480640dd806203747db8131822a04a601587f91f510376018823703020fb4094859b022a00ac4128abf011a449c42c819f0032063c11380dd09421a1434985d707b60ec47538dba81bb20a43d8882322e62e946dd85ef1b8e03746dd4129a0262b2c8058b69023701f47ec41198b2212c4566846f00ba13c423f838d02e903be31c86331e21) (ReplayFast.packedGroup 6 0x22e02980ba80eb02ac0b5807502f202bc0c4805f02e206346c4808b019216642ca8ec71d82025c76140c981a618e4764408b9df618e4177808b1dea16147558ef7091e032404785991df10626171807482d701d40bc80af0156062417185e9087600ac0c785770b3216540cc86ff04b6157424784a109c22ecc3f687eb0fe21fd43ed91730f6221dc39883a502d605cc04791191c32060c880416b8bd20bbc12286d9044e1ba4333828505062f340b541999e3a367c0c18f24831f17a40c785e90e5e00ac0cbc36f0c723caa0c7c25b06ee1572053c0a70dfe3d5a0c4c2e3087600ac05185dd0bde062412d855d0942138459383fb0b3216543f687eb0fb6452441b83a51f9a0f046fc8dfd05e237ea0c4cf571b4e060c7ae40ab80ea05e4057819701560624015836f031e16642ca8f21091e06467fe808f1fed063e7ff86390bce0bbc0648e0d01a643ca055c0ab0b160732047c6a30cbe023c8cf407580ea05e4762818d00560dbc7648d1d1d850636015819b1d71061e6c98527065105c62f28ec880eb02bc0c8843b02f206740cc802b06de06840c380751fc60a2c0c7900d078203640b881ed230a394c2078b8c80eb01d40c641a1805631f40c3c02b06de061c792419d815e0644015836f00fa36ec6998f1b18fa3f340c18fd48337014c2f78a0101750666057819100560dbc7938c7d1fca371c80885e5030640220c8c19100563fec0cb836f1ffe34747fc4197832201f47e84191831205e20c7cdcb1a3a37120c6cfe91a3a3f8a0c4c0550bda1bd20b8c5e702e1061e68e8f2a830b162c08b418388760f0489c417d8bba034a0bcc155003d05d602b80ba82e7385c1e090f882bf32648ef85c6815f00040578fac82bb30f46aa8b0e815f05740008155003e187402f8feb1fea179406d815f1f9e02bc0ba415f8bca3d6471c867103fe1e943cf878f22b645cc9538f7705c63d8c5c78f7482bb00040aa805f00fa007c78f8feb1fea3f3c0ae848f04b62114057c55d09c202bc1778fdd1a4a39320aec05f000201f40aa8d35003e3c7c7fa8fcf05de3fc40ae828b1c9a047c0af8173049d05d67f8828b02e239320b9c1f7037905c633881ff230102c602380b082cf123c18440b1823e0b8c05840bb8bde08ec5de8c4d017606cc0fa41618216130c324415f86da0f348e7415d9f9e05667f885e703dd055e02b85f50a06065421981670a5a042a0aac02b022d051664983548247029c034801e808317a4091842108ea1fd402084708287044c795413f836202e400f413580020f741874131a4aa1cca096c421082e4852091c42102c104762b9915b029104660ff8e9c81e717a48e240c9840203240a9408585f60c6404240cb819603ca082c3bf0782382a01ac00b0069040e1df87891ad102c624680b122dd0406367825681cb18cc31c90aa81bf18e485040a18782028206dc0530de103663f087f50fae1c3a069c3c10da90346281847108e6133425a854d0f6503166758c62817f11ac25a854f021502e600780d081674284124909e816330f416e8c22815f162c63e40ab8a062af204fc3bf013e2a1a050c1e90af5027e68d8e00802300440b44071850209fc6e8403183fe078a008d15b23e5000e1f6801e80030004008864d000500661f28e8a8027101459f400380020414001400d8792105c92b40038006027c0008011073610740068fd903a23f9c2f4805f20260bbc8058415078e31fc10282031f45003600c8001032e0ef4001841d013e004431b859b00be00c40068fff1ff20bbc7cd8771018e393a006c003013e000420e8cf7032e0ef431b80190b361144156805f0062298c00880a100e201340068013044e131c059857d018e034a038c197077a01c42cd86370af61e3c5ca8f9e80e310747cb40319fa202c47e6401980323f240008003083a027c00c80110c6e3eec7e08fbd0bd200c47e582ef1f8a10541e381e3040a01c47c94031813e3f040008011017e3f12009c031018e4a5441391350025027e00080110142111c5e184ad080d000e04f80ab017202bc0018000815f00045e284a102f23e8c7cd82ad0bd202ba05cc05f015608dc0008bc5094e05e400c801101723f247e18fc10b26048c7e281571f7902e600c8f92815700045e284ad032e02ac0fc82cc8157006402f817914c602ac06d80f5028615ec3c7915b1f3602e47cb40ab81b60004081817900223ef47e48fc31f823f142c98156813f00045e284a102f2006402f809f0002065c1de817901b602ac7e880f51f9a050c058cc3b1fa902ae8588103216642dc85790b50b2630ea04fcfbb1fa23f5c7ec8fd31a660ab414940838162437a03cc08d20fd01c60638e46808313846b8401980f20002009cfff1f720fd472c400d800200440af400182f2004c000800d0b1e00640e6400d801a00042c487f9001a010400c809f1ff9010603880410032020a04fc001025a037a038c001001a04b400c8fc080830004006803b8b120dba006c019073600ec03880410e76027c04a8fdf1fee3ffc326846f0b2e003423a8dc1162e1e3c072409f80e20312020c071000200640208ffc80f7336c7be407180e201ec00c80959ffe177c7fc407b803218dc04a803b055a166c55f8f21003200042f78c29055a3fdc7fd81ab052601ec6e04095803200ec03880839ffe09247e8407b8942)))) (q (q (ReplayFast.packedGroup 6 0x3160388e60818302c46c880f31b05006e1e0801b087603bc2bd878f0f820302011c3c1003615ec21d878f0f823882010c05f14c6017c40e802100be20b473087311c4e3c1c04d8f02804332d48718eed1a5a37dc74283c1017a20b40628e010e8610fc21c847908ee008c010855f03521172067c299019e039205bc001016d048e376802717dd01a60298068823b014c10982f30d9101a611981f500d207c208cc105077e17940b941158bde08cc645861282230d9c1b28297043205da086c41502b61fcc5fe410781fe295c2708a368207138407fc11f008e35ac61240f9852e08640bf40f388762c1a073c78f22b6037a009c27f0025029e0d580a681cb123c28c40df882e35ec08640db835606d421440d9800240e2066c0011f31032e0008fea8193105463d40c3a1be37dc0a68eec818330ec71540bb8c3e070c01e8224816f005407340b39cc23b42058c6390c6643ba057c5970b3a3fb2053c0bd02a2156a04dc2ef192d025e1778770811b0a9c0d583c318b602342dd4095904a20ac3ed90df21aa37dc0d581110786316c5a885ba811b12845a4407b846617bc029838103ea01a610882f5044901762f1815e801300240654057a39a01ea001c13f0005002e0058eb480ab0bcc10b400b81160554005403787860e8a005c07d00d20004001805d00ae002c08380ff0bd60dbc06684a118a601542708b271f5d002e02b800b20e241fc01b90a0801702342ce800a811b41e431c872f18a61e1c79f405d80ae01740538057011a026c04a8097210d026e8359077013641d2053c057011a02c405380ae8163319402b808d0e5e41c2057c0b320fd01a6045805f00d1025e31b872e80d301a404b807d20f5025e0aa8069000601f4835908920fe167431c8096814f3194397409788762cdc841406980023eb402f8068812b01c4397406980d216740018fa680d3000c0348095045a044c85085ed014614d4812409580d20554838406980d210ec04a822d014e044c84890a90be6105404b8b36814f044c84890a90072429a04bc0e5077a1acc03b4095a0f241b483a8639166d01a60008069212e025402f9098812b0004124906e80d3017c0468fa703ba01a41168115022642b2046c59d0b3241da045c0011f5901e60a0809480eb00047e7406d80da179c2f1900c80db3f6c2ef8fd4808301042f281ce8083383c2f38df6806b152c0a5400b86f20394397400380063ad4001805f00fa01b402080af00ea002c01a801f1f723ea41778faf08763c5c6db83c101b21cc40f181f703da103c20b8a571c8900d600180351f5501d6001805f00fa01b4057801f1f723ea417780750c3a3ebc21d8faf1c8a029c7d94075818e0232036c5ed016e01d202ac18708e100fe3eb87e1020500d601a806d00a900d601a805f015e000c03c804101160154001805f006a01e402080af007e025c2ca909b2146420421d82ef014e39c430e801e814f106c07c40978e5e427483f82ef0d96007c30e8e6e807f429c01f90a0811715dc072837901bd01e601a80bb00a900d602f80af000606140728055001605d4073803500da01a480b901f0b2a40848128e5b05de1b2a02bc0f300ae41fa02ac00300f2015400f80b11e2d01e603c8055015e000c045808d9f5e36dc7228fa91f6610ec28b408b8bde022c0158a0080f3007c02ac0af073617b402a84250b4a2b3c17c855480ab01d42f680550a061f1c41c81950892092c211864902960d6c099407580063e42034cc772112177c841405781e617848414041811a01e42f390a0807f165439740118022179c2f190fc802343342ef90d280070044001807502aa025c75d801f0c3a002c75c8ebf01820104715401180ea004431c803f00ae01a4015827b0502007c30e836f014d01a601f80110c72048c8064057807e004431c807500ae00ac13d8281006a01a4053d0ed14d63a8201fc03f002218e403a80a7017600ac13d8281003e29c430e836f21ca051474540a7802218e402b802b04f60a045388fdb00d317c4972403f80063f8c00886390c66000c03a803f04f60a0400f8a7101b6434c05390ce807f004431c800300ea09ec140803514e200fc869837f206d00fe034815702790046057800300ea002c0aa80bb002200fc015801f0c3a0dbc5318ff908763f540968e52807f02ec008800b0056007c1b7861d14c6030c21d8415166e047489b80c9077a07042ea8e7d007d030e1b78a630c3a3f44727800b02921e3c20f842119120e1c41e815308ea091c2cc819108c900467f180bb0016007c30e8fdf0876392c0088fcc80af015c03a4097812e01d202bc0570de102ee005808b003d000e00180bb05c618cc76240bb80ea01b400180bb0016022c08c861d07da02bc5d780c30b2a3b0208cc00300ea01b400580af05c602ec045861d01ce1bc47138f011e0a3bb42ca828b03fe08f459e40c385c6030c4119173031605b205dceb3000701d405780bb00060b8c015836f0235000e1f6806d0016000c045861d00560dbc5318d870b2a03240b5915b167205a408c416b88760fec27091b11e4503262ca8fd2817701d40578155003e187417180bb0c663fea05dc00b00da025c015836f14c63f447fd828b017605b48d1878b22e60a9c3d8882305061654177910e817707fc0ef40ab98ea178c2f39064812f002c0458d51003d) (q (ReplayFast.packedGroup 6 0x4602f801b03d600542d5802b001a0054008861f007a07ac019401183d60054008800d007e01040908f96807f07ac02f805b1cc23f32008c00d007a00540f580110c3e00ce03d8f968023005401981eb00be0042019c00d01fa00540f580331cc23aea019c021002b003402f81eb002a00fc10a804901aa071c014857d0066048c0f94029842a071c06a861f142a17f401491ab168604ac215403f8056000401f80150c3e003401e807b1f3100fe015800d002a017c022811b007e1774051403f80be00fc022c61f00e100fe413882f0af6456c3c7803f01761edc02f804503ee05ec55b819f0f26089c0278f9f1c8632247ce404f80a61c32022c04510c6344c70d8ec51d92142476140459c9e3fe42328d0e807f187c6a8803d00f617d42b681f700be467c0228827105e017c7d28f9f1c862e1c7d040158056005200ccec101923b0a00ac05f00da017c01f8079001a03840288019007e03e400680e100a205540278e61002a3afa01fc05102aa017c674805f019e046c006805102aa00fc090857b1f36039c721403f807e014603a802b00a2055402f807914c601a203cc0f900e315743af804480d3017c058800d00a203840aa8fd10e5e3ae2028c0750056003402881211f29014602f80cf02aa28b40aa805f016215ec7e8915b1d7203b4724404f9cc23aca022c48f0532199a00cc579003100fe02f882d1cc21cc47618e1b01363b2200cc07101dd003600081eb003216747ee800d007e00ac02780070bde280201fc02b00be0064022805101f2060401f859d000201d40348fef0b3a00047fa859d05de3fc47cc8103021901a62ce8fea80a3167400080f31fd63fbc2ce800101ae16740008e4d0126325a022c00d00a201140034065882a19fc3e787d10fb61fbc32790bf07f101162f68a008033003402f8019008a02d403c405b81ba0c3486440458032017c03640198056006201fc25300c900663fc802b03d6060401f806500be00642d58001105a20948c887db10563f847ee8dbd1fca00dc59f808d1fcd00660c0803f00ca003402f801900b2011408d882d104a15ec03f8743232220ac3c780cd00d202ac7ce8db5028e016c7cd4069830200fc032805f023601fc066857b001a006402280691b76029c0a3407f80be060401f8019022203fc281806900b2000441688250af61d0c8c8882b0f1e01fc7f58fed00b636fa03fc57b22b6017c0c0803f0032044407f850309c2034c6e083f9082a3712034c00d003201640c0803f00ca021c000805f01623f4441688250af61d0c415878f1fa63f3c6dd814f079206ac64780ea8033060401f806500be00640668137000201fc36a4019830200fc032800d0002017c026809500d200647fa882d05de1cc47268c97025901a60c0806500be046c0418068812b060401f80650002017c0588e490af61e3c7e98fcf1b760f2405380a10f823f4201fc1eb007e017c12985ab1f9a3fa41778f97012a07ac07b8e4a807f094c01f84bb019a017c09b80ab82fa36d2053c05f016205f46dd403f80be00fc04ac0f901fe13f408f8139109e0c2201fc03f097501a62bd915b0f1e034c03440838a060dca01fc13904a6017c0f5803f023600042bd878f22b601a40be80cb1f9e037c72640699b8235f406f8dba807f000428180d1109214042394033823a01a2006c02b0ff200040f5800d006616747ee4033801a017c0f58011001a01040f5805f001a00cc0c08065010616ac0008ee92196431c6f983c308ae028c00885ed0e5e0252019c00d00be07ac0c08033007e0c342f380b72099020e2d58e6080c70ab455f8e5f24d900fe006803f008307ac75d403f83d6003402f82530b563984019c00d004307ac7e6401b891e2b5c6ad855d01ca05bc193875e801b0034000805f0036167424f81250b3a15d401080011da212ec8ce85ed20a21cc41aa8f9a8043167406c401b801a000402f81810042019400d402184a60034000805f0037008400d85e9026e02cc5a08d8b17e23b5a010c00d0002017c00d8137004200cc2f3905480670004059402180be02ac010857b1cc23e6c6c5804b004705f40a340218af639843c78e1d1b16109c76b401b80be02c400680012072006c02f80aa8037034c6e740198c6618e4885401580be03fc2708ac10bd2017c07f850309c200047308107105a2b640fb8731036e06fc0f1400d801a031c0c08001002900360c0801b00ca003400080ae801b060402f80b7003600040f58021003217a401180c501de3bfc6ca800d1c49008e2f4805f018a03bc41688250af61d0c8c8882b0f1e2efc3e08e2900b635e200cc001004634d45be8041023200640538082804702c4000803300460302010c00100be2074010803f00c62df402085e701b6443a031c1050da900fe74280c321be1d0c01f401b8002060400d8015018d006e1298181016e000400d859d00c603cc75e80011c9a36fc11682c5025b00047f740f38b3a01d2031c0010b3a43547028efd1d2a08b405e812f2205006e000805f003634d40108033018a3af2019ccb501623bac7418d2921ba37d420b80bd22d644b4416857b09c6139421b874b0f1e487c03187c1062608d462c4021a1aa44140198efc8037008402f801b16fa01042f4843b0032105c200401b80be006c060805f018a03bc6bc8d9d105a0bbc3988c971b31) (ReplayFast.packedGroup 6 0x3c8a006c2e30002058c0068f1f00063c6402f859d1e563c7431c8b831e49003637f80070aba13840b182e3001a004c0018e470c1e3f2a009c0031f7900362ae84e104b612841718001027600640068fdd1fc60094725859d00910036000800d1c9a183c7fa400d8b3a004c041803d086a003200cc0f50c72008c803400d8b3a006403d8b831c36089c006405780ce007c171807d000201cc78d86ff000e015c7e78fbb1fb639242ce863900f101ce001807d00da3c6a037c2e3000201cc042847108de13f403786af096902160dd858d03720b8c00084810592195c395407383761634039406780fa019c7e8407380e6023c26a89e880cf007c0008067010a021e7e08faf00be3fac7908fff0b3a001c0178e4e810b000c033c06d1e41007e033801e80db16341b7801a80cf16341b7801b1e29015e03e8fcc807300e43ed8839032a140c21a840f0756353c02b4055834a01da023c0471b01014678c80071c8d004e00983aa809701b40b2825c808f001c6d240358c62019a019c0091f8100be31c8066805b309c7e3402780063e9a00acfcb1f8e3f1472386eb040a026c8d2804a802745440284007823e011c063800706fe140c00a8c25021604841a2808501522f62003c047000e120c2448001023e095c27e8849017e11ca003c0c70066004c01a811f187a096c0b3855d22ce00b458782dd005e151c00084b513d2009c0038055022900ce0138b0f042a2b5c14b8a5700661dec2154027961e30f416e80c7023e011c0438a57004e042c1a7846e810f021c08f8308810f42e4587832101fe13c427e8c3d01e2095a013c11f008e118c00380991842471c1af8cc280272c3c61e82dd018e004c0ae91db0632075a003c04708c6009c0034035808e057408f8b0f06b60c6401a4019813a0062035c09d00d5004604e8010809302740244083813a1cba03fc09d030500c604e803080f702740ea4079813a02b203bc09d03cd01c604e875080db02746894069813a35c2032c09d160d018e04e912e80c30274593405b813a328a02bc09d1641014604e83fa809702743034045813a078a021c09d03c1010604e81e4807f32141008aa0807b02740694035821e00d4084403b813a495a01cc09d104900de52e8139086100ce2c787271a1a31f414f40298b2a027404f40259e5607ac7f44023891e1614021808e8033039c2bd40158096047c28181608027047c0908166801b394c8b18dc48013005401e8045007e000400980570082002401180570b3a2e0c0194009802a01a40068f1f0c7200540e4858d001a009400c81cb001200a420a805b06de3ac2014c58d0075009600a858d001a0dbc7b040198c7200542c6800d00320dbc31c85e100ca36ca00cc59f001a00a47b74013800200347928041002a16341ba800d00ae0144020807100263d5c0128f588027003402b8051008200542c68b410026038400c8eac8027003402b80411b3e004c2f0800d00a22094893803700722fc41f88f66803300542f0858d16820062009c0150b1a0dbc2f0800d00a2015c020818100c60a14009800d00a201dc03082ef00d901de2f08f6700ca36b2030c5e1001a01842bd88250f621e8c4158d9f011a0a0a038c63900d9004e6d58f631ee6105400940398bc200340288f6d1ef23e1420a803900263abc0708db080db178400a858d001a0dbc7b78f7b1f0e019401c8db301c23ac2020c0010082008a009c0130261010600a858d0b3a1fe402040698b1a0dd2031c58d02fe018c044401980323aea02dc22d087600542c6805b00ed018e353862480b7067c62f84fa80af0b8c00a403f801a3c9200ac02b002900ee1b78f6e802b1fe400a403780a23dc46d58f731ef21784074401582aa0052012c00d00ae3d74413841517e21fbc6d38d1301c23aa200ac025002900a601d8f66804b00a4022802b006e00940068b411d4900de1b78036804b016c0708024806f0034034402580560dbc000805b001a009403480371b3e00fc7c58f7b17e23dba01fc5e9001a01a44169191000220a443b8d9f00b20bbc089926d0dae08a411581f71e3e05fc3ac803f053e0c141918319064a21cc5208f2517e21bac7b54037801a01a42f4805903022d0441487b110ee3cac177811300c649b436b8229045607dc0fe817f02f61d641428c9b053e0a0c0ec830506460f7407d8135006e0aa443940378a66282c3928a97147e286c26286ba804b003400085e900d200dc6cf8f1f0af61e8c1e185f7004a14ec1d34037801a3c9a012c82d232200fc411881b078606ac2dd87430bee1a6401b84a31016117401240698c6618e47c7405b8082016c000800d0076014202dc04101e600042ce800d1ee238e42528f7b03263dd2014c59d0051014e2c481c5059e18ac30185d480a3165c2ce8f72809f1fb43ed864e8093106c411882722d620dc89a8238808300ac0208639001a0dbc7954045801a3c82020c02b06de003478d800d1e5638b404b8f24807f0aa40d48a8e807b17b46144033801a3c72014c0010047003478f4015801a3c6a008c0230af5003601580110b3a003402f800103d60054014803d1f3203e4070812701fe13f4019403d8b3a166c7f9403384ae12a437b40158ff2003401e80110b3a017c00d8001015e072c55b86e3006600547cc403384d6088200ac5d30baa180c1f0877b0201))) (q (ReplayFast.packedGroup 5 0xc0078f1d05c602e47938ea50c66020c2ca85991e460204794400f8012000c0158f25032e189c791884d0376367c434807f1d49003637f801a8013000c0048f190056003463e8fbc801b000c0048f1900da0014028805900fa3eec0aa80330056105c1b78014801701c402d862708762012002c1551f363c54066800300123e4c0028f9d0da21e0c426800f1b6a3acc0058f9700fe3e7a005ca5d091a0f745ef82ba800b00ac0028c7d1f2d001600180050c6601b47d0400580520332001c1790002000c78f8003011600ac63e80050006001c01580011c9a3f7400587f50fae037c7f5850301c615740ac8ff4800b000c03e807480070014094800500fa000c0108f1a8007000c2ce8077034a001403e805f000236ec78d8fdb0242001c31c8e49001a14840328fd0801b17b401c4003800a000c10e40058056000c0028fa71e32014400587f50fae31f400980df022e3f02005d1850e62306c13b8030800b0014116859d001a002c02f8ea51d92001c0178e1a801b00342ce8003000201340908019000e07ac00b8fb51b6e39147d586330782004401d8417010d005e02f8077034a371c6e580351af900362ce8017003a00340708f1700be38b40178f2a803b1674001800d00333c5c22f8076802f0014116800d1d490016002801f0032005c03e8dba803300142ce807d0032007200fc07b050209fc8998040803b3c6c02f81428033001402f8019001a046c03d400d8aba140c0064019824200142ce807d0032157412d84e10a06128475c80611fa10066090805f001607ac003807d1fb63f347248fd700d63f52002c017000601f400e8fbb000a011c6d280190f3e45cc6138fc705c6157437f8deb09c2140c00f8d251f81001678c807d000e00141bf86ff1f8200fc7e390f1225100160038fcb05de01043cf9173000a3f042818e470aba00b2002cfcb05de01043cf917302423adc00284e10aba3f1c6138050803b002c0908dda802f008c001807d1f76008c00b802b06de0072011c59d00aa01f47d4805f0b3a005c0898022803b000c7d38003003e01043cf91731e32000c0288c271f8e0b8c2ae80130a0600747e0402380023fd4011801f00821e8489380031f96304c2ce827f00c5008e0008ff5003e3e9402087a10e9a00247e58f2b1b96001c05c8e591d9202f4048843508760e647ff401f89f20bbc0158f2b000e007c63e8fe8803f39646e580011fea0f041e2900c803307fc021400d803e019c02b82e30002003400c825b0aba01b400384a109c2002c7d68121004e39146db8fab009e01a200cc00d1e2e00242c68f1906de3cac03782e31e3a000478f86390052) (q (ReplayFast.packedGroup 3 0xbbc1b78ff48007000c0048001014a3c7a004c1550016000c0028f21001202e475f80071c9e00ac03e8fd106de3ffc17782411b82003401b8fde801b01f47e88ff9083e0172005c009000a000c0078007001a02e40528013001618cc7f288630095002e00281550012003c0038003017200ac0528011001605540048005001e001c00180b90056029400680130022005c03e836f0029002e7f1800b2001005e725800b1ca1005620d82ff1fa6401c1c89002802701f475c8ec500be386c76183911d910046603884d02721b4400691d1000e06ec03e80110d9e125c13582430712174a008c07d00a6125a007c009000a) (ReplayFast.packedGroup 1 0x1f4000800500123c7c7e780071c9a000c102812c8007000400480051e3e001c72680031fba01f47e781551fd600ac07387a5008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38998 : (runProg 6 (evenMask 217) (s38998,get4 s38998 0) p38998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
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
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h104 h105 h115 h118 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s38998 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R (R Z7383 u11 11) u75 75) u118 118),(R u65 Z24 65)⟩,⟨Z1102,(R Z4875 u127 127),Z1102,Z1102⟩,⟨Z1905,Z5832,Z1905,Z1905⟩,⟨(R Z2755 u50 50),Z6839,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z296 u66 66),Z3877,Z7506,(R Z296 u66 66)⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5322,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u105 Z2165 105),(R Z6112 u13 13),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3018,Z6972,Z3018,Z3018⟩⟩,⟨⟨Z648,Z4222,Z7768,Z648⟩,⟨(R Z1517 u89 89),Z5458,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u105 Z2338 105),Z6380,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R Z3205 u118 118),Z7146,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z936,Z4506,Z936,Z936⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5692 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2517 113),Z6718,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,(R Z7271 u10 10),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3764,(R (R Z7406 u13 13) u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1145 u118 118),Z5080,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1950,Z5866,Z1950,Z1950⟩,⟨(R Z2861 u55 55),Z6889,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z335,Z3998,Z7545,Z335⟩,⟨(R Z1357 u89 89),Z5368,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2189,(R Z6180 u10 10),Z2189,Z2189⟩,⟨Z3078,(R Z7030 u118 118),Z3078,Z3078⟩⟩,⟨⟨Z703,Z4290,Z703,Z703⟩,⟨(R u96 Z1556 96),Z5501,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z6440,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7180 u10 10) u11 11) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z990,Z4582,Z990,Z990⟩,⟨Z1773,Z5723,Z1773,Z1773⟩,⟨Z2633,(R (R Z6749 u10 10) u13 13),Z2633,Z2633⟩,⟨Z3519,(R (R (R Z7304 u11 11) u13 13) u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3826,(R Z7433 u13 13),(R Z191 u66 66)⟩,⟨(R u119 Z1192 119),Z5146,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2001 u55 55),Z5984,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2959,(R Z6916 u10 10),Z2959,Z2959⟩⟩,⟨⟨Z374,Z4074,(R Z7618 u118 118),Z374⟩,⟨(R u32 Z1418 32),Z5404,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2253 48),(R (R Z6262 u11 11) u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,(R (R Z7062 u11 11) u75 75),Z3105,Z3105⟩⟩,⟨⟨Z766,Z4358,Z766,Z766⟩,⟨(R u96 Z1599 96),Z5581,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),Z6548,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3357,(R Z7203 u10 10),Z3357,Z3357⟩⟩,⟨⟨Z1025,Z4702,Z1025,Z1025⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨Z2667,(R (R Z6771 u11 11) u75 75),Z2667,Z2667⟩,⟨Z3615,(R (R Z7324 u11 11) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z267,Z3858,(R Z7478 u13 13),Z267⟩,⟨(R u96 Z1232 96),Z5202,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6048,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2994 u121 121),(R Z6940 u13 13),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z508 u73 73),Z4150,(R Z7662 u118 118),(R Z508 u73 73)⟩,⟨(R u96 Z1456 96),Z5433,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R Z6304 u13 13),Z2295,Z2295⟩,⟨(R (R Z3153 u121 121) u127 127),Z7089,(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4434,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1646 96),(R Z5646 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z6624,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3432,(R Z7237 u10 10),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4794,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1864,Z5797,Z1864,Z1864⟩,⟨(R u49 Z2687 49),Z6797,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3651,(R (R Z7356 u11 11) u75 75),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3719,(R (R (R Z7389 u11 11) u75 75) u118 118),(R u65 Z115 65)⟩,⟨Z1113,(R Z4903 u127 127),Z1113,Z1113⟩,⟨(R Z1920 u97 97),Z5848,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u119 Z2816 119),Z6855,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z308,Z3881,Z7511,Z308⟩,⟨(R u25 Z1314 25),Z5335,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R u105 Z2169 105),Z6124,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R (R (R Z3046 u115 115) u121 121) u127 127),Z6979,(R (R (R Z3046 u115 115) u121 121) u127 127),(R (R (R Z3046 u115 115) u121 121) u127 127)⟩⟩,⟨⟨(R Z665 u73 73),Z4242,(R Z7790 u118 118),(R Z665 u73 73)⟩,⟨(R u32 Z1521 32),Z5471,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,Z6396,Z2348,Z2348⟩,⟨(R Z3210 u118 118),(R Z7158 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4522,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R Z6732 u11 11) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,(R (R Z7284 u10 10) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z173,Z3771,(R Z7413 u13 13),Z173⟩,⟨Z1149,Z5093,Z1149,Z1149⟩,⟨Z1968,(R Z5870 u127 127),Z1968,Z1968⟩,⟨Z2866,Z6895,Z2866,Z2866⟩⟩,⟨⟨Z344,Z4014,(R Z7560 u118 118),Z344⟩,⟨(R u25 Z1362 25),Z5374,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u105 Z2218 105),(R (R (R Z6234 u11 11) u13 13) u75 75),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3086,(R Z7041 u10 10),Z3086,Z3086⟩⟩,⟨⟨Z714,Z4306,Z714,Z714⟩,⟨(R u96 Z1560 96),Z5506,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),Z6459,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3318,(R (R (R Z7186 u10 10) u11 11) u75 75),Z3318,Z3318⟩⟩,⟨⟨Z997,Z4606,Z997,Z997⟩,⟨(R (R Z1789 u3 3) u33 33),Z5743,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨Z2637,(R Z6754 u10 10),Z2637,Z2637⟩,⟨Z3528,(R (R Z7308 u11 11) u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,(R (R Z7448 u13 13) u118 118),(R u65 Z226 65)⟩,⟨Z1201,Z5160,Z1201,Z1201⟩,⟨(R u119 Z2017 119),Z6008,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2968 u50 50),(R (R Z6920 u11 11) u75 75),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z379,Z4090,Z7644,Z379⟩,⟨(R u32 Z1425 32),Z5413,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),(R (R Z6271 u11 11) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3111,(R (R Z7067 u11 11) u75 75),Z3111,Z3111⟩⟩,⟨⟨Z774,Z4374,Z774,Z774⟩,⟨(R u96 Z1604 96),(R Z5586 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),Z6568,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,(R Z7209 u10 10),Z3378,Z3378⟩⟩,⟨⟨Z1030,(R Z4718 u127 127),Z1030,Z1030⟩,⟨Z1834,Z5775,Z1834,Z1834⟩,⟨Z2671,(R (R Z6777 u11 11) u75 75),Z2671,Z2671⟩,⟨Z3619,(R (R Z7330 u11 11) u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z275,Z3862,(R Z7488 u13 13),Z275⟩,⟨(R u96 Z1241 96),Z5214,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z6064,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2998,Z6946,Z2998,Z2998⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4174,(R Z7679 u118 118),(R (R Z588 u10 10) u11 11)⟩,⟨Z1466,Z5437,Z1466,Z1466⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z6332 u13 13) u118 118),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3158,Z7108,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4450,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5661,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z6668,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3437,(R (R Z7252 u10 10) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z1071,Z4804,Z1071,Z1071⟩,⟨(R Z1869 u104 104),Z5805,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2700 49),Z6805,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3660,(R (R Z7361 u11 11) u75 75),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3741,(R (R Z7396 u11 11) u75 75),(R u65 Z127 65)⟩,⟨Z1122,(R Z5001 u127 127),Z1122,Z1122⟩,⟨Z1925,Z5853,Z1925,Z1925⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),(R Z6869 u118 118),(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3885,Z7530,(R (R Z323 u3 3) u5 5)⟩,⟨Z1347,(R Z5351 u127 127),Z1347,Z1347⟩,⟨Z2176,Z6148,Z2176,Z2176⟩,⟨(R (R (R Z3051 u115 115) u121 121) u127 127),Z6998,(R (R (R Z3051 u115 115) u121 121) u127 127),(R (R (R Z3051 u115 115) u121 121) u127 127)⟩⟩,⟨⟨(R Z670 u73 73),Z4258,(R Z7809 u118 118),(R Z670 u73 73)⟩,⟨(R u32 Z1532 32),Z5477,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z6404,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3233 u55 55),Z7171,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z967,Z4542,Z967,Z967⟩,⟨(R Z1759 u97 97),(R Z5704 u127 127),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2574 u118 118),Z6736,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3498,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z177,Z3794,(R Z7420 u13 13),Z177⟩,⟨(R Z1173 u55 55),Z5118,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5922,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2898 49),(R Z6903 u10 10),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z348,Z4038,Z7570,Z348⟩,⟨(R (R Z1407 u75 75) u89 89),Z5382,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u105 Z2229 105),(R (R Z6242 u11 11) u75 75),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3093,(R Z7052 u10 10),Z3093,Z3093⟩⟩,⟨⟨Z721,Z4322,Z721,Z721⟩,⟨(R u32 Z1574 32),(R Z5531 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2399,Z6472,Z2399,Z2399⟩,⟨Z3328,(R (R Z7190 u10 10) u13 13),Z3328,Z3328⟩⟩,⟨⟨Z1014,(R Z4646 u127 127),Z1014,Z1014⟩,⟨Z1800,Z5747,Z1800,Z1800⟩,⟨Z2647,(R Z6762 u10 10),Z2647,Z2647⟩,⟨Z3559,(R (R Z7314 u11 11) u75 75),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3845,(R (R Z7456 u13 13) u118 118),(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z5173,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2022 119),Z6028,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2984,(R (R Z6926 u11 11) u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z404 u104 104),Z4114,Z7650,(R Z404 u104 104)⟩,⟨(R u32 Z1432 32),(R Z5417 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R (R Z6282 u11 11) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3118,(R Z7073 u13 13),Z3118,Z3118⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4390,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5608,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),Z6580,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3388,(R (R Z7222 u10 10) u118 118),Z3388,Z3388⟩⟩,⟨⟨Z1036,Z4742,Z1036,Z1036⟩,⟨Z1846,Z5781,Z1846,Z1846⟩,⟨(R Z2675 u115 115),(R Z6783 u13 13),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3635,(R (R Z7335 u11 11) u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z282,Z3866,Z7493,Z282⟩,⟨(R u96 Z1247 96),Z5307,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6080,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3004,Z6953,Z3004,Z3004⟩⟩,⟨⟨Z606,Z4190,Z7735,Z606⟩,⟨(R Z1490 u13 13),(R Z5442 u127 127),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u105 Z2328 105),Z6352,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3180,(R Z7113 u118 118),Z3180,Z3180⟩⟩,⟨⟨Z922,(R Z4466 u127 127),Z922,Z922⟩,⟨(R u96 Z1654 96),(R Z5671 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R Z6688 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R Z7257 u10 10),Z3454,Z3454⟩⟩,⟨⟨Z1091,(R Z4848 u127 127),Z1091,Z1091⟩,⟨Z1874,Z5809,Z1874,Z1874⟩,⟨(R u113 Z2724 113),Z6817,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3666,(R (R Z7367 u11 11) u75 75),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3760,(R Z7401 u13 13),Z158⟩,⟨Z1138,(R Z5056 u127 127),Z1138,Z1138⟩,⟨Z1932,Z5860,Z1932,Z1932⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),Z6883,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z331,Z3982,Z7538,Z331⟩,⟨Z1353,Z5360,Z1353,Z1353⟩,⟨Z2180,Z6168,Z2180,Z2180⟩,⟨Z3066,(R Z7011 u118 118),Z3066,Z3066⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4274,(R Z7848 u118 118),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1546 96),Z5483,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),Z6416,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3264,(R (R (R Z7175 u10 10) u11 11) u75 75),Z3264,Z3264⟩⟩,⟨⟨(R Z985 u115 115),Z4558,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5717,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u49 Z2589 49),(R Z6743 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3510,(R (R (R Z7298 u11 11) u13 13) u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z187,Z3813,(R Z7425 u13 13),Z187⟩,⟨Z1186,Z5139,Z1186,Z1186⟩,⟨Z1984,(R (R Z5966 u11 11) u75 75),Z1984,Z1984⟩,⟨(R u49 (R u25 Z2911 25) 49),(R Z6908 u10 10),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨Z352,Z4058,Z7588,Z352⟩,⟨(R Z1411 u75 75),Z5391,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2243 48),(R (R Z6248 u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,(R (R Z7056 u11 11) u75 75),Z3100,Z3100⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4342,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1578 32),(R Z5550 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z6492,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R (R (R Z7197 u10 10) u13 13) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z1018,(R Z4670 u127 127),Z1018,Z1018⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z5751 u127 127),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R Z2651 u50 50),(R (R Z6766 u11 11) u75 75),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3566,(R (R Z7319 u11 11) u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3852,(R Z7465 u13 13),Z247⟩,⟨(R u32 Z1218 32),Z5187,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R (R Z6040 u11 11) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2989,(R (R Z6931 u11 11) u75 75),Z2989,Z2989⟩⟩,⟨⟨Z501,Z4130,(R Z7655 u118 118),Z501⟩,⟨(R u96 Z1446 96),Z5429,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R (R Z6290 u11 11) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3130,(R Z7080 u13 13),Z3130,Z3130⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4418 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1642 32),Z5623,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z6600,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R Z7229 u10 10),Z3394,Z3394⟩⟩,⟨⟨Z1040,Z4759,Z1040,Z1040⟩,⟨Z1853,(R Z5785 u127 127),Z1853,Z1853⟩,⟨(R Z2679 u115 115),(R Z6792 u13 13),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3642,(R (R Z7341 u11 11) u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z3871,Z7500,Z289⟩,⟨(R u25 Z1261 25),Z5313,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨Z2153,Z6096,Z2153,Z2153⟩,⟨Z3008,Z6961,Z3008,Z3008⟩⟩,⟨⟨(R Z616 u75 75),Z4206,Z7758,(R Z616 u75 75)⟩,⟨(R Z1513 u89 89),(R Z5453 u127 127),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u105 Z2332 105),Z6364,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3190,Z7135,Z3190,Z3190⟩⟩,⟨⟨Z931,Z4486,Z931,Z931⟩,⟨(R u96 Z1658 96),(R Z5679 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2499 49),Z6713,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,(R Z7263 u10 10),Z3460,Z3460⟩⟩,⟨⟨Z1096,Z4857,Z1096,Z1096⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5813 u127 127),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2748,Z6823,Z2748,Z2748⟩,⟨Z3677,(R (R (R Z7372 u11 11) u75 75) u118 118),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R (R Z7385 u11 11) u75 75),(R u65 Z26 65)⟩,⟨Z1104,Z4878,Z1104,Z1104⟩,⟨Z1907,(R Z5834 u127 127),Z1907,Z1907⟩,⟨(R Z2756 u50 50),Z6842,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z298 u66 66),Z3878,(R Z7507 u118 118),(R Z298 u66 66)⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5325,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u105 Z2166 105),Z6114,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3019,Z6973,Z3019,Z3019⟩⟩,⟨⟨Z652,Z4226,(R Z7771 u118 118),Z652⟩,⟨(R Z1518 u89 89),Z5459,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u105 Z2339 105),(R Z6381 u118 118),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R Z3206 u118 118),(R Z7147 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z941,(R Z4510 u127 127),Z941,Z941⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5694,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),Z6719,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩,⟨Z3467,(R Z7280 u10 10),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3765,(R Z7408 u13 13),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1146 u118 118),Z5083,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1955,(R Z5867 u127 127),Z1955,Z1955⟩,⟨(R Z2862 u55 55),Z6891,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z336,Z4002,(R Z7552 u118 118),Z336⟩,⟨(R Z1358 u89 89),Z5371,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z6212 u10 10),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3080,Z7034,Z3080,Z3080⟩⟩,⟨⟨Z704,Z4294,Z704,Z704⟩,⟨(R u96 Z1557 96),Z5503,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z6444,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7182 u10 10) u11 11) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z991,(R Z4586 u127 127),Z991,Z991⟩,⟨(R Z1786 u33 33),(R Z5724 u127 127),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2634,(R Z6750 u10 10),Z2634,Z2634⟩,⟨Z3521,(R (R (R Z7305 u11 11) u13 13) u75 75),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3827,(R Z7444 u13 13),(R Z193 u66 66)⟩,⟨(R u119 Z1193 119),Z5154,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2002 u55 55),Z5992,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2962,(R (R (R Z6917 u11 11) u13 13) u75 75),Z2962,Z2962⟩⟩,⟨⟨Z375,Z4078,Z7620,Z375⟩,⟨(R u32 Z1419 32),Z5405,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R (R Z6264 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3106,(R (R (R Z7063 u11 11) u75 75) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z771 u75 75),Z4362,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1600 96),Z5582,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),(R Z6552 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3359,(R Z7205 u10 10),Z3359,Z3359⟩⟩,⟨⟨Z1027,(R Z4706 u127 127),Z1027,Z1027⟩,⟨Z1828,(R Z5760 u127 127),Z1828,Z1828⟩,⟨Z2668,(R (R Z6773 u11 11) u75 75),Z2668,Z2668⟩,⟨Z3616,(R (R Z7326 u11 11) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3859,(R (R Z7480 u13 13) u118 118),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5208,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z6052,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2995 u121 121),(R (R Z6941 u13 13) u118 118),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4154,Z7664,(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1457 96),Z5434,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2303,(R Z6312 u13 13),Z2303,Z2303⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z7090 u118 118),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z883,Z4438,Z883,Z883⟩,⟨(R u96 Z1647 96),(R Z5649 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z6628,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,(R Z7248 u10 10),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4799,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1865 u104 104),Z5800,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2688 49),Z6800,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3654,(R (R (R Z7357 u11 11) u75 75) u118 118),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3724,(R (R (R Z7390 u11 11) u75 75) u118 118),(R u65 Z117 65)⟩,⟨Z1114,Z4910,Z1114,Z1114⟩,⟨(R Z1922 u97 97),(R Z5849 u127 127),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u119 Z2817 119),Z6857,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z309,Z3882,Z7522,Z309⟩,⟨(R u25 Z1316 25),Z5336,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u105 Z2170 105),Z6130,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R (R (R Z3047 u115 115) u121 121) u127 127),Z6981,(R (R (R Z3047 u115 115) u121 121) u127 127),(R (R (R Z3047 u115 115) u121 121) u127 127)⟩⟩,⟨⟨(R Z666 u73 73),Z4246,Z7795,(R Z666 u73 73)⟩,⟨(R u32 Z1522 32),(R Z5472 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z6398,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3223,Z7161,Z3223,Z3223⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4526,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1750,(R Z5701 u127 127),Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R Z6733 u13 13),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,(R (R Z7286 u10 10) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z174,Z3773,(R Z7414 u13 13),Z174⟩,⟨Z1159,Z5097,Z1159,Z1159⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5871 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u119 Z2873 119),(R Z6896 u118 118),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z345,Z4018,Z7565,Z345⟩,⟨(R u25 Z1371 25),Z5376,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2223,(R (R (R Z6236 u11 11) u13 13) u75 75),Z2223,Z2223⟩,⟨Z3087,(R Z7043 u10 10),Z3087,Z3087⟩⟩,⟨⟨Z715,(R Z4310 u127 127),Z715,Z715⟩,⟨(R u96 Z1561 96),(R Z5508 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),Z6460,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3320,(R (R (R Z7187 u10 10) u11 11) u75 75),Z3320,Z3320⟩⟩,⟨⟨Z999,Z4610,Z999,Z999⟩,⟨(R (R Z1791 u3 3) u33 33),Z5744,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨Z2638,(R Z6755 u10 10),Z2638,Z2638⟩,⟨Z3543,(R (R Z7310 u11 11) u75 75),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3831,(R Z7450 u13 13),(R u65 Z227 65)⟩,⟨(R u32 Z1203 32),Z5163,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2019 119),(R Z6012 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2970 u50 50),(R (R Z6922 u11 11) u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z380,Z4094,Z7646,Z380⟩,⟨(R u32 Z1426 32),(R Z5414 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R (R Z6272 u11 11) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3112,(R Z7068 u13 13),Z3112,Z3112⟩⟩,⟨⟨(R Z775 u75 75),Z4378,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1606 96),(R Z5597 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6572,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3380,(R (R Z7210 u10 10) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z1031,Z4722,Z1031,Z1031⟩,⟨Z1837,Z5776,Z1837,Z1837⟩,⟨Z2672,(R (R Z6778 u11 11) u75 75),Z2672,Z2672⟩,⟨Z3620,(R (R Z7331 u11 11) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z276,Z3863,Z7489,Z276⟩,⟨(R u96 Z1242 96),Z5255,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2110 105),Z6068,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2999,Z6949,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u11 11),Z4178,(R Z7680 u118 118),(R Z590 u11 11)⟩,⟨(R u25 Z1477 25),Z5438,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R Z2319 u13 13),(R Z6340 u13 13),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3163,Z7109,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4454,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),(R Z5662 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),Z6672,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,(R Z7254 u10 10),Z3439,Z3439⟩⟩,⟨⟨Z1077,(R Z4812 u127 127),Z1077,Z1077⟩,⟨(R Z1870 u104 104),(R Z5806 u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6808,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3661,(R (R Z7362 u11 11) u75 75),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3756,(R (R Z7397 u11 11) u75 75),(R u65 Z130 65)⟩,⟨Z1126,(R Z5028 u127 127),Z1126,Z1126⟩,⟨Z1929,Z5857,Z1929,Z1929⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z6871,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3886,Z7533,(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z5353,Z1348,Z1348⟩,⟨Z2177,(R Z6152 u118 118),Z2177,Z2177⟩,⟨Z3052,Z7000,Z3052,Z3052⟩⟩,⟨⟨Z671,Z4262,(R Z7811 u118 118),Z671⟩,⟨(R u32 Z1533 32),Z5478,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z6410,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,Z7172,Z3234,Z3234⟩⟩,⟨⟨Z968,Z4546,Z968,Z968⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5706 u127 127),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u49 Z2577 49),Z6738,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,(R (R (R Z7294 u11 11) u13 13) u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z184,Z3799,(R Z7421 u13 13),Z184⟩,⟨(R u119 Z1178 119),Z5119,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5930,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u49 (R u25 Z2902 25) 49),(R Z6904 u10 10),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨Z349,Z4042,Z7572,Z349⟩,⟨(R Z1408 u89 89),Z5385,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2232,(R (R Z6244 u11 11) u75 75),Z2232,Z2232⟩,⟨Z3094,(R (R (R Z7053 u11 11) u13 13) u75 75),Z3094,Z3094⟩⟩,⟨⟨Z723,Z4326,Z723,Z723⟩,⟨(R u32 Z1575 32),Z5537,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,(R Z6476 u118 118),Z2401,Z2401⟩,⟨Z3331,(R (R Z7192 u10 10) u13 13),Z3331,Z3331⟩⟩,⟨⟨Z1015,Z4658,Z1015,Z1015⟩,⟨Z1809,Z5748,Z1809,Z1809⟩,⟨Z2648,(R Z6763 u10 10),Z2648,Z2648⟩,⟨Z3560,(R (R (R Z7315 u11 11) u75 75) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3847,(R Z7458 u13 13),(R u65 Z237 65)⟩,⟨(R u32 Z1212 32),Z5176,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2023 119),Z6032,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2985,(R (R (R Z6927 u11 11) u75 75) u118 118),Z2985,Z2985⟩⟩,⟨⟨(R Z405 u104 104),(R Z4118 u127 127),Z7651,(R Z405 u104 104)⟩,⟨(R u96 Z1440 96),Z5420,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),(R (R Z6284 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,(R Z7074 u13 13),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4394,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5617,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2453 u127 127),(R Z6584 u118 118),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3390,(R Z7224 u10 10),Z3390,Z3390⟩⟩,⟨⟨Z1037,Z4752,Z1037,Z1037⟩,⟨Z1847,(R Z5782 u127 127),Z1847,Z1847⟩,⟨(R Z2676 u115 115),(R Z6784 u13 13),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3637,(R (R Z7337 u11 11) u75 75),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z283,Z3868,Z7495,Z283⟩,⟨(R u25 Z1255 25),Z5308,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z6081 u118 118),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3005,(R Z6954 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z612 u75 75),Z4194,(R Z7743 u118 118),(R Z612 u75 75)⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨Z2329,Z6353,Z2329,Z2329⟩,⟨Z3181,Z7117,Z3181,Z3181⟩⟩,⟨⟨Z924,Z4470,Z924,Z924⟩,⟨(R u96 Z1655 96),Z5676,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6704,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3455,(R Z7259 u10 10),Z3455,Z3455⟩⟩,⟨⟨Z1093,Z4850,Z1093,Z1093⟩,⟨(R Z1892 u33 33),(R Z5810 u127 127),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2725 113),Z6819,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3668,(R (R Z7368 u11 11) u75 75),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3761,(R Z7402 u13 13),Z159⟩,⟨Z1142,Z5062,Z1142,Z1142⟩,⟨Z1934,(R Z5862 u127 127),Z1934,Z1934⟩,⟨Z2840,(R (R Z6885 u11 11) u75 75),Z2840,Z2840⟩⟩,⟨⟨Z332,Z3986,Z7540,Z332⟩,⟨(R Z1354 u89 89),(R Z5362 u127 127),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2181,(R (R (R Z6170 u10 10) u11 11) u75 75),Z2181,Z2181⟩,⟨Z3073,Z7013,Z3073,Z3073⟩⟩,⟨⟨(R Z695 u13 13),Z4278,Z7852,(R Z695 u13 13)⟩,⟨(R u96 Z1547 96),Z5484,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z6426,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7176 u10 10) u11 11) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z986 u115 115),Z4562,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3512,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3816,(R Z7428 u13 13),(R Z188 u66 66)⟩,⟨(R u119 Z1187 119),Z5140,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1990,(R (R Z5968 u11 11) u75 75),Z1990,Z1990⟩,⟨Z2946,(R Z6909 u10 10),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4062,Z7591,Z353⟩,⟨(R (R Z1412 u75 75) u89 89),Z5392,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6254 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R (R Z7058 u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨(R Z748 u13 13),Z4346,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1579 32),Z5557,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),Z6536,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R (R Z7199 u10 10) u13 13),Z3339,Z3339⟩⟩,⟨⟨Z1019,Z4682,Z1019,Z1019⟩,⟨(R (R Z1817 u97 97) u115 115),Z5753,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R Z2652 u50 50),(R (R Z6767 u11 11) u75 75),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3591,(R (R Z7320 u11 11) u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z261,Z3854,(R Z7467 u13 13),Z261⟩,⟨(R u32 Z1219 32),(R Z5189 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6044 u13 13),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,(R Z6932 u13 13),Z2991,Z2991⟩⟩,⟨⟨Z504,Z4138,Z7658,Z504⟩,⟨(R u96 Z1450 96),(R Z5430 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R (R Z6292 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3139,Z7082,Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4422,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),(R Z5624 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z6608,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,(R Z7230 u10 10),Z3395,Z3395⟩⟩,⟨⟨Z1041,(R Z4767 u127 127),Z1041,Z1041⟩,⟨Z1854,Z5786,Z1854,Z1854⟩,⟨Z2680,Z6793,Z2680,Z2680⟩,⟨Z3644,(R (R Z7342 u11 11) u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z293,Z3873,Z7502,Z293⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5314,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R (R Z2159 u10 10) u41 41),Z6100,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3009,Z6963,Z3009,Z3009⟩⟩,⟨⟨Z617,Z4210,(R Z7760 u118 118),Z617⟩,⟨(R Z1514 u89 89),Z5455,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u105 Z2333 105),Z6368,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3191,Z7136,Z3191,Z3191⟩⟩,⟨⟨(R Z932 u66 66),Z4490,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z6714 u10 10),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3462,(R Z7264 u10 10),Z3462,Z3462⟩⟩,⟨⟨Z1099,Z4865,Z1099,Z1099⟩,⟨(R (R Z1897 u5 5) u33 33),Z5814,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2749,(R Z6824 u118 118),Z2749,Z2749⟩,⟨Z3680,(R (R Z7374 u11 11) u75 75),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R (R Z7386 u11 11) u75 75),(R u65 Z29 65)⟩,⟨Z1105,Z4899,Z1105,Z1105⟩,⟨(R Z1918 u97 97),Z5835,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2757 u50 50),Z6848,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z299 u66 66),Z3879,Z7509,(R Z299 u66 66)⟩,⟨Z1307,Z5330,Z1307,Z1307⟩,⟨(R u105 Z2167 105),Z6116,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3023,Z6974,Z3023,Z3023⟩⟩,⟨⟨Z654,Z4230,Z7775,Z654⟩,⟨Z1519,Z5464,Z1519,Z1519⟩,⟨(R u105 Z2340 105),(R Z6384 u118 118),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3207,Z7149,Z3207,Z3207⟩⟩,⟨⟨Z945,Z4514,Z945,Z945⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5697 u127 127),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2550 113),Z6725,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z7281 u10 10),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3767,(R Z7410 u13 13),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1147 u118 118),Z5089,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1957,(R Z5868 u127 127),Z1957,Z1957⟩,⟨(R Z2864 u55 55),Z6892,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z342,Z4006,Z7555,Z342⟩,⟨Z1359,(R Z5372 u127 127),Z1359,Z1359⟩,⟨(R Z2214 u11 11),(R (R Z6216 u10 10) u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3081,(R (R (R Z7037 u10 10) u11 11) u75 75),Z3081,Z3081⟩⟩,⟨⟨Z705,Z4298,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5504,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z6448,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R (R Z7183 u10 10) u11 11) u75 75) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z992,Z4594,Z992,Z992⟩,⟨(R (R Z1787 u3 3) u33 33),Z5734,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2635,(R Z6751 u10 10),Z2635,Z2635⟩,⟨Z3524,(R (R (R Z7306 u11 11) u13 13) u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3828,(R Z7445 u13 13),(R u65 Z221 65)⟩,⟨(R u119 Z1194 119),Z5157,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2015 119),Z5996,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2965,(R (R Z6918 u11 11) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z377,Z4082,Z7632,Z377⟩,⟨(R u32 Z1420 32),Z5410,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),(R (R Z6269 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,(R (R Z7065 u11 11) u75 75),Z3108,Z3108⟩⟩,⟨⟨(R Z772 u75 75),(R Z4366 u127 127),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1601 96),(R Z5583 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z6560,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3372,(R Z7206 u10 10),Z3372,Z3372⟩⟩,⟨⟨Z1028,Z4710,Z1028,Z1028⟩,⟨Z1832,Z5764,Z1832,Z1832⟩,⟨Z2669,(R (R (R Z6774 u11 11) u75 75) u118 118),Z2669,Z2669⟩,⟨Z3617,(R (R (R Z7327 u11 11) u75 75) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3860,(R (R Z7482 u13 13) u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5209,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z6056,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2996 u121 121),(R Z6943 u13 13),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4162,Z7666,(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1458 96),Z5435,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2309,(R Z6320 u13 13),Z2309,Z2309⟩,⟨(R Z3156 u121 121),Z7101,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z894,Z4442,Z894,Z894⟩,⟨(R u96 Z1648 96),(R Z5652 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R Z6656 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,(R Z7249 u10 10),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4800,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1866 u104 104),(R Z5801 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2698 49),Z6803,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3656,(R (R Z7359 u11 11) u75 75),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3733,(R (R (R Z7391 u11 11) u75 75) u118 118),(R u65 Z118 65)⟩,⟨Z1115,Z4945,Z1115,Z1115⟩,⟨(R Z1923 u97 97),Z5850,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u119 Z2823 119),(R Z6858 u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z310,Z3883,Z7523,Z310⟩,⟨Z1322,Z5337,Z1322,Z1322⟩,⟨(R u105 Z2171 105),Z6132,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R (R Z3048 u121 121) u127 127),Z6993,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R Z667 u73 73),(R Z4250 u127 127),(R Z7803 u118 118),(R Z667 u73 73)⟩,⟨(R u32 Z1530 32),Z5473,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),Z6400,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3224,(R Z7166 u118 118),Z3224,Z3224⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4530,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1752,Z5702,Z1752,Z1752⟩,⟨(R u113 Z2557 113),Z6734,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z7290 u10 10),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z175,Z3774,(R Z7417 u13 13),Z175⟩,⟨Z1160,(R Z5101 u127 127),Z1160,Z1160⟩,⟨(R Z1972 u104 104),(R Z5872 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2892 u104 104) u118 118),(R (R (R Z6901 u10 10) u11 11) u75 75),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩⟩,⟨⟨Z346,Z4022,Z7566,Z346⟩,⟨(R u25 Z1375 25),Z5380,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u105 Z2226 105),(R (R Z6238 u11 11) u75 75),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3088,(R Z7044 u10 10),Z3088,Z3088⟩⟩,⟨⟨Z719,Z4314,Z719,Z719⟩,⟨Z1572,Z5516,Z1572,Z1572⟩,⟨(R u112 Z2389 112),Z6463,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3322,(R (R Z7188 u10 10) u13 13),Z3322,Z3322⟩⟩,⟨⟨Z1005,Z4614,Z1005,Z1005⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨Z2645,(R Z6758 u10 10),Z2645,Z2645⟩,⟨Z3553,(R (R Z7311 u11 11) u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3832,(R Z7452 u13 13),(R u65 Z231 65)⟩,⟨(R u32 Z1206 32),(R Z5164 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2020 119),Z6020,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2971 u50 50),(R (R Z6923 u11 11) u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z401 u104 104),Z4102,(R Z7647 u118 118),(R Z401 u104 104)⟩,⟨(R u32 Z1430 32),Z5415,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6274 u11 11) u75 75) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,(R Z7070 u13 13),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4382,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1624 u127 127),Z5599,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2432 112),Z6577,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,(R Z7212 u10 10),Z3384,Z3384⟩⟩,⟨⟨Z1034,(R Z4726 u127 127),Z1034,Z1034⟩,⟨Z1843,Z5779,Z1843,Z1843⟩,⟨Z2673,(R Z6779 u13 13),Z2673,Z2673⟩,⟨Z3632,(R (R Z7333 u11 11) u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z277,Z3864,Z7491,Z277⟩,⟨(R u96 Z1244 96),Z5274,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6072,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3000,Z6950,Z3000,Z3000⟩⟩,⟨⟨(R Z591 u10 10),Z4182,(R Z7681 u118 118),(R Z591 u10 10)⟩,⟨(R u25 Z1479 25),Z5439,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u105 Z2326 105),(R Z6344 u13 13),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3166,Z7110,Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4458,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5668,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),(R Z6680 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3451,(R Z7255 u10 10),Z3451,Z3451⟩⟩,⟨⟨Z1089,Z4833,Z1089,Z1089⟩,⟨Z1871,Z5807,Z1871,Z1871⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6809,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3663,(R (R Z7364 u11 11) u75 75),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3758,(R Z7398 u13 13),(R Z139 u75 75)⟩,⟨Z1127,(R Z5053 u127 127),Z1127,Z1127⟩,⟨Z1930,Z5858,Z1930,Z1930⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6872,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z329,Z3974,(R Z7534 u118 118),Z329⟩,⟨Z1349,Z5355,Z1349,Z1349⟩,⟨Z2178,Z6160,Z2178,Z2178⟩,⟨Z3054,Z7001,Z3054,Z3054⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4266,Z7816,(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1534 32),Z5479,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z6412,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3235 u55 55),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z979,(R Z4550 u127 127),Z979,Z979⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z5707 u127 127),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u49 Z2578 49),Z6739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R (R (R Z7295 u11 11) u13 13) u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z185,Z3800,(R Z7422 u13 13),Z185⟩,⟨(R u119 Z1181 119),Z5122,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1977,(R Z5934 u118 118),Z1977,Z1977⟩,⟨(R u49 Z2904 49),(R Z6905 u10 10),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z350,Z4050,(R Z7573 u118 118),Z350⟩,⟨(R (R Z1409 u75 75) u89 89),Z5388,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2240 u75 75),(R (R Z6245 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3098,(R (R Z7054 u11 11) u75 75),Z3098,Z3098⟩⟩,⟨⟨Z724,Z4330,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5547,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),Z6484,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R Z7193 u10 10) u13 13),Z3333,Z3333⟩⟩,⟨⟨Z1016,Z4662,Z1016,Z1016⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z5749 u127 127),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z2649 u50 50),(R (R (R Z6764 u11 11) u13 13) u75 75),(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3561,(R (R Z7317 u11 11) u75 75),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3848,(R Z7460 u13 13),(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z5179,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2025 u104 104),(R Z6035 u10 10),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2986,(R (R Z6929 u11 11) u75 75),Z2986,Z2986⟩⟩,⟨⟨Z497,Z4122,Z7652,Z497⟩,⟨(R u96 Z1444 96),Z5422,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),(R (R Z6285 u11 11) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3126,(R Z7076 u13 13),Z3126,Z3126⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4402,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1631 32),Z5620,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2456 48),Z6592,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,(R Z7226 u10 10),Z3392,Z3392⟩⟩,⟨⟨Z1038,Z4755,Z1038,Z1038⟩,⟨Z1848,Z5783,Z1848,Z1848⟩,⟨(R Z2677 u115 115),(R Z6787 u13 13),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3639,(R (R (R Z7338 u11 11) u75 75) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z287,Z3869,(R Z7496 u118 118),Z287⟩,⟨(R u25 (R u9 Z1257 9) 25),(R Z5309 u127 127),(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨Z2136,(R Z6084 u118 118),Z2136,Z2136⟩,⟨Z3006,Z6958,Z3006,Z3006⟩⟩,⟨⟨(R Z613 u75 75),Z4198,Z7745,(R Z613 u75 75)⟩,⟨Z1506,Z5445,Z1506,Z1506⟩,⟨Z2330,Z6356,Z2330,Z2330⟩,⟨Z3182,Z7131,Z3182,Z3182⟩⟩,⟨⟨Z927,Z4474,Z927,Z927⟩,⟨(R u96 Z1656 96),Z5677,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2495 49),Z6708,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3456,(R (R Z7260 u10 10) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z1094,Z4851,Z1094,Z1094⟩,⟨(R (R Z1893 u5 5) u33 33),Z5811,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2726 113),Z6820,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3670,(R (R Z7369 u11 11) u75 75),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3762,(R Z7403 u13 13),Z160⟩,⟨(R Z1143 u118 118),Z5064,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1941,Z5863,Z1941,Z1941⟩,⟨Z2852,(R Z6886 u13 13),Z2852,Z2852⟩⟩,⟨⟨Z333,Z3990,(R Z7541 u118 118),Z333⟩,⟨(R Z1355 u89 89),Z5364,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2182,(R (R (R Z6172 u10 10) u11 11) u75 75),Z2182,Z2182⟩,⟨Z3075,(R Z7022 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R Z697 u10 10),Z4282,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z5486,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),Z6428,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7178 u10 10) u11 11) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z988 u115 115),Z4574,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1770,Z5721,Z1770,Z1770⟩,⟨(R u49 Z2591 49),Z6747,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3515,(R (R (R Z7301 u11 11) u13 13) u75 75),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3817,(R (R Z7429 u13 13) u118 118),(R Z189 u66 66)⟩,⟨(R u119 Z1189 119),Z5143,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1992,Z5976,Z1992,Z1992⟩,⟨Z2947,(R (R Z6912 u10 10) u118 118),Z2947,Z2947⟩⟩,⟨⟨Z354,Z4066,Z7599,Z354⟩,⟨Z1413,Z5393,Z1413,Z1413⟩,⟨(R u48 Z2248 48),(R (R Z6258 u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,(R (R Z7059 u11 11) u75 75),Z3103,Z3103⟩⟩,⟨⟨(R Z749 u11 11),Z4350,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1581 32),Z5573,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),Z6540,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R (R Z7201 u10 10) u13 13),Z3351,Z3351⟩⟩,⟨⟨Z1022,(R Z4690 u127 127),Z1022,Z1022⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨Z2665,(R (R Z6769 u11 11) u75 75),Z2665,Z2665⟩,⟨Z3613,(R (R Z7322 u11 11) u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z262,Z3855,(R (R Z7474 u13 13) u118 118),Z262⟩,⟨(R u32 Z1221 32),(R Z5192 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6045,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2992,(R Z6934 u13 13),Z2992,Z2992⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4142,Z7659,(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z5431,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),(R Z6296 u13 13),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,Z7083,Z3141,Z3141⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4426,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1644 96),Z5627,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z6612 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,(R (R Z7233 u10 10) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z1042,Z4784,Z1042,Z1042⟩,⟨Z1858,(R Z5787 u127 127),Z1858,Z1858⟩,⟨Z2681,Z6794,Z2681,Z2681⟩,⟨Z3645,(R (R Z7353 u11 11) u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3874,Z7503,(R Z294 u66 66)⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5316,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R Z2162 u10 10),(R (R Z6106 u11 11) u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3015,Z6965,Z3015,Z3015⟩⟩,⟨⟨Z646,Z4214,(R Z7762 u118 118),Z646⟩,⟨(R Z1515 u89 89),Z5456,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2334 105),Z6372,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3194,Z7137,Z3194,Z3194⟩⟩,⟨⟨(R Z933 u66 66),Z4494,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1723,Z5684,Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R (R Z6715 u11 11) u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,(R (R Z7267 u10 10) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z1100,Z4871,Z1100,Z1100⟩,⟨Z1899,(R Z5815 u127 127),Z1899,Z1899⟩,⟨Z2750,Z6827,Z2750,Z2750⟩,⟨Z3682,(R (R Z7375 u11 11) u75 75),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3716,(R (R Z7387 u11 11) u75 75),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1108,(R Z4900 u127 127),Z1108,Z1108⟩,⟨(R Z1919 u97 97),(R Z5837 u127 127),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2759 u50 50),Z6850,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z300,Z3880,Z7510,Z300⟩,⟨(R u25 Z1312 25),Z5334,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u105 Z2168 105),Z6120,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3035,(R Z6977 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z660,Z4234,(R Z7782 u118 118),Z660⟩,⟨(R u32 Z1520 32),Z5470,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,Z6392,Z2345,Z2345⟩,⟨(R Z3208 u118 118),Z7151,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z954,Z4518,Z954,Z954⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5698,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2551 113),(R Z6731 u10 10),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R Z7282 u10 10),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z172,Z3769,(R Z7411 u13 13),Z172⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨(R Z2865 u55 55),Z6893,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z343,Z4010,Z7556,Z343⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨(R u105 Z2217 105),(R Z6224 u10 10),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3082,(R Z7039 u10 10),Z3082,Z3082⟩⟩,⟨⟨Z706,Z4302,Z706,Z706⟩,⟨(R u96 Z1559 96),(R Z5505 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),Z6456,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7185 u10 10) u11 11) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z993,Z4602,Z993,Z993⟩,⟨(R (R Z1788 u3 3) u33 33),Z5739,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨Z2636,(R Z6752 u10 10),Z2636,Z2636⟩,⟨Z3525,(R (R Z7307 u11 11) u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,(R Z7447 u13 13),(R u65 Z225 65)⟩,⟨Z1195,Z5158,Z1195,Z1195⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨(R Z2967 u50 50),(R (R Z6919 u11 11) u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z378,Z4086,Z7643,Z378⟩,⟨(R u32 Z1424 32),(R Z5411 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2259 48),(R (R Z6270 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R (R Z7066 u11 11) u75 75),Z3109,Z3109⟩⟩,⟨⟨(R Z773 u75 75),Z4370,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1603 96),(R Z5585 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),Z6564,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R Z7207 u10 10),Z3375,Z3375⟩⟩,⟨⟨Z1029,Z4714,Z1029,Z1029⟩,⟨Z1833,Z5765,Z1833,Z1833⟩,⟨Z2670,(R (R Z6776 u11 11) u75 75),Z2670,Z2670⟩,⟨Z3618,(R (R Z7329 u11 11) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3861,(R Z7487 u13 13),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5213,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z6062,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2997 u121 121),(R Z6945 u13 13),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z565,Z4170,Z7677,Z565⟩,⟨Z1463,Z5436,Z1463,Z1463⟩,⟨(R (R Z2317 u13 13) u41 41),(R Z6328 u13 13),(R (R Z2317 u13 13) u41 41),(R (R Z2317 u13 13) u41 41)⟩,⟨(R (R Z3157 u121 121) u127 127),Z7105,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4446,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z6664,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,(R Z7251 u10 10),Z3436,Z3436⟩⟩,⟨⟨Z1070,Z4802,Z1070,Z1070⟩,⟨(R Z1867 u104 104),Z5803,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2699 49),Z6804,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3658,(R (R Z7360 u11 11) u75 75),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z7395 u11 11) u75 75),(R u65 Z126 65)⟩,⟨Z1121,Z4953,Z1121,Z1121⟩,⟨Z1924,(R Z5852 u127 127),Z1924,Z1924⟩,⟨(R u119 Z2829 119),Z6862,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z320,Z3884,Z7525,Z320⟩,⟨(R Z1333 u10 10),(R Z5339 u127 127),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u105 Z2172 105),Z6136,(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6995,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z4254,Z7807,(R Z669 u73 73)⟩,⟨(R u32 Z1531 32),Z5476,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z6402,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3232 u55 55),Z7170,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4534,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1755,Z5703,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,(R Z7291 u10 10),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z176,Z3793,(R (R Z7418 u13 13) u118 118),Z176⟩,⟨Z1165,(R Z5114 u127 127),Z1165,Z1165⟩,⟨(R (R Z1973 u104 104) u118 118),Z5914,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2895 49),(R (R Z6902 u10 10) u13 13),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z347,Z4030,Z7568,Z347⟩,⟨Z1395,(R Z5381 u127 127),Z1395,Z1395⟩,⟨(R u105 Z2227 105),(R (R Z6240 u11 11) u75 75),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3092,(R Z7051 u10 10),Z3092,Z3092⟩⟩,⟨⟨Z720,Z4318,Z720,Z720⟩,⟨(R u32 Z1573 32),(R Z5520 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),Z6464,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,(R (R Z7189 u10 10) u13 13),Z3326,Z3326⟩⟩,⟨⟨Z1008,(R Z4618 u127 127),Z1008,Z1008⟩,⟨Z1798,(R Z5746 u127 127),Z1798,Z1798⟩,⟨Z2646,(R Z6761 u10 10),Z2646,Z2646⟩,⟨Z3557,(R (R Z7312 u11 11) u75 75),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3842,(R Z7455 u13 13),(R u65 Z232 65)⟩,⟨(R u32 Z1209 32),Z5167,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6024,Z2021,Z2021⟩,⟨Z2983,(R (R Z6924 u11 11) u75 75),Z2983,Z2983⟩⟩,⟨⟨(R Z403 u104 104),Z4110,Z7649,(R Z403 u104 104)⟩,⟨(R u32 Z1431 32),(R Z5416 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z6276 u11 11) u75 75) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3117,(R Z7072 u13 13),Z3117,Z3117⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4386,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1627 32),Z5600,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2434 112),Z6579,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R Z7221 u10 10),Z3385,Z3385⟩⟩,⟨⟨Z1035,(R Z4730 u127 127),Z1035,Z1035⟩,⟨Z1844,Z5780,Z1844,Z1844⟩,⟨Z2674,(R Z6781 u13 13),Z2674,Z2674⟩,⟨Z3633,(R (R Z7334 u11 11) u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z281,Z3865,Z7492,Z281⟩,⟨(R u96 Z1245 96),Z5283,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6078,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3002,Z6951,Z3002,Z3002⟩⟩,⟨⟨Z605,(R Z4186 u127 127),Z7686,Z605⟩,⟨(R u25 Z1484 25),Z5440,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u105 Z2327 105),(R Z6348 u13 13),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3167,Z7112,Z3167,Z3167⟩⟩,⟨⟨Z920,Z4462,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5669,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R Z6684 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,(R Z7256 u10 10),Z3452,Z3452⟩⟩,⟨⟨Z1090,Z4846,Z1090,Z1090⟩,⟨Z1873,Z5808,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6812,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3665,(R (R (R Z7365 u11 11) u75 75) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3759,(R Z7399 u13 13),Z141⟩,⟨Z1129,(R Z5055 u127 127),Z1129,Z1129⟩,⟨Z1931,(R Z5859 u127 127),Z1931,Z1931⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z6873,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨Z330,Z3978,Z7537,Z330⟩,⟨Z1350,Z5359,Z1350,Z1350⟩,⟨Z2179,Z6164,Z2179,Z2179⟩,⟨Z3056,(R Z7004 u118 118),Z3056,Z3056⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4270,(R Z7847 u118 118),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1535 32),(R Z5480 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z6414,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3236 u55 55),(R (R (R Z7174 u10 10) u11 11) u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z984 u115 115),Z4554,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5712,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R (R (R Z7297 u11 11) u13 13) u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z186,Z3810,(R Z7424 u13 13),Z186⟩,⟨(R u119 Z1184 119),(R Z5137 u127 127),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1981,Z5960,Z1981,Z1981⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z6907 u10 10),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨Z351,Z4054,Z7576,Z351⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z5389 u127 127),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2242,(R (R Z6246 u11 11) u75 75),Z2242,Z2242⟩,⟨Z3099,(R (R Z7055 u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4334,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u32 Z1577 32),Z5548,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),Z6488,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R (R Z7194 u10 10) u13 13),Z3335,Z3335⟩⟩,⟨⟨Z1017,Z4666,Z1017,Z1017⟩,⟨(R (R Z1814 u97 97) u115 115),Z5750,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R Z2650 u50 50),(R (R Z6765 u11 11) u75 75),(R Z2650 u50 50),(R Z2650 u50 50)⟩,⟨Z3564,(R (R Z7318 u11 11) u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3849,(R (R Z7463 u13 13) u118 118),(R u65 Z239 65)⟩,⟨(R u32 Z1216 32),Z5183,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R (R Z6038 u11 11) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,(R (R Z6930 u11 11) u75 75),Z2988,Z2988⟩⟩,⟨⟨Z498,Z4126,Z7654,Z498⟩,⟨(R u96 Z1445 96),Z5427,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),(R (R Z6288 u11 11) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3127,(R (R Z7077 u13 13) u118 118),Z3127,Z3127⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4410,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5621,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2457 48),Z6596,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,(R Z7228 u10 10),Z3393,Z3393⟩⟩,⟨⟨Z1039,Z4757,Z1039,Z1039⟩,⟨Z1852,Z5784,Z1852,Z1852⟩,⟨(R Z2678 u115 115),(R (R Z6788 u13 13) u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3641,(R (R Z7340 u11 11) u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z288,Z3870,Z7499,Z288⟩,⟨(R u25 (R u9 Z1260 9) 25),(R Z5312 u127 127),(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨Z2150,Z6092,Z2150,Z2150⟩,⟨Z3007,Z6959,Z3007,Z3007⟩⟩,⟨⟨(R Z614 u75 75),Z4202,Z7747,(R Z614 u75 75)⟩,⟨Z1512,Z5446,Z1512,Z1512⟩,⟨Z2331,Z6362,Z2331,Z2331⟩,⟨Z3184,(R Z7132 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R Z930 u66 66),Z4482,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u96 Z1657 96),Z5678,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2496 49),Z6712,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3458,(R Z7262 u10 10),Z3458,Z3458⟩⟩,⟨⟨Z1095,Z4854,Z1095,Z1095⟩,⟨(R (R Z1894 u5 5) u33 33),Z5812,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2736,Z6821,Z2736,Z2736⟩,⟨Z3672,(R (R Z7371 u11 11) u75 75),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3763,(R Z7405 u13 13),Z161⟩,⟨(R Z1144 u118 118),Z5079,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1943,Z5864,Z1943,Z1943⟩,⟨Z2853,Z6887,Z2853,Z2853⟩⟩,⟨⟨Z334,Z3994,Z7544,Z334⟩,⟨(R Z1356 u89 89),Z5365,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2188,(R (R Z6174 u10 10) u13 13),Z2188,Z2188⟩,⟨Z3077,(R Z7028 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z702,Z4286,Z702,Z702⟩,⟨(R u96 Z1549 96),(R Z5487 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R Z6432 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7179 u10 10) u11 11) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z989,Z4578,Z989,Z989⟩,⟨Z1771,Z5722,Z1771,Z1771⟩,⟨Z2628,(R (R (R Z6748 u10 10) u11 11) u75 75),Z2628,Z2628⟩,⟨Z3517,(R (R (R (R Z7302 u11 11) u13 13) u75 75) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3823,(R Z7431 u13 13),(R Z190 u66 66)⟩,⟨(R u119 Z1190 119),Z5145,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1995,Z5980,Z1995,Z1995⟩,⟨Z2958,(R Z6914 u10 10),Z2958,Z2958⟩⟩,⟨⟨Z357,Z4070,Z7602,Z357⟩,⟨(R u32 Z1414 32),Z5394,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),(R (R Z6260 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,(R (R Z7060 u11 11) u75 75),Z3104,Z3104⟩⟩,⟨⟨Z765,Z4354,Z765,Z765⟩,⟨(R u32 Z1582 32),Z5574,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),Z6546,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,(R Z7202 u10 10),Z3352,Z3352⟩⟩,⟨⟨Z1024,Z4694,Z1024,Z1024⟩,⟨Z1821,Z5758,Z1821,Z1821⟩,⟨Z2666,(R (R Z6770 u11 11) u75 75),Z2666,Z2666⟩,⟨Z3614,(R (R Z7323 u11 11) u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z263,Z3857,(R Z7476 u13 13),Z263⟩,⟨(R u96 Z1229 96),Z5193,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6046,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2993 u121 121),(R Z6936 u13 13),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4146,Z7661,(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z5432,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),(R Z6300 u13 13),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3152 u121 121) u127 127),Z7085,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4430,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1645 96),(R Z5631 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z6620,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,(R Z7235 u10 10),Z3399,Z3399⟩⟩,⟨⟨Z1044,Z4793,Z1044,Z1044⟩,⟨Z1860,(R Z5788 u127 127),Z1860,Z1860⟩,⟨(R u49 Z2686 49),Z6796,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3649,(R (R Z7354 u11 11) u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3875,Z7504,(R Z295 u66 66)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5318,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u105 Z2164 105),(R (R Z6108 u11 11) u75 75),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3016,(R Z6966 u118 118),Z3016,Z3016⟩⟩,⟨⟨Z647,Z4218,Z7767,Z647⟩,⟨Z1516,Z5457,Z1516,Z1516⟩,⟨Z2336,Z6378,Z2336,Z2336⟩,⟨Z3203,Z7139,Z3203,Z3203⟩⟩,⟨⟨(R Z934 u66 66),Z4502,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5686 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2510 113),Z6717,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R Z7269 u10 10),Z3464,Z3464⟩⟩,⟨⟨Z1101,Z4874,Z1101,Z1101⟩,⟨Z1901,(R Z5816 u127 127),Z1901,Z1901⟩,⟨Z2754,Z6828,Z2754,Z2754⟩,⟨Z3684,(R (R Z7376 u11 11) u75 75),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38998 ok38998)
