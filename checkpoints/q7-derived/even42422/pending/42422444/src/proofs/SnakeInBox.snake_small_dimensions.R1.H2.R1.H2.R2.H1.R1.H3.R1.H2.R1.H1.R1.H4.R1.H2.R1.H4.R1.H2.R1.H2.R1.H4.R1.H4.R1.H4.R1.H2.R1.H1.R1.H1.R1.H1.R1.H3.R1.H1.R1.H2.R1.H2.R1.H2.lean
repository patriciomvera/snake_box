import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s26067 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7895963154052764991516) (lf 1138823) (lf 1138823)) (node (lf 65424767508503) (lf 1126007667169984520) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711885001) (lf 1126035154961088532) (lf 16711885001) (lf 16711885001)) (lf 3424537)) (node (node (lf 7600842271574514024582) (lf 7822320299542938452008) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 179225630408775) (lf 9076536751577721241612) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 9224110711864247484442) (lf 761945) (lf 761945)) (lf 3277139)) (node (node (lf 8043618172539877081226) (lf 115454224113684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 130305886871749) (lf 6125012664882062114830) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749316948012) (lf 8707809048879858073636) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473789)) (node (node (lf 10920940896786378440712) (lf 115454224007176) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132995624981) (lf 1098962979258581012) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 7453376426261984362564) (lf 66528440393833) (lf 66528440393833)) (lf 6420223625954293252120))) (node (node (node (lf 10134610055) (lf 819740902410338332) (lf 10134610055) (lf 10134610055)) (node (lf 8120639529) (lf 1099005860212703240) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139083) (lf 8707601875600417259542) (lf 138003542139083) (lf 138003542139083)) (lf 3162407)) (node (node (lf 3556974613) (lf 8855401020266358947884) (lf 3556974613) (lf 3556974613)) (node (lf 40136939708425) (lf 1098955282677317644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 8560172040397571784730) (lf 1925315) (lf 1925315)) (lf 3490145)) (node (node (lf 52228882882575) (lf 1044925280483049505) (lf 52228882882575) (lf 52228882882575)) (node (lf 6375989323) (lf 7305658328797149446158) (lf 6375989323) (lf 6375989323)) (node (lf 1648379043382935598) (lf 1062940778772643878) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 6198808649475800924176)) (node (node (lf 59926403964941) (lf 1107967979624251400) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269854716100) (lf 891803990382395412) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727731871803) (lf 9076843027138708570180) (lf 68727731871803) (lf 68727731871803)) (lf 6715398552731947221016))) (node (node (node (lf 9597722763) (lf 6715371534432717832222) (lf 9597722763) (lf 9597722763)) (node (lf 4094009373) (lf 738667307118788620) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 1107967979624415254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506477)) (node (node (lf 7895918115861830975622) (lf 1080959576402952238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1044953874766045382) (lf 9002920912068589207564) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361843598065704) (lf 8560036937906308562980) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260783)) (node (node (lf 1315079681447624741) (lf 738667307118723080) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1712209) (lf 9002902898769591320590) (lf 1712209) (lf 1712209)) (node (lf 1990867) (lf 9076843010646034153510) (lf 1990867) (lf 1990867)) (lf 8855337954478412857360)) (node (node (lf 11745419407) (lf 945846087204503560) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 137447141097492) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792886373586534460) (lf 9003074066341757288518) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7896026202248525037592))) (node (node (node (lf 918828892453707914) (lf 7527172388865490616350) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1630403) (lf 9224047653772882788364) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 8707773012386257649686) (lf 6376087639) (lf 6376087639)) (lf 3342663)) (node (node (lf 1270064576834273307) (lf 963886876812034132) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8043708269824413548682) (lf 891790796242714638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 876619) (lf 8707745998485074772004) (lf 876619) (lf 876619)) (lf 3277175)) (node (node (lf 127004935774343) (lf 78068144259080) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728595) (lf 909809593067159572) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 1126008766681628714) (lf 69827109511223) (lf 69827109511223)) (lf 8855139800492854706200)) (node (node (lf 16308936851) (lf 107756703268872) (lf 16308936851) (lf 16308936851)) (node (lf 9076798001593970114710) (lf 945866977925742612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251) (lf 7896161310237346398232)))) (node (node (node (node (lf 1597587) (lf 7895981168451274506268) (lf 1597587) (lf 1597587)) (node (lf 11437260579666835849238) (lf 1062958370958917640) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51133398278219) (lf 7305604289999667413014) (lf 51133398278219) (lf 51133398278219)) (lf 3293467)) (node (node (lf 10035389081661512712200) (lf 7822347321140702724136) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 127007486189767) (lf 7305658327697637818380) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827037) (lf 7748380193164053757978) (lf 1827037) (lf 1827037)) (lf 3391829)) (node (node (lf 85835946946058649289785356) (lf 882790198017556506) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 130305886871693) (lf 8559982882616152113166) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957302051020) (lf 8707908128071660404772) (lf 131957302051020) (lf 131957302051020)) (lf 3383707)) (node (node (lf 15637749925) (lf 135247849226248) (lf 15637749925) (lf 15637749925)) (node (lf 64327135043605) (lf 90162772344852) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 9002902928456405270596) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7379454317788934766616))) (node (node (node (lf 13355901063) (lf 8855364982673246896156) (lf 13355901063) (lf 13355901063)) (node (lf 34638576050203) (lf 1126034055449444360) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 7305658333195195957270) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 30238650343447) (lf 8855337970971087274030) (lf 30238650343447) (lf 30238650343447)) (node (lf 99135164195684672269221896) (lf 7453367388276404027404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 7748524308352129875994) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 122606218043535) (lf 882796795087323174) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912858300615) (lf 945833992576647182) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194641) (lf 8560172046994641551398) (lf 7584194641) (lf 7584194641)) (lf 8855139796094808195088)) (node (node (lf 11611185293) (lf 84665214124040) (lf 11611185293) (lf 11611185293)) (node (lf 48934106488855) (lf 1062940778772611092) (lf 48934106488855) (lf 48934106488855)) (node (lf 13946297033705294348346) (lf 9224434994127162933316) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 7600842268271616311320))) (node (node (node (lf 13624270987) (lf 756691607138664478) (lf 13624270987) (lf 13624270987)) (node (lf 4228341807) (lf 891789696731086860) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 7748515298953851863062) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 7896026205551422750854) (lf 7896161326730020814902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 58829979639883) (lf 9002956940865608237068) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 891802890870800420) (lf 136905372803273) (lf 136905372803273)) (lf 3408241)) (node (node (lf 12080971941) (lf 891789696731021320) (lf 12080971941) (lf 12080971941)) (node (lf 7583965257) (lf 8560235084195285319694) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 945863679390810154) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 954842294161932304)) (node (node (lf 1433745) (lf 1107975676205760520) (lf 1433745) (lf 1433745)) (node (lf 122609976631447) (lf 1044942872669356052) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634616894) (lf 9224480031222948347974) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7379535382582227583000))) (node (node (node (lf 43432789811215) (lf 7896161313535881281566) (lf 43432789811215) (lf 43432789811215)) (node (lf 5167980613) (lf 7305604284502109274124) (lf 5167980613) (lf 5167980613)) (node (lf 8523604047) (lf 8560235088593331830806) (lf 8523604047) (lf 8523604047)) (lf 3162443)) (node (node (lf 102815008792731) (lf 1080981566635507798) (lf 102815008792731) (lf 102815008792731)) (node (lf 1679437) (lf 1098956382188765198) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 7453376408669798318116) (lf 7181262891) (lf 7181262891)) (lf 3424633)) (node (node (lf 1035927981531660455) (lf 945833992576417800) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 185823505580115) (lf 1098960780235292692) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923153974) (lf 1098989367538040874) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6715326495137909162008)) (node (node (lf 133053122248850) (lf 127550328487944) (lf 133053122248850) (lf 133053122248850)) (node (lf 5973401625) (lf 1107996566926999572) (lf 5973401625) (lf 5973401625)) (lf 3383707) (lf 963853891597418520)))) (node (node (node (node (lf 303113) (lf 7822203199355556839452) (lf 303113) (lf 303113)) (node (lf 135801968320663) (lf 1044946171204288520) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 9224065673668950442006) (lf 50033349713947) (lf 50033349713947)) (lf 3473693)) (node (node (lf 114358941237388) (lf 7896161319033439420456) (lf 114358941237388) (lf 114358941237388)) (node (lf 127008023044231) (lf 9076545758776975998988) (lf 127008023044231) (lf 127008023044231)) (node (lf 1810641) (lf 891797393312661530) (lf 1810641) (lf 1810641)) (lf 3539285)) (node (node (lf 121506572230797) (lf 747687706754334756) (lf 121506572230797) (lf 121506572230797)) (node (lf 130305886822541) (lf 7231862345302922264590) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957301805228) (lf 9076861023945032040484) (lf 131957301805228) (lf 131957301805228)) (lf 1117010368419266646)) (node (node (lf 10994736881380318609451) (lf 747680004065902600) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 119311307530437) (lf 945846087204503572) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 8560199085085080240196) (lf 136905641238745) (lf 136905641238745)) (lf 8043537104443686584344))) (node (node (node (lf 2751602697) (lf 954848891365916700) (lf 2751602697) (lf 2751602697)) (node (lf 16845856923) (lf 639588115719241740) (lf 16845856923) (lf 16845856923)) (node (lf 138003407855819) (lf 9224119716864478986262) (lf 138003407855819) (lf 138003407855819)) (lf 3162411)) (node (node (lf 1252030385236410391) (lf 9150512897748741242926) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 128106595147973) (lf 7453376395475658784780) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 9224263834251578359834) (lf 15503777959) (lf 15503777959)) (lf 3342691)) (node (node (lf 122056462254222) (lf 945863682545041476) (lf 122056462254222) (lf 122056462254222)) (node (lf 113813078204559) (lf 1107963581577904142) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 7748542329347709157414) (lf 16846332147) (lf 16846332147)) (lf 7600815242275805528080)) (node (node (lf 129753983254668) (lf 1044919782924828680) (lf 129753983254668) (lf 129753983254668)) (node (lf 47834326425623) (lf 107756703268884) (lf 47834326425623) (lf 47834326425623)) (node (lf 138004951417018) (lf 8560199086184591867974) (lf 138004951417018) (lf 138004951417018)) (lf 8855220865286147522584))) (node (node (node (lf 5167521805) (lf 7822203200455068467230) (lf 5167521805) (lf 5167521805)) (node (lf 8523341879) (lf 1098955282677137420) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 9224254824853300346902) (lf 8389369885) (lf 8389369885)) (lf 3408193)) (node (node (lf 84628054252200188107194376) (lf 8043735281518988918842) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1486246157188972619) (lf 9076861010750892507148) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1080992019110232232) (lf 1062939679261016100) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539313)) (node (node (lf 1324087980348211239) (lf 1062926485121237000) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448521) (lf 9224416950041839468558) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320629) (lf 1107993268392067114) (lf 136905641320629) (lf 136905641320629)) (lf 79173293932560)) (node (node (lf 1974445) (lf 891803990382395400) (lf 1974445) (lf 1974445)) (node (lf 135804653068487) (lf 1126007667169984532) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056881) (lf 9224471026222716846154) (lf 1056881) (lf 1056881)) (lf 7896107267041817853976))) (node (node (node (lf 1216014783430770703) (lf 7379481348182792060968) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 117111747322053) (lf 9002704739286475030540) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 7231862351899992031258) (lf 14967070927) (lf 14967070927)) (lf 3293515)) (node (node (lf 102815008776339) (lf 108856349040648) (lf 102815008776339) (lf 102815008776339)) (node (lf 59928551710733) (lf 675618012249899022) (lf 59928551710733) (lf 59928551710733)) (node (lf 137454793089226) (lf 9076689887159191650340) (lf 137454793089226) (lf 137454793089226)) (lf 3219847)) (node (node (lf 1384489) (lf 82464848642056) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 747682203089190932) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775440055) (lf 1098993765584617514) (lf 136905775440055) (lf 136905775440055)) (lf 7600770210677578252312)) (node (node (lf 64324987297813) (lf 137447141097480) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 1098993765584617492) (lf 5973286937) (lf 5973286937)) (lf 3440913) (lf 83571340443672)))) (node (node (node (node (lf 565261) (lf 7600878299267658596380) (lf 565261) (lf 565261)) (node (lf 3825655833) (lf 1126010965704917000) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961242) (lf 7305649325995941199894) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473695)) (node (node (lf 1269907) (lf 1080956277868068904) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 909804095509184524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 1107970178647670810) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 14765236364) (lf 891802894830452772) (lf 14765236364) (lf 14765236364)) (node (lf 44535523139655) (lf 8560027918612425900046) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181295663) (lf 882796790993469478) (lf 7181295663) (lf 7181295663)) (lf 7600743184681767469072)) (node (node (lf 1417261) (lf 909809593067159560) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 1107975676205760532) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905574121688) (lf 8560235113882099269700) (lf 136905574121688) (lf 136905574121688)) (lf 6420241640352802766872))) (node (node (node (lf 22541666230281) (lf 1080949680798302236) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094124061) (lf 8559928838321111941132) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 945838390623158294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309867)) (node (node (lf 118208171548823) (lf 8855392014166615818286) (lf 118208171548823) (lf 118208171548823)) (node (lf 8560262142083443769540) (lf 9002902897670079692812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 7231871364596804927524) (lf 62129453998121) (lf 62129453998121)) (lf 3178861)) (node (node (lf 270361) (lf 639588113840177160) (lf 270361) (lf 270361)) (node (lf 936862535504150670) (lf 8560172033800502018062) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880275) (lf 8560235097389424853030) (lf 16577880275) (lf 16577880275)) (lf 7822203192758487072784)) (node (node (lf 3154468903) (lf 90162772344840) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 127550328487956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727732084845) (lf 9224281872839343685702) (lf 68727732084845) (lf 68727732084845)) (lf 7600869289869380583448))) (node (node (node (lf 112711552966797) (lf 7822239229252087496734) (lf 112711552966797) (lf 112711552966797)) (node (lf 1056829) (lf 6124994649384040972300) (lf 1056829) (lf 1056829)) (node (lf 14832804045) (lf 9002902903167637831702) (lf 14832804045) (lf 14832804045)) (lf 3293509)) (node (node (lf 1269787) (lf 963880279742267464) (lf 1269787) (lf 1269787)) (node (lf 129207314784459) (lf 738668406630416398) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255283307) (lf 7305793448880598712356) (lf 8255283307) (lf 8255283307)) (lf 3277173)) (node (node (lf 161631833538599) (lf 78066667864072) (lf 161631833538599) (lf 161631833538599)) (node (lf 16174948557) (lf 747680004065902612) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 1044943972181000234) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6715317487938654404632)) (node (node (lf 12550856885) (lf 1062940778772611080) (lf 12550856885) (lf 12550856885)) (node (lf 8191327264458147414166) (lf 1062958370958917652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3285391) (lf 900803496814116888))) (node (node (node (lf 7600770206283894702214) (lf 7896026211044618059816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 116561924366530) (lf 7305649320498383061004) (lf 116561924366530) (lf 116561924366530)) (node (lf 14966972575) (lf 8560027925209495666714) (lf 14966972575) (lf 14966972575)) (lf 3490125)) (node (node (lf 8043492070650799079562) (lf 82472029306900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 114912724082885) (lf 8559964868217642598414) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 8707773020082839044132) (lf 62129722466349) (lf 62129722466349)) (lf 3375485)) (node (node (lf 57727112241161) (lf 2818736136) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 909811792090447892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117028513516011702) (lf 1099008059235991594) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8855148807692109463576)) (node (node (lf 16376045732) (lf 1044942872669356040) (lf 16376045732) (lf 16376045732)) (node (lf 14564384921) (lf 1099008059235991572) (lf 14564384921) (lf 14564384921)) (lf 3211543) (lf 711654511353249820))))) (node (node (node (node (node (lf 1204359) (lf 756690507627036700) (lf 1204359) (lf 1204359)) (node (lf 34638307581975) (lf 909835981346619400) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564270233) (lf 6051225692985136201750) (lf 14564270233) (lf 14564270233)) (lf 3195163)) (node (node (lf 1187857) (lf 8855337967672552390696) (lf 1187857) (lf 1187857)) (node (lf 179226167279687) (lf 9224110704167666089996) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 7231871359099246788634) (lf 1056861) (lf 1056861)) (lf 3293523)) (node (node (lf 1286173) (lf 129751030005780) (lf 1286173) (lf 1286173)) (node (lf 112713566560397) (lf 693632410759413774) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630434348) (lf 9002956954059747770404) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3506557)) (node (node (lf 11342766245) (lf 127550328307720) (lf 11342766245) (lf 11342766245)) (node (lf 64327135158341) (lf 1107970178647539732) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440295513) (lf 7748524331441874059332) (lf 66528440295513) (lf 66528440295513)) (lf 6641584554839210524696))) (node (node (node (lf 11208351879) (lf 8855337961075482624028) (lf 11208351879) (lf 11208351879)) (node (lf 8120639513) (lf 1108013059601661960) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139035) (lf 9076536757075279380502) (lf 138003542139035) (lf 138003542139035)) (lf 3211559)) (node (node (lf 5704458261) (lf 963864886579478572) (lf 5704458261) (lf 5704458261)) (node (lf 57729259986953) (lf 1107962482066276364) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 9002893898167406329882) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 1098968476816801825) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5302214671) (lf 7453232281387094294542) (lf 5302214671) (lf 5302214671)) (node (lf 1648386739964330030) (lf 1107976775717437478) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 6346382602065745772560)) (node (node (lf 59926403915789) (lf 1125982378402168840) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 909818389160312852) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 9224416979728653418564) (lf 69827243499579) (lf 69827243499579)) (lf 6862972505321892069400))) (node (node (node (lf 10403029131) (lf 7379454321087469649950) (lf 10403029131) (lf 10403029131)) (node (lf 8389107757) (lf 747674506507747340) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 1125982378402332694) (lf 6241869909) (lf 6241869909)) (lf 3391797)) (node (node (lf 7896026205551489900690) (lf 1080959576537169966) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1044953874766045380) (lf 9224281840953506480140) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136905372803303) (lf 9076545771971115532324) (lf 136905372803303) (lf 136905372803303)) (lf 3285391)) (node (node (lf 99517413531813) (lf 747674506507681800) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465225) (lf 9076689875064563744782) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9076861025044543668262) (lf 2007157) (lf 2007157)) (lf 7822347307946563190800)) (node (node (lf 11745411214) (lf 1044925280483049480) (lf 11745411214) (lf 11745411214)) (node (lf 119311441649815) (lf 891820483057057812) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523833463) (lf 9076861042636729712710) (lf 8523833463) (lf 8523833463)) (lf 8855256894083166552088))) (node (node (node (lf 918828892453732493) (lf 8855337962174994251806) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1663171) (lf 6051225687487578062860) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 9002920917566147346454) (lf 6376087631) (lf 6376087631)) (lf 3457353)) (node (node (lf 1270064576834289691) (lf 963886876946251860) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8634004080183119200394) (lf 909805195020632078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 876587) (lf 9002893903664964468772) (lf 876587) (lf 876587)) (lf 3309943)) (node (node (lf 100617059360903) (lf 882783596853706760) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618231379) (lf 945838390622994452) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 945866977925742634) (lf 66528440148023) (lf 66528440148023)) (lf 6198817661073102192664)) (node (node (lf 16308986003) (lf 108856349114376) (lf 16308986003) (lf 16308986003)) (node (lf 1777753) (lf 1044946171204288532) (lf 1777753) (lf 1777753)) (lf 3482023) (lf 8855401009271242670104)))) (node (node (node (node (lf 106662426919046) (lf 8855211860285916020764) (lf 106662426919046) (lf 106662426919046)) (node (lf 12282290327) (lf 1098987168514752520) (lf 12282290327) (lf 12282290327)) (node (lf 52232909905995) (lf 7748326147769501958166) (lf 52232909905995) (lf 52232909905995)) (lf 3375389)) (node (node (lf 9731956877) (lf 7896134297435675148328) (lf 9731956877) (lf 9731956877)) (node (lf 113812943986823) (lf 7748380185467472363532) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 8707610884998695272474) (lf 1827033) (lf 1827033)) (lf 3424597)) (node (node (lf 85837127537679366701088780) (lf 891797393312587802) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 130306155323589) (lf 9002704740385986658318) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957302050988) (lf 9003056033251550101540) (lf 131957302050988) (lf 131957302050988)) (lf 878288798956634136)) (node (node (lf 127554691580068) (lf 137447140917256) (lf 127554691580068) (lf 127554691580068)) (node (lf 102762089264516544363790356) (lf 882795691481792532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775554793) (lf 9076689904751377694788) (lf 136905775554793) (lf 136905775554793)) (lf 7600815246673852039192))) (node (node (node (lf 13356032135) (lf 927827293467426844) (lf 13356032135) (lf 13356032135)) (node (lf 67623924883483) (lf 1126035154961088520) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356811) (lf 7453232285785140805654) (lf 138003676356811) (lf 138003676356811)) (lf 3326247)) (node (node (lf 47830836387863) (lf 900815591307804718) (lf 47830836387863) (lf 47830836387863)) (node (lf 99135754527527676485877768) (lf 7748515293456293724172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 8560181047596826542106) (lf 15638257831) (lf 15638257831)) (lf 3228003)) (node (node (lf 87421510402190) (lf 891820483057057825) (lf 87421510402190) (lf 87421510402190)) (node (lf 114912858300559) (lf 1044913185855193102) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188991568) (lf 8707745999584586399782) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 702640715162943504)) (node (node (lf 15906218149) (lf 882790193923571720) (lf 15906218149) (lf 15906218149)) (node (lf 65427317907539) (lf 1098969576328445972) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946306040904549089338) (lf 9076897070334237114436) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 7822203197156533583896))) (node (node (node (lf 13624369291) (lf 774706005648179230) (lf 13624369291) (lf 13624369291)) (node (lf 8523341883) (lf 909804095509004300) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 8560172038198548529174) (lf 8389369941) (lf 8389369941)) (lf 3506491)) (node (node (lf 13745439023113) (lf 8855392018564662329398) (lf 13745439023113) (lf 13745439023113)) (node (lf 12175328519692063703115) (lf 9224317869750525509644) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136904835670185) (lf 909817289648717860) (lf 136904835670185) (lf 136904835670185)) (lf 3457393)) (node (node (lf 12081004709) (lf 909804095508938760) (lf 12081004709) (lf 12081004709)) (node (lf 5436416017) (lf 9002956941965119864846) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768820) (lf 1044942872669356074) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 954842294296150032)) (node (node (lf 1974447) (lf 1125990074983677960) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1062957271447273492) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056895) (lf 8707809069770579001418) (lf 1056895) (lf 1056895)) (lf 7600896311467144855576))) (node (node (node (lf 43433863553039) (lf 8855392005370522796062) (lf 43433863553039) (lf 43433863553039)) (node (lf 5704851525) (lf 7748326142271943819276) (lf 5704851525) (lf 5704851525)) (node (lf 6375989279) (lf 9002956946363166375958) (lf 6375989279) (lf 6375989279)) (lf 3195211)) (node (node (lf 120407060603027) (lf 1117024657305698416) (lf 120407060603027) (lf 120407060603027)) (node (lf 59928820162635) (lf 1107963581577723918) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 7748524313849688014884) (lf 16846266603) (lf 16846266603)) (lf 3449251)) (node (node (lf 1035923583082487942) (lf 1044913185854963720) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 185823505596499) (lf 1107967979624251412) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684412239320891446) (lf 1107996566926999594) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6862900447727854010392)) (node (node (lf 133053390684306) (lf 129749620178952) (lf 133053390684306) (lf 133053390684306)) (node (lf 5973385289) (lf 1126010965704917012) (lf 5973385289) (lf 5973385289)) (lf 3211535) (lf 981868289972715544)))) (node (node (node (node (lf 565257) (lf 7895990175650529263644) (lf 565257) (lf 565257)) (node (lf 135252212498582) (lf 1062960569982205960) (lf 135252212498582) (lf 135252212498582)) (node (lf 67626072694811) (lf 6125057705276382412822) (lf 67626072694811) (lf 67626072694811)) (lf 3490077)) (node (node (lf 10403111059) (lf 8855392010868080934952) (lf 10403111059) (lf 10403111059)) (node (lf 8486466157489772093634) (lf 9224119711366920847372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777873) (lf 1044919782924959770) (lf 1777873) (lf 1777873)) (lf 3359063)) (node (node (lf 10537353356) (lf 882795691481792545) (lf 10537353356) (lf 10537353356)) (node (lf 8117504253868195217548) (lf 7305649321597894688782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751503) (lf 9224434976534976888868) (lf 8523751503) (lf 8523751503)) (lf 5829855753602429288464)) (node (node (lf 1342130966160048171) (lf 82466190835720) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 121510330785989) (lf 1044925280483049492) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437736) (lf 9002920942854914785348) (lf 136905708437736) (lf 136905708437736)) (lf 8855193843688383250456))) (node (node (node (lf 4899086345) (lf 8855401011470265925660) (lf 4899086345) (lf 4899086345)) (node (lf 16778748058) (lf 7305550241306580729868) (lf 16778748058) (lf 16778748058)) (node (lf 120410684874907) (lf 882787994900447254) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 1252047977422454807) (lf 927837189072076846) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 128107668906183) (lf 7748524300655548481548) (lf 128107668906183) (lf 128107668906183)) (node (lf 1108013067185733798) (lf 9003056027753991962650) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3178857)) (node (node (lf 122056462221454) (lf 1044943972181000225) (lf 122056462221454) (lf 122056462221454)) (node (lf 122609439694991) (lf 1125977980355821582) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 8560199068592405823526) (lf 16443662547) (lf 16443662547)) (lf 7895963147455695224848)) (node (node (lf 1433647) (lf 1098962979258581000) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 108856349114388) (lf 65426781003799) (lf 65426781003799)) (node (lf 138004414546106) (lf 8707773038774536716358) (lf 138004414546106) (lf 138004414546106)) (lf 9150368770466037219352))) (node (node (node (lf 24740957921293) (lf 783713205037154334) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243487) (lf 1107962482066096140) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 7453376400973216923670) (lf 14832853205) (lf 14832853205)) (lf 3522881)) (node (node (lf 1253526) (lf 927851482723237960) (lf 1253526) (lf 1253526)) (node (lf 120410416455883) (lf 9224434963340837355532) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129196200) (lf 1098968476816850980) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178869)) (node (node (lf 1324087980348211239) (lf 1098955282677071880) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16174948559) (lf 9224480000436622770190) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 1126007667169984554) (lf 136905641074869) (lf 136905641074869)) (lf 5829873772398985314328)) (node (node (lf 1384593) (lf 909818389160312840) (lf 1384593) (lf 1384593)) (node (lf 122609976533143) (lf 909835981346619412) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 9224480052113669275756) (lf 3187075) (lf 3187075)) (lf 8043681219631762702360))) (node (node (node (lf 113809185431687) (lf 7600842277067709333544) (lf 113809185431687) (lf 113809185431687)) (node (lf 954875284611965122) (lf 6125057699778824273932) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 7305649328194964455450) (lf 14967070879) (lf 14967070879)) (lf 3342667)) (node (node (lf 102815008776331) (lf 639588115115261964) (lf 102815008776331) (lf 102815008776331)) (node (lf 59928551661581) (lf 7305586271203111387150) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9224263839749136498724) (lf 1941613) (lf 1941613)) (lf 3244411)) (node (node (lf 22542605918217) (lf 84664140333064) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 84665214124052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775308983) (lf 1108000964973576234) (lf 136905775308983) (lf 136905775308983)) (lf 7822131139562495524888)) (node (node (lf 11363464596172608667668) (lf 891820483057057800) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564384981) (lf 1108000964973576212) (lf 14564384981) (lf 14564384981)) (lf 3457297) (lf 6715326497336932417564)))) (node (node (node (node (lf 303125) (lf 7822239228152575868956) (lf 303125) (lf 303125)) (node (lf 8120639543) (lf 1044950569250865160) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 7453223278585886048278) (lf 121510733439179) (lf 121510733439179)) (lf 3490079)) (node (node (lf 14161240211) (lf 92367433465896) (lf 14161240211) (lf 14161240211)) (node (lf 8486466157489704943750) (lf 945832893065019404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990887) (lf 1125984577425588250) (lf 1990887) (lf 1990887)) (lf 3408225)) (node (node (lf 1302559) (lf 909817293339967524) (lf 1302559) (lf 1302559)) (node (lf 5436465227) (lf 8707601871202370748430) (lf 5436465227) (lf 5436465227)) (node (lf 8523472943) (lf 891803990382428198) (lf 8523472943) (lf 8523472943)) (lf 7822104113566684741648)) (node (node (lf 24741897609229) (lf 945838390622994440) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269854716114) (lf 1125990074983677972) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056315) (lf 8707809066472044118084) (lf 2056315) (lf 2056315)) (lf 7600833261072361553944))) (node (node (node (lf 40133852274697) (lf 1080949680932519964) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107771) (lf 9002650696090946486284) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 1044917583901704214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326251)) (node (node (lf 118208171532435) (lf 954858786836348974) (lf 118208171532435) (lf 118208171532435)) (node (lf 972891882211819716) (lf 9076689873965052117004) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1621361844068098120) (lf 7305658340891777351716) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3244397)) (node (node (lf 270353) (lf 76967156219912) (lf 270353) (lf 270353)) (node (lf 999913480378728590) (lf 7453376396575170412558) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2023667) (lf 9076743931454231822374) (lf 2023667) (lf 2023667)) (lf 783705508321542160)) (node (node (lf 4228243499) (lf 882795691481792520) (lf 4228243499) (lf 4228243499)) (node (lf 119311441748167) (lf 129749620178964) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419804) (lf 9224317901636362715206) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 7379517368183718068248))) (node (node (node (lf 774704907479523466) (lf 8855256897381701435422) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1056825) (lf 7231799293808627335180) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 9076689879462610255894) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 50031738724379) (lf 1080973870054113352) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314800843) (lf 747675606019375118) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 7453367401470543560740) (lf 7315742795) (lf 7315742795)) (lf 3309941)) (node (node (lf 100617059377319) (lf 675618010907656200) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432081) (lf 82466190835732) (lf 14027432081) (lf 14027432081)) (node (lf 134706416484532) (lf 1062958370958917674) (lf 134706416484532) (lf 134706416484532)) (lf 7379400274593406222360)) (node (node (lf 12282405011) (lf 1098969576328445960) (lf 12282405011) (lf 12282405011)) (node (lf 9076798002144061571222) (lf 1098987168514752532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3318163) (lf 7896134288639582126104))) (node (node (node (lf 7600842263877932630150) (lf 8855256902879259574312) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1630279) (lf 7453223273088327909388) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 8707601877799440515098) (lf 778333) (lf 778333)) (lf 3162451)) (node (node (lf 8043618172539944263826) (lf 90168610816020) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 130306155323595) (lf 9002686725987477143566) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 9076707901557701165092) (lf 68726792233005) (lf 68726792233005)) (lf 3391869)) (node (node (lf 57727112224777) (lf 107756703088648) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 945840589646282772) (lf 1744981) (lf 1744981)) (node (lf 1117028512710705334) (lf 1108015258624950314) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9150296712871999160344)) (node (node (lf 1499191) (lf 1062957271447273480) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1108015258624950292) (lf 14564368585) (lf 14564368585)) (lf 3277079) (lf 7379454319987958022172))))) (node (node (node (node (node (lf 1204363) (lf 6420241642551826022428) (lf 1204363) (lf 1204363)) (node (lf 65425170161703) (lf 945864778902454280) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711884953) (lf 6125012669280108625942) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 44531361898505) (lf 9150485872852442087464) (lf 44531361898505) (lf 44531361898505)) (node (lf 179226167328839) (lf 747674506776330252) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056857) (lf 7305658335394219212826) (lf 1056857) (lf 1056857)) (lf 3342675)) (node (node (lf 15944730714125) (lf 134149076582420) (lf 15944730714125) (lf 15944730714125)) (node (lf 130306960629963) (lf 7305604285601620901902) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788191944845393964) (lf 9076743930354720194596) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539325)) (node (node (lf 128104447402149) (lf 129749619998728) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734814781461) (lf 1125984577425457172) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 8560181070686570725444) (lf 66528440295481) (lf 66528440295481)) (lf 6715371531134182948888))) (node (node (node (lf 13355835527) (lf 7822347314543632957468) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 1099008059235991560) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 9224110709665224228886) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 5704491029) (lf 7822239238048180518958) (lf 5704491029) (lf 5704491029)) (node (lf 57729259970569) (lf 1125976880844193804) (lf 57729259970569) (lf 57729259970569)) (node (lf 133056612319426) (lf 9076680874462378754074) (lf 133056612319426) (lf 133056612319426)) (lf 3539297)) (node (node (lf 86441664369572614550765582) (lf 1098968477689872420) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5302181903) (lf 7748380186566983991310) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 7305793449980110340134) (lf 1974385) (lf 1974385)) (lf 7600761199080276983824)) (node (node (lf 11068316684945203691532) (lf 738675003700232200) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426915254355) (lf 945847186716147732) (lf 65426915254355) (lf 65426915254355)) (node (lf 13946306041455445885018) (lf 9003074065242245660740) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 7379481339386699038744))) (node (node (node (lf 13624254603) (lf 7895963155152276619294) (lf 13624254603) (lf 13624254603)) (node (lf 8389107741) (lf 76968632680460) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 7305793441184017317910) (lf 8389369947) (lf 8389369947)) (lf 3424565)) (node (node (lf 7896026202252887867526) (lf 8855364996966898057270) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663051) (lf 8560235083095773691916) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 9224119724561060380708) (lf 136904835915977) (lf 136904835915977)) (lf 3309935)) (node (node (lf 98967590600869) (lf 76968632614920) (lf 98967590600869) (lf 98967590600869)) (node (lf 7583965263) (lf 8560199055398266290190) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 891820483057057834) (lf 68727597867061) (lf 68727597867061)) (lf 927820696397660176)) (node (node (lf 1433773) (lf 1062939679260966920) (lf 1433773) (lf 1433773)) (node (lf 122609976631495) (lf 909834881834975252) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800671) (lf 9076897071433748742214) (lf 8523800671) (lf 8523800671)) (lf 819738703387082776))) (node (node (node (lf 1171471) (lf 8043699237328807100446) (lf 1171471) (lf 1171471)) (node (lf 1728707) (lf 6125012663782550487052) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 9076707893861119770646) (lf 6376054863) (lf 6376054863)) (lf 3490121)) (node (node (lf 87421711769747) (lf 1080980467123880020) (lf 87421711769747) (lf 87421711769747)) (node (lf 8634058123378647646346) (lf 945833992576466958) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266891) (lf 9076680879959936892964) (lf 8255266891) (lf 8255266891)) (lf 3342711)) (node (node (lf 127005338427527) (lf 891790796242665480) (lf 127005338427527) (lf 127005338427527)) (node (lf 1522266157846528083) (lf 1044917583901540372) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975031351) (lf 1044946171204288554) (lf 69826975031351) (lf 69826975031351)) (lf 6346391613663047041048)) (node (node (lf 102266796671122) (lf 111055640805384) (lf 102266796671122) (lf 102266796671122)) (node (lf 5973401685) (lf 1062960569982205972) (lf 5973401685) (lf 5973401685)) (lf 3514795) (lf 9150548914451132366872)))) (node (node (node (node (lf 106505) (lf 6715398554930970476572) (lf 106505) (lf 106505)) (node (lf 16577388711) (lf 1107994367903711240) (lf 16577388711) (lf 16577388711)) (node (lf 52232909905947) (lf 8559982887014198624278) (lf 52232909905947) (lf 52232909905947)) (lf 3391773)) (node (node (lf 114908697059469) (lf 8855364989270316662824) (lf 114908697059469) (lf 114908697059469)) (node (lf 118210990497927) (lf 8560036924712169029644) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 9076545766473557393434) (lf 1827025) (lf 1827025)) (lf 3473749)) (node (node (lf 85837127663781805736280084) (lf 945840589646340122) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912724033677) (lf 6125057700878335901710) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218401956012) (lf 9076843009546522525732) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 878294296514854936)) (node (node (lf 32438747504683) (lf 693636807732150280) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726248130400632852) (lf 891802890870751252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 9224263857341322543172) (lf 136905775554777) (lf 136905775554777)) (lf 7822176175558769311768))) (node (node (node (lf 891803995751956615) (lf 7896161312436369653788) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11585104751533025091626) (lf 639588114242846732) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122610245001371) (lf 7748380190965030502422) (lf 122610245001371) (lf 122610245001371)) (lf 3424553)) (node (node (lf 47832447000599) (lf 7822347324439237607470) (lf 47832447000599) (lf 47832447000599)) (node (lf 114912455614661) (lf 8560172032700990390284) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 8707755000186771390490) (lf 16577781959) (lf 16577781959)) (lf 3260771)) (node (node (lf 999886538786652302) (lf 891820487016497220) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912858267791) (lf 1062927584633110542) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506990739664) (lf 9224254833649393369126) (lf 132506990739664) (lf 132506990739664)) (lf 6198817656675055681552)) (node (node (lf 15906218125) (lf 891797393312530440) (lf 15906218125) (lf 15906218125)) (node (lf 52232641470487) (lf 1107976775717404692) (lf 52232641470487) (lf 52232641470487)) (node (lf 138004951548122) (lf 9224480030123436720196) (lf 138004951548122) (lf 138004951548122)) (lf 7895990173451506008088))) (node (node (node (lf 909811796654784651) (lf 7379481342685233922078) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 4228309039) (lf 945832893064839180) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 9002893895968383074326) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 954863184882860086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1486246156383649867) (lf 9224416948942327840780) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117024664621465800) (lf 945846087204552740) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3482023)) (node (node (lf 1368103) (lf 945832893064773640) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 9076743918260092289038) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 1062957271447273514) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 963849493416689680)) (node (node (lf 1417385) (lf 91262283989000) (lf 1417385) (lf 1417385)) (node (lf 118211661586583) (lf 1098986069003108372) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056893) (lf 9076843030437243453514) (lf 1056893) (lf 1056893)) (lf 7600959361861928157208))) (node (node (node (lf 43433863667727) (lf 963857189998084126) (lf 43433863667727) (lf 43433863667727)) (node (lf 5704884293) (lf 8559982881516640485388) (lf 5704884293) (lf 5704884293)) (node (lf 8523603999) (lf 6125057707475405668378) (lf 8523603999) (lf 8523603999)) (lf 3244363)) (node (node (lf 120407060603019) (lf 131949852065904) (lf 120407060603019) (lf 120407060603019)) (node (lf 59928551710789) (lf 6051207674188580175886) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 8560181053094384680996) (lf 15906726091) (lf 15906726091)) (lf 3187075)) (node (node (lf 1035927981128999046) (lf 1098956382188716040) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410953392339) (lf 1125982378402168852) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537855774774) (lf 1126010965704917034) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7379409281792660979736)) (node (node (lf 133053390700690) (lf 134148203560968) (lf 133053390700690) (lf 133053390700690)) (node (lf 5973385241) (lf 1044950569250865172) (lf 5973385241) (lf 5973385241)) (lf 3244303) (lf 1080947481775046680)))) (node (node (node (node (lf 172045) (lf 8855220867485170778140) (lf 172045) (lf 172045)) (node (lf 3825655861) (lf 1098989367538040840) (lf 3825655861) (lf 3825655861)) (node (lf 67626072629275) (lf 738672805079711766) (lf 67626072629275) (lf 67626072629275)) (lf 3522845)) (node (node (lf 1237139) (lf 954855488301465640) (lf 1237139) (lf 1237139)) (node (lf 7896134315035445444742) (lf 882782497342308364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 122060556402896) (lf 1062934181702877210) (lf 122060556402896) (lf 122060556402896)) (lf 3359067)) (node (node (lf 14765236378) (lf 882795695575695396) (lf 14765236378) (lf 14765236378)) (node (lf 8707854109071898132620) (lf 7453223274187839537166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751471) (lf 9076897052742051069988) (lf 8523751471) (lf 8523751471)) (lf 6420151563962208682000)) (node (node (lf 1342130966965354539) (lf 882787994900283400) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 134704470319301) (lf 1062939679260966932) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905708437720) (lf 9076707919149887209540) (lf 136905708437720) (lf 136905708437720)) (lf 756688308603781144))) (node (node (node (lf 4899151881) (lf 963856090486456348) (lf 4899151881) (lf 4899151881)) (node (lf 4094124085) (lf 7453124193896525578252) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 891795194289405974) (lf 138003407855771) (lf 138003407855771)) (lf 3244331)) (node (node (lf 1252047979033067543) (lf 927837189206294574) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 128107132035269) (lf 8560181039900245147660) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 9076861018447473901594) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 270367) (lf 1044943973859000390) (lf 270367) (lf 270367)) (node (lf 122609439662223) (lf 7305793436785970806798) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007283) (lf 9002920926362240368678) (lf 2007283) (lf 2007283)) (lf 8855193839290336739344)) (node (node (lf 34637770743847) (lf 1107970178647539720) (lf 34637770743847) (lf 34637770743847)) (node (lf 65427317907479) (lf 111055640805396) (lf 65427317907479) (lf 65427317907479)) (node (lf 1130536563082215610) (lf 9002920943954426413126) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 783709906368053272))) (node (node (node (lf 112710479093899) (lf 7379517371482252951582) (lf 112710479093899) (lf 112710479093899)) (node (lf 8523341871) (lf 1125976880844013580) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 8560181045397803286550) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 14496768150) (lf 8855392028460266979400) (lf 14496768150) (lf 14496768150)) (node (lf 129206509478091) (lf 9224470992137856385036) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1107975676205809700) (lf 1925227) (lf 1925227)) (lf 3195253)) (node (node (lf 161631296618535) (lf 1107962482066030600) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027448465) (lf 693636807732150292) (lf 14027448465) (lf 14027448465)) (node (lf 136355885498580) (lf 909835981346619434) (lf 136355885498580) (lf 136355885498580)) (lf 6198808653873847435288)) (node (node (lf 1974441) (lf 945847186716147720) (lf 1974441) (lf 1974441)) (node (lf 135804116066455) (lf 945864778902454292) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 9224480056511715786868) (lf 3219847) (lf 3219847)) (lf 8855337958876459368472))) (node (node (node (lf 113810124955783) (lf 7822203205952626606120) (lf 113810124955783) (lf 113810124955783)) (node (lf 112163609419970) (lf 738667307521572876) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967038159) (lf 7453223280784909303834) (lf 14967038159) (lf 14967038159)) (lf 3391821)) (node (node (lf 120409073901723) (lf 76974471151628) (lf 120409073901723) (lf 120409073901723)) (node (lf 100344237589254090412032012) (lf 7453160223793056235534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 7748542328248197529636) (lf 68727060930637) (lf 68727060930637)) (lf 3309947)) (node (node (lf 57727112241189) (lf 90162369560584) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929188018558074372242) (lf 882790193923571732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117028513516142806) (lf 1126015363751493674) (lf 1117028513516142806) (lf 1117028513516142806)) (lf 7895918115857467949080)) (node (node (lf 93091568025198314593222676) (lf 909834881834975240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384969) (lf 1126015363751493652) (lf 14564384969) (lf 14564384969)) (lf 3490065) (lf 7895918118056491204636)))) (node (node (node (node (lf 565269) (lf 7896026204447548293148) (lf 565269) (lf 565269)) (node (lf 8120639541) (lf 1098993765584617480) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 7748371183765775745046) (lf 138003542139091) (lf 138003542139091)) (lf 3178789)) (node (node (lf 1728659) (lf 819749698503360556) (lf 1728659) (lf 1728659)) (node (lf 1646665) (lf 1044912086343565324) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 7305793443383040573466) (lf 1892547) (lf 1892547)) (lf 3440993)) (node (node (lf 17044242358287) (lf 945846087204503585) (lf 17044242358287) (lf 17044242358287)) (node (lf 5302214727) (lf 9076536752677232869390) (lf 5302214727) (lf 5302214727)) (node (lf 1648386740367212622) (lf 945847186716180518) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 7895891089861657165840)) (node (node (lf 59926403964965) (lf 1044917583901540360) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098997070630109380) (lf 91262283989012) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827377979483) (lf 9076743947946906239044) (lf 69827377979483) (lf 69827377979483)) (lf 7895981166252251250712))) (node (node (node (lf 40134926016521) (lf 85770363699228) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094074909) (lf 675616911396077580) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 1062931982679621654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391789)) (node (node (lf 118209782210711) (lf 963865986091106350) (lf 118209782210711) (lf 118209782210711)) (node (lf 1044949476249747652) (lf 9224263826554996965388) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621361844068098088) (lf 7453232293481722200100) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3211631)) (node (node (lf 1351717) (lf 675616911396012040) (lf 1351717) (lf 1351717)) (node (lf 999913480378695822) (lf 7748524301755060109326) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846315731) (lf 9224317884044176670758) (lf 16846315731) (lf 16846315731)) (lf 819734305340571664)) (node (node (lf 3154468879) (lf 891802890870751240) (lf 3154468879) (lf 3154468879)) (node (lf 135804250415315) (lf 134148203560980) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658288700) (lf 8707908146763358076998) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7600878297068635340824))) (node (node (node (lf 918820095555379338) (lf 819742001921966110) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11806492702015303909408) (lf 7305586270103599759372) (lf 11806492702015303909408) (lf 11806492702015303909408)) (node (lf 14832738461) (lf 7748542320551616135190) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 50031738740763) (lf 8855392031758801862734) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410416439435) (lf 78068144308238) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 7748515306650433257508) (lf 7315742763) (lf 7315742763)) (lf 3211639)) (node (node (lf 100616656707719) (lf 738668406630367240) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948553) (lf 882787994900283412) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 1098987168514752554) (lf 2023543) (lf 2023543)) (lf 7600761203478323494936)) (node (node (lf 16308953269) (lf 1107976775717404680) (lf 16308953269) (lf 16308953269)) (node (lf 9076770979996205891734) (lf 1107994367903711252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935) (lf 8855364980474223640600))) (node (node (node (lf 7600842271574581174410) (lf 819747499480105000) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 47834058006599) (lf 7748371178268217606156) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 9002749782979330211866) (lf 778329) (lf 778329)) (lf 3195219)) (node (node (lf 8043618172539944263818) (lf 107760797122580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 114912724082829) (lf 9076473702282449567758) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788193594314408012) (lf 9224281854147646013476) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3416479)) (node (node (lf 57728185999369) (lf 108856348934152) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933972369477) (lf 1044919782924828692) (lf 48933972369477) (lf 48933972369477)) (node (lf 1112522164304265398) (lf 1126029657402867754) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 711652312329994264)) (node (node (lf 31339772698647) (lf 1098986069003108360) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885013) (lf 1126029657402867732) (lf 16711885013) (lf 16711885013)) (lf 3326231) (lf 7600815248872875294748))))) (node (node (node (node (node (lf 1597579) (lf 7600833263271384809500) (lf 1597579) (lf 1597579)) (node (lf 65424633159703) (lf 1044943972181000200) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 7231817313704694988822) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 10035389081661512728584) (lf 900812292772921384) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 118211393167559) (lf 7231871351402665394188) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7453232287984164061210) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375445)) (node (node (lf 51129237069845) (lf 882790193923629082) (lf 51129237069845) (lf 51129237069845)) (node (lf 121509793849485) (lf 7453178238191565750286) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314162220) (lf 9224317882944665042980) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3359103)) (node (node (lf 15637749927) (lf 134148203380744) (lf 15637749927) (lf 15637749927)) (node (lf 64327135158293) (lf 747687700647411732) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 8707755023276515573828) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6862945483724127797272))) (node (node (node (lf 11208417415) (lf 7896134290838605381660) (lf 11208417415) (lf 11208417415)) (node (lf 33539064422427) (lf 1108015258624950280) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003676356819) (lf 7231871356900223533078) (lf 138003676356819) (lf 138003676356819)) (lf 3260711)) (node (node (lf 1237015) (lf 8855256906177794457646) (lf 1237015) (lf 1237015)) (node (lf 57730333745161) (lf 7305793435686459179020) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 7453376403172240179226) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 87421577519247) (lf 882796790993436705) (lf 87421577519247) (lf 87421577519247)) (node (lf 6375989263) (lf 882783596853936142) (lf 6375989263) (lf 6375989263)) (node (lf 7584194665) (lf 7748515307749944885286) (lf 7584194665) (lf 7584194665)) (lf 7822122127965194256400)) (node (node (lf 11068532865973856010252) (lf 747682203089190920) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48934106587159) (lf 1044926379994693652) (lf 48934106587159) (lf 48934106587159)) (node (lf 13946306041455445884986) (lf 9076861041537218084932) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 7527055291976643887128))) (node (node (node (lf 10403045515) (lf 8855193846986918133790) (lf 10403045515) (lf 10403045515)) (node (lf 4228341815) (lf 882782497342128140) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 7453367393773962166294) (lf 6241869853) (lf 6241869853)) (lf 3359031)) (node (node (lf 7896026205551489900678) (lf 927841587118587958) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 50033081294923) (lf 8707809035685718540300) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915945) (lf 882795691481841700) (lf 136904835915945) (lf 136904835915945)) (lf 3342703)) (node (node (lf 11544101029) (lf 882782497342062600) (lf 11544101029) (lf 11544101029)) (node (lf 5436465169) (lf 9076707889463073259534) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 909834881834975274) (lf 66528305913909) (lf 66528305913909)) (lf 8855391997673941401616)) (node (node (lf 1433769) (lf 1098968476816801800) (lf 1433769) (lf 1433769)) (node (lf 135804653068499) (lf 945863679390810132) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523800639) (lf 9224471024023693590598) (lf 8523800639) (lf 8523800639)) (lf 819738703521300504))) (node (node (node (lf 25840603766799) (lf 7822347315643144585246) (lf 25840603766799) (lf 25840603766799)) (node (lf 1613893) (lf 693631311247785996) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 9224281846451064619030) (lf 6376054815) (lf 6376054815)) (lf 3539273)) (node (node (lf 87421711769739) (lf 1117009264277127252) (lf 87421711769739) (lf 87421711769739)) (node (lf 8634058124478159274122) (lf 1044913185855012878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266859) (lf 9224254832549881741348) (lf 8255266859) (lf 8255266859)) (lf 3408249)) (node (node (lf 819750800968704134) (lf 909805195020582920) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 185823237144659) (lf 1062931982679457812) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537923154006) (lf 1062960569982205994) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6420178589958019465240)) (node (node (lf 133053390700724) (lf 115454224187400) (lf 133053390700724) (lf 133053390700724)) (node (lf 5973401673) (lf 1098989367538040852) (lf 5973401673) (lf 5973401673)) (lf 3547567) (lf 963853891463200792)))) (node (node (node (node (lf 172041) (lf 7600842270470639566876) (lf 172041) (lf 172041)) (node (lf 16577388695) (lf 945866977925742600) (lf 16577388695) (lf 16577388695)) (node (lf 67626072694859) (lf 9076491721079005593622) (lf 67626072694859) (lf 67626072694859)) (lf 3440925)) (node (node (lf 14026940557) (lf 927833890537193512) (lf 14026940557) (lf 14026940557)) (node (lf 127007083520135) (lf 8707610877302113878028) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810649) (lf 9224119719063502241818) (lf 1810649) (lf 1810649)) (lf 3490133)) (node (node (lf 85837127663781805736230924) (lf 747687700647411745) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 121509793800333) (lf 738668407033200654) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833036972) (lf 9224416962136467374116) (lf 130307833036972) (lf 130307833036972)) (lf 878297595049787416)) (node (node (lf 1342104577880981547) (lf 738672804676943880) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 102762974726248130400518164) (lf 909817289648668692) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456473) (lf 7748542345840383574084) (lf 136905775456473) (lf 136905775456473)) (lf 7895963151853741735960))) (node (node (node (lf 1677860873) (lf 8855392004271011168284) (lf 1677860873) (lf 1677860873)) (node (lf 11585104751533025091610) (lf 6124958620587021942796) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356763) (lf 9076545764274534137878) (lf 138003676356763) (lf 138003676356763)) (lf 3522857)) (node (node (lf 47832447049751) (lf 8855364992568851546158) (lf 47832447049751) (lf 47832447049751)) (node (lf 119310502125765) (lf 9076680866765797359628) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 9076689881661633511450) (lf 16577781927) (lf 16577781927)) (lf 3309923)) (node (node (lf 122056462254230) (lf 945863679390810145) (lf 122056462254230) (lf 122056462254230)) (node (lf 122609439695047) (lf 1098956382188945422) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 7748524314949199642662) (lf 16577896691) (lf 16577896691)) (lf 7379454313390888255504)) (node (node (lf 130303739076749) (lf 909811792090447880) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426781003847) (lf 1125991174495322132) (lf 65426781003847) (lf 65426781003847)) (node (lf 138004951548090) (lf 7748542346939895201862) (lf 138004951548090) (lf 138004951548090)) (lf 8043564126041450856472))) (node (node (node (lf 1155085) (lf 7600842271570151194654) (lf 1155085) (lf 1155085)) (node (lf 4228309023) (lf 1044912086343385100) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 9076680872263355498518) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 84628054252200188107210760) (lf 1080963974583681078) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1486246157188956235) (lf 9003074034455920082956) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117024664621465768) (lf 1044925280483098660) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506545)) (node (node (lf 30239724216359) (lf 1044912086343319560) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448525) (lf 8707908115977032499214) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 1098986069003108394) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 1080943083728535568)) (node (node (lf 1417361) (lf 882796790993436680) (lf 1417361) (lf 1417361)) (node (lf 135804116164759) (lf 1107993268392067092) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056889) (lf 9224434997425697816650) (lf 1056889) (lf 1056889)) (lf 7822320290746845429784))) (node (node (node (lf 1216014783430656015) (lf 1080950780309930014) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1459212463857270853) (lf 8707556834106585333772) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 738675004102967322) (lf 14967070935) (lf 14967070935)) (lf 3260747)) (node (node (lf 120409073885339) (lf 91262015512584) (lf 120409073885339) (lf 120409073885339)) (node (lf 59929625469003) (lf 6124994650483552600078) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 8707755005684329529380) (lf 16846250187) (lf 16846250187)) (lf 3195259)) (node (node (lf 1035927981531652230) (lf 1107963581577674760) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953375891) (lf 738675003700232212) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775440087) (lf 1062964968028782634) (lf 136905775440087) (lf 136905775440087)) (lf 7526983234382605828120)) (node (node (lf 1482805) (lf 135247849406472) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 1062964968028782612) (lf 8120901705) (lf 8120901705)) (lf 3293455) (lf 1116976278928293912)))) (node (node (node (node (lf 303117) (lf 783712105391308828) (lf 303117) (lf 303117)) (node (lf 3825655849) (lf 1107996566926999560) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357961290) (lf 7231862349700968775702) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359007)) (node (node (lf 14161207443) (lf 963862687556223016) (lf 14161207443) (lf 14161207443)) (node (lf 8486430125394151096454) (lf 891789696731267084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2900074) (lf 1098962979258712090) (lf 2900074) (lf 2900074)) (lf 3318163)) (node (node (lf 120956816408716) (lf 891802890870751265) (lf 120956816408716) (lf 120956816408716)) (node (lf 1695823) (lf 7748371179367729233934) (lf 1695823) (lf 1695823)) (node (lf 7583948847) (lf 9224480012531250675748) (lf 7583948847) (lf 7583948847)) (lf 6715299469142098378768)) (node (node (lf 1342130966965370923) (lf 891795194289242120) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 134704738771141) (lf 1098968476816801812) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905708339416) (lf 9224281871739832057924) (lf 136905708339416) (lf 136905708339416)) (lf 756688308737998872))) (node (node (node (lf 4899282953) (lf 963856090620674076) (lf 4899282953) (lf 4899282953)) (node (lf 4094124077) (lf 7748272099076415275020) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 909809593067323414) (lf 138003407790235) (lf 138003407790235)) (lf 3260715)) (node (node (lf 1252047979033116695) (lf 7896161322331974303790) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 128107668906181) (lf 8707754992490189996044) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 747687700915863588) (lf 66528037642313) (lf 66528037642313)) (lf 3342697)) (node (node (lf 270365) (lf 1108019657409740916) (lf 270365) (lf 270365)) (node (lf 8191291231262545068174) (lf 7748515294555805351950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 9224281855247157641254) (lf 16846348531) (lf 16846348531)) (lf 7600842263873569800208)) (node (node (lf 25841409253391) (lf 747687700647411720) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426780905495) (lf 115454224187412) (lf 65426780905495) (lf 65426780905495)) (node (lf 1130536563082215610) (lf 9076707920249398837318) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 783709906502271000))) (node (node (node (lf 112711552835723) (lf 7600878300367170224158) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341855) (lf 5682272791614206427148) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 8707754997987748134934) (lf 14832853149) (lf 14832853149)) (lf 3178821)) (node (node (lf 1769625) (lf 954873080487510088) (lf 1769625) (lf 1769625)) (node (lf 113813212455051) (lf 675618010907705358) (lf 113813212455051) (lf 113813212455051)) (node (lf 893035) (lf 1125990074983727140) (lf 893035) (lf 893035)) (lf 3228021)) (node (node (lf 161631833489447) (lf 1125976880843948040) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027432137) (lf 738672804676943892) (lf 14027432137) (lf 14027432137)) (node (lf 136355885498548) (lf 945864778902454314) (lf 136355885498548) (lf 136355885498548)) (lf 6420169582758764707864)) (node (node (lf 1974417) (lf 1044926379994693640) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 1044943972181000212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3252619) (lf 900803496679899160))) (node (node (node (lf 6420178585566483398790) (lf 783718702461075496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 116561655931074) (lf 7231862344203410636812) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038111) (lf 7748371185964799000602) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 6862900449933387776138) (lf 738667307118895116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100344827939109294114897932) (lf 7748308128972945932302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 8560199067492894195748) (lf 68727060930605) (lf 68727060930605)) (lf 3342715)) (node (node (lf 31338833174537) (lf 91262015406088) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206032956583854226) (lf 891797393312530452) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117028513516142774) (lf 1062977062656868394) (lf 1117028513516142774) (lf 1117028513516142774)) (lf 8043492068447412797464)) (node (node (lf 16443154597) (lf 945863679390810120) (lf 16443154597) (lf 16443154597)) (node (lf 16711885015) (lf 1126027458379579412) (lf 16711885015) (lf 16711885015)) (lf 3522833) (lf 8855148809891132719132)))) (node (node (node (node (lf 565285) (lf 8855256896282189807644) (lf 565285) (lf 565285)) (node (lf 3825541145) (lf 1108000964973576200) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439131) (lf 8560027923010472411158) (lf 121510733439131) (lf 121510733439131)) (lf 3326245)) (node (node (lf 46731190542357) (lf 7896161321232462676012) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259987013) (lf 1062926485121482764) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 7748515301152875118618) (lf 1990891) (lf 1990891)) (lf 3473761)) (node (node (lf 34636696838159) (lf 945846090358997028) (lf 34636696838159) (lf 34636696838159)) (node (lf 43435743043599) (lf 7231871352502177021966) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367212590) (lf 1044926379994726438) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 5829873768000938803216)) (node (node (lf 59927477723179) (lf 1062931982679457800) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098999269653364932) (lf 882796790993436692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827377979451) (lf 9224317900536851087428) (lf 69827377979451) (lf 69827377979451)) (lf 6641611576436974796824))) (node (node (node (lf 40134926082057) (lf 6420223629252828135454) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107765) (lf 693631310173995020) (lf 8389107765) (lf 8389107765)) (node (lf 9224362949183415074970) (lf 1098960780235456534) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457325)) (node (node (lf 6715326495144419672198) (lf 8855419035764380090414) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1044953874296258756) (lf 8707773006888699510796) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1621357445551554600) (lf 7748380198661611896868) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3244399)) (node (node (lf 3020234789) (lf 693631310173929480) (lf 3020234789) (lf 3020234789)) (node (lf 999912930287337614) (lf 8560181040999756775438) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056435) (lf 8707908129171172032550) (lf 2056435) (lf 2056435)) (lf 7822320286348798918672)) (node (node (lf 3154436111) (lf 909817289648668680) (lf 3154436111) (lf 3154436111)) (node (lf 119311441748119) (lf 135247849406484) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672121417788) (lf 9076843028238220197958) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7822239225953552613400))) (node (node (node (lf 918828891648401546) (lf 837756400565698590) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1614019) (lf 8707538819708075819020) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 8560199059796312801302) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 1270046982769180699) (lf 1080977168588996686) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8634058124478226456770) (lf 882783596853755918) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1007723) (lf 8560172045895129923620) (lf 1007723) (lf 1007723)) (lf 3252619)) (node (node (lf 127005875314855) (lf 747675606019325960) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399313) (lf 891795194289242132) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 1107994367903711274) (lf 69827109511255) (lf 69827109511255)) (lf 7895909108658213191704)) (node (node (lf 12550840467) (lf 1125991174495322120) (lf 12550840467) (lf 12550840467)) (node (lf 9076798002144061472918) (lf 1126008766681628692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479) (lf 927825094578389016))) (node (node (node (lf 7600842271574581174406) (lf 7600959370658021179432) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1468220762757857351) (lf 8560027917512914272268) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056863) (lf 9076536759274302636058) (lf 1056863) (lf 1056863)) (lf 3227987)) (node (node (lf 8043618171440365453450) (lf 111059332055060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 121509793849541) (lf 6051225688587089690638) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314407980) (lf 8560235096289913225252) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3441021)) (node (node (lf 10920724715757726105608) (lf 111055640625160) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933972369429) (lf 1062934181702746132) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 1126034055449444394) (lf 2039929) (lf 2039929)) (lf 711652312464211992)) (node (node (lf 65424767508519) (lf 1107993268392067080) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368537) (lf 1126034055449444372) (lf 14564368537) (lf 14564368537)) (lf 3408153) (lf 7822176177757792567324))))))
set_option maxRecDepth 524288 in
private def p26067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5960d48cbd123600ac1d48ce882c30ba406c8065001e004c5d8825f0606002c2838b9d02ca0584095883e8a0f003c28384d5176a175e1918071059a174e2f586f10cd5141e12f85070822169429f85411ae9169612f84a48a0f38fc6b64503893a12bc256802d001512167238622890719b433f44818c1211fe34b86f487730ec47248282844f0b4447e866b044a17540f685f903f602c20fec1fd044e0eb6007800d14890c9e038862505eb1b7c2f641fd837e07f2164c3ad074e121a12ccbb506062ec2116c09d172107f61138103023a00c4041800f0026004411681fd02aa18942eb85ed00e20b2426b848083fb00c408e85a5044e040c041800f002600440fe83230901080e1888bba83fb00c40fe86b90ba60c9a0fec1fd048a09641168011001a003c09d8227006200bc08e81511cd2080c16385048407111c008800d001e04ec018802f02a239a4103810302aa0c5c01780850276020c009800d0c4e17642fd80b3074619d43078001000e01146b58d55095a0a6a0fec22d088e0044006800f0276089c018802f023a0544734820303fa040c0428083002639bc327810f0bd2183430886930bbe178c3288677090617441dc81550c4218942e985d70d7217b403882f50592141c24043b9806204742d285d1090a11fc018802f023a054410380850106003c009800d00220bd419385d30d72140c24083b90c8a02ca1dcc31f08220ee2193c62102a90bd616382f4845b04ec1138031005e04740a88083045a0c9c2d2c071047317b42eb862502a908b61018103001e004c006801102aa188c2ea860301c608e432785e90c9208b426c84e50903120402d8e1100b912060228bb4864f00c408e8327047223d2149c26105250c9e1138031023a23d4006800f027600c401781510c9e17a4349864903fa080c7378207045a0c9c19281550c46189c2ea85d90cfa1bbc2fd85a50166172c12e86510bbe18340878481089a399a47ac8f501c5193e305864f1cc939be2e6845104ba043c32886fd0c1939a612081a50c7a18fc2ef85e30ca21844732ce650905384670881af0612332a708cd6706063532481c5cd0ba213fa47ec0e30c0e176433782d091f719fc20bc6df0de50ea61d883a9082e121c34a87090d31183e307805c8ceb119418f83a9090e1a6c2ef867505ea141247ace110c05183e1748504890707f4101825c844f00c40db84830c1e089c73746d7948207dc52846838a761292307c483006200bc08e81b702a2080c0fe820703f604ec007800d0022183c0f98e71044a08ac06d88fb0dae375473488f504ba19442ef860d021e113422883690d06153c2ed86da8daf00c401781b702a2080c0fe820703f6040c09d8083001e004c0068dd5000a027402e8e7305d2043c30685df0ca209742e688fd0dae0c444814dd583da14ec29f8c00926f18c4482c6ed0d7123ee738822b044a00c4017811d036e05440fd800f001a004447d8a5514a2290429f8e7491f739c406d8225090600c4017811d036e054410181fd040e07ec081813b0106003c00680111baa001404e805d1ce6043c30685df0ca2097449b88fb120a39d60fb81e69ce700c40db800f0026113470984e902aa188c2ea867d06d22f841818bc69c2706dc70981929ce3120c01881b71cdf384c0c74dd5844a08ac0f685350a7614fc6ea46d789ba064c31885d30d721412241c031005e04740db8151040607f410381fb020604ec041800f001a00440cc82410c1e07cc241810f0c1a18442ef85e30ca218fc12e81a70b9a173c2e884dd11ea018c73782e909fa1aec2eb86d70a9539be26e85d10b9a020c031805b05d2001449b81ed044a39743188e6d8ba61ae427e49378a6a14ec49b4483823a00bc01881b702a207f410182410022003409d848304ba19442ef863d034e1374735ce2f02a91aa635484969cd302745264e6786d20ee2322c5fb0bb2189c0aa460f8c8619142ef85e10ca2183c12e8e658906043a0a8c1510162398e3138e618d8617ea72fc09d0015393e72782808cbf1a5c32f4e5d836e065a72dc3171c1517762ee863a9cb313a41688e1b032d395e70282809cab17743154e538bba1982728c6f10bd5393e32f86970c51393632d82849c970a14724c36b0cb7196c723c6f10cf919b636f866c9c8b135c24b4e43870638d230fc5dd0c3d39062718df09c7f14fc2524e3d84c60c0c13c4e3b820a0382462c51b0a2a231271cc3a306d538de34b86828d5b1ab424b4e35892e0da4356c6ad0d031b0c3404e3385621332718c1b9032538be24b86230de21aa2716c1bf02b138ae35684968c3b1bb430e4e2989b63852713cde50cd938960cc8e239bd20652710c04100f5387e1748e149c1f01047074e0b9c160b4270ec497063a1abc70c82d09c3718e470cc6970ce1385e17682ce9c2b382c1674e138c6638462ea862302a9383e012800a9c1b138c6ec4e0b9bde19b2704c1ed03f60562703c2d1050a38166f9866a8caf1bb432b4e03813a07b2700c20702ad37fe0208dfd812a37ee010800a9bf301040054df7892e0a146fac6a91be71bc432d4df1892e379c0cb46358dbe18d26f7c5d71bdb1aac24b4deb8942127c1e683789bb337646f4c4971bcf18d46f2c6df0d55378e0ac8de18c66377e37886229bbb0c741424ddb8372138c0cb4dd98372065a6ebc4af0aed) (q (ReplayFast.packedGroup 6 0x1926128825d037a086c3d9463d8f3201ac3cd45e98bf6150c36b423d881a015c0178031010a003c00680110479175e2e585cf0fdd10662f386a4847b029c032813308ee11cc22f813b0bae1e0c3aa87970f221e3c11e81090b96111c164c60b0c1a17a42ef86950d360b2420c859d0f29175e032813308e604ac041863d013203fc02181cd0bad18f607981cd00b6175a2f0c5e10dd1118608584870c1a1bf434d42478886091a1c5c6510dfa18f2123c461071507ce12381f28c87117402c811687170f941b1848707161a6c320c6fd0d11063e2f286a1090d015e08e802f0022003400980850062036402b840d031e1d4c3b1811508ba07343b7877d0eca0bde12182f68c6f0a2c01642f7889e13ec0d382f70c821a8c33c45f98e121c1a2b0c2d30871151637885f883eb15140fa418f81b2029c0c742358f4a01ac3e642158ac215943f242039a0e104467e41f3846a085412e820303e518863db806b0fbd176e3d0806b0f79161e3cf806b0f710ed63ab806b0eb907d60fa825d0407190c37e865083fb173c1c786890bbe1a6c3738487076a161a02bc1fd023a029c0178031001e00340088203081a1d8c02b85da8c0b10042cb46038cfe13de36f860480af029c08e8057081a07f4017820300621d8c0818083001e004c00884f70c061d8a27bcb8b039a075403187650ef20c4427b8b948c07166c06c82330ed6060c1158b9c80af015c0fe80a7005e00c4007800d0022080c30144f789ee1df2307c4eb0a1d180e08e80a701a6176c3b145fb899616622edca410306290a2ecc4eb0a19175e0a58a40881b029c06943a98a6e1292101c0d9031f0194095416189d6129206dc7cb00d61e8a058c84d0a0e1d9a02bc1fd020604740178083001e015c0b08003000a027402d805d033202c406d853b0a7e080a058c2e90006003c0098011045a2e245c58b8706060c445c78645059e19ac33885d50bb617e431c80b30162064c1d881fb03662e34258816e81b70ba40cc802f001e06bc06d8645059e19c42ed8639031e09660de8192831f38a45dd40db835e066408e800f0026036c12c818f044a10341d481fb016217e42ea8633032613745e5830317c90ea60f3814307522f1427785ae87530c0c5d1816d044f12642d7416180ae0474017800f02c214ec29f8541040730045fa83b301660dac72385f8831f038c0c781658c0e1b0c31b416180ae040c08e802f00ca05840b2820300d61384113420381b2029c01780310106003c0098011040607ec05885f90baa19ac2eb812b0751080e041800f002600440f6822501c6181c2ec86370cde080c2ebc06305d20b3c27484db17620c446684203844a003c00881990c0505960b08057020604740178083001e004c10181fb016217e42ea866b02c9080e041800f002607b411280e30c0e176433781658352018c17482cf09d2136c1018bb082c300440b08165008a003c5c743a9838a073441f416582c2015c0fe8103023a00bc04180130022016c02e81990752331c66d8cb904c60c240058ce1005613740b28cd88753066408e802f0026004412f83030622002c6658cbd19f200ac26e8ce902cb05942eb819282cb003c31986370baa17642fc8607016602c407183b703f608946ea416183fa040c1d48045001e06a430740db82c20c0c0de8bb480af015c06d800f002206f45c440db823a040c06d805700d605940178083001e004c2fd81fb016217e42ea86330cd619245d884e90c420b340cc82e900c5192600781a900c60ba418882cd0c8b13a426d8bba8c4313a40ca45fb820607f406d805700d6059431080010366003c0de8b9d0bf6059a310c083001e004402d805d03320ba41d48b8909d20b34231ce1b032910365f5830317a1059602b81fd001e0044206804502ca118c307c14703062e8a0b2c00f002205922f6c4b10949103602b81030106004c008805d081a175a2f5c4dd0329175e2eb81bd198d175e1818463837a332a206c1030753020c0d4805a82c306f45d84057888e036c0fe8103023a020c007805700060014004809d00b601740cc82e902c210442eb8bb682c3101c08e802f010a04ec007816106062f845d188ff176a10340c786330baa17ac2fc807101660c5c1d183a90bda2f4a0b0c00f00262ec45e28bd1031e13bc31982e70baa0c5c2f5807080af003c231841100ae14fc2a08bf480af118c2088161000e036c20381fd0206047406c80a7005e020c032800f002204ac02b806305d2183c5c485d789d2175a307c00f028e17ec27481970c6617542fc80b307460de40c18ba48bf7060c5ce4057806600bc00780110332015c0d485fb058e01c42f585d50c66180e0c78b888bf71dbc430850788060352231c161008a001c000844701b607f4081811d01b2029c01780850276020c032800f002600440b280630a0e32f4665891b19b60c4467c84dd032e18cc2ea85eb0bf201c4059831708c60e8c1d48ce90bdb12c414d450781a604ac0a381c70ecd05960d48b8e82c3111c06d81fd02060474053802f0062021409d8083001e004c008805b00ba06640b0818f0c6617542f585f900e202cc0b2825f04c2098c132850708220c7c6c145078352336a0b2c3a308c60c5c203800b0a0e0594208831f0bda14fc2a08d3d005636ea2f6c379035232fc0158cea8a0f0c0c17384ef17a1) (ReplayFast.packedGroup 6 0x43a283c6f10db9140e2f385f6899737d424b44498d4e125a206c4971c4e0b3216ec60d0dfa17fa164c5e30d950a6e36686628497008c00542478bce18ba11fc04b001508761a6852a83fb1bf437d41f58d2e19620b1c53f046202640f6415d808e04020adc6350cfd04867178158823f18ac7298282822f0f3402a410b8052015207ec09b01db011c00540db8332085202ac261053500c61ab8502805f03f406d8033005e00c4042813b0106019400780130022015420687630f12019c03487810f161c34053810b02421e3408f848b091e0fd43c780af048e1e143c880e9038a045c076800b02c618da08bc109022e0b74169805e8243116c08a81190086071402f8271028e2e2a08fc78d06a21c3408f81210f22091c3c7412186a211d414384950a0e0aea085c5d103961e4a075c04300bd015606d8033005e103402a824a80af14ec0f640558026003c042802f0066036c07e840d014e015402b81210916123c1fa840107f6071c03380a702760194085870f0f5a1ecc3d580af0b9e056c12387af01d203aa090c1c700ce029c09d806502161c3c26587ad015e056c0ae87ab06a2047c3d782470b9a1ed202bc1c700ad02c624385c90bf21a6202bc13b0106019408580570916123c1fa840107f61dd43bd87730b9e091c058877681d7048407682dd021102c6074870b016103a6075811481630d4405880ed01d102c61a8811702120114074405786a21c2c265877500ae02c43bd85cf02ba1dcc123811f0eed057622d81150232010c0ed812181ca002c0ae802c81630d442fd8553023e1dcc3bb877d0b9a091a02bc76909961dd402b877b0ac6173c1a8811f0eee091c3b9845b022a04640e6804300be05441388bce80af0d4430540558022004c0078085005e00cc06d80fd081a015c05881c700a9047e22b84a280ab019c053813b00ca042c3cf8351023e0f8c245848f07ea10041fd87ad0f661eac2e7821d0a8e091c0fe87af08921e9c16980e70626015402c82c9029603ac638411f80ce047c09d81210f66173c10e87b5047e07d2265c35108ea0a1c19e412186a2019c090811f00ca132c2fd85970586150c2ae84470f5e1edc2e585790f6902c6017803301b610340e380a70a2a02c22bcc23f088a16742e485bd0e0e1c2437c45158efe075428a87788a0f117413c4109821210e2230c06b00d21d9a07ec0db00ae029c019802f0062021409d800f001a03f4283878910861fec06a812107c60ffc2028881110a11342e784608a0f03f406d8057014e00bc0188083001e003400885070ec6019c3c085790aa229022bcc011001e15e40e2864e8af714c4252457996de15460e281468a0709c415d40fd81b600cc017840d01fa092a251c471092903f620680db014e00cc01780fd038e042a1dac3fb0735042e1da823c81fb042c06d8031010601940078013001a00440e6864f148e29040c18447148603ec1128231148a29540db84e702aa378472e40fb81fa001407d444784be0d44238833701ce125416983fb04f10ed6035806901610cde229845504f10b261ab80e508e20b4c19b424b8eda019c0e387a4847b1dc403387a8846b194412e4215892e379c0c941f38a4e14820d2c63b1ca60a02085c40d01b6015c019802f0062020c0078013001a0044085831716de2dd451f81cd00b6018c5b9804505d20c445bc8645059a19ac2ea862303062dc40db815481cf0d44073849482b71da403387a08217029c5b78b73038e060c5b881b7016201a43d4410986e60dd429e843c81e7097c13b40e981ca0cf2073c2af066d0396130828b0015036e20680a7006600bc0188065001e0034008812b0266122c246847308ee11e407980e501ce03a408480db0f2e1e2c03587810396144c3c940db814e020c03281cd038e08d406d810b03ba056c109815d030e002c13082c082b7140c2ba410b8bd2132c2fd805f05820b0c2cb85510606098425683110b6213c425240db838e036c31085db0c16085408541518af2126c2bd410b9baa168c2cf87ea821304ec084870d0f061e5c3c587870016172c03581f30f021e140b182130a7607aa084c10b0b96175c08487d8821704ec0e3858701b607cc2ed81eb094614ec005815d0425042626585fb0b2e14bc0f540f3814e0194099847708e6117c2068057005e00c4042813b001e003407987550f2e1e443c785cb088e0b2408540f3847a029c0328133091604ac2068033005e020c007800d0022073432780f30b96175c2f487d881e70544008800d001e00bc01980a700ae103411e80f3010601940958133039a193c23c847708e6123424584890276056c0e383b50c7a090408486110bc618fc0d3809909e6003c009800d002203fc003804b062a1b5c0ee854306f2291c1cd827882b7073409d81c70c420ed431e85db0482042430686110bbe178c328863f0c9206920a8c011001a003c0178033014e015c206823d01e6020c032812b02660734327847908ee11cc246848b08be046c018813b049607ec2f482350366056c0a88a428c9f010c02d424b8496182e26585fb0582165c2a884ad0af9092e3e8875b0fa61f643e487bb0aca111c12585a3021617242fc860a81e701940998479091604ac09d808301e607340e3805b046a18841da85e90c7a0904084860d0c22177c2f186510c7e069432481d90bb5))) (q (q (ReplayFast.packedGroup 6 0x93c103840b045e048c30d864a840b06dc0ac41b59bc6064a0bbc2ef05d607fc0ac8157036a05dc12e41ff840a07fc12e4e9f993a2cd4622815d0d1e1a5274ec01112c53a6e158829899f3132c67c8e9981e63a5e1bd879a9d2b132c1414e939d1e0a146924e91858e0daa747c2ed08193a3618b8935092d3a2e079827507e6116424a4e89802626da49ace191c6e0b34174893504e53a1e71b86c29d0b39fc7404e838822320a740c9b7002632e273fc01f1cfb00444e74e7b853a39e61bd80f29cef31c4739c01d16dd39c611281fb03d939be0d082f11ccb399420382ce9cd30a7c1414e6785460a0a732c195044a16d2729ce371c3210443298e4986d2391e174837b04f139161748e29926a09e270ec1991c3a389e0b881469c3b0ba427c8275053a12fa27ac2e904f209d41bd829d09e9386e2c0854c9c23003c5c0479b8f36125a702c65b06cd37de0fb8df58352052a49ac37b06cd24ce6c28cab05da104470a4363875e0e941d58935126636146fa849703ea386416682cf08120d8c13783430026121c14d82aa9beb0bc41768ab50f9636126f8c225032937be0c1816a9bd70c3c13c4de783de05126f2c94f001e293a6eac31f0ed133e614e828299c7263c0098c1698ab0ebc1d98c188f4715ac0fd816d02e2130425e829d09f21e8c14b4c4b87060e1c5c54b9799c60e145cb4c0199b2246e00e8b8c91ff07ec0b748fd875e0ecc62a48f58d860b441d1831700a9221616884830d85220620886c30906194a430c2ed1791213614e8317052d20fe35c8c4a8fdf14fc04a87eb841607b23efc7d3183d1f6600d801113051f4e10581628f9b05c40d9816a8f97010c12f800a8f93097c2bd47b98b021ede35485070ad5199629f86648f6b1a540ae81b3044a065a3cfc1f70f3d1ece1b186528f5f0e1c2a647ab8332052a3d3c1a105e214123d2cba10a93003c4e844f58b02152427a84ba8f470c5c166479f8a7e08c404c81ea8f3738dc1b347998d5a1b0a3cbce0505991ae602386b88eab09fc378c2cd053a1bb617482748dd7120c16746a384c21a8a36fc2f10599199611886648db314fc04a81ec8d1f101c34746d380362e82361c41106d51a8e01485e48d2f0b24243466586d6167620385b688c304dc2ce410d826e043211ec4610479195602587548b7f17342df45898b9e16222e4c5cb0b91022609d80888a57174429540d182720342067c139019d16f62e685bc8b8317342e045bb8b9a16ea30ac6550c29193635186648c371a8c30d45fd8c9a17f2304c6970c111a2e375868a8d771b0c36c46078d86181a35ac6df0d751ace37886b48d5f1bb4369469f8dda1aca24bc6af092d121e34f84868d3b1a74243469b8d36121a3bcc25f1bf1048e09a8122810f04ec0434125826a049231fc4df0ef10d261a4863e8c5f0994317462184c6188210ec5d10439045e0148116866f097c19b403187f600c213ac25f04e90b8e13182e284f3097c13c437584ca0dd21b9c26506e50dc613283708ca713a4167427384be09ca14cc26105310a561308294852f098414b437784ca0dda1bcc26506f10b7e13182de85cf098c17342e184c60b82172c26305c918b604b8dea81d3115c07444198dd618b212ec25d090e10643294791833a08523c6c41105a11e2e14e82808f13097432a86528f0f049c03c4783804a01523c0cc1918e60576049812702b91dee27284e709b2359a3bcc4e309ae35f234ac0470d2919c61d786708d7f125c6f286be867f06fc0de8d1a86730cfc24683388eef1384166477589be1a623b7c4df064a37da338c40f1c9516ae1d88df68193009c064447f8b5611fc338476b82e205522f7c6970bdd1da61db82848ecb104c1b5475d846216ba3adc4350b591d5e2c0856a8eab10cc17346e18d861b82387c1711cd51c360bc88708e170a146f986328e13138470e470789ae38aa37ec40706d51bee14285210def1bcc32e46ab89be16e472285a9082e1aaa37ac3171bed1bce36f86be8dcf137c2e186e68ddf170c2d546e989ca105416846e78b5637bc37946dd88261a9235ec0210d79032610580c88daf06cc6f846cd8cbe0a12365c5ab11f60daa35ec093024e032235cc0931bf51ac620986a787620daa31dc63b0b56193437b46a58d5a0daa350ce2f02ad1a662e185228d2b008409380808d271bc435e468f862e0b42344c2251be119e635884968cef08ac6f84675893a09d2333c4e90819198e26e8e228cb306f40cb46518456388a327c2e90819192620a84e51c29191e24b8df5050118fe2e884b90a550afe2708521059a386436242bd857a124c15f463d86ae115424a463781ae030a317c53b013a0de22dfc2450b7d18ae244848d0629188e1fa84750b0f0d4424a4563890e161c092410f826e0904029810e819b121c2b180cc8c430114170411f823e055a2fbc5f70caa199a30bc0430c19184e04d85e28beb1a8c2fa46118a5e182e25384a48b3b11442ce860b0b81183604c800a821b114412285c1021a182e38186a30c25180625482c28be708ac0ca45e9895e08342f3c53b0aed0b7609c82dc8bcb024c2f1c0430015177e375860087170e2c12e45db8c021bac2f845d78bca1a3a2eac7090c8d092e024824a8b3b091408745878a2a1a622bcc4870ac71804375869c8a8f178c2f945158e12185a16ec0d105ba) (ReplayFast.packedGroup 6 0x2e3400789bc83ff391417882e902ee1784078817d04be0ebc62a8a79004e179413c8c7306f607fa078c2670bc205dc3e683ab0f021f7c24d84990bc2099c3e683ab0f6a220412f8ded0c6a19b416682cf1cde0c5c18e8323080e29e46398b131d6a178c02181b3010203c42da47df8bc2099c3e683ab0f6a05dc6f686a90cda141c1668eb50a3606cc47f856c8f6b178413387cd075639123c0c4970cbe008c0138ddd1626306466089bc87570ebc1d283b307563154676891712323a9c6f687810c6a19b40de82cd059e2c4c18b840708221ed463947cd8fbe05dc01584b10bc237b433682cd062e0a5c14e89230d521acc2938eb50f9a12fa491cb93001e270a3efc7df1c89248601584b10b021e8a430cded0d5218d43368507032606540d9822502de07ec2b6851b1ca20b423efc177005612c41d18055062e10340bb802b09620e8c14c829d00aa0c5c1d985e110c213e46f686a90cda1bcc35982d10a3a10442af84bb0fbe31e2430c02b09620e8c14c829d00aa0c5c1d98860922b0b44241836890c300ac2588ded0d5218d433686b30326065416881b3037a0894203841102d624840b889128fb3342c49189251d4d05f6255802b056205f414b83a31d1917860bb819d092e37b470c8e370c6a1ad40c98195044a3aa417887d905da218448a822507460ebc1d985e10fde3112430c19d092e38646f686b50c6a1f640ca82251c6e1aa43598915033a064c75482ed0366240c20583a3075e0e94430892b04923612430c4b100560a640b5829d02e2244c00d88608fb3067424b8e191bda1ad431a81931d520ba471b87d91c520e8c1d7817d11e3006c008897c8fb3067424b8e191c6e37b435a863503263aa41748e290022067435486b3092e386471b8ded0d6a18d40c98195044a1f64133840b075e0e9448188f10492281a3ecc1b3096200ac0b581710fb20e8c48ace5106d51f6614c829d0fb2244e29384be9223061c0b5490f803e1622442cca3070e2dd2376c38706cd1a7620888848bc312ac0158055062e0b442088011132a251c35189aa8b13006c5e142018bde18e20ffc4111c6905f601585c682ef05dc0ff81b91d6905de0ff817d040214a41768913122a06e41d283ab02ee26ea175c207016d080637681ff82fa166c0ff890f122232e41768e8f0d52125c6f683210636141c70c8e370c6a1ad417582cf182610241d9836706fa0e0c34e818f0bc21c0c75685270a2615b42b382010b113ab628084fd033e16f20ffc17d033a125c6f68e190c6a1ad40c981ff1d513a4e1d78e9283ff0bb473e417d82fa1bb40ff8ead0a5206e435484971bbe3864166831d1d421e02756c1ff03720ebc1d98ead0f03125c6f68e190c6a0b3416781970646101c20882250f022c4a75ac4971bda386431a82cf032e3ace2038eaf844a16c2756c3af1232245c1d583a5037226f40bbc6a91bda377c31a8193033e05da753c6a91bda1acc34986350d6a113a74dc2ad052d07fe0ff81b9092e37b470c8635032e089429482cf1ca3101c2d845b389520ac414b45b18b66127c2d8492198f2307c0ae8b188a5306e46f686350326125c71b86a90d2613e4748852083ff166c0ff422f8aca147a0ffc3b3074606e435484971bda377c3498e190c6a064c0cb819f03fe12a415885c705263a9418b822e83ff0eac1d28e510ba2149c29484f9124207fc1674e518a3e15940ac46ed833a192e6f686351c610cfe1588297062e1bb4166417d82fa0cfc3258e51197639962658ddc9ca300940148b0d182626dc660c323037a1aa4728802f00dd0cfe0ce8cc10d5237b46f9863503263ab41d783b3067e30a40108b20998300946f680110c6a09644af475586f61a041b34215837a08520bece6502fa32ec1d7831d0d52125c6f98e190ea924d61a7827482fb399474d827b04ce125c0be8cc1095224d20bec4971c32102c71b8ded0d6a18d435486930d662444487852705523a9c124844f033e0b34167831b081205f2205c40b06420b42753c58309760fac1b34e9b84f62444487826707460e941d983ab1826171c66086a9092e37b435986931c3218d435a844f05d5171e2548e9a889f149c12482a9033e0a6a175c2cd059e0c5c191840708222c343da8c6c85370bbc14d42a98376171c28f42498a4e06540c984ff0a020924227823b05370bac0bec25d090e161414d84bb097a05f41544e659cca3a9a544c193075e0ecc19f8b211d5e2a241788ea89d5f3abc6144ea78d5237cc7538ead9bba1b4a753c3af0da5399673284991d4e3ab2758c31d04fd39967328eac926b0ac414b831712693ab60ce8ded0c6a064c35a84971c323914754c2cd0a2e1402722c4971c6e3912732c19d075e0ecc754849b092e37b470c8635032639bc7328ead18522a2419f8b211d5f02543bc4ead833a37b431a81950d6a1aa43598eac9ccb06747324ead895206741d583a50b360ba417782eb0022240c4eb88ef0a4e1a6c33a84ff03fa0a7411d85bd1d57160425d4ea9875e1b4c753c3b30746067402a8317092e37b470c863505a206540c98407082208940de8ea71d52057400889909d5300444d34ea78022257a752c02500522bb20ffc40903fe0562751c1b71d43081c0ac464b875e0ecc65d80291825186e0098974845f125c70c82d108221aa424b8e511bbe3864038815905a2)) (q (ReplayFast.packedGroup 6 0x125c3368e37059a0d9c18b83a305292cf60fb81e8956710446f684970cda38dc47a4a7f87661bb23ecc1fb02c51876692856b803a2e820c3c2f105da2a1c6fc8b1e81e30a741d18298811b0234001861d01e237b424b86a90c6a19b4379865f1bbe061c55987d903262484191856b1626008c0108cbb1d4230622b5c56b1d423a923ecc1b9037a15ac5898023197515ae01580251619061e6ea8cbf037205640cb81fb040e089436c8c1c811b061c6f6866d011a18742b582cd063a30022b5c187092e197c6f6866d011a15ac30e82ed013a2acc66c41879bda1bcc3368635011a15ac30e8187032606843ec8921859a13e429041879bda1ad4336808d0ad618740de8921059a3aa418e81a1030d24862b5809d05e206f424b865f1bda19b4046856b0c3a24843bc8ab314f124865598b128fb30c741918187962629e404e8778811b02340c3856b0c3a37b431a866d032e08943ec88bf9ca2194a3eccded0c6a064c0d086f304ca0bb427c809d0a420c8c762408d811a12c40d9816f03f637b4354866d0a0e22fc0c3861d05da1e021f7c2ed0d521acc6f686f304f6149c48984bd053a0fbc14b8ea7062e171428e4187830e3ad46f68635030e064c35485070d661bcc3368267011a12c413d856b0c3a0ba427c8521062e0c842d9829700aa0a741d18923097624842c187b50fb1061e35485071bda19b404684b1036605bc0fd8187117f0b34378c3170a3601541d1856c830f15ac04684b11bda19b40d9816b013a05c40de86a90d661bcc133827b0a7a18741788187096a149c48984bd053a0fbc2c08297062e0b4428e84070b8a0ddc1ca87d8830f061c58c877914fd023630e8ded0c6a19b404686f10ca6101c45f88f79d5e065a45fc1b91d011bc60468ded0de618d42b582650c3a0bb465c809d0372064c27c852106460bb41788ec4811b023475a8ded0c6a02340c981a10de615ac27982e909f2148428f831706420b1c2e586f1117e02742d9861d0ef229fc30e877911ee099c35486b304f63a9c2c18ea3097922fe0e18b3d05620abc156852d122e22fa59ec675052d1bc66f686f3011a18d40c984f90a420c8c2b5861d161a0274378408d9bda1ad4336856b0a7a18740d981b9037a2c3404e86f1059a194c7548317080e06841bb8a7307260e44710808d1d7d1bc6178877914e515ae30e80f10ad61bc46754adb8bba1b1a378c31d1d1e3374347cded092e19b4378456b8c3a03c475d86a90d6637b4379866d0c3a03c43478cbf096209ec48e891f04ce15ac19f8cff0a4e3ad4290831706420a5c753829d0b0612ea2b5c2670d52141c3598ded0cda1874078868f197e12c413d891d123e06cc0b5816f02e207ec56d83a30ad615b428d85c5059a0cfc67f85831d4d2b6e2e3829919fe0a74489468f8c3a03c475d861d01e206e46f48193034229f40cb82250d52377c3478b170ef223c64e0800f04591a3e0328e2d1d1a07ec36c461d81e206746f684970c6a19b432f8193037206f430e80030d1e23c455986d30046257e4b2800f15c123c60158881804a1f364af800f15b51a3e34787cd0046009c59e8ecd15ed1f363478b251a5e008418e876918591a3e0158025164918763e688810d1e37b4336819d0d6a18d40c98ea905da0654112861d093214f42c4831d0b3b1674168461d91e214f46f6819d0c6a064c0d98195044a112430e816b02e205040f78ebc91e337b40ce8635032606e473f468f813a37b4336819d0d6a18d40c98ea905da06e43478e7c9103220476488f09d9b0c743b44ab3863a0b44203861b07463772440c7cd013a37b4336819d0c6a064c0dc8c550d1f12c443083a30d1e01523e6cded0cda067435a863503263aa417684970cbe03c455987cd1102360c18e8769012a3122440cded0cda067435a863503263aa417680f103721f3469381b30d521acc258886102d60e8c0b8801105320a7444089131b311f3607887cd1d923b2e00d8bd4966f34bc18e8769012a30b2559cded0cda067435a863503263aa417682f1037a06e40ca8225092e197c0788ab31a4e2cdc55580411d96360c18e87690fde3122765c26100152ace6f6866d033a1ad431a81931d520bc40de80f10f9a2acc764cded0cda0c7424b86f18cbe1bc2559cb3d0ef22aca763cb250ef22a2a3e6cded033a18d40c981b903661aa435980f10f9a12c4430816b074605c400885c705320a744898a1a9d8b29dc6fc8b109d873b0c009800f17153b0e4dd801d12e93b0629e837706ea0eec48b4ebf922e12541e2861a9d7b02740f54ebb9d5a33726eac0230056009c58b8ceb1baa307275cc31f0de13ade00f801b178d1bc637882809d5b004c4e04ea382f2250206ec0dd00e13a3658b8ea3183939be1ca80f28d1f1a3c30d4e4582f2055a714c39304f1342e4db800f170d33061c98dea9947101c1d1861a98ab0044492c01b12ed246600d8958922f1074213849491030ac44fb484d856209d23efc90508911f3600889d48f6b0e5413c461b8a7a0de22f0c01312b903c6078801d0bc2186a33dc3670cfe19ec3368657059a213413747a3853a0a5a078c0f10bc21e065c5800f137516d618f86cc83ff00ac258827b05da21846f686a90c6a19b435a86f30d66141c20587a30b06113a0bec013131d03c60ff80f102ef0c7420640f182ee1784078817d0757) (ReplayFast.packedGroup 6 0x12c443083a300aa0a6418b829d05a229b42088ca0828b054c06f84490d5e1aa43598ded0de619b40468187045e0514490831d067e3ad20c6c0990cca011c250800a828b061c117819f0332112435786a90d66125c32f8ded1dba19b404681b303760a6c1668317063a146c0a287d90d52141c6f68edd011a15b42b483b306c616040fa818c828b2cd43cf804700f6074c0a2429b85360c7419fc79f0a950a6e20582d1080e0a6c24c849b054f08c42db429b82d605c411d829a830f125c71b8ded0de619b431a84b1030e0a9c0cb8921044a0c5c02a83a31d2222fa153c187034212c413086a90d6637b476e808d036613fc0b5429b85da13e44968d85125627cc48982a7053508be06c84971c6e37b476e86b50cda18d40c98195045e06cc75482250932126c176859d063a0b1c74f83b306d508be6f68edd0d6a19b431a8193032a21840d98ea9044a0ebc1d982ed1d3d061e25882610d521acc6f68edd0d6a19b431a819310c206cc75483a3076605ac176829902e20a74489883f1671054e06f8187067e37b431a81b9032606643548ddf011a051c0b881531d6a37b431a81b903261bcc27c822f0a510cfe6f6866d067e0c7473e8ded0cda102c35486b3092e38dc37986b50c6a104436182cf074a0bb44938929089e34a2222c5271d550cfe7478e8305a1061e06f818703723a920c3c187088a125c32f8e8f1d2634920c3c6a90d6637b476e866d011a09ec1308187067e06640d0814709ff05c451d860c830f0b3404c818689eb0c741664445863a187219fcded0cda102c35486b3092e38dc37986b50c6a064c4818ea905da0b1c4938d2905530dac1d2844e831b1e7c5a0417f87f2035a06fc08d01be05fc0c68199028e05c40c2809905520bbc76242a9892e197c729833f05de321411dc3af1bb9063624b8e370cbe37b435a866d0c6a064c0d981b91d523754174827904ea0dec1588b3715120d9a0bfc0df1bda3b74046825f001605fc0c681990342051c0b8818504760bbc5458041164908ee24b8e5305de29940208b00831b097c005817f1bda3b7424b865f0d6a19b431a8193036606e47548dd505d20bc413a829d05623b1c5448e531d6232120bfcded1dba1ad433686350086011c0bf81990342051c0b8818505de28ba0bfc193036606e47548dd505e228ba06fcded0d521acc37986b50cda13dc04688f302fe06640cf814b028e05c404c823b16ca149c70e84bd1d6a0aa427e82cd059e173c2c28583031a1114190831b04ba04d409b80df12190bbe0dc8e6a84771aa435984971c6e37b4379866d04be394c2058a37059a0b3c18e831b081208ec2938913097a0aa414e85cf0b0a160c13b825d06f63064485423b812a07dc6068b7d14fe32ca0bfc8f308921abc35486b31bda1ad43368635011a04f42cd8903032a064c11281b903763aa417482f105de09e413a829d013228dc5628527122613d425d84ff0b0a08ec2de86ff0e0a10643c4817f001e2402562cac51bee0ed419b85b0946f0ba413a829d04f20dec35486b3092e38dc6f686f31ca60d9c1b483b3058e29b404a8c0c91e737b476e86a90d66125c046825f001623cc0cc81a10296051c0b88a3b1612010451b8e53158a149c25e81f70b022b2251bca3703ee149c25e858114e12c265848e531692149c25e81f70b022d2a584cb0903ee149c25e8581161528ee06c8043008e28dc29384bd0f3e160451d48f3811a097c0058ded1dba112435786a90d661ad43368635092e064c75482f111e63b7c0208ee11ca62b1427a853f1a5e07dc5644ee1946e14fc69784f503ee29c276fcded0d6a19b431a81931d523b7422486af0d521acc0468edf169213d429f8d2f03ee2d2a76fc2e904ea0a7413c837b1bda3b7435486b3092e38dc3798e5306ce0da458482c714d923ce6f68635032606e402188f2846b07f411a4de987660d9a5b2cbed001e286a536c5270976157c28e4a3996ca003c4ce4a379472011c5364249874a0922479cded0d6a19b431a81931d520bc44818edd092e38dc13380471bd228dc51c8a2f11e609ec2588ede9bd30bc40238de9146d3b7e6f6866d08161aa435986b50c6a09241d288609dbb1bcc3368635064606f476dc921032506de0db8ea69db301ac0434e238342388a76bc09d06ed3b560cc814b03de0ba427d8ed384f20dec2a74ed1886a026c30d4e278332389a3d5c7ab0329184e132861281fb099407e4ecf825e020236cc15903f6081c36c8c489d8b275475fc00f1749379e2c084c08e1f064c0cc870f028d1ebe1c1854e828b36146c48581028a2f0c0f787ae8a97066417684fb09f236146c48581097a152c0b88de69d7316042a54eaf832606643b5c76b028d3a9e38780da9d4b1c3c04680db81b6051a751c3ff01a93a360f781489d0337b424b866d0cbe3ae2313c6e10c4d33e61d78cf89cff011c3064dd58956375273ecc83003a2dc2728ce8f05a2104464e4e219d1e27dc151828091fb004c4ea47b38332051a34acc9d002626b20fac49703ea37b43368e8f0f660c5c1528695132d1ece17687b304dd0d8e1b1809311f9385e2088e1685d70ecc1754df1875e0a0a6f4c2e904f20dec12f8367075e0ecc51985e515e51d5623b80bb07b50cfe25482610b8e0cfc15883a30cde1d5413b4dd5830a05aa697c14b03d606646f84c199bda)))) (q (q (ReplayFast.packedGroup 6 0x3ba618182e08c03122c24680550c020a52773c4ef0b592c060a581cd029124ce1a7853d126614f430d8b0106ed3b961c880f29dc70e141b44ee189ae112247dc36911f616a276fc2c708e20b922d2c4a70b491e2e3c582749db7137c24b4ec78766194a75ac4df1cd523f60fb81488437135c10d465389be23f2282c5b90a09118e32984e908c501fe0d7814a80fb01f4000807e8233115c08c4eab95b204745b745db864a0a7c14044f589c213d21f0c5db010d0f761f0848b07b93aa6033825302493a9e04e8541025704ac09883c908e60de2752c41306d13a7e18186749c4f0fec1f98298850f012419882e284ef09841438e2704ea116413b4e93896200ac584805507ea0b0a748c4ab09a13a3e25783a89d1b0ec41b34091830a12ac0eb809106be1342741c1851cfb06a40a34e5b86aa11c419e4e57895605b21a9c3530a59394e18481af00bd23ce47986c49ca310041fe82769c7311bc24a83f507e609da713c62308ea09dc1f984949c4309e4172827507f611c422985869c3b0a5c02a863d88de18f26fbc5270a0136662dc854e922b103c48a4d8388ba0462697c45b02311b6e36d8e1a9a4f0fcc1ef4b0980562c22659c185028d3286015805498330fdc2cc4249896209225a0c40f1681100e20180d6981b10c430d46618cc202d231ec3f50c79301e19182d096830b44241c48306d51b0637086c0967303bc08a4b3785fe0abc24a40bd817a11dc09945d386460b442e98070966b0ec47254b0b8a820dd2584c4b1052d19862fe866096030fcc564c47509292b1621882e483d714fc0f54a8988e603d40974a7f809213bc1724a3b87ee165a1b6c3f306da0f6a51bc097079e14e41ba4a2f89ba064a163c301058d031e20280d68187030c00180c692db0c4413a493388aa11641bb493180c2073c02e492f875e09fa36dce370db524b625f8e270a0124ae19882e692530e1c71a40b188da095c05847f5801e25b23f9c7f501521d7a3acc7f301561d6206dc4db01b5249e1d9879a924310d411885b0921b05e40aa42cb9bda19b4715868105960c5c71c805492170e8c72d805489f7105c31a819509f616a20cbc22b032d222e18e8362823f0edc103811e8e67211444580690e651e1e02387868d7f1afc0f94909879a0de2483c9050cd1240e08a8062920310441b44567805605b21f7c3ef0acd020608d81b3010123fe107857691fb170c36548f787661a92479c5ef00e123be025843305c922fe08e8201832e08040384861808a002a41fc04506060b8a3efc4db02ed1f6629384bf0f471acc354479f875e1e6a18ac31504e91bc601582988db31a4c29045678b86159a282c7df0a091ade35784488d6b197414040ed804603b234ac1550cf7395435b463b82e23a3230ec6bf0ee9183670282848b8b0a7c32345bd823a01c22cec65f0501161631d81968b070e0c3cd4569837e05522a5c09d06f114a60dc815489ff098473f40fd804a03f227ec1fd0d3513e607884c0889f06e40ac443d881e0daa205c40f0d4910262b483ef8dc238aa1d2c267003e3b0a1bec6a90d6613021b1ce5705990cfe275857a864313b4022830905c50bbe27182ee8637138c0c942c789da0b8a154c13b090e151c043429b88a610f212ec04900150926015816e8387070c01581c702d908ee1fd83f3052508be1cb82af01e5086e29387df0a0107fe19181bd037507d604b8374828b14f421a809b06ed037e2c084bc81b702340a280db01bd06ee6f686350cda1bcc76d40db830a37540d980da830f02040e4807881bf02340c380df11fa067e0dc8ea681bf061c3548ddf1bda18d406f8d270372065c11286d8830f37b43368635030e0bb4329840711ee061c1768ded0cda194c2048e8f063a007420586a90a0e1ad40a281b903763aa428b819f09fa17345d0851b06360c5c17684a90de201541d1867b0ace004c1be821b11de09720c3cded0de619b431a808d01be061c0c98921063a07d47538d2483eb37b433681870de618d40c98921062e05142548055074637b433686f30c6a064c4908197044a22fc24b8e371d21061e06f81b902a7273c0078b9e828b05140c381f505da3ad4747831d0d52141c0098153140907d60c380df028a1aa43598ded0de61ad431a8d99126224bc29381f50a423ad418b831d0642113c6c1858309621e8c25d41f5925e24c424b865f03ea360c18e8e2083eb06cc35485071bda19b4258816f02d607ec0b886f107de0b320c3c0df028a061c17681f51d69061e35486b31bda1bcc35a86351b3224c44978d270a4e06e428f85211d6a171418e844f0b06061a0fac1b911f9061e25e817913ed054e25886f1036623fa0a2c0df02a605146f6866d030e07d41668653063a104434a41f5892e197c6f6866d03ea0bb46f6866d08161aa435984971c6e1bcc35a8635063a0b1c499892b125a0aa20fac23b1ca1061e0c384971c6e37b4379866d096207d4490831700aa0e8c3618eb505da3284483890903fd07d625886a90a0e37b433681b302d605bc0b881fb0de20b3427c82ed1bda1bcc33682d10a3a10442e58ca1120e0fba0c3cded0cda102c35486b3092e38dc32f86b50c6a064c0ca89031d520894176818703ea0c741638933125609241b541f59ca20b443b484110fde301a0c3cded0d6a19b431a81931d520bb435486b30de6) (q (ReplayFast.packedGroup 6 0x3d5402a412d9fda0b2c00e84d71ff2125c71b80d9014e002400182671736104c7be8765172e0e8c136853500aa1294197833105b60b540968eab10c93fe60048ff09fef0e0c49342cb803a3f0c26b801d1fda000c5c782ed05953fd600789d49fe7000c0c2816d03b605227f8c4ef1c7d3fbe1338ec29bab37540c285509fdb007404e8feb802626027f4ca3b0aa93d4e2778f529eaf04747ab4c09812a026460448fb882616e411588fa9fcf025404c8b549fcb02545ab4fe3812a02646014c5d813a31727f0c3a30ec93f7e00e8bb29fbb00745c44fdb837e01c27ecc01914893f5e00c8a7c91e7047419188f2926f004c4be4501926e14027eac4d703e53f4e1c48bb69fa30cd419684949f9f0f4419a80549f9b13841918e0a9f97138424b4c91886e0b921b2c4131c6909be04c8c9081e309bc07883649c3b000c0028e1c9f9301c42f78eec91e706fc4794fc786c2036a7abc3231ead0afe19182be9f8b02645bb4f57837a23ce26b88f29ea73d4c21584211ead23ce47981f29f8702645b742cb88220b2a371ce370dc53d4e1738f5305c9387614383311c390b4e17382e305a62c2431e8ca087830f0414c4e1d9c3a0b9a7e0c28706622c247988ca09f7f02545ae46eb89b61baa5f7c09d17dd3ef604e8be09f5302747d44369870e0da2375c2ed0dd53eee1d886a49f7302546234fb781322de27dac00f13f93ece1d886c29f630a7c74e46eb88221bac480c38312013ebe32f8e9c9f2b007c7ca4fad8032298a7d5c01d171d3ea604a8c1c8bd706842f54fa7812a30e27d2c479025d3e8e00b8f9e9f43006c5224f99802e3e627cfc01b148d05f600f817c9f030e141c18f809f3b0e0c7464f9b812a28f232dce9d0cb63a32711c4dd1c453e6600a8b8a9f2f006400a8bb094b7296c00c801516b9296e52d801d147929d653a801517113e5600c801d14813e4e1c28f928da30e1c74642478302091c3684f9387062ef234acf8318e115e62bc80d0897f149c0bc8695097d3e46009801d130122fe19281bd117d3e3e2938ef89f1b10dc1734f8b80362f2a7c4cb93003a337a37dc1bd064a1bea328c4dd033a19427c3c4d9092d3e1626b84e31a993d9e32f8e370dfa3d9a7c1c01113553e0604a8b688bb7125c32f85da9eff004c4c147af8b721eba7bec41309b238d27bdcecb19d53de600d8bd29eef00447b64f7580362f827b9c38713f93dc600d801112fd3dbe0078b569edb006c4c04f6b801e2702323c2a30c8d3da6008801f003625ea7b3c3b10509392e1d88e4a9c9b0ec47268e8c9ecb101c494479987621e627b1c3870f353a761d882828bc3178474e8b109ec3122424783d880b7016c02f845d02293d7e238829a92cf2b8c00789669ebb0e8c6504f5b853a0e8c3784f59879a0a627abc045060e125419482e29eab0b9c171846f08aa10ea7a9c32f060d3d462708e649e9f1aec2a74f4d87e60e8278ec5b909b23c72074c20f02c5018607480609e97138c33c430785fa0c1a7a4c32f078a1802564c2e71de22b227a3c48909160e82583c49109260e82582cb07063a2c1259fcb430b022cfa7a1c3751e860de27a2c4d7092d3d0e22983a09e7f027479f4f4188220b3a79fc20d03d1110610584409e7b083404c81e89e7702740f44f398456376a797c2251d793c1e229845905c92d2e7978f0716953cbe1c18f2e9c97101c7254f37850a1bf618b86fd05cd24ce2188ac512660b9a1b3c48506cd0e7e2038f2c873b0e7c247839c9e6b0ec477e4f33881e139471a4307860e1252798c63d05cd3cbe1c48ae48bc3007c2f04103820606640304f0787060e14574479789c21e5a35fc4d70d7d0fbe26f83ee89f7137427d464187da190234bc5d10d2d02c609a80b08fb3135c3ec458589ce16120ddc4db03753a0e0228f0681233a0c0484e3984be38e259bc2ad166d388671082e29dbb136c76e41ff89b607fa046c4db01191e9e26d87a688c309142304f2b869e3caa76fc3011dbd04362e6810c9e1b129c7864ef589da3bd2796c5410a953b9615b8ee49213025c4844ee9808a3ba2729c0451ca50db6237836c958b13bc5624a2f834228ba166c4e9059916fe22885be9e4f0254793455387fa154a650c4b119411bc625886f08bf710042fd4e5184be3942585c09d1615380e2a08e029d7b150475e4e059be20ebc7024e75880e0e8c1bc47ab8a6a07dc73a82250f5517b613085ec9e570d4413a4441812a07a221fc441091210fa794c3b705053c9e29d820f03d1156629a85589e4b06bc0a34f23967e0c745a24f2189320be413a835105c5190604f85ff81a20e3c32085fe8b8311442e04697869a1a5c10e4f1f8cbe3bb278ec4491e371abc2a74f19808a0b9278bc4af0949192e271864a8c3b137c30e4f158a720f2c1bc4f1380121292788c5c30ad93c3e276804506120b92786c58b09993c2e349851e8907120c1674f09881e3852282c4d90a093c1e181883f05ca0a1c782c44704e93c0e1d786ec8f2f0c740798279053a0ba43cb8eb09e03389c24a4c4b9d562d5a5cbcc4b172d3bfe22b81149dfb0a7c74a4efb87fe035a77cc1bd09c6148202cc0591b05154e2a985989def0e5c1cc84949deb0c041724ef385320d4402a4ef185ca0d3c1734eef83420bc42314eed89c6125a775c1f70a6a156a32ac26301361954219849f06f1) (ReplayFast.packedGroup 6 0x19a45df8b9d0a323a823d5c01d1d1a19f46f98fb11c6e0a8400483a91dda2ee22bdc2a100fe002400f8e431cae0e141c18b8d17662f6c2bd8f4b09c6177447e815f0f55395e00482a11c863a3c03f801d17ba405c5d94e439c8601fc2b54e43803a007c03f8b8d17663876271819e8a4306e40aa84b90a410ea625383a884d7125c32f83af050609ac3cd4db9830a395a5cbccd109da332a5c2c29d1d39134e0ea84d296ff13543344b4b803a1eba329c3af0ca524de2098fba91f314bc2c585548b5314bc78b42a1813200745a582a1003a16a449b83b116fe23e45f58b8389d2078a5bfc01d05422ed45e084e503c50a8600e809905422d2e5c28f5509ce01fc7e28fe70cd30ec45a5879a85432c0c2d482a10cd2138c5a5c6a91be609ac74e48f989ce1b72334c2a1160616a400e866917810a862d48b03003a196c74682a11c6e23e424b84e7131523e62d48b031c9a0c5c00e8bc11efa2eec1908fd88b53007404a8b5b0e1e23e42738413045638d424b8ded1c860dec7c086090c6a105c07081950b523bac7f2819d03361182581c01d126f01fc49b4a5b94b636e42748d6094b7139c2728d5483c710440f18e3492170ebc18e869c8ce30c7433848d1882636e2334c4130cd109b61d7826c8cd309ac1dc426d8eca1394356407f86c201fa0f1c26d1c2903c600f8fe480ff19a403f84ad0962078c7fd801d095a12640788bbb177e23445da8019003e29145c48309200d2346270900a859738b458141e3803a138c0f180f10032007c16588d112160e0c721879b080e0ecc7878a529217242c0cf82691731242e5218b87203a2eaa468cba9033e2e52165cba3033e2e3a0f1c4e9092e3864802801d01322dc41348b8280ff00740f182cb00fe19a4078800917762ed47f884ed1782129426f84130a7623dc5df443f803a2ed2165c1e3000640520f1cffb00ff19a4485801d09c6296c04c800900fe129429d853503c614fc21f8e1d05960c5c46881bd023a3f22468caeb1696249a21fc267073a10fc468407f94b602641338019003e004c7f984ed09d610fc5258b8f00fe077c0fb839d11a1296e078801d013200245bf8b7909c613b4252853514b5242e00184e9156613a404c86690012242c2528535003a296e52d8b9692170074274809901e22dfc275890b170923465f38beb0706234252dcff7170101867878309035e018247ac4110d0a19cc47a4669a032406c04a90230cd200745ad466989c6025470b8499096219e42ee866914b60e147bf81b91bb6065c11290210e1d296e1338e35080e3c3c52d5023a032406c70b801d012a00243d78eaf09da3fc470e84a50e1e2b5c29d8413045606f480f8156a043126c2d7501f8b861612771c6ad1dc540760fb807ea037007480c87af1fce1384208901b093212c47bf8e150c960ba40cc850ea037000c80a8fe691a3104c11588d0a03303c400e8b67812a2d9a134c4e304d11bbe26f86eea02f138c49346e189be1b8280ac4e1156514360cc850ca027138c6b5501189c6359a807c00d142540362718bb4a017104447b46e3881e3c44371836aa013032c05a5007835e3c940ea850ca00b10447a0826d1c69400e26f89f09aeb138c26f8d74a00304740714fff89be35b26e7c4e109be373a7fcc4e709d2373a231c19b08c5242e001840f12153fce07889849fdf020c7f6c19901d5242e485840a9f8306e472c4d37882234da078c01f01e10d9e20982d584561b9a165c003000a0b2a078c01d01e104b675083b306cd03c609680f1095a12c47f28b9909ae2e1c5c482698d52377c1344157812a2daa096c01d01e212b42588fed025a3f047f784d702ae249c5df415789ae1aa46ef8383177e081c0ab817105a93fbe3d78fc19fda135c07884b1095a067c096cbad1efe135c493837b070604b27bfc09516b124b626b892c9d57026404a8c0e9d1302645c1426983723a82096ceeb175503c609680f104d23a22712c3b30db91b8671586e11e2123ee04a8c1481e300741348b8909ae09a471288fb01b23fb40788fe51ff237b427b8b9b1d5608ac20980e29c4b3fb413480f111f60cc40028fc109aa13bc001805507461b745cd48fb9f8609a600e82688caf116c49842699fda04b4078865704d200247f88b9d09ae2ebc11588fb1c4a2eaa749c4ef05cd09a600e8ff31efe099c1b080d91fe63a4c18b80030d7e06cc0b7816b03b605c40a587d9033209a410d4e938006001414b8e93092212341ab82d305c213bc21d4657803a026432b4e17803a3f9a078cfed01e23fba334c01d1d5d03c600e8fff013203c432bc01312e503c617684db08221bac70b86690cde195c34080f106f63bac00989869fff0074009897e925b149c49648fb89ba0e0c47d47af812a2d6a387c09516d904b6387812d0f5e3fb2798c4ef075139ae1988f31050d1ebe00e84d71c561aec7fc8fff1f6e02647aa81b91cd605c40a488fd03de1ebc5c04fff803a135c7fc84971c6e067c5e08ea506f63bac7c94ffd822224c2078c00301e13abe04a8b60972f14ec5c1470f825a2e5c757801d0e1d3fee00e8f548e1f136c6f686351eaa06e43874fb781322e127aac09916e53abe00e8fb6972f04b45cb8fec9c4b07dc712814a972f135c00e819f1bda19b470b8bb490cb06e475742d591fa2ef2096c01d1fca00740968fc28597))) (q (q (ReplayFast.packedGroup 6 0x10cc18182f905fe012c1c8849501f2195623b84790ca903e66c180f8834b096419281a49aff3c3c19084710612401c795827907f60cdc24a437d8b020df251bc1b9063507760ec81dd0b5d09de58486f1069e09da43cc13301f121162728d7e908300a414b454d8d6e15322f8c43106ed12e67748303062e1e2a210cf2d1efa3b5a1f0c09500ae3a9c51b424984160922044c54701110d262778420819b04e4226809f0199091e1a4803d0972091a092c24f08d60492154c03b04320fc4067425b88e20cea068c2a904b60f8406844878be2151c2ef848704b6033a2e0c2450b8118062348343031d13f609b845109fa16fa264c4c90c090cd615b80f285770aec19a86008ac711ac2b1478588b20d5c24a47638ec621043c780af0f09210605480ab10f11d8e4228763015a2102829d05720a6356c0d18a96a0af33bc53c81a1199141566ac85271ab5414e0ce819b156d414612885c89a3b14e41e38378964b2c940de8d1c8aa300ac258855102d5413e1638ef5088e401a3d3c391092916860d087a70b42065279fce3d1e7e3ba2145c28b06a20b02710c3031c413f0618e8fc0a09b132c6f84f9b872a3e6a647cf811de20f340148331065e0dcc7838c8ea09710042c3504987a20152823cb8702f22e4a617c17512ed30a66148c2f075e30b27c9c01b177d108621082e49d5f3abc6a483871761353e7c98d4ea08b18e430480e0994300f404444a38962328477984a2864f3a8408e8326926b11c422983911fa212542238934a0873bec0604057946e0f3c02b80f51e593d660148f589fcf11cc23b8f2c85a3137c1918fe705a13c2e2938f0b0d5116162e1822b03721612820c22b0b0940fe1a7903d856a09d27afc3751ebe0de281dc533072a18f281cc275061a3a2a81bc3f307ad383e2078e0a9b9f383c3bd8dcf09b635b281ac2ad05f209d2175c4e5081e120a040c2eb01023a82153c53f054d015e1078056a06706ac0ea81468a1b1bcc31a8325037a138c77c81930a4a1432818c049170540be06b80c0a05b097c2d4502b895e1a0a747c4eb1d1d40a62568574a04f0a2413a502589d20b4240ec3cb1da11fce3f9881c9c87135c72146e9863a1ba2811c301204313b4284477786461dda80ec37b0cb5406e0e18248968313945a0501989da143a80bc2331d7907ce26b81f28dbf136c36f501186461e36270878c8ce719ac3398ddf0bba081472e900b83f608947014de19bc23972803c30104e908e611c806ea00b0b040794ffb856203ca7fcc1bd0c391a6619181bd0d3137866f082049f4b14fc6f7c4eb0b59096627182589b770c94142471b807e1c6a59ec535167936be22c839a82ff05fc64443db88ea0f6a658ce510b2d15660fb855899530fe406a4ca79e5a3b5c1f9847507bd3066257820d07fd2c8e2a0809d164632bc2a981f718322c2a591c59714760ff41ba43ff82da071c0b743f987f20ffc1ba4b218a76375c60c8ff28883009c22048d196460c7459040c59f4a04bc098802101890aae1558ca711a236ba155c2ab1b76105465442ab8822103c658423f84c608fa13ec27d055534f624c8508823f05e4151811e9a6f07046f74d3189d616ba280c50103250846108802702d91106220820b093605b2640c4a9094931d615a84d08407080c6408c77081e31d2101c203082a104c67a4c8f9e020cf2644c027017d321e6438d3d191210546984c87991e104c2078c86991f34dc6474ed78a823b5a7becf071ef90f5629d83d5095a083c2be4a37946e0f3c1078efb01853fde17c8b069fe714ec10684af0af9032604a80c89fe3084c7014fe78cd63f6634987749fa70c5c1634fcf866e10ea7e4c3dd07b60fd414b4fa581320254097407780ee3e9403d4f3b8a823cea7e2c45b02293eee013820b02cd3ec60fb8b009f3714cc001863d8c7a0dd2659c185095632cc0e281689f1b14c430285549f03126c24c82e506ee0de422c8f7d87e62b2279fc45307e63cc623784948c7b03cc13c863d06ed3c6e00d8b9c9e2f0c0c13a4edf837e3462757c3831fa539ae00c8013003a24ea72bc5b91e3501d603a8100917f138c45f4641889a190234bc13b0d2d02c62e580b09c8713848084e3f84c63fc270bc0491cd524ce277893288c3173423045f389ce17ca707c4dd1ff1334e0128fce832f139c0cb4caf8a723cfa5c1c4ed1dbd2dfe0258b7e8f57012c3d5425d84c6009412e41218372138c0904b6784c2383a5a5c4dd14252c0e0de8e408f5f13bc1318e8e8f07098c798424b84c6092a37bc3310f0503c666885b919a501fe03f80f11c2d0a8604a8c1a83e707cc37b828081e30074078426b812a314a078cb83003a2d9c5a584dd1606002415080f109de3a3c03f826b02ad03c600e807f1efe01fc0788e1d0f5d2d9e00e8b6717072d2c03f8b831d5d0186002806096cf0074078807f000a2d9c00c80611f352d2e03f8b4a81e3007403f80f09923025461a4669812a2d7a28cc4e1121501fe00e807f0a323f1433484e31ea92f6e26b8be496ff13bc64847ab89de3e322bdc099195d14662bd8b7f0a3115ee00e82a10a3213bc26a807f03c62f4a28cc519070a15ec009866909c625e228cc5190af63a3471b8eec8a3315ec746867d1be63ec400e82a10a322ee400484ab1c7d14662bd8e8d1c6e1eac776801d0af63a3433e8ddf1c9a) (ReplayFast.packedGroup 6 0x19e05880d510ce019c45640d580d201ac42840b18e861d2c39c406d847a1c64389806d0e2902be57a8aef15e63f0457840ad821e0dfc1c080ab013e02bc3f487e70fb61c742e580ac815f1dfc2e580d5015e02c438b83470f790356389877d0ee202b61a384fc81571fcc3ac80af015a1d4a029c07d06b2125422f85970aba166c083810f00a61fcc1d883a7171a007c06a40538b2e15741ac859b01560f941f583ed07521e7438e805308c102ae24a845f0156099c06a410f846a20c43b980af0f7d02ae3b182b9062602ac027873f08c21f1c625886c820f2d6c5ac8b5f1f822d82071c82b107a146c40b40d581aa4284226844b0ff202bc41040d5871e1a1c34885d70bf2185438185bb01aa038c083810f107a414441041078ea2414439e40e3913a02bc42540d591461d340878834818b14c4245860f1bde115427585af007e0d84118843906120c04735403f89d614c425284eb0a6216bc84682250a621554275850b098600fc1d1860f06b214942bf84f30b3637bc203845516722c2c0ec823103aa072c0eb80c7018a030c12a807d01aa09045b18c691872302c57b84e30cb206f431986390d661a4c30484bb1df2147c07180e107ce0d0c2b28107016109061d1876305ba02bc05685970ece16a412140d58746031458584070a62155427584f30b3603543ac82dd092a165c22f842b0b5212b412083e30efe1efc38b87bd0f8a172c1a383e509f90f8e04f883085bb0f8c20080aa84ab1154238856081ab2c2c062807d01862bdc5b18c39037a1e84452809f101902ae05580af015a1dc43b6875301aa1df2055c75904aa119c055877f0f761ef43e285cb068613f212ac85710aa217406ac4650686173427e403f8c1e13ac28583590a62155484684f31bde101c22a803f069e245c24a847308de10ac2d78b39067e130c2cb85a903aa12b42b881cb03ae01f4112859b03be18dc06a82350482095404f88371026146c41342558f5a1f043c78243829e2c92120cba5176e2f547e08be0807f37bc298855507ee100420283e30c1e1154275850b09e6150c2cd85af167207540e581d7046a428412188d911461f9c44b874d106a087c01f80530482027c16e42438b9a16ec37f87010e0a1a2c2a3838d09921d7c4048801102604e4121821f0f12095441b44c9813e1f443ce871d0f1e014c1a58ca0846b23846b888e3113e224445b87e1105a1734121821f04aa08d42df43a991b20ea426450a1889a112c41a41758f9e27e40ba89ce9ff30c947fc509f895a0f2c1494f3ba10237de2148494879f135c6fb4151841e0f3c0a84e07863a381a0a8cf3b0a822c2c0a8857d094e154a062c4730189418e0df8326a09713bc21882de87fb0c0480383fb04f1037619180dd180d0ef6001906305310ca61e5832f065212b424a904b07fa0a6400183bc9fb3137c32c81bd1fb218ca84ec2f1043539b626b8ee10a4e39b2822c5f30456411219ac3fd06693ca61af82748cc30edc06582a30cc23ca284dc02b096205aa84cc147207f07147dd503b885a3ba27fdc0271ba93b66219804b11de0b8424f832f06520ddc1bc887907e6116c24a4eaf89520ac426683fd1ff531ae59b82788d6b0ac481f450d864a13b48038301053a143435a4c498c1e2dae0e885088b47168c2914079825e01e25b4c00520752b6e0de825915b63f523e3c17302f62e9a3bfc7c7015e1dfa42ccb5f1d5e2daa1c4c38916d231341c28c6a871321645b18389189121661c3838316b920c605580ad10b1206e40d882d0aca20c2757c3af16c535c609d81370e4d30be00b8a3e807300e476c47cf9376337c0bc8cb88e7f260c61789748e371f3c38d873e8f9f00f401c87ce8e97146c3a54d4f9d5e353c6b845c984ae172284bc02704160ffa1ecc48d09260f6284ac62304e9424e27782dea1230cb401282ad0529423e18e865f1c3213d43c5c2e90f15416e17c849486a313bc41f8f171c7a0d4482d508d8a62156a845c3fd0b2d42262c5849909a63c32843c1bf0d7d37be2988deea10b251400a8978a06340c40248ef706560b1a536c4d714d924ce0248932a10702741e6802920862c2a840c37906ee41fe1e2907d8726125235bc6b71c35017677f805ca0f708340b145ff87da17fa824c4ad20910ea629b83a9094a12b416050799e8a0c943665077803625e2838c32b05c540fe14c8297207e418a1edc29907b60a5a73cce9d053a39e47464e0f89ca383a372c0210ef117f608e8757016e17f43724b4ba0e22d2c4f2507189d2136c4f541bb863e06f40dd41f3864a07ca1d2d07104ce39ac1d29075835241ce0c18146a0e3004c00e8979003a004c4bb8e1d074941be0d4906d8312051a7c8c043020139ae7358f9112f600345234f91802a003c4a34bc79f2227de4fb800f178d25ae4b5800f15cd24e649c800f1459193e18f864f04f13cfe02a8e9b1e7d301e2708c068ba713842e9492b809224aa835c4ad07963c061bc837500aa3bcc23884531e0141a629c83cb1e85419e07983129ea701147a9434f88e20d3c24a506588021652831c4751d15418615884a9079614e414c829300063fec49a837899030984640505f808a24ca82ecbbb001e27aa1e9c3d3065e0a5282dc4ef1dee09c421582e4a0b337cc5c24deb9bd6125282bc1c102cd0ef629c837706ea106c1de84949efb)) (q (ReplayFast.packedGroup 6 0x23e405880c3038a073c11284a5095607742628c81019a02bc25a84f30a86166c6f78407007e11bc1a082fb07ae0f7c0a2836f014e01a405c812b00ca019c01c80870df2175406780ad0f86027c46540ad842e02b40a78208819f22e404f87b0815b093412888c2807320a441c883b10461ca441788150ec2112c23483eb027600f42438038810f087c2e087ec80cf1744043852b026e1b3c36481fd0b8207d40338241019e027c22686010fe101a603e810d00d2027c05681f503b2031c03640ad826e173412285bf0e021c14164852b015a1e2410b88cf118a229a056c0ad119e095c42d40ad849a093c128885280d3019c2df86f90e021454164852b01a9014e6f780530a621554846800709d614240718591010a23e405880c3038a073c25281dd098a320406680af096a13cc2a1859b007e11bc077834107ae0f7c1b0814506de029c06880ad03ea019c22680690172033c1c686910d1a140c164852b0e9e230401c87ec819f0fb41f587d680cf235c47288cd0e92019c45d4069826e150c2268069019e1b3c2eb838d07d6145c455406990de236c3a788c111da094c03483eb0b96158a056c0a709e611442df86f90dfe1c0428a85d50d160b24056852b01aa0e3423e83eb0e8222a4754886281ab237443588cb01aa1d1a056c0a709e602e42958107117202b44654107871a0fb41f587d481a3029c2a18125017204ac0328087105220e441d88230e5220bc3b0846907d600f422580d0810f14ac36786c90bea07f40438107026a07d2043c7270e36021a09ac513107904962a1810d821a04940fa88390a2e205a092c107105e209428b8810821b1be43808515059214ac414881f0fee1ca406ac0690249014e298908d000e13ac28480e3038a073c0ee84b509e6150c2cd813501aa0d0424682fb0b5a03bc029810d1036041c38082c90a5620ec40f85651065043627585090a6202c400381cf01aa0bec24685ad026a13cc2a1810c80a713ac28485310aaa038c2c8808511f202c4061908d000e073c02985ad094a12ac0ee8c81019a02bc17484f30a862eb410c810d821a03645858438843301f410c8b431b6e06fc191880e843301f410c8b4709c20c74445872510522064033880e843306fc192880e81ab001c27585091bde021407180b10a6215542c88495085610bc48b84a5098a06b407980d4821f04dc2e684fd021e0f9c46a4135a11a14c42aa8007038a13ac0718085094a077426285090b2202c406180cd015e13cc09a81f591a6231c459874500ce237a09ac0e30a62155404284eb094a131428485910162030c06680af096a04d446d874f11d2239446083eb068600f4035827d0bee021a09ac53109d615540718085094a131428485910162030c06680af096a13cc09a85170e7504d606786cf0c9a0d1428b88bb117a22ac1f2803d04f9033e1a2852a819b131c19f40c3869e37ba057c5310aaa038c2c888f9096a13ac2848085211a001c27985430b3602bc2528c81098a07742d78def038a03bc01f846f06820d6c1ef80a7018602e40678135112a226c443887d10061e542e583eb0432223c23480cc826b041c2e087fe819f1bfc38085df059214ac44187930e6a0aa443d40c3818611ec06786c903fa16ec447846b1091033e067846b0e62087444640cf8a56211a061c0c30ffa21fc398888d1112223c22883eb0d2d030e06780c31132145c43b40cf90ea145c44940c38186041c06786f907d6145442188711d521cba057c0e3010a14c42aa84eb015e131425240af846a02ba061c13502761cb2057c0530a624234275855503ba001c0e780c70ec602ba029c4eb0a1214c42d78def00a607d454440af846a038c26884a91d2223e42758509000e14c4279859b018616bc6f78225080e03bc58581c5047a01f4057423d80ca091c2a1823c846b038c29885550b2213ac11a8508847b01b439983e910b208f404f81bf10e9091e5778c290e65090e4a78105136109063eb809f11ad08f63fe87fb0e421ffc400880308ca0d0c09d80ce843f16fc04f88e481df03bc32140e389d614c46f7855501c6165c2458493091e3e3451d8509000e06b410f843720cd087e5858439204639aa071c5310aaa13ac284858d046a038a054c21f0c8220c443480a9119108d617d8305092a10ac6f740e38a6215542c6808509d61424071830b0d0612b480241d9960a23440828a3514663f04518418f8e7e1f1c82340e38a6213ac07185ae821f0f9406740e3810a0cfc298855509d614242b7823101c5041e22585ba819f173422580ce81c7001c0d68b0b01c50216003808509d62dac0d6826504be098c071cdef01ab115421c848d0625033e34d81fd0b7503162988d30816311546f740ad842e053c1268208810b13ac298875c80cf085c0a7824680a713ac29885af1bde115423980f50871001e29884eb211a001c0ec85ae807f11547984007807e097c00384eb0a16058c0eb805b1cd500fe275850b0a62155401f84c3067d00fe3078def08aa101c84684eb0a6216bc112803f0a160d642aa84f30a86166c19f80c50b2e0d3c24a855d0b52075425685710ade117c21784730856072c0eb807d1dd6077c59c80c70c6e014c05680af00da019c09c837f0702027c07185cd0b761be437f87030bf2177c0c780850e3e17243954085810a0d1c067821f0ff9) (ReplayFast.packedGroup 6 0x4d2161c48d058517361fd83f51615172e022904e8b931224245839a8b530e4c120849505ca147c00283788b0f025c014904308f211cc0854515872641fc01c8f3b1ebe0a4a139c391055e09ca214c429206a161c197851488530bfc24c849f04f20e441c98275055a16fc24a8379065e000c02a43738b520a1a1abc09b08520d5c13882af1bee0dca2e0c0290532126c12d890888b311643d3445580421e1a214c45508b20dca097cf2d161610a43d3407b80f601f4010812e8b7f0e44120459d8b7611cc2ce45bb925616a624c86f68b3b02bc12e4533820a41121b8c3950a660dc2194c4ad0a720ca42ba4335866a151a2cbc3030096026c07c459187e641f22c6c52715690bfe1e283bb05fe163415682748b1b0f141dd82ff20fe09e22c3d03504820b7a2bcc425158e066c68044258342109453e457185b61002281c09b0a05076619881d88adf14cc7f4456d998212522b3c30d04e9158e0e689028ab71244249855a8ac30674709455b873611be15680f2821f13bc012804912560cc41438e1708de10dc08780788a8f12a415882448a630bfc1c9904b0b0e09d2295c2b11cdd130e0dc84c280f301e40e48ece83fb06e429381fc85ff0bfc82d41658456065c0b290008a3f11bc23a82de8a2f012483845159c5212521e1c28708aa24aa087c0290662043c17c83c3052907c61d981f1070e1b6c37643c387861252289c6b71cf60df2288ca43001e250a269c53d092a245c1e48378821724241e6849b021505767a283250b39046611584d281ef0254093804702ba046407b413589620dd409a8378856712a477982b30531142672a85dd0409140e02584331f011406273819289fb25140078a4482eb26540088c1682e705cc0ba44f9801e2f3a0b9c7cf02e605ec694424f849e2b7a279c3a5132a003c5ae44d389ce104c36544cd802a005c00689748993007c7eb44258346067454d42c3891611bc1618292860b003c5f64241884a090217dc30505f61252263c00f143d130e10384c31d4113165c380171485130e313856c8947291400e8a94890f3e647cf8a7688fb007c756417382e61f3a159c2b309290fc60dc8de3146d0d2e024830107fa3bd413c833720620e6a09cc37d1eb61ee201dc3f102720d2c01d857881d70c34075447b8ba217342e788ea88e303cc6d7827488d7197433f8e7888d3027449944679e0e0fec24a4141833a050219fc5c3067d119614f904c826b00ac09a4461884a106c3d38b0a88bf009473f445780362922229c225200111362718a9e8897139c2728a98840b3974738820488730ebc36e442f9dae026c69780fe88330c94385810c8813008c1ff4405861a09ca200c26310c10fb619181bd1cb10fae2c0840885b7000c00283031c7a3c5c16d8621204e389c156832f0cae125216dc0031d06126416d8f3e87d3003c4a0437f86fe2e321f3c01514f90f960028e3d1e2e20fc1f1cf0707f60f7e199849487af0f5c5c343d9802a2a021ebc01514e50f4e00e8b98852f000c1a28005052e412459b8495066e0b821e0c22b1fb10ea627787c8874f0abc1dd8298871f05e4294438d84561aaa1c0c00f137d0dfe00a8a7886df38bc722435b801e272a1a8c00f13490d3e1d985fc868f249c2bd407783a601da1a2c2af07810d0e00d8bee8683006c5fa433f89ae3c2a189c58107dd0c2600d8be885bb0c0c5bf42c9802a2a1a15dc00f13e50ae621184948553006c66c427d86462b6a12ac1a12139094e208836884a30254619424f801e258a126c01b179d091e00d8bd0848b134c2664087848a021c58f4245837a3b7a120c41b092908f62ab908b0ab508d62c084f90ead086622b8b3881ab02d47318158806303541388031004a086209ac4531c4e04d210fc1850acd08767958e9a8433123415d4209812e323a0fec4dd0a0107d6022835083b3026c76c41ad89c2381a0c3c541195106062728f0882ab0834590414f800224c209dc4e5122904de04d8f7c826b00ac251412b89c61bea092c02320ad043e01483d2821b138c32c41098a7a17c202bc09500ad041e0118d3681df14ec79e40e388aa0d3a06ac3fb0f0903462568cd2819f138c43240cd862206bc05c40c79e96177412c40c38396426a05cc14703aa1442059c003016312a435a40ad9e1a162c26940378afa15dc7b083d908ee0fdc24a40358cfa15141d88df31d3a00d4059811b050a0c946ee8e671bbe00dc14e8317001a0044007807f015a02bc5718f17145902be0018005030d02b60568b9f013e0552056c003179237545c540ab802227a2054c19d0c95027e0dc8bb0810f06e45934085870a1e7a036c1a10c9501a64e4800f1731019e5048527140d0166185827480a7004400d8988807f006c5f94039922e186a003c00703a214c427585af007242342988555000e014c0d684eb0a12038c2c880850162030c0e784a5095607742628c81019a02bc25a85431bde031c01f8341092a10ac833403f82c6166c27981c500b200fc0338065010e01b420381ad044a077c04f848d08560c4c03482670156032c054409f892a0bec084408788e603d4098403f807e021c0678814810f085c0a780871052146c41d4087810e1bfc20c81810e36027c3f187ed0fba1194087403f8f86232c04f881e807342342988555000e014c0d684eb0a1201640718591010a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4627583108a8b1bfc6c0408187661b0c34e867d062e15146ef80808cd3006c3344757812a31723a5c13f08611cfe5ea8b6714991cc601285c68e030ebc1d88c4e827f04fc17746ff96ce2aa234bc6971b111bee18e878c8df30e4426946dd8a7a00a448483cd084e0dd477d81308a2b2be457e87b915f5124e32f8e6686b312a429e906105621b741ca83910df214541ac884c84b70f2c78a906906ea124c12d823a8d9b245c68e461b8646418a26dc4db0e31158639f82868a6f004400d814d130a063c2b04431802241da214c01b17650fa6008801f13e90f8e00889e4850f13a4102410f8a6e12b436d407580ea043c14384ef08620f8c78c410f850e0dfa03ac07507d102a615b8f1680eb0a1c054810f00ea31da1f4c0a9050e0fa4277874b1d750fa6054875f050f0fa403a83e908d20fa414380a909de007c64f8017085229aa1f4c61b07d2417c143809b008a2b1418186fe8c3702a414383e90c362dfc1818eb68c3713bc00f874b193d0fa626482870e610f8e1818ec28153132405483e909de0f8c30d86cd085231c2366c3e907c639ca30dc0a909de1d2c1f48e7707c702a4277861b08520f8a223c4471e2d0f8e05483e30c370fa437d40a981520fa430d84c914c5186e26480a907d2186a298cfad18e110de00d8b5a80eb026421b87ab0092098c11880751cfd0b9e19286cd05cd132621b84ef054d02a61f487590e622dfc180801700222514054895087d30d8408743e59fba331a1f1c4ef0e950d2602287571ea50b8e2568782821f1d9c14384ef0692043c66e83e3050e1d7c087c3490ece0a1c27783e905c6124c08783e50f01043e06c8767021e0d241f484ef0852098c14384c90a7e01242778dfd182e0ec47b3870089930b8c24984ef09920f9466344c989de331c181883f0dca3c6418b8e4b182911f671b865f075e3cda1a4c2670ec5043e3b3847d050e0d24264810f1d8513262778cd907c70f8c71f4349809213bc06c8349066224ac215853104b911f6264847d050e01fc5b3891a89931324143807f04ba246a3b3c3e909de1d2c3b1c2871d8519066f686410cf11d860dc81211ce239023afc4cd14f91d360bc82ee87d30a1c1bfc4cd07d229021a4c28706fd0b9e27182058c5218e410242e3808a13bc1a482e305ce10ac1834349808a0ccc1958307069110a60228303107e3cac78c874d08510a1e143804509de03647b48303107e3cac78c805d0ebe01cc214475f850e13bc3a58f688e0318e431481b90e02376a3acc01f1f45192e1929086827f04fc3254757891e0c0c3a9c11512610f0e00d801112750a1e008801b002e24ea087c4ef125610ac1e18331050e00940878b3705291d4600b8fa08c07180c070474f8606145c1f2474d80e601723a5c303107e3c1478c4457802e115a3a4c29d1bcd1d1e1f18e9f060620fc2238f1887c7011474f8e3d107e3c841f14531804a025403c451f88623cb476b83f309de0c0428f85308e8b14f42188ee68e870f846af4741802a2f5a2aac57f06f6155239fce1920491cf617484f48e7709d40cc873985d2086a188c31118911cd6270870a8e67025c37244d3812e134a347c31d09c21a3a396c3af1cc917ee106816d0bf611c2297c52f0e591cc600d8c2e8e5f0ec43b7472d8b16375a205c3b10815183618e860d06f61e5a395c0230ef116d62da84968e53003c4da456f9c2226ca295c52b0add13062c0817b09811c7e38f8c988e4f008c0e089108e4b0ebc7a847218646383a21ec40f11ed0f4670783d108791a4e29f81608b470c746ee8ca32049043627286790bba1aa434981bd021a3f3419185a28e3f324c3dc8c9688ff139423f90248e331c6471a471b801e2dc238cc37b1c3e09e238bc56f079614e438ac3750e270e442ba470b863a16aa382c29d1d311c0e2c784708e03089470442c3879614e478a8f5f06ea0b0c14d46ff803e3e0a37dc01f0d290d4637d8350830306047238f328df7004400d89728df338cc757859486a30d445b746dd88de3b022b7c56f01c51b6e12f81608d9f0e8c21e46c980362dea34dc4070d351ad60f78f2e8d370e8c796469786f6001a348c2a3209909de13b82748d1b00ac60c45778b1614bc257820d0aed14167d78f4487070e0c3cf43d1862e3d7214cc5050b720ba4769421d895a000c14c821d07a23a2a308c25f21121842345c3b3040e40247318e00847b15040fb823c8d0f099472f437184ca2da47cd8e5e81c73e6c1b887b5074e038c02a456f87960e542b746838056375232cc9af001e2de2326c5350479190e48b90808c8318d472a820483e706fc0f94637837e3ad2313c4db1c55186e00a8b6e8c2b0c740dc85f48c1f26c40078b7c8c030e1c3cf42a585460a9455345fd9e460c941918db08bf3007c7ee45f780362f02098c131018117d61518e4f121917c65db801b19990aa61548bc28bbf083429d907b0bae26ac4ca8c19000600ac01181ed13e6258c11288bf13c1175e10684af004e0ffa2eac6391c6e3f847f945758b3215d2239c029012e0f3408b82950216126c156847320fa0dd22e8c3cd012e00a481745cf872e38f21aec35d200d0f7e02283930b9e0f7c2df8f2900b90f7e1c983de8b9f10cc1efcf2d212a3ba2195c32b07bd10a61f2877884e709cc21441d9809610cc47782e10c5a076209ac541013a) (q (ReplayFast.packedGroup 6 0x12242e0875f040e1db41c880591c86053c7968039080e24d4156827505260ba424c82cf03ba19ac337867303da377c30384530595053e3af83a306da16c411285c1040e378430d871e826b060c2a840dd80ba0dfa05ec1ed017a03ea043ce6b00bb021c04e8541058a098402e80dd019a18f41c88237064e13c4156830d0cea129206ec0dd058a021c1b8805d01c6122c3b382370c26010c35181b51fe2089409a8f2d025e0864186814e826b08bc351861307460a344b6817d147204d408b417d845e05f412d422f8022003c5c48b99045e2e6a0bec4e102fa081c4f785371391096e12d8011001e1b14034425b89c205f46f086990db908de162808701ba0174071829704663fc209ac5a91341045e5b6801b184903761628541010e0dc402e802b0c260374066823681bb07e480b405d810e027406e83cb0a163c5440e8b0b0002017206ec087073e02742a080dd1e5a2c2c213841d0722045c24a40dd877603748408117855a159a06ec36d122e0ab420240878ee60b1412d83d308e6139409a8153058a1dcc7d8811709e6093c1d282c3010e0e9c1a280dd099a3cb42038478899b0b0c23984e50ee63ec47a68ed7080e054c23cc673180d0f4e09a815305860b1404e87731f62045c279824f0a8224841a2811d050e17bc38b4135858a1dcc7d8811709e6093c1d284b1005604d41ff86830c260e8c0fd832d068a174c1618f851eae17421aac5f90ee10176213841d07221254156830d213e0d5402e43c388f2290a1bfc37f099a0f0a0bec9d903fe27320bac17d02e90e861d0801f07a513e627c89fe868b0e944d5800f16e90b0e1d2859713c1054e1d2815281c714e41e584ad20c2038c38a82c300060d142ba4715895a0f2c07190610a72026c38a47739ed23b0a3b8c9e10022331a3b6c939002a00344ac47678ece24644ae47678022003c56c475f8ebe1d8e007801512791d7e4b8800d14791d6e4c8800d14b11c663898957002a262a389c00d001e2952343c9df001e2eba33dcbc10b8f003c4f845c18b82255400a89888b8300340078a528b4327740068a908a23269c0068a648913144400a8479801a25da239c3a50cf50fee7b7898e87f3339c00e8b9a874f10540b243a1849a3392148c6290c72033a147c20706dd05861e584ad0a7a2c2c7d8816106b21c4a0b0cfb10b8d016627585c104c214f40b0809d019a18f402683910d0e0a44147805900710de61fc83a084b73ec42d0825a822f02742a083cd00522c2c7a18b0707f6122414a40e78052025c1e680e709360de4239863c81cf00a404b83cd022e039c1d38479205d08ee11d90688e2f0c8c7ed425b879602742568b0b0a821c4c12d448f844a3832073c1171eb200a404b83cd074e039c06b813089170cd41ca42b3891e122c1dd82b28dbb27bc0078bbe8d8b1b845cd46c18dc2262a34cc6e113e119ee500800f17a117960ce827c8ba7060c79245d19b4e1ee46d245c7813a12b42a0825a8b8315043ad45b3837a174a14bc3cd16161504484829705350b0e38b82c2827300ac258816f02d607ec0b8813888e724d41c88473205d16a6272899f1bda0c8c29385c30de614721cfc3cd012e3b4436e435786ae06f41d1839f05a116868308539095202747d8825a8b2f003c5d84595872216a2244c3cd0b8106d624481b48b0f14ec47f456383a6158a14bc3cd0b0d01de0e38076841312b414b410b8412042a1acc0b306b1093e1d2824e8a530e4483f45218866165a018c3fb0061061e04e81868a1714e4835448786024062242cf95090d0d16256834488df13ac285421f8956087a108c4af0421116e27285a0883f13ac624432781360c9a088cf9b02210e562ca854686af0c8c1ab900b1fb10e2e20a82d4836b027420f81b51dad0e064b7800f15d50d5e2748f110d821a62196c9f9001e2f22193cf3b083e420211bc4f10bd9039e01483cd074e0d5c2e8847901cd08be1918fd8836b116c43c40e79c52039a088c5c70b660e541e2846f06750376021809b0912044420f887881071d2c666874b065a341411b8b17064606fc29f84e1045e098408782050bde3864037877701060ba40288a7d036a307401485e506a203746ec41b5840e0c9c0da8fed06a10cb63a58237162e0c8c0df853f09c208bc08783d5183a333410285ef00de00bc4e042378e9608bc0878b670ebd08be3a58ceb199a1d2c30a89c0821f1d2c03a810f19961d344df422987022e3a10ecf6b1721069e1968e9a821f1d2c0878fe5001e14a2087c1a70e9608a41178fc300fe1d2c5c584b5029a25d40c784851732043c10e8b89172a0a740dc84be845f069c1148237001e104427089290e961384208837f1d86271c188822f138a23cc47b895d1392034410e82ad1dee37aa114c74b11e1069e3a581a700fe08a41c58fe30e32138437d831d211e19ac31486c51be60a0429088fa8a5302544c7438b834e08a40d6823781320d42116c79706f639320d6c3b1082206b2114c74b0755085e294867b1225069e3a5822d123e24746758099002a00741a88cdd09c20c7484786290c721b142f881b91c62376c29481591faa08dc0d38229042e0e2a3acc4d70a091c6604a8c168dff1bfc4cb47058b9a0b0237fc9490dca27ca37cc53d121210741e690910df112161d98e01090a1b0a34ec4110e3114161d887050a09) (ReplayFast.packedGroup 6 0x12fc2fa8629062e197c1638df11cce3a7468883a301363082078c9b9001e2e2204dc20f0d79015e02580570372026c4ae82a3097e17d47e98b1a813706e419285f50c9627142e5837e80af2c3c325904f19a10006685800101e2015c665854101361d8202bc0011a1603c40b98ced00ae06fc6004057813610cc03a8cf3199206e4025842109da33bc19f8cf11a3a015c76b8f2d07e6150458981b510f2142424a86c71a5e0bf47ea83170c4105ce2198f2d0746012c2108541013605cc10b81f316320b9c66741f38a820de417381f286f33bf458841f3961e331c5cb829f03e5085e02584331e5a0e8c76b81370dea0b820b9c1bf1f1206fc0258433084213b479683a300ea05cc73480130cbe272c7c389c482e726ec1518172837f10cc76b8f2d07e6012c1c9813706f103c66758cf519fe3aec02589c1199a05e415181b9042e17d47e98d008003342c0008cf5013a15043b08cca800300046758c01137a01ec0068a7880f70c0c1ef8e3c8003342c0008ebb19fe01ec58b8325037e17d44e0407b99fe2704151817906961f6468040019a1602740008401013a15043b08a74800300041c6807b209e01d40788c791a1e2c646848325037e3e1c30e85ef1a1a16f41f08c1e81e302742a08761161e192c668407b871a062c03a807b18f2343c6f686351e72333a03dc07500f626944e58ded0c6a3ce44dc407b9f36000403a82a302f20e7c00780f10b9a0a2c03d82c7074d03c60bc82a300ea401c07883a7871e085c3128d130c6a3ce2078c1790546221c03a80f117350e7e0bc82ef0fb201ec8038c7a80f700042e6828b0582123417c835f00f6145c0d984bf172d0e5619281bf0be90e361c6809d0a821d844dc438d813a15040098761198d0de619582e086e70a8c0ae430f9c6e0f42021c043061e3ff21b6c7cb06fd0c1e018821d002200c47b642f38336031a16bc3851e650b4620782d0855b178c2424297971e005453d4295958200545f3427385e6086a117cd6909ce3742041c0830e9633fa07ec015152501462588ab28063014401280fd079a2c2c117833106e600c414a422f81fa014413980fd045e0a5a146c6e506fd09ce093908284e31adc35a8e40845f014407e8097079a14f41ba86f9004a0b5a0b9c17319be338410b8cc681fb014401280fd013a142a07ec307013a014401287790b820c1c1468541013a08bc1bc863d055a0db41498b01026a07bc1bd837101fa317c35b8c6281fb18f41bd839505260e7c02880fd07220e4c7e880250ef2081c13990810a52101c138829484e742441d18272855b0c1c04e8051004a1de42e0830706da0274028802501fa1de4156876307190db62a0809d060e18f41ca849907220144321909106da16b21c6cb5b16da0e2c5aa42ad8a820274183828d045e0de431e839509322c0409a839100a20e4c7e881ef06f600941b880fd0ef20ab48408529080e245c14a84e104e309c41d3838d002a00344c386b713050e361c6800f149e1adc528438d92ae251449f8951071a254a1d3cd3d03a202e2156c2ad212209d41d1836d0616390c2d68489040e09ce1398015001a1b021cac051004a01642948f0086f302740288025060e0dde3bc837e84e709cc0078a4f0f7229421acc01915090ca620a822b1ddd0c1e0288025013a0b5e1308df91cd509a633c82691caa0e3c60f42b38dc22862139c9530f72253a03bc025038201dc84d425b8b86130a11ec9d3001e2e8a11dcba9046f003c4ec422f895214ac028802505660e520ecc3a51a31069e4228d6882c32ee400789e8829f1c6c4d34131939a04460078b9c81c70bb410d40c189d20a4a02cc025034d014611b80510a820274146822f026201641e680290181016602c811100a20a341a2405980a210cc02c8f2c8183038c48480c1161608f420d837882630144146809d046e12b41e58f1516163ec420d8329047504460888051051a093a088c05102220a3423984df029e014414682c282231d1402840e380a2038c12d8029012e0f342548f591e92100c098410b84563832073c0e70c3a368435f8da681cf368c35f8da881c710cc025862d02150166028804b0136076421983bb078a0c1c43c845d1592127c697837680a301444b3823700a20d8416b80e700b21d5c2a083711602038c31e8c6303de3194088837b026a317c61589991c3605e436a8ddf0ad1016616b805100b209cc071c23702c2038a02cc2d70aba044402c823705ae04d40288371013a150431e837b160207bc14983a680b308dc16b809d0a8218f4580813506f607bc1b8805106b2016472183a78cf239541cf82071c590e7e69a86b71a650c9e8078abe85ff27940078bb485af0144167c3a5059727d40078bc48527138c7ff42378ee6014411b828d045108de3b98237051b40d417f84611e590446088848a84e7285c0078be884b709cc17f9035012e096c24d89090b7e0dd212dc029012e01547ac82d701c908de0288f70845f150475386550866242409942198866012c210417d837a08ac72041398dae04e20a7c1bd0ced037683284ce810f004450c405d9f56336a028c08700ba0b1406e80e70eda1d7c0a780e30b8204d42448207064638b40df86290c4a17bc70c86f300de1ddc3ba802f00a2255a0a7c921058a0174043837101ba027407385410c7a0d640b08b01026a))) (q (q (ReplayFast.packedGroup 6 0x1f2c14b423f81320e5c015823e838712c410581c304910a861cb83c707960f3467e8ccb06a2080c150822b0d1a3b1c67d43cd812a00ac25886f706621a347e48477015f0cc405743cb8056306412e8cfd199633ec1a882030456170c8208ec70366092460d43c7805613fa1e2c4eb0a7e1d721d5c40f014b08ac79c86390c1238dc05280e084730eac752418f813208fa017c37f001e1d9c68586a3031e0c8c0de83fb005e08e2061c1d501850f0626b84e319a10efe0078d0b021e2e4a1ddccf70e9a32f21c7c001071d0ee626d89c4875719fc20b86ee874f0074673439f8d02189a1cbc00107550e565c3838519710e3e1c6802b07550e363b9837f0ae20eaa1bcc4150e110d7e186903c856b0f1c15a903886b71384740413b82760dec32740a5814a3a921a9c00b008212120e5c5c3082a072a195ced71a4e3cb2189c20b01920bf670183a304d10b9e2408e3a817f425c013820b0a063a9c06480bf01af0efc06b42859e3e0a1216cc1fb07fd0b1e13286b88583098c0248dfa800300043b942b5856a164214fc3c7025d0a2e3448e0284d3089420c422d878e125210bcc19195e3e6c0fc41f582360e8c06441d789561a4a0e5c22b08fd05fe3e98350824f082c093817f0d7904861d88f62806700cc1404001800204843478cca824304842718ec8836b008c1bb4121800208a2019c03300dd03de1d8822c8137003c5ca4037872e0e6477b832b08563a4a000c0f70002026c090853b095e083401b8e3f0aee375c2c785fb02d3000c07c403781e2000413d84e3006d044e78b8e3d053a407204dc00104f6132402b803706fe02a478b82b50135000607b82c504f60004090811306fe3c5c71e829d06f605a20b6c35b173505a610e865b07f500d620980350d4d048607b837f1e2e38f414e837b043a38140344113894e161c793858b03f1026e0218495085a132c25c406b864a0f0201bc0f700d600dc67c809a81df00141a5904e8137341c5c884ef1c7e1d1c1f3403780d600dc07b8113013603bc04a816902420ebc2e18119036905a66668b911a0231dc7d48f4504560edc32f86e7002a0a142038a7d062e3ba204dc59b09da026c0b4816d075e01242e1850d02322bfa0b6c43918dd05a60248ccd0a1a2c5a089ccff199e31e41d785c3023103be13480ef075e170c08c8b6f18f641e47b18aff18fa008c3bc82e681df340463b8f4b1ff2177458b85f300461de4212406b806e03dc077806b0226000c60c4113895e05a41d4815480d7345c6828b9900d635fc1ec406b89de2e64035830303ea3c647b28d1480d73434688852709de2e6466a8c7f150206c408281a10226202c0eb83530a5a072c391880705f2145c402806b163903be01b80f70b3603bc29d85d7095e08340b480031e2605bc0b68dd709da06cc0b8857f042e33fc6678c79183e065c31a846a842f085c09086770369085e6668d0118ee149c0cb84bd0d3e18c20b4c20d0a7603e611981ec81df166c63f8d0519aa2e64209822b01de3444276809b0092143458e40ef9e8a38d4304837b1c7638f4540403781ee02642648037042e05a46878d070d22272a01bc099009614ec2eb84af041a03bc2f380370aa607e481682791c7a0b6407c41699246012c04c80f7053e14d40b48ef5058e101c18b828b05460a0432e86f30b8614742929022851727042e183af166a1b2c4c782250fd505a607b804b01320a7c13482e70802173c78b824b004e0a74160828b1e420d7c77480eb039a101c0cc81c502d207ec17e83130cc20ee45c843139842057457642fd834a2572173c53505ce0a8c6f6904d1d2a18d42bc8d01076e14043ec8c1d036605c47dd42e793820ebc3cd855507dd0a7e14f82bda0460744243429f892e112471b869f057a0a7c4ba42bd8546413468084451a050a7e4e38f03138109a666683af1db6197c73389b8842f34345cc8015150235fc1258d11163a0dcc4e440f780f60dfa000c0f7039200020f9c37b025907262718cca83170e4401c40f7800203dc2718cb681ef01d402b409b86023bd45c1843b1e0e09e202bc4df09c6335a000cd0b0002015c6748cf70136332c07b8cdb053e01fc8268cfb0a761d8207bc1b90cb233dc1b080f70542043c2358cfd0c6a065a07bc1b901ee14fc3b040f78cb219dc67e409b999633dc4df82a3071e0e543148b150cbe37c47338e9d19f60e8c04d8c1a80af342c03a805701ee31e4687810b199d03de02b8d0b00ea03dc6398cf30216332207bc0571a16062c07b41b598f61414601418b80ea062c3a689ca831737b4177863502f23ce44d240f79a16015c07b800082e70054541412191f6141466840f781ee012403a826318de335c4dc841305460ee46fe8c1481ef2c3c1ca89b880af342c000805719da3e2466789c30132048458c81b90cf239540ac81fb091e07b429d8d0d04d21b9407b412180ea343c19281b90cf21874284853b1a19015e02b8cc90cf239541c789bc80af05cc02b82bd07ca062c77e8f3502420bbc1d181fb02f21af44c7418b8372062c4dd82a3071e17d40da8629062e197c74e8c17039211520b9c057013201d40b987610a7607cc5888465163907ce19285c519ce3fe467241b585461c320b9ccc70bb62c3a02bc05701e2026403a817313961d8429d85351392271c1d7831282e706e402582a3071e) (ReplayFast.packedGroup 6 0x45e03f822b03963e2a081c07f0d29028e01f811709be028c0f483031c7a03441bd81f308263a9433f84f70c6a040c64889271abd07ce1a38c0883d3028c0b9c457072d028e01f834b022e137c01180a31c7a3c5c14e80d102e5040e002822b0be6040c070417386f6196c1b2879f1d55028e26f83970ea202640b984130456194c0e580a3095e08340b781b30baa065a0b9c09902e6141400b8a6e82e7025404c801714ad045e1cb80f1007e05cc78b829d1c7a0dec04a865b022d05ce01f834b0c7e0e5c04a81e90a0a05cc53041e9802e2b4a0e5c19d0cc506e603f824682e70054387412d82e2110208dcd8d1b2e242c6d640c1988e19c462740b3800233aa04dc4e1052500fe01f809b01662e4413d80170e7d026e01f84b10046097404d83510166030480a8bb48183008c60c84b101822acc5f48beb0b86104c82082a1036609245b040b38036009204dc3c7007f034401f8f7b007e026c2148cc88137092c01f83970236026c1a882ab045602cc3738bdc816708ac059812d04560b5c373816d95761cac6c5412d8dce36da04dc11b049600fc52d8397024e026c5ee8bd3087a2d7a04dca5b025a103c04d88f702cb003c506409b85ae3114395809a825b36dc6298927070a360439580171561046e01f839701e3006c5ef403f807e03460118c18807f03c42f8824b01a203c41a880011eea0d0401f810f863a072a078c0d1049603c4000835107c63e4c13685f681e3092c0688001018203c41a884110e1103c632c83090872021a06ec2a31d2903566e68efd1b29034602380230016097c3b940b3833614ca052c6d90d51028e65a8ad11af62fec6e981050336104c822409b802e2972041c3b11c5616ac34086fc810312ac393406981ba134202ec01b17b9015e2c782b7048901467e28ed6805f07340ea846e804b00940188396804b1dcc04d805700a20e5c0178025197e33d40348082804b03c41cb802f013600940288d0b00ba01a41bf87670102043c1df89c281030c8c0dc853f050e15842f78407082201c41a8811b04623e42034c2b10c221c0c2a3405d80ae08a2017c0f1043a017404d802500ae0e5c1148d0b03720204034876707f6186c1d9812d040e0d4406a802f014625d2040c1b9056201a41fd81f301e5017610e80f10136009402b80510a7e0e5c1148d0b012a029c068876706a20a1c70c9010804b0e5c02e809b00a2009429f80811a160dfc3bc810f1245020615887310c2202cc2a3857303f207a202ec21d02ca026c1cb805d095202045c48cb7199e33544dc8c1502f21a2a040c05101020c441bf408180ba0e5c254802504c239fc1bf83510ef2026c02b805102da10441df83b880bb05941cb80250136015c028853f0db60f04052805d010232dc6678cd5051e26e2040c057072e0984028809b004a059429f86db014a39fc1a8805d078201a4685837f008202040b6416582ca0e5a0b6c3bb137d0596012809506ed026e02b8051072e1a3404d821d0d1a14fc25886db212e00ac02e816d06a20f040b2822908221d9c08e85b282db00ac04c836c8137026c666805719ea01441cb84b10a7e1b6c680802b01b6341204dc0510a7e0e5c25886db0056015c14b83510d1a01a4078822908223f1c04d83b882cb2acc66540a585621cc412283f707b5017660d8c23182a3f1c610405780a201d402b8e85072e0144277853f0bd9015e1cb805109920d2403a838f07ad014610e80f10ee605cc028805d072e08e402b82c506a2080c0b6822b07da029456c4057872e014402e8173047206e40b6805715b22dbc20981650b0a2d5c1ea8b9880af05b41cb805100ba05cc11c80570002029400a800f047e0a34001838d137d0a3629d8640847f08fc10183d0847f01a411f83cd005215c41e58a62814b2bfc20980a4847333146368b0d0456104c0de901f02ca330c1ea8c1282e703c4028805d00ae05b46858173047e0264034853b0c821d9a0b9c39701a30fec351837e80bb014402b839705a2017407882c504060d4401280d107f205cc25688f50bba3ce474241738456042c661839504710346162820306a20094068816d054205cc25688f50bba3ce4685417386a20a341e940d1804a03440b984ad07aa23d460985dd1e7105ce11581730b0a0a361d58b9882e72e1c6098cc3012a1b9437782e714e503465cd8c25012a1b940b9405d85a2014402b80f1072e000414680d100ba00941c640d1814e0e9c1ec80d100f232f4085835080f3009403c43d987a608fc03443d3998631b41b3c41305410a361cb828d06ce0f54671436786ce0fe41e683f9012a2d9c1ec810b07a50f66209853087a72dbc7718c7086cf33141ca836518d90a361cb8025051a03441ea8c1b00f30cc40248078851b0e5c1d38367079a025414643d186a2161467d43cd9806308c1e5c4130b090d9e661836718d90e9e0128b9b19fa15c40b942d1872e096e01284fe847f0ecc12d405180ae0e5c11f83cb00a200ac60c81c305a2335c5878cd5182a0c8c1d98b4085a300ac60c80690132070c01584b105a20ecc1d386e303f6406a1d3cb9b06da0e9a168caed184a06f416843cb847e015c1cb829700a30d440158050854308ac7634297878e0e5a11fc397054208fc1c78b1519fa332c1a88203037a08ac0b2901f18360f5467d423f872e026411f805d0056)) (q (ReplayFast.packedGroup 6 0x13846b184dd1b9505d616284e9034d05be008801b1eee1cd44b8416d863e16d473a8e0a82d73d4473a870882af0a8c6c84141864a0a1208dc2a3098102a6151817b0fb1010e05484711c7a010c1da40f181aa2822071c1710e9103560ce80c681a300ac25883fe818b001441f8303088e0b92060c4b1000a13bc81a82d3065e0ef42338c6a81672ae40068a0a811b066c0ce8a5e80ef003c4a54059806203c201fc00f17e1001e0038772806f022c02d4007800e06d400284b1212e026403b402f97aa003c5024007800e3ddc0594007807e0e5c01b802f001201fc02c8e8f03ae001c1378c911a8a357c1d9834b1aaa01767438fca800f01fc003857b17ba362c271834b1b6e10444948dc5018a0c4420f822515760ba42314007813201741d9808d06960d442718007092e38dc3618db117a607c46da400789c63a5c003408d80fe2f0c6c284e303e21a5c493405d80fe02546048c4509c63bb41a58e191c6e065c1354059806e0e5c21480d1072e00dc02c805c80cf104426d4059806e138c017807f013202541cb803f004615741ee808d092e38dc33483b31bd20dac1bd840700ce0d4402c86c31b6636040ce81f880cf00142778a7f1de20ba429680c100ce361c0ce821a80cf1d3c0d890531142004403340c197ae36143a780151569023601b84e3005e01fc04c8397007e12ac71f83510552125c70c8e370022065c50140599b7a3f1c6d8402f806e0e5c02c8429007e00bc27580231832092c04680c101aa005c00f816c81ab138c1d984971c6e0dac20382a706a2104400b8db51562160c3958544818314fc6298c591f96005c71b8a5d0b5e1cac1188c4512020d42046c0170181016601b8397085200dc271802318320e5c01f824b0102125c0468e3706a2005c06080591ef21b0c1d980e302d90306053801f00221bfa046c03f006e008c60c824b0fa601641cb84e3092e38dc0118c1900ba008c1d9818c80b3314c62d808d18ad00de0608099012a0e5c01b80d502360d440f98058823703bc1aa40d5806e030404c8095072e03541a88e4300b301fc02c84971c6e38640818197186d035601f84ef00fe00140f482511f0a020a02cc2510e16351a01bc0c1072e00dc01f80091d1e01fc04c809502360d4406a84e30282016462741418f320fa206ac09906a200240eb8e8f012a050410380d48283138c67c411b80fe03bc12684eb000a11f4776405989c606043cf40378102030403f8099072e00fc01b805906a2390c08d80110bbe093208dc0950046050408d820d02de06cc3c881030d3a31820a0c4af0237040c34e8c6480b3002400284ef205601640418156806f026404a83af006e0d44721879b092e0dec71b816b092e38dc6f6866d089224140818279032e0ba462f820318c100de1d78095000a00fc2778e3f006e138c041879b07120ebc3cd86a9092e0dec6f98e3701e60dac14e811a806f13bc03f8005006e3e140418174806f15740028f21006e3e3407940c1872e0504060802318323e4a060c141007e05fc1cb80c10496007c00b8011032607ac39589930e6a2a620f5c4e11a8d064e1d784eb092e064c71b866506a1064e1d78081092e197c71b86c31aca399c4f240c1828200fc0bf802f072e092c0f984971c6e03020bfc0231832050401f824b1c86064c6b584970e16386462086fb02fd064e01f83970282092c7218023075e125c71b801f002e0dac203821d06a21b0c6a3872b153103061d787d306a21b0c3cf80c11ad105060118c19072e00fc0a0824b032607ac103c4e9202507ae0118c190102064c0f583c506a2035624b865f1c3238dc10383b11d3a3a347d9829d06f603cc06a42078df631920f5c0231832425c24e8017002237f402089548327138c01184971c6e0ebc826879f06d60a741bd840701e608741a8816b8d860fa2017c4eb0102008c60c853f000e422c2ab81dd005e04920a0c02318320e5c01f824b1c86082400f8017040e067429f86790396187c2ee8225032607ac0d981ef028205c4113816a843b39fc25082a68413006c008872d12fd016626e8058840f2b443958da6840706741e741f98e7209e20abc01b02ad07ce00d84e1176907a6277874f0ea106e60008cc8832f3d042088e4883030dec003838882070ec424b879b0cbe040a08dc92f080e0c5c7494117879e241c27a410f863a1b7a071cdc31b7e067407140c1870e2ed2051c4d709c62eea043c4d713d501662718d7a807f00fc02c8eb7043900fe02c830700b217c402c80b3010e00fc04c835106823b2c01180a3095e08340b781b3032e18e470c86e91ee9028e00d8fbd021e2fca043c0590be200fc02c834b01660d0404386510685021e01f805901321b2405940598ee600fc0518059010e00940c08f70810f00fc051808700b312c402c83310dee02bc584820907ea1d52051c03f00fe045c154803f0146045c011807f013202541cb8351018212bc106816f0366091c08d83b10eca19fc31a81970ee1046e03f825103723ee2060c09b00fe046c38080c10eca19f46f983e91d9a0e820dcc1970c7238dc3678ff2822f045c0c080a31ee20e5a08bc03f0146021e043809901361a741a84087810e33f2081c37b170a03ca051c03f072e01fc05181b90b12121404c809509be040c209811706420c5c59a84f2822f01fc08b893704a1) (ReplayFast.packedGroup 6 0x134c0d4830d011e018a05fc541013a18f41bd80311b9e06046ae80bf0d6e35620c0cdcf0c7a0dec0e3800f0401047e0fe8031013a063c58081ef0a8218f41bd807b01d63ec483782030302003c5dc8bbf023e2d6a101c9ed13de27a45a586b6840327b44f889eb1cae11220fec0eb006206340c78201019a03ac0fe42018a82027431e8391198206a40a38563061a1b3422c41fd8a82027403d8dcf00fa071c00789e51d0225820e3cbb502da2b720c7c0eb058504be27186a080830e9402040519dfe0142020c2bb178500de02081a9006d03ae0d4818f028d022e5a986b716a100b6018861301d600b42b683c9025d01f62a0809d0c7a0e4466080410352022c0a3805b01d6071c2b6812f1fce11d403e41f9819a373c0cf41f5967e15320f9c5b91e9e189a0f8cacb002a2fd20d3c1a105e207f207bc31d01ee3a0456e869d034d07ae7cb84a283d302d403f8d7483af2ddc00a8a6883972b840ff8bd8825304345f540bb84ba02bc12f86b9025202ec7e785ba8387003c0068a4c836b0d2c18083fd04f20e6c2e48491066e0cf484941b1881e0da20d3cb5b0d722dca0cdc94d002a26020c8cbb7001e279a0c7c17105dd05be13285390c1501ce0098948807308b401c406182de0184200832100e6394a0bec2910cbe38642d1417789c205da0bac29d02b905be1908e531cb63c3a09dc045024d04ae54b800d13c5033e2ee8e55019d049e2778e2082470bc43ef411d835641b2086c291063a197c70c878b059904067408b3281eb2a9400689f080e311dc03840d98e0e18dc35d817101af05240a381ef03320a6202bc4a700ad0326018855a818b00c419540938126049a061c175045d02463a780c4811b001c65f40898122005a003c007002d01c6199859c80df139409d406b89ca05b2029c497076e124a021c4e50815007e2078928802f00943b380170086014c00f80d900d601c406183a309c601ba038c06b0086007c4908053002e01c410682fd1fe501c60468541013a05ac6328ff918cd01be0de8325025636ec32e82f50c6a1bcc037807104b2148c1a6846d04ae048c0cd861900220222046c09d00620402035c043002e014c00f8921011a01ac04d80c3074616d408640c38416380c79680f50191023621985031e5a425c1d18dbb0cbe047200fc0170086007c1068ff31c060e8c112841901ad01ae0298436803f010c7538053002e035c046835101860c4c00f806b003605f2061c017011a035c02180530186007c2a0809d003605bc0bec35b16c1023606b804300a6005c3a28ea70626007c0468c0f1ff23042046c08d00d731440358c4e811b138c2a0807b00b2023410a40d78086014c75380d682df05ac62340d7813a035c21b411d9db6310a029c04300a63fcc1d18431002e08341348e0280a7005c08e83b700a504762188141002d040602584331e5a0cac1d18fe704d20402086c76f1ad90166276830104f240841ae8594802f007c021811d02fa05bc02c810d002d05f608e8017008600440be803113c505f61ab8058823b010c4908ea7002e04740be81bd0022138c14580310416265a0bec09d0062035c61a411d92420d4408e818f09c605f20c7c031031b278c0c0c00f176505f619181bd0b663acc1004017803e005a05fc0310e8630d200bc0170086027401880bf18a6425c10580d11aa902fe021809d006205f405f8c45212e082c06840bf808600c403d80bf05e6297205fc09d017d05f604e8031017e30d206bc20b0192035c6444017808600c400b817d1b02085c6db417d808600c4487807b08ad05be0188d45042e357a00bc04302de00c47bc855d014e0274018801708660864025832b194e13b41708fe70a4204046a28d87044a072a00bc0311d4e005c00889ad023a05f40c0822b0b8608cc42f41818062363403d8abc82fb00c46a2807b152d05be01887451ef105a64b4800f15c9010e00f804281ab08940c840d1893607b41128b028087010c7b440b7854a2ab205ac4e309be354a021c0b51eee1d9c06880431ee2175c0b74043857a034405b87af041a175c29d801102fa03540c0852f1832010c0b441818bae05f419281bd0b5602944ce8527133d0356008801701aa25420bec9f10e5e264a068c01100360342078c9ef0e4a2792068c97913120ebc0a040c389c606f419287ef044a08040fa8418816f097c26a902a816b006c05a8bc300362f5400d8ae10036115c05b8bb317a606f41918fcb1f9a199c2f78411018e0ba40378fef06a102de008845712ca278c2e580f0816b02d42f08eb7005602dc0618181092e006c1f4830f17a1030e0c7801b06aa1a540be8bd0816f12c471f81810056098400d8bc515660d4404c82ac816b1d9c7bb802b0d1a12c4008801b002e070c06881fb016a00ac34680c3016e026c0d3818d13461c844cc41a7942e1c84515418d805612c41d9849705660c3c559895706a23edc3e540b78ae2063c8118957127a255449f818d1c4902d629f86db002e004405881a71c86006c4bc80b7016a37b44cc8edd133d02de50b8a230bca289a05ac3b31c561e6c3db8e610d0202dc05a836b023a088c22183510bfe02643e58581129d069e26485710752253c49e8955127e0d3c4a9413b863e04ea0cec64517b5064e0c98a9f09b22a920c9c4e709ba2b4a0c6c4d70899060627181ea82ff)))) (q (q (ReplayFast.packedGroup 6 0xe402884231c7240a2038c1c3033501b6007800d0186292a030cdb5070e2f4a01ac97f002a252a00fcfb1006a0b0c016806102c2007a030c035003e018415e81ea80c300d40f5802d006a01b400f8061177a2f045d98bbb01b201c456e4061813e018408f409f806a03ea030c061006a0e1c08080b7153d01b601a809f01f600d404f8061070e01b204fc63f00c200d400f8263177a2f045dd80d902062b740c08b5a80db2c040f7801500d901e672981d31e49018609b80359f62007c05f8079005a00d40f4819e806b0e9400f8035017e2d9c03c80b5038d00d600f80f5017e01e4030809f013201fc5e18fbf16ea2f4401a897a813f0e9405f801f01ea01842718079008a098c04f8bc3036e2b7c6ff8b5d01aa127c0414061874a01e4271847300c2003c4fe89f3015e0e1c7b183b10f3e07bc4ca8f2713fd02be4fe81ed13f501e6016816080e3098c05d825d08be01e403880ae83db0e1c78e40bf817e1c620acc97d001a292206ac6a90cf2377c2ee81590ed607ec0cc80d503d9075e7288598838f06dc12740f59f6203d20c0c0491bf903d600f80f5005a2f1c0b0c0451c7a0c0c78b8657076903d601681f1017f139c0cf401f9c3a03d421f8fb11c3a007c0168d4f017e05847998bc082c3007407ace1d003e354c7d8802d1a92353c7998d46817f007c05f802d1fd6007c00e80bf805a27da00fcfb11c3a0bfc00f8157005a387405f80cd1b9e051407a8bbd178225e45dc8bbb081e16e4313836f0d561a7435d81fb044a3d540f681e50a7607bc75c8bbe81eb05842e340bf82ae387405f80f502c31394207800f00df24a44f6401f82ae38740378a5b1766358400f8d5c82af387409b414585620cd423841298e9a2f8a04dca03001e2f4a037cfb1028a04a404d80cd00de35b45da8d691ace0e1c080cf1d03de2c02037c129028a026c0668dcf00de03de12f80f680df04a40a2809b019a373c12f81571bfe0404207806f12522cba0abc1450252026c0668dcf001e04864f68121132505160948137805a279c0168133801e2eda094c1f90137026c07fc4fd002a02fa07dc0151541030e34e8a3e81370434061809b1495030e0868077802a01da05bc015001a261204dc00d12fd014604c80ff01f6011c099404b8b9218ac13c40399a5e360c13c402d805a00e4025809d0a8208c40a284351da210bc69780b6809700e404e854100a218f41c9809b0866012c09b8f2d04ea188c170409b80a23ec40618039025206042a0809d0c7a026c58081ef06f604740b081570d6e1b720c0c541013a18f41c981ab01720c2c14f84588253030c0288b0103de150404e863d06f63ec40948d691ada3c746b3406d80da2a82094c12902af2ef400789ec825319ec0f9905c8187026c0cf40b7808e02f2059c0b3002a02da059c15714a1023e17884491bda3854482863508b501b65528f1d153d00e6016808f1f6200c4059802d00a2030c3a2808f160207bc2a0809d0c7a0dec018806d023a00e40c0801517662f4c274812883032a5c55884e9021501b6016808f006205f45d98a4900da2f620bec015001e2522061c08f005a00c40eb808f005a030a094cbd70d6e2f72085cab50d6e2aea061c031018600545d9810b17bd030e54b810b1579023e016808f0252030c3a2808f0cb202740be412994ce00545b940c3811e014458081ef0a82027431e837b1f6200b40c081930252030c0c7c09d0a821d820c0c08f013a15040b5865882532e0400a8a708187326c78e8c94816f00344c3408f80a2023c2a08031029a02dc36d811d096600e62a0809d0c7a0e441c981ab206617641858038816f00b4028808f0e8a02dc06180eb1769030e04e802d016e030c3a2812900da0c9a094c02d016e03aa061c745148a05f452540b7802a00b43a280c3016e2a62061c02d0e8a02740be8076811f3ec401680c30352030c0288fb1011e064c0168181177a29440948bf88303030c7d8802d0301030e028808f032600b406181c7178229545fe81a1013a15040c783f0838f00b408f4193a066408a061c54100a2027431e837b160207bc78e80c3177602742a08f390c66377c227818f83f603e2061c541013a18f41bd8b0103de00b400a8193031d023e7d8802d011e06a40168fb1011e0a5406181fd0402071c5de420180a200b40478fb1052a00540868aa083fb3ec40fe8015177a0ca45fc41fd882a00b47d88aa1159e08ac6f684fb1c29071e6f686490c6a0ba42f98199017104a61158e22811f023c028802d038e07f400a8129178107f656689571586185455241c7838e0de40858bb4838f00b40288b0103de150404e863d06f60054225807704ce04f420a80150cf211243248e0b038e1abc18c82f70a9d071e2ee800f0be625120c7c0150892003c3578d9912a1023e0168fb1023a023c0c781a997fe005456a418f83022ef45288bf906522f9a0c0c01502af003c4a9408f805a0474047811f17d62f040868050823f0054389895681d7043405fc3ad12f102de007810d1289023e3bd8051160207bc2a0809d0c7a0dec24b84491c321abc2a785b90dd2284c0078be480fb055c4fa4063816e251a028ce6b005b0534028818f0a82027431e8391198201f40d4814703a600b2028c18f160201440f78541013a18f41c8807b198203ac7d880cd023e029c372906f017e) (q (ReplayFast.packedGroup 6 0xd6c3e640858062036c0ff88808023004404241958022144a085c0110215023e008808e832700442da416d802205b2052c0110149062e00883828107004404141818022065a0bfc0110d3904e6008813882f30044138416980221ada0b1c0110f71055e0088f3482ab0044323414d80220df20a1c011090504ee0088362826f00444944133802238d2097c0110f3504ae0088e14825300447154121802237b2081c0110b4d0376008851c81b300440ca40d39756003c4ed40598a820162065c011020502c606c86ec814f004449340298a822c04014863c8113004435240698022078a029c0171602004400b81f700d2029c06980b112be04441ee80dd12d22b945a680530196125c1db8089030a1c743c7865f007a0a0a088c1f70222055206ec0dd012d014e4b48b4900a62d32084cdb903ee0552029c01100a503760088e2b0d023e7408186d115bd01a600b810901ba3ec4034801681bb0424058895f002e048401380951b72028c04b8169002238ac340838100220ebc781895901ba2b9a090c0110162257c00b8af712b62bf41d78121029206143488af8824300440904109802202c44af8017041a082c57b8afd075e0424090c1f7012e3d8c56b41098022083410581fb002e05240c2864d0a2902c600b868d1f62025c1278011002e00ac13b855101620a740b881090701047e51d86050de1045e0f3815f1c7d04461068cb2821b00443d180de82130df44b540e384ee038c2a8410180221aa207dc0110f3d03de0088cf881eb004422440e98022125a06cc0110d59022e04580d900ea005a05fc09d02d5022e06c808b002e02fc028c4ab030a0142045c0d9002e2c8c2f48017049e2c040f7809d0a8218f41bd80bf012e00c4045801103e9022e0088017049e2c0404e85410c7a0dec0f78031017e025c009808b1e3a112407a80e9053a2d3c13a900705d22d142fe840c81eb004400b824f160202742a0863d06f607bc01880bf012e004c0458f1d08921aa46f980e9169e064c2fe828081d31abc70d8380817f02fc06cc06d0f9902fe7d880168147082c59e40978fea2ba2043c011044a3af470181ef03f63ae42cf83ea80f3068408b404d812e0994005804d20e637d40a1903e809b24840264013802600c44af401380261a3c1274075841a3ec4034ccb302a9004e3a28966802313840348075002203d4009401180f201a4008800708d2005a03cc079014603a203cc08700d2135405f808700d201e471f8fb11cd6021c26a830107fa09d413c81b50512036205fc51f013a04246068fb11e8e0fcc0d582fb0a1d01a6051900c8023004403a84e30221004603a801100d102d605f8d1a8027004c05a40e989c603a207ac2bd010d028e0078074810f01d400780a280eb021c07d801d00ea1d2c27081c881d3137c5e0408781d2138c04340e981ea03a407b80070e8a03ee271900281ef039407440f589c2138c4f240f18a7a062c1ba40eb86b23462074c4e3139903960d5907280bf1d2c02f40d9873636bc19b82de81ab2a1400a8b9c819f264435c89a68193275c0068a8c8187030c0668943002a25da061c0cd001e0f0a05fc01d0e96332205ec13b0eb502ee0078990816f090468e4035834600d2057ca8b001a275204fc29d1d6101de09e801b098901be16e834880db1d2c034c01d0049017e00e800080b71d2c00e8396805307bc0144057808a0c0c0e9805e80ab01141818e3d1e2e0b6c81a839901ca3bdc81d875280730064558402d801a260a014c37b1e39007e0188160803b007400f80790059007e01482c300aa055c00e802d035e3c94014801f0a7e07540e980370bb2016c174800500720b3a02ac01d005a3c940b8801f02c607ec097403989d20d141278f411c320812016ce6b0053387400e80cd01fd007600e82c3003e00a401c801d805a067c7c2801d014500e609d80fe805b00b4051819e805b00a400f813b033e003c00a894509ba2542014cfb100720b0c01680290072015c721805500d235ac5da8d690c023552034c18d1c8603c400780f6805b00a401c80571c8600b45db8d631ade35cc6f684970cda197c00e8d4900aa355c7408ecd063a2ca461c8fa70dbe1b9454d4057805a00a401c801f0322129c721853f0586015c23882b100d2083c837857d075a04ac1d189790c1a01da034c2c300ae11c4158819120de0eb4095812112f10156254818900a3051c025c1d100d100a67d880288073390c0cf403585e2045a014c029006a00e40948bb4807300d40ce804b0072067c5b9869d0585012e014801f02c607ec01a819d0d421aa40bc8ddf089e2ee201ac00f005300e45a58029006a25fc4c2898712e61bac34e897a806b00a45a58039006a067c4f240358cf2125c71b80cf13da094c4d44029803e058c01481fb16961a840b88e7c805300e40148035001e06740368e6a806b00d45a580290072012c4d48979082201ba025c051019e0054342895304a624fa014c01f005200d40b181fb1c86003c1b78be28053007c016814d009600a4735404b8096003c735800d01d62922025d085009601464c28983034e24ea025ce6b002a04344a44039805a05fc01c819f026500e6016819f13cd00a611881630132098429f804b0072014422f82130b5e00a424c80c90676210402a82af057202f2028c0e9046214fc02580c903ae) (ReplayFast.packedGroup 6 0x5240b8800500fe026402e806100ce0dec079829d029a15ba033c02f008a029c01f4061910a04ba004c09d008600240034045800a000c021809d000e042404c87291d1100260ed8008800b001401fc09d0086001c04a803f03b637d43af403f813a001c004c0030306051c0e28166800b00fc04e8043000e017400284b10aa209dc0b8829d00c200240078067029a0114514853f0db61f64512404580c201141b3802e80cf027402180070012003c0178061076601740018dd5144202c40174009805e0184021803f000a09dc14e809d000e15440b884b100ba01140018dd50012019c1b38bf7018205fc5f14067829a0d9c3ec8bff0d262fe2030c00500c2010c04e8007007e000c084802f02fe2fa416d85c080c300bc0018043013a001c0848005007e15440b88277053a37540078a2302fe1f6450b80ef144d0016080805d007e00bc6f986b300ce0ecc03c80f7005e00fc0028083013a00fc017812f02fe03d4482808901de0182044c03f06f603cc14e827905d2027402180070006375400a8bd7125a2f62002c005024e04a40bf86811b6a1bb45e94079805e019c1d9805d00f202240b580b11b8d02260b58bde81072ae40588a4880f300bc07b803e80cf000c021809d000e0424033816517b9019e01f802f1d3a0a74079837b00f100fe021803f0006010c04e8007021200bc03f809500ce2d746278c4d071203ec09b8c450822104c25882cb1c7e3142033c0670006010c04e8007021200bc03f84f880cf00bc1d9807f024204a409786350d021d941b586c3080e020c0f081df00ce2f445e284ef0b6d020e022809d0086001c017807f02960524165819901b208940338bd10a7e045a033c00f1ee501160018043013a001c084802f00fe02540228d5118660ecc02e8d4f025d0116022809d0086001c0018109005e02547d880cb16b6310461f83af016101160418003008602740038dd5008a35646b282db01fd011604180450006010c04e800702123754658802f00ce357c5d983b3016204bc6ae837b0ab1019e0018043013a001c084855104ee05c414e8067029a1b72033c05d008609dc14e809d000e15440b880831ad203bc3ec905c80bb00fc02140458006010c04e80071baa025461d8c35186e154413b80ef02e20a743ec8c3c8087010c0368130808701b404c804316e204ec04a806d0132010c602804500ce00bc044805d047902260898c8480bb0264033806d0086321404a8c050e6a00ba021c06d012a0604021823d00ba050c05d40438122010c0c08045005e01b404a8089017902460218181008a00bc0368095082208f406580bc80870464022802f00da026404e80430826321c5d7809101f9010e08c804500da0274050804301de02440708baf020a2a4a070c181005e01b411580e11efe2ea452186b102b617aa070c02f00da0254082817d14b1010e03680950312038405d802f00da08f4021818081c30604036809501c102860c08045005e01b404a809d029e03bc050414f83020114017806d012a053c050c23d014203860a18c30814308ac05080e0831301b411e805d0301053e0c08119008a00bc03680950122062400a8baf029e2ea20c4ca59152608ac30186b08303019c03687a48233019c03681190f49053e0d0904482330114017806d013a06047bf83b100ba08f407784ef17522ebc209811908d6044c59a851b0c6a28bc0a7405d80da01747bf418180da025405d8181002a053a0c0c045005e044c0a1c02f07620114036823d0822050c36182e90cfa416413a414f808a00bc036809d00ba08f40778759151d01760d6802e808b019c017807f00da025404c8c83173e309c69283b100ba0114164413b802a2992050c4f70c0e19fc337818080cf019c036848880cf01b40a9806700da026416d823d01060d440668c8a810705fc017406780da054c041806d05b608f4033802e810701b404c814e805f01b404e802f13aa027475f402f813a000c0038109005e131c5f9402f805e020a01fc09d000e060c47e402f805e02745e3402f813a001c0018dd51f6200bc0508171007d028604e80070006051c0a4819903b604ec0b3403f807e286c0a68a1c807f027401f814d060900be001809d000e04246ea8cb1012a3ec414e80f304ee0dec75185c9206e02745b28095013a00bc1518a1d133626042c08169076e02843f24109960208340844083813a064202ec05d04790116022817d010613bc6964089876202220bec3b102d7104c0444159803a054a099c37b026502360468031197505460118016827704840d98635063504767da8bcc82070e5c02d86d28187007406140e382fa056205bc0f50d3e038a03cc3b1025d016602c8bad020600c45d0837101a601ac5ac809d005203a45d7865f0e8a1da418e823c80b300c45d0837101a6027405b8ba700b22ea40148baf0e8a248411e8197006e290c5ce82f100f101660188ba100b206ac11e897701720c7415182e90275040e5d480cd078502de77285390b4a129c04e863d023a0e4c0c4814703a231d424a80b71a3a109c278406b820608f40b58baf0a82025403587cd0e660f0a081c16b175e05445d68059175216e40908417173a170c7fc81030f9a0b1c1158b7082d705ac3a2823c82d7150404a816a833f0d6c11e41078932041a0cecc551a15066e2048016832f))) (q (q (ReplayFast.packedGroup 6 0x150404a837b006a042403d8037011600540618dbd03fe36c201cc013003200c40048b0103de0dc40468541012a0dec01a810900f600dc0458015018605a46e181ff1b6d00d606180310012004c04680370116150400c809506f62c040f78035007605a401c8dc28077005406180310012004c1b8803b1b8100de00c8013006e016201cc01503420024009854100322c040f7809506f600c4046803501ea1abc14c81691b9209540638745006e2cea01ac0310e810066036803100120064369805a803300c40048013021605ca00ac0c30062002400990551ab202d41b880311aba030c6ad808d1abe1604770810d0d3e05c425d829d002a33240bd9076802b1cec0a34013806a004c13280150122022a00ac06520ea005a009c035002a002406180310072022c04680131b0a361c6c58aa7034206f419f827d1b1a1d146c04013806200d40468015001200e404580c300322ad40608ab7157606f419f8abd0e8a004c558403b8342031a01cc0150012030c0188039007636146c38d8d154e11a412a8d808077002400c803100e500e601a826500fe000c01a808d002a0024018803d0072362c64e838b1b0100e600480310076105401c403d818600c401e803b04561b9c6e18abb1dde36da01dc0c3006200ea01ecd8b05aa327201dccab195a03e4534403580120384018806d0ad5005600480311a8a00c47ef401385da0afa004c541002a00d400b8009006200fc00981bd064a019c3a2809506720e4c02689211646061c7538115030639f40a381cf038a06640e88737109e22cc45888b510e6203c45787a9034a11ec25b846d044200f42288243007501363a28017004e0132033c035007e004c1928009074a03a405381410cbe0e8c140807900f900fe00a808d006a00241d280c3007e0dc4033403f806a00241d2803f0186019e04581bd064a039a01fc035001202541bd803f0116170401681bd1ff205e40d4403f802a00d400b800901860994045807b09e21294057815f1cf900d600a8035007e019c02cc08d0a820274132807f000602540e08059091a021c14d80c4810f060c7dd40598a8202541c980c301ca0c5201fc035002a019c01bc1071602060c0ee8124806b005413280911cd5005601a8153006e0024061803f006a005402c80870d0e00a411b40878a823bb432f859b01da1c240bb840705d2152c13a83a3013d00fe01a83a5002a150c00487cd064a06f40618eed02420504052865f0c6a0e8c1408259053a00fc695835b01e609d4796823d1fee16fa01fc1bb0342149c11e8d291e2e2a3201bc03518aa000201ac009003a04fc000401580da034c1b88152801300d4000801d01860054004808d1a41002604380350002005429c809507220dc400e800906b6057483c829d074609d43178575095e08f417c85be801300d40008087002a03a470c801d074a023400487cd00521a1c0768921021e00dc54240158186021c0748e19006a000400e801504ca02a401f8b311a4635ec048807f1546043c6b5403f802a00d40008087018602a400e803f1a422cb403f868f1acd00fe00a80350002021c05483a502421bcc07a869f01d2197c1b88527015600fc25d80d70b020c746b4807f012d00fe293829d054609d4174821b0332051c0b880df007d035e536827e8157149c07a86af0d3e03a470c801d00121f342c0810d097605c414e80d704ea1cf407640a981520c940aa89ee8153030c054832502aa27aa054c1210de603d434f832502ba41e429380dd053a157c13a84bd05d205c43d9821a810f00d40008015074a030c0438105164d021e0748265003a34640488a950186353470c810f00fe351a01ac015074a030c08883a5002a02ac08980f50d3e04f4085808d002e008c04380a9023200d43848aa3080e045a08cc46907c5045e2a0854b0b5a0e8c24c82d902c502a60618d7b023627aa043c0f50d5e030c0548d7b1afa160404383ef0d361b9a054c0a920ed044e08980c31af202a401f411381860dc4088cd4d01522782055c06d1e3500561d28d4b002a044405580008223030c6bb801d1a3e027403f8a9d0246359200ac3a51a962cac0618d7702ba0d6c14e8d651e2e2ee400a8a9c8217027400b410982162ae2046cc19195e04440a8405b80620d8402d808c81cb00c438240c381ca030c01883970e960672072c1090186005c033c15100cd030e08480e50185042608480e5013104260ac8099804a1d2c742801702a20262033c06706fd00ce19281bd006504164f083731a9903f619281210de605547c789fa805b379400a802c81f30684139409984ca0262078c031174200c42a440ef924a26da076c23d08d21a1a048c02301210386018806d1a49036603880cb0ebd034601880708017097c00540c18b1a2ada025c1850956012a001c00301d9028e00180a28053000c01440bd800603e205dc00301e102be00180d0814f000c0b640a180060b0204ec0030e5502660018352812b000c31e4091800637e2044c00316cd020e001825c80ff000c125407980063032033c0030ef1002e001800a80c3144420880ae80bb000c2004053803a08f2022c08b00a5010e00181e4807f27b41b889e08013002468c402f80360002004c37101a5001607b8bac8007026404e80030086001c6ea80050c1e0114017803f0766027402180070012) (ReplayFast.packedGroup 6 0x9400e800b001a1222002c003004a0074005800d000a1f340088f17053a003c0a381990349003e00581cd00ad00160048011001e004c00580251c7a3c5c1bd829d003a003432d8ff50009004e004800b004a0074006804f0142006c616400f8016003401280a1003a1d6c00480130015000601280010022002c006801d001e020c00b80d30916009c03780c90006007400687cd018e06640a5814703de05c40ca85a0804f0034245801d01a6020c34382bd024204a431a86bb0006007400687cd04b206640a5814700ae07bc0b880231a7e06546a140238006007400685b903423b547368a8c802f0074008800d002b0154244400f9f62002c00680530002004400e80d3001e09d413c884d053a0abc1bd8027002e00540048003001a00746a0839b010a0cdc7d28d3e802b000c00e800d01a6213413a829d04f20dec0138053004600a40a3819902fe031c00a8c8c8053007400680d304ea0a7413c837b004605c40e680b90fb2350a013c009003a003469d8d39004705a431d814c802f003400e868704f20dec7998052801f002c000801105d2002400e800d00a604ac00787cd04b60224030400f8006003402983230ccd0016004801d001a2e92000c00900160034000801d1d8a0074006800501ee2772002c01d001a003c002400d8012001c7d88009001a41d4003400d8012003400380270022087c00b80d1016600b401185c0804f00240098009000e1d7c0388ffb005a02cc01185c103060842011c009000e03dc05b80108027032c038400d8012001c09a820b00120044003907501b1002e1d28ec3002600a4001800b002e009c0178023001a27ec4ff89951f8e0ecc50082eb05e241d44a3400d801e00340194023805e009c00b800b0056008c00880450e02064a017c009178d009e0018009002e002c013802f1b36367406d8d9f011e41d4555402f9ff60cb400b80a3001600bc6d38dab179e0e7c00b81b104a636b43e98ca4805f028c08e800302521a041058027001600bc5e58fc717a2023c019d075148d00be0018f03070e00440b4813903de0894021400b801200bc00b800b1b1e36540948681178a00cc0518d93006a3c0c008403380122f146c78c47076602c47d88d928017002c008802b006d002e004827b005e005c131812102020bd46f9800b001a00cc022809100c62abc6f88aaa806700cc001400b800609ec00b89f9001603f4022403780ba39aa01ac009073a005c08f802b096236546c98d91178a0e1c2c08101025e05a447386b30a0e0ecc0f78565046a04b462340299d86004c2e98e6a802705647614003801206441618013002200ec00e800300521f340cf8013002200ec014801d0f9a035400e80cd1e2e05d469040298076004c00880cb02521a047d88017005200d2001c0650076097c01e803f000600e44d48979082204dc01b403f807600744e6403d8076003c00e825f173a02441d6403b802610c40dc40138862004c012403992c201fc4f240379f6227b2009c03704be00ac07f85710c2e00e40078012807327940bf89a8806f00740984035988230fc7818b5a804300240a2401b81d2197c52c84b91c7a101c09940118012004400381028023038c02080110136008400d402f9f62005c0284021813a063406681cb001e28240ff8964803700745d0801d0a9100467d8804100120584071400b801201b4005800701dd002e017806d00360084008802f0036002c5018a0d004612d47d88a0b0b2616040748e37006a024c4d6825312f900d60048a0d07ba265c1d986c30e2239fc4d6400b805e006c0058a171f62285407d838712fd002e0118011005e00d401b89b50126011c4d0800b02ae27fa01bc17f00d227fa01ac725005d0046004802f00da006c01a800713ba27440088009000e08f412f80cb02fe033a01ac02f00da006c01a802193ba08f44e88037139e00e40108735132100e600580470a32269a01bc9dd03163ec40694035805e006c01180351baa281a01ac023006a37545114035804600dc28c80350126082c6dc89b0806f008c6ea8a10806b008c33885190e6a00244c689a3078a267c06d8992805f0024036801b13aa28145078009143e002400380e90cbe3b344cd80298306426200dc3a500da006c03f89ce803701fc4e8800900fe275402482631bfa032c4c8401192ee00444e74019856202b200bc00900ea001a00ac25b0f99004e5da817f16e500260048017002a1504009801900be02fc11e401980da006400b8e03044a2c0c3e68745002e15040a981bf0179006600c807b03b100660618d210e8a1a1c00980eb06e2034c014802f1739005e00c809900260064000874b002600640008371002e034c00d8017001200d43438541006e0d7c04a80bb056a084a01bc0130032000400b8076806b004c00c8001002e0024061859b006a05bc278807b00ed00d601a8017042500d61b8801701a6004c00c80010037006c0354019802e0064018c01d091100668378008802f00240468016802b12ac00a4013802602340098009002f00640408016803300240c28fb10096051a00accb30335004e00980310169004e0c780f0801300c4004806d0f4a002401b808b011a15040098019012a0dec58081ef002a0dc40618031006a042403d803b007237040ff8db48077004c00c803100122c040f78371011a)) (q (ReplayFast.packedGroup 2 0x334000805303fe003a009c00b004a0034000868f00a5001600680308003004c0028001095a002c00c80208027002c0068025003a001400a80130016007c0024013804a0074005800d000a00041718687057a2c040f78025003a002c00680d302521aec00780230531003e012801d0016003411d4005800a) (ReplayFast.packedGroup 1 0x36800318aa0002001c0030012001a001c13d0003002c01280050006009400e800b001a004c00880890f9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26067 : (runProg 6 (evenMask 217) (s26067,get4 s26067 0) p26067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h74 h85 h88 h89 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26067 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5082,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1370,(R Z6847 u68 68),Z1370,Z1370⟩,⟨(R u112 Z2285 112),(R Z7292 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3434⟩,⟨⟨Z352,Z5375,Z352,Z352⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6957,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z7410,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3703⟩,⟨⟨Z670,(R Z6205 u74 74),Z670,Z670⟩,⟨Z1956,Z7069,Z1956,Z1956⟩,⟨(R Z2757 u50 50),Z7547,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3877⟩,⟨⟨(R Z1014 u24 24),(R (R Z6757 u68 68) u74 74),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2143,(R Z7199 u74 74),Z2143,Z2143⟩,⟨Z3054,Z7733,Z3054,Z3054⟩,Z4938⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5136 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1431 32),(R Z6871 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2329,Z7315,Z2329,Z2329⟩,Z3498⟩,⟨⟨(R u2 Z473 2),Z5495,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1822,(R Z6979 u85 85),Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z7447,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762⟩,⟨⟨Z742,Z6377,Z742,Z742⟩,⟨(R u55 Z1991 55),Z7098,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7573 u85 85),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z4752⟩,⟨⟨Z1105,(R Z6777 u68 68),Z1105,Z1105⟩,⟨(R Z2188 u74 74),(R Z7218 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3115,Z7757,Z3115,Z3115⟩,Z4967⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1533 32),(R Z6903 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2347,(R Z7341 u85 85),Z2347,Z2347⟩,Z3533⟩,⟨⟨Z560,(R Z5582 u126 126),Z560,Z560⟩,⟨(R Z1869 u68 68),Z7013,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7495,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3822⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6717 u68 68),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2030,Z7142,Z2030,Z2030⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7621,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z4864⟩,⟨⟨(R u88 Z1180 88),(R Z6799 u68 68),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2223,(R (R Z7237 u74 74) u85 85),Z2223,Z2223⟩,⟨Z3184,Z7788,Z3184,Z3184⟩,Z4996⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5268,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6931,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),Z7372,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3651⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z5841 u126 126),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1919,(R Z7044 u74 74),Z1919,Z1919⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7526,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3855⟩,⟨⟨Z972,(R (R Z6736 u68 68) u85 85),Z972,Z972⟩,⟨Z2083,(R Z7180 u74 74),Z2083,Z2083⟩,⟨Z3006,(R Z7659 u85 85),Z3006,Z3006⟩,Z4917⟩,⟨⟨(R u89 Z1290 89),(R (R Z6819 u68 68) u85 85),(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2241,(R Z7265 u74 74),Z2241,Z2241⟩,Z3333,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1381 u25 25),(R Z6851 u68 68),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2300,Z7298,Z2300,Z2300⟩,Z3447⟩,⟨⟨(R Z379 u24 24),Z5390,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1797,Z6962,Z1797,Z1797⟩,⟨(R u112 Z2472 112),Z7416,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3708⟩,⟨⟨Z692,Z6311,Z692,Z692⟩,⟨Z1960,Z7076,Z1960,Z1960⟩,⟨(R (R Z2781 u114 114) u126 126),Z7552,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,Z3881⟩,⟨⟨(R u88 Z1028 88),(R (R Z6762 u68 68) u74 74),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2156,(R (R Z7203 u74 74) u85 85),Z2156,Z2156⟩,⟨Z3078,Z7738,Z3078,Z3078⟩,Z4942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1480,(R Z6882 u68 68),Z1480,Z1480⟩,⟨Z2334,Z7323,Z2334,Z2334⟩,Z3505⟩,⟨⟨Z518,Z5547,Z518,Z518⟩,⟨Z1840,Z6993,Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z7454,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨Z768,Z6411,Z768,Z768⟩,⟨Z2004,(R Z7111 u85 85),Z2004,Z2004⟩,⟨(R u55 Z2843 55),Z7591,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z4764⟩,⟨⟨(R u88 Z1133 88),(R (R Z6781 u68 68) u85 85),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2198,(R Z7222 u74 74),Z2198,Z2198⟩,⟨(R Z3130 u57 57),Z7762,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4971⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5206 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1574 32),(R Z6908 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z7355,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3589⟩,⟨⟨Z564,Z5687,Z564,Z564⟩,⟨Z1885,Z7019,Z1885,Z1885⟩,⟨Z2671,(R Z7503 u85 85),Z2671,Z2671⟩,Z3827⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6722 u68 68),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2047 48),Z7152,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7645 u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,(R Z4887 u126 126)⟩,⟨⟨(R u96 (R u88 Z1235 88) 96),(R Z6804 u68 68),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z2228,(R Z7251 u74 74),Z2228,Z2228⟩,⟨Z3234,Z7796,Z3234,Z3234⟩,Z5002⟩⟩,⟨⟨⟨Z309,Z5292,Z309,Z309⟩,⟨(R u2 Z1725 2),Z6937,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2409 48),Z7377,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3661⟩,⟨⟨Z647,(R Z5858 u126 126),Z647,Z647⟩,⟨Z1924,(R Z7050 u74 74),Z1924,Z1924⟩,⟨(R u49 Z2700 49),Z7531,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3860⟩,⟨⟨(R Z984 u81 81),(R Z6741 u68 68),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7185 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7664 u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4925⟩,⟨⟨(R u89 (R Z1304 u81 81) 89),(R (R Z6823 u68 68) u85 85),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u48 Z2249 48),(R Z7270 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3341,(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5108,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1406,(R Z6857 u68 68),Z1406,Z1406⟩,⟨Z2313,Z7306,Z2313,Z2313⟩,Z3455⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z5397,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1811,Z6969,Z1811,Z1811⟩,⟨(R u112 Z2478 112),(R Z7425 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3715⟩,⟨⟨Z706,Z6351,Z706,Z706⟩,⟨Z1969,Z7085,Z1969,Z1969⟩,⟨(R (R Z2786 u114 114) u126 126),Z7559,(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,Z4684⟩,⟨⟨(R Z1064 u17 17),(R Z6766 u68 68),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z2164,(R Z7208 u74 74),Z2164,Z2164⟩,⟨Z3092,Z7742,Z3092,Z3092⟩,Z4947⟩⟩,⟨⟨⟨(R u2 Z153 2),(R Z5177 u127 127),(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u89 Z1511 89),(R Z6889 u85 85),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2338,Z7331,Z2338,Z2338⟩,Z3517⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5563,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1847,Z7001,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7460,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3774⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z6543,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z2016,(R Z7116 u85 85),Z2016,Z2016⟩,⟨(R u113 Z2924 113),Z7605,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4791⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R Z6787 u68 68),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2204,(R (R Z7228 u74 74) u85 85),Z2204,Z2204⟩,⟨(R (R Z3154 u126 126) u127 127),Z7770,(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩,Z4975⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5228,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u32 Z1579 32),(R Z6914 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),Z7361,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3615⟩,⟨⟨Z591,Z5733,Z591,Z591⟩,⟨(R (R Z1897 u5 5) u33 33),Z7029,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2677 u114 114),(R Z7507 u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3832⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6726 u68 68),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u112 Z2061 112),Z7162,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2976,(R Z7650 u85 85),Z2976,Z2976⟩,(R (R Z4903 u126 126) u127 127)⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),(R Z6809 u68 68),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨Z2232,(R Z7256 u74 74),Z2232,Z2232⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7816,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5015⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5330,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1749,Z6943,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z7401,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3668⟩,⟨⟨Z656,(R Z5993 u68 68),Z656,Z656⟩,⟨Z1934,(R Z7056 u85 85),Z1934,Z1934⟩,⟨(R (R Z2731 u85 85) u119 119),Z7537,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3868⟩,⟨⟨Z989,(R (R Z6748 u68 68) u74 74),Z989,Z989⟩,⟨Z2130,(R Z7189 u74 74),Z2130,Z2130⟩,⟨Z3034,(R Z7670 u85 85),Z3034,Z3034⟩,Z4929⟩,⟨⟨Z1327,(R (R Z6828 u68 68) u85 85),Z1327,Z1327⟩,⟨(R u48 Z2260 48),(R Z7275 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3394,(R (R Z5056 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5130,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1419 32),(R Z6862 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2318,Z7311,Z2318,Z2318⟩,Z3464⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z5413 u126 126),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1815,(R Z6974 u85 85),Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R Z7432 u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),Z6367,(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,⟨Z1978,Z7089,Z1978,Z1978⟩,⟨(R u55 Z2803 55),(R Z7568 u85 85),(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z4743⟩,⟨⟨Z1095,(R Z6771 u68 68),Z1095,Z1095⟩,⟨Z2179,(R Z7213 u74 74),Z2179,Z2179⟩,⟨(R (R Z3104 u92 92) u128 128),Z7748,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩,Z4952⟩⟩,⟨⟨⟨Z158,(R Z5188 u126 126),Z158,Z158⟩,⟨(R u32 Z1522 32),Z6895,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,(R Z7336 u85 85),Z2343,Z2343⟩,Z3524⟩,⟨⟨Z545,Z5568,Z545,Z545⟩,⟨Z1865,Z7006,Z1865,Z1865⟩,⟨Z2647,Z7491,Z2647,Z2647⟩,Z3810⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6713 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z2026 u119 119),Z7131,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2933 113),Z7612,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4819⟩,⟨⟨(R u55 Z1161 55),(R (R Z6794 u68 68) u85 85),(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2210,(R (R Z7232 u74 74) u85 85),Z2210,Z2210⟩,⟨Z3163,Z7775,Z3163,Z3163⟩,Z4983⟩⟩,⟨⟨⟨Z293,Z5251,Z293,Z293⟩,⟨(R u32 Z1635 32),Z6919,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2385 112),Z7367,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3639⟩,⟨⟨Z618,(R Z5777 u126 126),Z618,Z618⟩,⟨Z1905,(R Z7039 u74 74),Z1905,Z1905⟩,⟨(R u49 Z2686 49),Z7522,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3847⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6731 u68 68) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2070 112),(R Z7175 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),(R Z7654 u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4909⟩,⟨⟨(R u89 Z1281 89),(R Z6813 u68 68),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2237,(R Z7260 u74 74),Z2237,Z2237⟩,Z3324,(R Z5020 u127 127)⟩⟩,⟨⟨⟨Z348,Z5357,Z348,Z348⟩,⟨(R (R Z1763 u66 66) u114 114),Z6950,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2436 112),Z7405,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3677⟩,⟨⟨Z666,(R Z6171 u74 74),Z666,Z666⟩,⟨Z1951,Z7062,Z1951,Z1951⟩,⟨Z2750,Z7541,Z2750,Z2750⟩,Z3873⟩,⟨⟨Z999,(R (R (R Z6752 u68 68) u74 74) u85 85),Z999,Z999⟩,⟨Z2135,(R Z7194 u74 74),Z2135,Z2135⟩,⟨(R Z3048 u127 127),(R Z7679 u85 85),(R Z3048 u127 127),(R Z3048 u127 127)⟩,Z4933⟩,⟨⟨(R (R (R Z1359 u74 74) u92 92) u94 94),(R Z6842 u68 68),(R (R (R Z1359 u74 74) u92 92) u94 94),(R (R (R Z1359 u74 74) u92 92) u94 94)⟩,⟨(R u112 Z2275 112),(R Z7284 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3424,(R Z5071 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5086 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1377,(R Z6848 u68 68),Z1377,Z1377⟩,⟨(R u112 Z2286 112),Z7293,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3443⟩,⟨⟨Z353,Z5378,Z353,Z353⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6958,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z7413,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3704⟩,⟨⟨Z671,(R Z6215 u74 74),Z671,Z671⟩,⟨Z1957,(R Z7070 u85 85),Z1957,Z1957⟩,⟨Z2758,Z7549,Z2758,Z2758⟩,Z3878⟩,⟨⟨(R u88 Z1016 88),(R (R Z6758 u68 68) u74 74),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2144,(R Z7200 u74 74),Z2144,Z2144⟩,⟨Z3060,Z7734,Z3060,Z3060⟩,Z4939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5153,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1432 32),(R Z6872 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2331,Z7318,Z2331,Z2331⟩,Z3500⟩,⟨⟨(R u2 Z474 2),(R Z5497 u126 126),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1828,(R Z6980 u85 85),Z1828,Z1828⟩,⟨(R u113 Z2518 113),Z7450,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨Z747,Z6389,Z747,Z747⟩,⟨(R u55 Z1993 55),Z7099,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7576 u85 85),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z4753⟩,⟨⟨Z1114,(R Z6778 u68 68),Z1114,Z1114⟩,⟨Z2189,(R Z7219 u74 74),Z2189,Z2189⟩,⟨Z3121,Z7758,Z3121,Z3121⟩,Z4968⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5198,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1534 32),(R Z6904 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R Z7342 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3564⟩,⟨⟨Z561,(R Z5583 u127 127),Z561,Z561⟩,⟨(R Z1870 u68 68),Z7015,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2659,Z7499,Z2659,Z2659⟩,Z3823⟩,⟨⟨Z920,(R Z6718 u68 68),Z920,Z920⟩,⟨(R u48 Z2035 48),Z7143,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7625,Z2946,Z2946⟩,Z4876⟩,⟨⟨(R (R (R Z1200 u85 85) u95 95) u119 119),(R Z6800 u68 68),(R (R (R Z1200 u85 85) u95 95) u119 119),(R (R (R Z1200 u85 85) u95 95) u119 119)⟩,⟨Z2224,(R Z7248 u74 74),Z2224,Z2224⟩,⟨(R u55 Z3222 55),Z7789,(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z4998⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5273,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6932,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),Z7374,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3656⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z5842 u127 127),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1920,(R Z7045 u74 74),Z1920,Z1920⟩,⟨(R u55 (R u49 Z2694 49) 55),Z7528,(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,Z3856⟩,⟨⟨Z979,(R Z6738 u68 68),Z979,Z979⟩,⟨Z2084,(R Z7181 u74 74),Z2084,Z2084⟩,⟨Z3009,(R Z7660 u85 85),Z3009,Z3009⟩,Z4921⟩,⟨⟨(R u89 Z1299 89),(R (R Z6820 u68 68) u85 85),(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2242,(R Z7266 u74 74),Z2242,Z2242⟩,Z3335,Z5043⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5098,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u89 Z1400 89),(R Z6853 u68 68),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2306,Z7300,Z2306,Z2306⟩,Z3451⟩,⟨⟨(R u88 Z382 88),Z5391,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1798,Z6964,Z1798,Z1798⟩,⟨(R u112 Z2473 112),Z7418,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3710⟩,⟨⟨Z693,Z6313,Z693,Z693⟩,⟨Z1962,Z7079,Z1962,Z1962⟩,⟨(R (R Z2782 u114 114) u126 126),Z7554,(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,Z4056⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z6763 u68 68) u74 74),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2158,(R Z7205 u74 74),Z2158,Z2158⟩,⟨Z3080,Z7739,Z3080,Z3080⟩,Z4944⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5170 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1486,(R Z6883 u68 68),Z1486,Z1486⟩,⟨Z2335,Z7324,Z2335,Z2335⟩,Z3506⟩,⟨⟨Z519,(R Z5549 u126 126),Z519,Z519⟩,⟨Z1843,Z6994,Z1843,Z1843⟩,⟨(R u113 Z2605 113),Z7455,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3769⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z6533,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z2007,(R Z7112 u85 85),Z2007,Z2007⟩,⟨(R Z2866 u24 24),Z7592,(R Z2866 u24 24),(R Z2866 u24 24)⟩,(R Z4767 u127 127)⟩,⟨⟨(R u88 Z1134 88),(R Z6783 u68 68),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2201,(R Z7224 u74 74),Z2201,Z2201⟩,⟨(R Z3131 u57 57),Z7766,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4972⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5220 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1576 32),(R Z6909 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z7356,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3595⟩,⟨⟨Z567,Z5689,Z567,Z567⟩,⟨(R Z1892 u33 33),Z7021,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2674,(R Z7504 u85 85),Z2674,Z2674⟩,Z3829⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6723 u68 68),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2048 48),Z7155,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7646 u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,(R Z4888 u127 127)⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),(R Z6805 u68 68),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨Z2229,(R Z7252 u74 74),Z2229,Z2229⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7798,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5004⟩⟩,⟨⟨⟨Z310,Z5294,Z310,Z310⟩,⟨(R u2 Z1727 2),Z6939,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2410 48),Z7380,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3663⟩,⟨⟨Z651,(R Z5869 u126 126),Z651,Z651⟩,⟨Z1927,(R Z7051 u74 74),Z1927,Z1927⟩,⟨(R u113 Z2712 113),Z7532,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3861⟩,⟨⟨(R Z985 u81 81),(R Z6742 u68 68),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7186 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7665 u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4926⟩,⟨⟨(R u89 (R Z1305 u81 81) 89),(R (R Z6824 u68 68) u85 85),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u48 Z2253 48),(R Z7271 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3384,(R Z5049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5109,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z6858 u68 68),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2314,Z7307,Z2314,Z2314⟩,Z3456⟩,⟨⟨(R u65 Z443 65),Z5399,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1812,Z6970,Z1812,Z1812⟩,⟨(R u112 Z2481 112),(R Z7428 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3716⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),Z6361,(R (R (R Z718 u74 74) u80 80) u94 94),(R (R (R Z718 u74 74) u80 80) u94 94)⟩,⟨Z1972,Z7086,Z1972,Z1972⟩,⟨(R u55 Z2795 55),Z7560,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4734⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6767 u68 68) u85 85),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2167,(R Z7209 u74 74),Z2167,Z2167⟩,⟨(R (R Z3100 u92 92) u128 128),Z7745,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,Z4948⟩⟩,⟨⟨⟨(R u2 Z154 2),Z5179,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R (R (R Z1516 u85 85) u94 94) u95 95),Z6892,(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R (R Z1516 u85 85) u94 94) u95 95)⟩,⟨Z2339,(R Z7333 u85 85),Z2339,Z2339⟩,Z3519⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z5564 u126 126),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1852,Z7002,Z1852,Z1852⟩,⟨(R Z2626 u119 119),Z7476,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3793⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z6577,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z2018,(R Z7117 u85 85),Z2018,Z2018⟩,⟨(R u113 Z2927 113),Z7606,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4793⟩,⟨⟨Z1148,(R Z6790 u68 68),Z1148,Z1148⟩,⟨Z2205,(R (R Z7229 u74 74) u85 85),Z2205,Z2205⟩,⟨(R (R Z3155 u126 126) u127 127),Z7771,(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩,Z4976⟩⟩,⟨⟨⟨Z261,(R Z5234 u127 127),Z261,Z261⟩,⟨(R u32 Z1580 32),(R Z6915 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),Z7362,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3619⟩,⟨⟨(R (R (R (R Z612 u68 68) u74 74) u80 80) u92 92),(R Z5766 u126 126),(R (R (R (R Z612 u68 68) u74 74) u80 80) u92 92),(R (R (R (R Z612 u68 68) u74 74) u80 80) u92 92)⟩,⟨Z1899,Z7030,Z1899,Z1899⟩,⟨(R Z2678 u114 114),(R Z7509 u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3842⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6728 u68 68),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u112 Z2064 112),Z7172,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R Z7651 u85 85),Z2988,Z2988⟩,Z4904⟩,⟨⟨(R u96 (R u88 Z1244 88) 96),(R Z6810 u68 68),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨Z2233,(R Z7257 u74 74),Z2233,Z2233⟩,⟨Z3318,Z7848,Z3318,Z3318⟩,Z5016⟩⟩,⟨⟨⟨Z333,Z5332,Z333,Z333⟩,⟨(R Z1759 u114 114),Z6946,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2431 112),Z7402,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3670⟩,⟨⟨Z658,Z6029,Z658,Z658⟩,⟨Z1943,Z7059,Z1943,Z1943⟩,⟨Z2734,Z7538,Z2734,Z2734⟩,Z3869⟩,⟨⟨Z992,(R (R Z6749 u68 68) u74 74),Z992,Z992⟩,⟨Z2131,(R (R Z7190 u74 74) u85 85),Z2131,Z2131⟩,⟨Z3035,(R Z7671 u85 85),Z3035,Z3035⟩,Z4930⟩,⟨⟨(R Z1328 u25 25),(R Z6839 u68 68),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2269 112),(R Z7276 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3395,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5131,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1420 32),(R Z6863 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,Z7312,Z2326,Z2326⟩,Z3465⟩,⟨⟨(R u65 Z450 65),(R (R Z5417 u126 126) u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1817,(R Z6975 u85 85),Z1817,Z1817⟩,⟨(R u113 Z2512 113),(R Z7433 u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759⟩,⟨⟨Z724,Z6371,Z724,Z724⟩,⟨(R u55 Z1980 55),Z7090,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2807 55),(R Z7569 u85 85),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4744⟩,⟨⟨Z1101,(R Z6772 u68 68),Z1101,Z1101⟩,⟨(R Z2185 u74 74),(R Z7214 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3105,Z7749,Z3105,Z3105⟩,Z4958⟩⟩,⟨⟨⟨Z159,(R Z5189 u127 127),Z159,Z159⟩,⟨(R u32 Z1523 32),Z6898,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,(R Z7337 u85 85),Z2344,Z2344⟩,Z3525⟩,⟨⟨Z551,(R Z5570 u126 126),Z551,Z551⟩,⟨(R Z1866 u68 68),Z7007,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7492,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3813⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6714 u68 68) u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2027 u119 119),Z7137,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7616,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,(R Z4824 u126 126)⟩,⟨⟨(R u55 Z1163 55),(R Z6796 u68 68),(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2217,(R (R Z7233 u74 74) u85 85),Z2217,Z2217⟩,⟨Z3179,Z7781,Z3179,Z3179⟩,Z4992⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5254,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1638 32),Z6922,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),Z7368,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3644⟩,⟨⟨Z628,(R Z5784 u126 126),Z628,Z628⟩,⟨Z1911,(R Z7040 u74 74),Z1911,Z1911⟩,⟨(R u49 Z2687 49),Z7523,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3848⟩,⟨⟨Z967,(R Z6732 u68 68),Z967,Z967⟩,⟨(R u112 Z2071 112),(R (R Z7176 u74 74) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z7655 u85 85),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩,Z4911⟩,⟨⟨(R u89 Z1283 89),(R Z6815 u68 68),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2238,(R Z7262 u74 74),Z2238,Z2238⟩,Z3326,Z5030⟩⟩,⟨⟨⟨Z349,Z5359,Z349,Z349⟩,⟨Z1765,Z6951,Z1765,Z1765⟩,⟨(R u48 Z2456 48),Z7406,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3697⟩,⟨⟨Z667,(R Z6179 u74 74),Z667,Z667⟩,⟨Z1953,Z7065,Z1953,Z1953⟩,⟨Z2754,Z7544,Z2754,Z2754⟩,Z3874⟩,⟨⟨Z1005,(R (R Z6754 u68 68) u74 74),Z1005,Z1005⟩,⟨Z2136,(R Z7195 u74 74),Z2136,Z2136⟩,⟨(R Z3050 u127 127),(R Z7680 u85 85),(R Z3050 u127 127),(R Z3050 u127 127)⟩,Z4934⟩,⟨⟨Z1360,(R Z6843 u68 68),Z1360,Z1360⟩,⟨(R u112 Z2279 112),(R Z7285 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3427,Z5078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5088,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1378,(R Z6849 u68 68),Z1378,Z1378⟩,⟨(R u112 Z2287 112),Z7294,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3445⟩,⟨⟨Z360,Z5379,Z360,Z360⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6959 u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z7414,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3706⟩,⟨⟨Z676,(R Z6223 u74 74),Z676,Z676⟩,⟨Z1958,Z7073,Z1958,Z1958⟩,⟨(R Z2759 u50 50),Z7550,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3879⟩,⟨⟨Z1019,(R (R Z6759 u68 68) u74 74),Z1019,Z1019⟩,⟨Z2145,(R Z7201 u74 74),Z2145,Z2145⟩,⟨Z3061,Z7735,Z3061,Z3061⟩,Z4940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5165,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1466,(R Z6875 u68 68),Z1466,Z1466⟩,⟨Z2332,Z7319,Z2332,Z2332⟩,Z3501⟩,⟨⟨(R u2 Z477 2),Z5525,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1834,(R Z6981 u85 85),Z1834,Z1834⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z7451,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3764⟩,⟨⟨Z749,Z6391,Z749,Z749⟩,⟨(R u55 Z1996 55),Z7100,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2840,Z7588,Z2840,Z2840⟩,Z4760⟩,⟨⟨(R Z1116 u24 24),(R Z6779 u68 68),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2192,(R Z7220 u74 74),Z2192,Z2192⟩,⟨(R Z3126 u57 57),Z7760,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4969⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5202,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1535 32),(R (R Z6905 u74 74) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z7353,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3566⟩,⟨⟨Z562,Z5683,Z562,Z562⟩,⟨Z1871,Z7016,Z1871,Z1871⟩,⟨Z2662,Z7500,Z2662,Z2662⟩,Z3824⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6719 u68 68) u85 85),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u48 Z2038 48),Z7146,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R Z7643 u85 85),Z2959,Z2959⟩,(R Z4881 u126 126)⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),(R Z6801 u68 68),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2226,(R Z7249 u74 74),Z2226,Z2226⟩,⟨(R u55 Z3228 55),Z7794,(R u55 Z3228 55),(R u55 Z3228 55)⟩,(R Z5000 u126 126)⟩⟩,⟨⟨⟨Z300,Z5280,Z300,Z300⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6933,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),Z7375,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3658⟩,⟨⟨Z645,(R Z5848 u126 126),Z645,Z645⟩,⟨Z1922,(R Z7046 u74 74),Z1922,Z1922⟩,⟨(R u49 Z2698 49),Z7529,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3857⟩,⟨⟨Z981,(R Z6739 u68 68),Z981,Z981⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7182 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3018,(R Z7661 u85 85),Z3018,Z3018⟩,Z4922⟩,⟨⟨(R u89 (R Z1301 u81 81) 89),(R (R Z6821 u68 68) u85 85),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2243 48),(R Z7267 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3337,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5103,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u89 Z1401 89),(R Z6854 u68 68),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2308,Z7301,Z2308,Z2308⟩,Z3452⟩,⟨⟨Z383,Z5393,Z383,Z383⟩,⟨Z1800,Z6965,Z1800,Z1800⟩,⟨(R u112 Z2474 112),Z7421,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3712⟩,⟨⟨Z694,Z6321,Z694,Z694⟩,⟨Z1963,Z7082,Z1963,Z1963⟩,⟨(R Z2783 u114 114),Z7555,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4060⟩,⟨⟨Z1044,(R Z6764 u68 68),Z1044,Z1044⟩,⟨Z2159,(R Z7206 u74 74),Z2159,Z2159⟩,⟨Z3081,Z7740,Z3081,Z3081⟩,Z4945⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5172,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1488 u25 25),(R Z6884 u74 74),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2336,Z7325,Z2336,Z2336⟩,Z3510⟩,⟨⟨Z522,Z5559,Z522,Z522⟩,⟨Z1845,Z6995,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z7456,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3771⟩,⟨⟨(R Z772 u80 80),Z6535,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2010,(R Z7113 u85 85),Z2010,Z2010⟩,⟨(R (R Z2887 u119 119) u128 128),Z7596,(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩,Z4768⟩,⟨⟨(R u88 Z1137 88),(R Z6784 u68 68),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2202,(R Z7225 u74 74),Z2202,Z2202⟩,⟨(R (R Z3152 u126 126) u127 127),Z7768,(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩,Z4973⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5225,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1577 32),(R Z6910 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),Z7359,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3613⟩,⟨⟨Z588,(R Z5691 u126 126),Z588,Z588⟩,⟨(R (R Z1894 u5 5) u33 33),Z7026,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2675 u114 114),(R Z7505 u85 85),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3830⟩,⟨⟨Z936,(R Z6724 u68 68),Z936,Z936⟩,⟨(R u48 Z2050 48),Z7156,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7647 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,(R Z4892 u126 126)⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),(R (R Z6806 u68 68) u85 85),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨Z2230,(R Z7254 u74 74),Z2230,Z2230⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7806,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5013⟩⟩,⟨⟨⟨Z320,(R Z5301 u126 126),Z320,Z320⟩,⟨(R u2 Z1730 2),Z6940,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2411 48),Z7398,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3665⟩,⟨⟨Z653,(R (R Z5871 u126 126) u127 127),Z653,Z653⟩,⟨Z1930,Z7054,Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z7533,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866⟩,⟨⟨(R Z986 u81 81),(R Z6745 u68 68),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2110,(R Z7187 u74 74),Z2110,Z2110⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7666 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4927⟩,⟨⟨(R u89 (R Z1306 u81 81) 89),(R (R Z6826 u68 68) u85 85),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u48 Z2255 48),(R Z7272 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3385,(R Z5052 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5111,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1414 32),(R Z6860 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2315,(R Z7308 u85 85),Z2315,Z2315⟩,Z3458⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z5401 u126 126),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1813,(R Z6972 u85 85),Z1813,Z1813⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z7429 u85 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3733⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),Z6363,(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,⟨Z1974,Z7087,Z1974,Z1974⟩,⟨(R u55 Z2796 55),Z7564,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4737⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6769 u68 68),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2170,(R Z7210 u74 74),Z2170,Z2170⟩,⟨(R (R Z3101 u92 92) u128 128),Z7746,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩,(R Z4950 u126 126)⟩⟩,⟨⟨⟨(R u2 Z156 2),(R Z5181 u126 126),(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1520 32),Z6893,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,(R Z7334 u85 85),Z2340,Z2340⟩,Z3521⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5565 u127 127),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1856,Z7003,Z1856,Z1856⟩,⟨Z2628,Z7481,Z2628,Z2628⟩,Z3794⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6579,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2021,Z7128,Z2021,Z2021⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7609,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z4795⟩,⟨⟨Z1159,(R Z6791 u68 68),Z1159,Z1159⟩,⟨Z2208,(R (R Z7230 u74 74) u85 85),Z2208,Z2208⟩,⟨(R Z3156 u126 126),Z7773,(R Z3156 u126 126),(R Z3156 u126 126)⟩,(R Z4977 u126 126)⟩⟩,⟨⟨⟨Z282,Z5248,Z282,Z282⟩,⟨(R u32 Z1581 32),(R Z6916 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z7364,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3620⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u92 92),Z5770,(R (R (R Z616 u68 68) u80 80) u92 92),(R (R (R Z616 u68 68) u80 80) u92 92)⟩,⟨Z1900,Z7035,Z1900,Z1900⟩,⟨Z2681,(R Z7510 u85 85),Z2681,Z2681⟩,Z3843⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6729 u68 68),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2065 112),(R Z7173 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2993 u114 114) u126 126),(R Z7652 u85 85),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩,Z4905⟩,⟨⟨(R u96 (R u88 Z1245 88) 96),(R Z6811 u68 68),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨Z2235,(R Z7258 u74 74),Z2235,Z2235⟩,⟨Z3320,Z7852,Z3320,Z3320⟩,Z5017⟩⟩,⟨⟨⟨Z344,Z5333,Z344,Z344⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6947 u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),Z7403,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3672⟩,⟨⟨Z660,(R Z6035 u74 74),Z660,Z660⟩,⟨Z1946,Z7060,Z1946,Z1946⟩,⟨Z2748,Z7539,Z2748,Z2748⟩,Z3871⟩,⟨⟨Z993,(R (R Z6750 u68 68) u74 74),Z993,Z993⟩,⟨Z2133,(R Z7192 u74 74),Z2133,Z2133⟩,⟨(R Z3046 u127 127),(R Z7672 u85 85),(R Z3046 u127 127),(R Z3046 u127 127)⟩,Z4931⟩,⟨⟨Z1333,(R Z6840 u68 68),Z1333,Z1333⟩,⟨(R u112 Z2273 112),(R Z7277 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3397,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5132,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1426 32),(R Z6866 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,Z7313,Z2327,Z2327⟩,Z3488⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z5452 u126 126),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1818,(R Z6976 u85 85),Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z7444,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3760⟩,⟨⟨Z735,Z6373,Z735,Z735⟩,⟨(R u55 Z1989 55),Z7093,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7571 u85 85),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z4745⟩,⟨⟨Z1102,(R Z6773 u68 68),Z1102,Z1102⟩,⟨(R Z2186 u74 74),(R (R Z7215 u74 74) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3108,Z7752,Z3108,Z3108⟩,Z4960⟩⟩,⟨⟨⟨Z160,(R (R Z5192 u126 126) u127 127),Z160,Z160⟩,⟨(R u32 Z1531 32),(R Z6901 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2345,(R Z7338 u85 85),Z2345,Z2345⟩,Z3528⟩,⟨⟨Z557,(R Z5575 u126 126),Z557,Z557⟩,⟨(R Z1867 u68 68),Z7008,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7493,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3820⟩,⟨⟨Z883,(R Z6715 u68 68),Z883,Z883⟩,⟨(R Z2028 u119 119),Z7138,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2936 113),Z7617,(R u113 Z2936 113),(R u113 Z2936 113)⟩,(R Z4847 u126 126)⟩,⟨⟨(R u55 Z1164 55),(R Z6797 u68 68),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2218,(R (R Z7235 u74 74) u85 85),Z2218,Z2218⟩,⟨Z3181,Z7782,Z3181,Z3181⟩,Z4994⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5256 u126 126),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 (R Z1642 u24 24) 32),Z6923,(R u32 (R Z1642 u24 24) 32),(R u32 (R Z1642 u24 24) 32)⟩,⟨(R u112 Z2389 112),Z7370,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3645⟩,⟨⟨Z634,Z5819,Z634,Z634⟩,⟨Z1912,(R (R Z7041 u74 74) u85 85),Z1912,Z1912⟩,⟨(R u49 Z2688 49),Z7524,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3852⟩,⟨⟨Z970,(R Z6734 u68 68),Z970,Z970⟩,⟨(R u112 Z2073 112),(R Z7178 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,(R Z7657 u85 85),Z2999,Z2999⟩,Z4913⟩,⟨⟨(R u89 Z1284 89),(R Z6816 u68 68),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2239,(R Z7263 u74 74),Z2239,Z2239⟩,Z3328,Z5032⟩⟩,⟨⟨⟨Z350,(R Z5361 u126 126),Z350,Z350⟩,⟨Z1770,Z6952,Z1770,Z1770⟩,⟨(R u48 Z2457 48),Z7408,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3699⟩,⟨⟨Z668,(R Z6195 u74 74),Z668,Z668⟩,⟨Z1954,Z7066,Z1954,Z1954⟩,⟨(R Z2755 u50 50),Z7545,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3875⟩,⟨⟨Z1009,(R (R Z6755 u68 68) u74 74),Z1009,Z1009⟩,⟨Z2138,(R Z7196 u74 74),Z2138,Z2138⟩,⟨(R Z3051 u127 127),(R Z7681 u85 85),(R Z3051 u127 127),(R Z3051 u127 127)⟩,(R Z4935 u126 126)⟩,⟨⟨Z1368,(R Z6845 u68 68),Z1368,Z1368⟩,⟨(R u112 Z2280 112),(R Z7286 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3430,Z5080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5094,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1380,(R Z6850 u68 68),Z1380,Z1380⟩,⟨Z2295,Z7297,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R Z378 u24 24),(R Z5380 u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1796,Z6961,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z7415,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3707⟩,⟨⟨Z678,Z6309,Z678,Z678⟩,⟨Z1959,Z7074,Z1959,Z1959⟩,⟨(R Z2760 u50 50),Z7551,(R Z2760 u50 50),(R Z2760 u50 50)⟩,Z3880⟩,⟨⟨(R u88 Z1022 88),(R (R Z6761 u68 68) u74 74),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2146,(R Z7202 u74 74),Z2146,Z2146⟩,⟨Z3075,Z7736,Z3075,Z3075⟩,Z4941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5166,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1474,(R Z6876 u68 68),Z1474,Z1474⟩,⟨Z2333,Z7322,Z2333,Z2333⟩,Z3503⟩,⟨⟨Z512,Z5528,Z512,Z512⟩,⟨Z1838,Z6992,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z7453,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨Z761,Z6409,Z761,Z761⟩,⟨(R u55 Z1997 55),(R Z7108 u85 85),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2841 55),Z7590,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z4761⟩,⟨⟨(R Z1121 u24 24),(R Z6780 u68 68),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2193,(R Z7221 u74 74),Z2193,Z2193⟩,⟨(R Z3127 u57 57),Z7761,(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4970⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5204,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1573 32),(R Z6907 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z7354,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3572⟩,⟨⟨Z563,(R Z5685 u126 126),Z563,Z563⟩,⟨Z1873,Z7017,Z1873,Z1873⟩,⟨Z2663,(R Z7502 u85 85),Z2663,Z2663⟩,Z3825⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6721 u68 68),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2039 48),Z7150,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R Z7644 u85 85),Z2962,Z2962⟩,Z4885⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R Z6803 u68 68),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨Z2227,(R Z7250 u74 74),Z2227,Z2227⟩,⟨(R u55 Z3229 55),Z7795,(R u55 Z3229 55),(R u55 Z3229 55)⟩,(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z308,Z5285,Z308,Z308⟩,⟨Z1712,(R Z6934 u85 85),Z1712,Z1712⟩,⟨(R u48 Z2408 48),Z7376,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3660⟩,⟨⟨Z646,(R Z5851 u127 127),Z646,Z646⟩,⟨Z1923,(R Z7047 u74 74),Z1923,Z1923⟩,⟨(R u49 Z2699 49),Z7530,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3859⟩,⟨⟨(R Z983 u81 81),(R Z6740 u68 68),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7183 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7662 u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4923⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R (R Z6822 u68 68) u85 85),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2247 48),(R Z7269 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3339,(R Z5045 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5107,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u89 Z1402 89),(R Z6856 u68 68),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2312,Z7305,Z2312,Z2312⟩,Z3454⟩,⟨⟨(R u88 Z395 88),(R Z5395 u126 126),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1801,Z6966,Z1801,Z1801⟩,⟨(R u112 Z2477 112),Z7422,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3713⟩,⟨⟨Z697,Z6349,Z697,Z697⟩,⟨Z1968,(R Z7083 u85 85),Z1968,Z1968⟩,⟨(R (R Z2785 u114 114) u126 126),Z7556,(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,Z4068⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6765 u68 68),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2162,(R Z7207 u74 74),Z2162,Z2162⟩,⟨Z3086,Z7741,Z3086,Z3086⟩,Z4946⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5174,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R Z1489 u25 25),Z6888,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2337,Z7330,Z2337,Z2337⟩,Z3515⟩,⟨⟨Z531,Z5562,Z531,Z531⟩,⟨Z1846,Z6999,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z7459,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z6541,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z2014,(R Z7115 u85 85),Z2014,Z2014⟩,⟨(R u113 Z2921 113),Z7598,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4789⟩,⟨⟨Z1140,(R Z6785 u68 68),Z1140,Z1140⟩,⟨Z2203,(R Z7226 u74 74),Z2203,Z2203⟩,⟨(R (R Z3153 u126 126) u127 127),Z7769,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩,Z4974⟩⟩,⟨⟨⟨Z247,Z5227,Z247,Z247⟩,⟨(R u32 Z1578 32),(R Z6911 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),Z7360,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3614⟩,⟨⟨Z590,(R Z5704 u127 127),Z590,Z590⟩,⟨(R (R Z1896 u5 5) u33 33),Z7028,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2676 u114 114),(R Z7506 u85 85),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3831⟩,⟨⟨Z941,(R Z6725 u68 68),Z941,Z941⟩,⟨(R u112 Z2058 112),Z7158,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7649 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,(R Z4899 u126 126)⟩,⟨⟨(R u96 (R u88 Z1241 88) 96),(R Z6808 u68 68),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z2231,(R Z7255 u74 74),Z2231,Z2231⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7811,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5014⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z5308 u126 126),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6941,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7399 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3666⟩,⟨⟨Z654,(R Z5977 u68 68),Z654,Z654⟩,⟨Z1932,Z7055,Z1932,Z1932⟩,⟨(R u113 Z2724 113),Z7534,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3867⟩,⟨⟨(R Z988 u81 81),(R Z6746 u68 68),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2122,(R Z7188 u74 74),Z2122,Z2122⟩,⟨Z3033,(R Z7668 u85 85),Z3033,Z3033⟩,Z4928⟩,⟨⟨Z1307,(R (R Z6827 u68 68) u85 85),Z1307,Z1307⟩,⟨(R u48 Z2259 48),(R Z7273 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3388,(R Z5055 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z5113 u126 126),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1418 32),(R Z6861 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2316,Z7310,Z2316,Z2316⟩,Z3460⟩,⟨⟨(R u65 Z447 65),(R Z5406 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1814,(R Z6973 u85 85),Z1814,Z1814⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7431 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3756⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z6365,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1977,Z7088,Z1977,Z1977⟩,⟨(R u55 Z2797 55),Z7566,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4739⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6770 u68 68),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2176,(R Z7212 u74 74),Z2176,Z2176⟩,⟨(R (R Z3103 u92 92) u128 128),Z7747,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u2 Z157 2),(R Z5182 u127 127),(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u32 Z1521 32),Z6894,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,(R Z7335 u85 85),Z2341,Z2341⟩,Z3522⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5566,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1858,Z7004,Z1858,Z1858⟩,⟨Z2645,(R Z7489 u85 85),Z2645,Z2645⟩,Z3800⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6703,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2025,Z7130,Z2025,Z2025⟩,⟨(R u113 Z2930 113),Z7611,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4818⟩,⟨⟨Z1160,(R Z6793 u68 68),Z1160,Z1160⟩,⟨Z2209,(R (R Z7231 u74 74) u85 85),Z2209,Z2209⟩,⟨(R Z3157 u127 127),Z7774,(R Z3157 u127 127),(R Z3157 u127 127)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨Z283,Z5250,Z283,Z283⟩,⟨(R u32 Z1582 32),Z6917,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z7365,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3632⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u92 92),(R Z5772 u126 126),(R (R (R (R Z617 u68 68) u74 74) u80 80) u92 92),(R (R (R (R Z617 u68 68) u74 74) u80 80) u92 92)⟩,⟨Z1901,(R Z7037 u74 74),Z1901,Z1901⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7511 u85 85),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3845⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6730 u68 68),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2067 112),(R Z7174 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z7653 u85 85),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩,Z4907⟩,⟨⟨(R u96 (R u88 Z1247 88) 96),(R Z6812 u68 68),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2236,(R Z7259 u74 74),Z2236,Z2236⟩,Z3322,(R Z5019 u126 126)⟩⟩,⟨⟨⟨Z347,(R Z5338 u126 126),Z347,Z347⟩,⟨(R (R Z1762 u66 66) u114 114),Z6949,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),Z7404,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3675⟩,⟨⟨Z665,Z6045,Z665,Z665⟩,⟨Z1950,Z7061,Z1950,Z1950⟩,⟨Z2749,Z7540,Z2749,Z2749⟩,Z3872⟩,⟨⟨Z997,(R (R Z6751 u68 68) u74 74),Z997,Z997⟩,⟨Z2134,(R Z7193 u74 74),Z2134,Z2134⟩,⟨(R Z3047 u127 127),(R Z7673 u85 85),(R Z3047 u127 127),(R Z3047 u127 127)⟩,Z4932⟩,⟨⟨(R u89 Z1342 89),(R Z6841 u68 68),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2274 112),(R Z7282 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3399,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5134,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1430 32),(R Z6867 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2328,Z7314,Z2328,Z2328⟩,Z3496⟩,⟨⟨Z472,Z5488,Z472,Z472⟩,⟨Z1821,(R Z6977 u85 85),Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z7446,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩,⟨⟨Z741,Z6375,Z741,Z741⟩,⟨Z1990,Z7097,Z1990,Z1990⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z7572 u85 85),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z4751⟩,⟨⟨Z1104,(R Z6774 u68 68),Z1104,Z1104⟩,⟨(R Z2187 u74 74),(R Z7217 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3109,Z7753,Z3109,Z3109⟩,Z4966⟩⟩,⟨⟨⟨Z161,Z5194,Z161,Z161⟩,⟨(R u32 Z1532 32),(R Z6902 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2346,(R Z7340 u85 85),Z2346,Z2346⟩,Z3531⟩,⟨⟨Z559,Z5577,Z559,Z559⟩,⟨(R Z1868 u68 68),Z7011,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7494,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3821⟩,⟨⟨(R u2 Z895 2),(R Z6716 u68 68),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R Z2029 u119 119),Z7139,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7618,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z4861⟩,⟨⟨(R u55 Z1167 55),(R Z6798 u68 68),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2219,(R (R Z7236 u74 74) u85 85),Z2219,Z2219⟩,⟨Z3182,Z7785,Z3182,Z3182⟩,Z4995⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z5267 u127 127),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6927,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z7371,Z2401,Z2401⟩,Z3649⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z5833 u126 126),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1918,(R Z7043 u74 74),Z1918,Z1918⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7525,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3854⟩,⟨⟨Z971,(R Z6735 u68 68),Z971,Z971⟩,⟨(R u112 Z2074 112),(R Z7179 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R Z7658 u85 85),Z3005,Z3005⟩,Z4915⟩,⟨⟨(R u89 Z1286 89),(R Z6817 u68 68),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2240,(R Z7264 u74 74),Z2240,Z2240⟩,Z3331,(R Z5035 u127 127)⟩⟩,⟨⟨⟨Z351,Z5374,Z351,Z351⟩,⟨(R (R Z1787 u3 3) u33 33),Z6953,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2459 48),Z7409,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3701⟩,⟨⟨Z669,(R Z6203 u74 74),Z669,Z669⟩,⟨Z1955,Z7068,Z1955,Z1955⟩,⟨(R Z2756 u50 50),Z7546,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3876⟩,⟨⟨(R Z1010 u24 24),(R (R Z6756 u68 68) u74 74),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2140,(R Z7197 u74 74),Z2140,Z2140⟩,⟨Z3052,(R Z7686 u85 85),Z3052,Z3052⟩,(R Z4936 u127 127)⟩,⟨⟨Z1369,(R Z6846 u68 68),Z1369,Z1369⟩,⟨(R u112 Z2281 112),(R Z7291 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3433,Z5081⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26067 ok26067)
