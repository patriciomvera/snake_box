import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s28422 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 8855220874082240544808) (lf 1204359) (lf 1204359)) (node (lf 1387172460931514421) (lf 141300801306698) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 65426781003799) (lf 9529638926) (lf 65426781003799) (lf 65426781003799)) (lf 1135045111048782010)) (node (node (lf 7674638256168252850312) (lf 9298086850338686091310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001260109979) (lf 1157533966220705818) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832804045) (lf 15570600040) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 270365) (lf 9371864826031473524794) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 1157552661676752978) (lf 179226167328839) (lf 179226167328839)) (node (lf 1117020816129196200) (lf 891802896508174362) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473761)) (node (node (lf 12684992653) (lf 9298276019115222040654) (lf 12684992653) (lf 12684992653)) (node (lf 122609439695047) (lf 1107976776926019622) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905641320629) (lf 9224434977634488516646) (lf 136905641320629) (lf 136905641320629)) (lf 8855220860888101011472))) (node (node (node (lf 110512261177481) (lf 7896107275837910876200) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 1157540562485264398) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401673) (lf 747687707626749966) (lf 5973401673) (lf 5973401673)) (lf 69827243728991)) (node (node (lf 10330573028833030774806) (lf 9150404814656219037748) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12684992669) (lf 141303620075636) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 115460666966066) (lf 17114587343) (lf 17114587343)) (lf 3424553)) (node (node (lf 161631833489447) (lf 9371927876426256826426) (lf 161631833489447) (lf 161631833489447)) (node (lf 7047028807) (lf 1157562559697469558) (lf 7047028807) (lf 7047028807)) (node (lf 13429734148749316948012) (lf 909818395200405542) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3244399)) (node (node (lf 12819226791) (lf 9298276023513268551766) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 1125977981564436494) (lf 14027448525) (lf 14027448525)) (lf 136905775538359) (lf 7527091320773662916632))) (node (node (node (lf 918828892453732493) (lf 9371927866530652176424) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655833) (lf 17248436274) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978123) (lf 9224281842053018107918) (lf 67626206978123) (lf 67626206978123)) (lf 1056881)) (node (node (lf 120409073885339) (lf 7896107283534492270646) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 1157560355305472038) (lf 17114325167) (lf 17114325167)) (node (lf 1777825) (lf 127557442535506) (lf 1777825) (lf 1777825)) (lf 3350935)) (node (node (lf 10920940896786848227366) (lf 9371909869724328706120) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 113263389532354) (lf 1114134) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523472943) (lf 945864784405479494) (lf 8523472943) (lf 8523472943)) (lf 3424633)) (node (node (lf 11879702673) (lf 10805674120) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 135249326424086) (lf 120410953392339) (lf 120410953392339)) (lf 66528440393817) (lf 9298239962830412316700))) (node (node (node (lf 113811198828687) (lf 7600869301964008489006) (lf 113811198828687) (lf 113811198828687)) (node (lf 9150418326558640242840) (lf 141297579147286) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003407855771) (lf 11007115290) (lf 138003407855771) (lf 138003407855771)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 8855401025763917086774) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 1157540566243360838) (lf 1450145) (lf 1450145)) (node (lf 1908841) (lf 97867541135382) (lf 1908841) (lf 1908841)) (lf 3260747)) (node (node (lf 12550791341) (lf 9372026965513663807564) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989769868) (lf 129751499767830) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16443662547) (lf 1126015366570393682) (lf 16443662547) (lf 16443662547)) (lf 1144021519950659638)) (node (node (lf 102816485367955) (lf 141302814539880) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241820755) (lf 1098969577939697702) (lf 6241820755) (lf 6241820755)) (lf 68727731871803) (lf 7896134291938117009438)))) (node (node (node (node (lf 9597689991) (lf 9297969753449839362088) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460787) (lf 141303754096758) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441748167) (lf 97866064740366) (lf 119311441748167) (lf 119311441748167)) (lf 68727732019293)) (node (node (lf 14161436819) (lf 8855401021365870575662) (lf 14161436819) (lf 14161436819)) (node (lf 8389107771) (lf 1157554856941944858) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 16778559610) (lf 16980353181) (lf 16980353181)) (lf 3293467)) (node (node (lf 1319069) (lf 9150512904345811009594) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 1157562557281550418) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 1062939682348564506) (lf 7315742795) (lf 7315742795)) (lf 3162467)) (node (node (lf 130304007577741) (lf 9150666041026793046100) (lf 130304007577741) (lf 130304007577741)) (node (lf 936862535504150670) (lf 1098987169857306694) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1117027414004367540) (lf 9224281872839343685702) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9371765723749927010320))) (node (node (node (lf 900812294115631238) (lf 7896134297435675148328) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 135802102669479) (lf 1157560353694859278) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 1044925283033743374) (lf 8120901657) (lf 8120901657)) (lf 115457138711704186634616894)) (node (node (lf 972878685320454280) (lf 9371864822732938641460) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 141304022728826) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 135251876560946) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457327)) (node (node (lf 127005338443943) (lf 9372080998813587701818) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147913) (lf 91268861460518) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554573168812) (lf 1098969579550310438) (lf 138554573168812) (lf 138554573168812)) (lf 3408241)) (node (node (lf 855780697969049742) (lf 9298239996915272777818) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 11141218342) (lf 14027432137) (lf 14027432137)) (lf 135805995245751) (lf 9371909843336049639448))) (node (node (node (lf 43433863553039) (lf 9372062974519473537064) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 14094180434) (lf 8120639541) (lf 8120639541)) (node (lf 50033349713947) (lf 10334978070) (lf 50033349713947) (lf 50033349713947)) (lf 2105585)) (node (node (lf 120409073868947) (lf 7896125297933001785398) (lf 120409073868947) (lf 120409073868947)) (node (lf 96718788214909369626001440) (lf 909824992068845618) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2900074) (lf 137454523727976) (lf 2900074) (lf 2900074)) (lf 3547567)) (node (node (lf 92919941079177) (lf 9372026963314640552008) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162635) (lf 11946491954) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386739964330030) (lf 1107994370991112262) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3539321)) (node (node (lf 16174686381) (lf 2105480) (lf 16174686381) (lf 16174686381)) (node (lf 133605361377491) (lf 801725405462937626) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955257345633878072) (lf 8855220868584682405918))) (node (node (node (lf 927837191354318991) (lf 7600959373956556062766) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924949019) (lf 141299189956630) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029675162) (lf 111061009776666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375377)) (node (node (lf 52228882915343) (lf 8855419040162426601526) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 1098987171535028294) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 127554355527702) (lf 66527500509225) (lf 66527500509225)) (lf 3293521)) (node (node (lf 1523886) (lf 8043744299713359953998) (lf 1523886) (lf 1523886)) (node (lf 5436465227) (lf 111061681373258) (lf 5436465227) (lf 5436465227)) (node (lf 16577880243) (lf 1126029660221554796) (lf 16577880243) (lf 16577880243)) (lf 981897981551394894)) (node (node (lf 133603213631667) (lf 137449759113338) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 909824990659559474) (lf 134705007206611) (lf 134705007206611)) (lf 67627146502203) (lf 8043744273325080887326)))) (node (node (node (node (lf 13355835527) (lf 8855256902879259574312) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 1157509776159227918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 90169483116558) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245805)) (node (node (lf 47832447000599) (lf 9298239972726016966702) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 141299190890546) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 115459861659686) (lf 6375989279) (lf 6375989279)) (lf 3408159)) (node (node (lf 98967590600869) (lf 8043744288718243676218) (lf 98967590600869) (lf 98967590600869)) (node (lf 127007486173319) (lf 1157562558757945448) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 6567788572444494970906) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 8707709976289488437388) (lf 9372081013107238862932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965263) (lf 1098989368880562250) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 8560235117180634153034) (lf 69827109511255) (lf 69827109511255)) (lf 7896134284241535614992))) (node (node (node (lf 112710479126669) (lf 9371873823335123632168) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322663) (lf 10805788698) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 1125990076326559758) (lf 14564368585) (lf 14564368585)) (lf 1153061709118619838)) (node (node (lf 50029859676187) (lf 9150666023434607001652) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 1157533967026012198) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 134153707094086) (lf 2105567) (lf 2105567)) (lf 3326259)) (node (node (lf 127005875364007) (lf 8855365006862502707272) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874766045320) (lf 134149814943860) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8523751531) (lf 909824992270172210) (lf 8523751531) (lf 8523751531)) (lf 3178869)) (node (node (lf 7583703087) (lf 9298276037806919712880) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 14094008402) (lf 14027399313) (lf 14027399313)) (lf 9372063017957968363734) (lf 9371657643955939688476))) (node (node (node (lf 87420906365063) (lf 9150503889449974857772) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416639145) (lf 15839010924) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 13288128534) (lf 138003542139091) (lf 138003542139091)) (lf 3285391)) (node (node (lf 981886983818403986) (lf 8855364996966898057270) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564833) (lf 1157552659529269298) (lf 1564833) (lf 1564833)) (node (lf 16242229442) (lf 137455329034356) (lf 16242229442) (lf 16242229442)) (lf 3211591)) (node (node (lf 128104447402121) (lf 9371900864724097204300) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323595) (lf 15570370664) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194609) (lf 1062960573740580938) (lf 7584194609) (lf 7584194609)) (lf 3244411)) (node (node (lf 1466419) (lf 91270270746662) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 111061681406026) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9445854497302812229816) (lf 7896026205547059920926))) (node (node (node (lf 1225023081257508878) (lf 7600977388355065577518) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12685107379) (lf 127554154201110) (lf 12685107379) (lf 12685107379)) (node (lf 6241869901) (lf 134150754304026) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 86441664369572614550798350) (lf 9372026953419035902006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 630857) (lf 1157562556476244038) (lf 630857) (lf 630857)) (node (lf 1621361843598065704) (lf 137449960325142) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277139)) (node (node (lf 164933992415277) (lf 9371909873022863589454) (lf 164933992415277) (lf 164933992415277)) (node (lf 43435743043599) (lf 134151425556596) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 8707755006783841157158) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1117024662070427760)) (node (node (lf 1089973376620331187) (lf 2105484) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134154915848402) (lf 1062958373106712646) (lf 134154915848402) (lf 134154915848402)) (lf 13946306040904549089338) (lf 9298239963929923944478)))) (node (node (node (node (lf 110510650499207) (lf 7600896320263237877800) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339772796967) (lf 1157516373229092878) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568621101266) (lf 738675010813771790) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445872513899808129212)) (node (node (lf 1252047979033067543) (lf 9372080992216517935150) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091067) (lf 115459728089170) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 135251071254566) (lf 14967070879) (lf 14967070879)) (lf 3260711)) (node (node (lf 1368103) (lf 9371909862027747311674) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1126029660020228204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 9224434971037418749978) (lf 62129722466349) (lf 62129722466349)) (lf 3309929)) (node (node (lf 11142112670088899641358) (lf 9371927891819419615318) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965257) (lf 9530605582) (lf 7583965257) (lf 7583965257)) (lf 1684415537923154006) (lf 9150666003643397701648))) (node (node (node (lf 112160656195725) (lf 9298122875837170237480) (lf 112160656195725) (lf 112160656195725)) (node (lf 1107986675685277862) (lf 2105508) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564270233) (lf 9076599803072016171022) (lf 14564270233) (lf 14564270233)) (lf 2105473)) (node (node (lf 87421711769747) (lf 7896044233139708969014) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325179) (lf 1157552658723962918) (lf 17114325179) (lf 17114325179)) (node (lf 2105565) (lf 129755928952906) (lf 2105565) (lf 2105565)) (lf 3359035)) (node (node (lf 1035927981128999046) (lf 8043744296414825070664) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1486246157188956235) (lf 90169484050446) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7583948847) (lf 1098976176620077106) (lf 7583948847) (lf 7583948847)) (lf 3309943)) (node (node (lf 7583703081) (lf 141300532297761) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 16509927542) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9372063017957162926262) (lf 9371864809538799108124))) (node (node (node (lf 113811198713999) (lf 9298140892434703007788) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 16510099574) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 15838576662) (lf 138003676356819) (lf 138003676356819)) (lf 3449251)) (node (node (lf 10478164998020239958042) (lf 7896161326730020814902) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105533) (lf 1107983375673507890) (lf 2105533) (lf 2105533)) (node (lf 16577781959) (lf 801725399422943254) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 6789194545579406164104) (lf 9298140910026889052236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871693) (lf 16778330234) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011597390000) (lf 1044950573277577298) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3416479)) (node (node (lf 168229171789875) (lf 111061480046666) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206034056095482002) (lf 135250937217142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 69827377979483) (lf 9371783745845017919518))) (node (node (node (lf 79724190736521) (lf 7896134300734210031662) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001528610995) (lf 141303753916438) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853205) (lf 11946721330) (lf 14832853205) (lf 14832853205)) (lf 3326231)) (node (node (lf 999903581619609754) (lf 8855337977568157040698) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 1157559258209747018) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 1062958370958917654) (lf 136904835670185) (lf 136904835670185)) (lf 3318163)) (node (node (lf 15906250925) (lf 9371927887421373104206) (lf 15906250925) (lf 15906250925)) (node (lf 5302181903) (lf 945847190340386854) (lf 5302181903) (lf 5302181903)) (node (lf 66528305913909) (lf 9224281855247157641254) (lf 66528305913909) (lf 66528305913909)) (lf 6198817656675055681552)) (node (node (lf 1482805) (lf 17248321676) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 1107996568403755082) (lf 48934106587159) (lf 48934106587159)) (lf 138005018534075) (lf 7379481348182792060968))))) (node (node (node (node (node (lf 1597575) (lf 9150368779262130241576) (lf 1597575) (lf 1597575)) (node (lf 101716973740197) (lf 141302814572648) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907479) (lf 84671925010446) (lf 65427317907479) (lf 65427317907479)) (lf 1144052310303523002)) (node (node (lf 7674638256168252833928) (lf 9371873826633658515502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845856923) (lf 1157536165243994138) (lf 16845856923) (lf 16845856923)) (node (lf 16980353237) (lf 15839035500) (lf 16980353237) (lf 16980353237)) (lf 3195163)) (node (node (lf 270361) (lf 7896134307331279798330) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 1157554860700041298) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621220008) (lf 909817295017689114) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490145)) (node (node (lf 15906349229) (lf 9372062995410194464846) (lf 15906349229) (lf 15906349229)) (node (lf 113813078204559) (lf 1125991175435534374) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 9224471006431507546150) (lf 139104664576181) (lf 139104664576181)) (lf 9371729694952907980816))) (node (node (node (lf 110512261243017) (lf 8043681228427855724584) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633159703) (lf 1157552657113350158) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 891802895702867982) (lf 8120901719) (lf 8120901719)) (lf 8523833439)) (node (node (lf 1261056277933719577) (lf 9297978767246163886132) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091053) (lf 141303754293366) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 127555295051826) (lf 14966972575) (lf 14966972575)) (lf 3457321)) (node (node (lf 161631833538599) (lf 9150666026733141884986) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729796874311) (lf 78074721927182) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944845393964) (lf 945847192219435046) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3285391)) (node (node (lf 11745419407) (lf 9372062999808240975958) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 1146902) (lf 14027448521) (lf 14027448521)) (lf 140204444672231) (lf 9371765728147973521432))) (node (node (node (lf 1171471) (lf 9150666016837537234984) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 13288874054) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905995) (lf 9224434964440348983310) (lf 52232909905995) (lf 52232909905995)) (lf 2105599)) (node (node (lf 102815008776339) (lf 8855337975369133785142) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325151) (lf 1157562554328760358) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 129756465823826) (lf 2105553) (lf 2105553)) (lf 3440961)) (node (node (lf 1333122668064800809) (lf 8855419050058031251528) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 119860459299010) (lf 10335879194) (lf 119860459299010) (lf 119860459299010)) (node (lf 1648386740367212622) (lf 1044943976207810630) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3449251)) (node (node (lf 16174686383) (lf 88520216608782) (lf 16174686383) (lf 16174686383)) (node (lf 118211795902611) (lf 137448349712406) (lf 118211795902611) (lf 118211795902611)) (lf 66528440295481) (lf 9372026939125384740892))) (node (node (node (lf 783713206245908614) (lf 7600878309163263246382) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1531963) (lf 17248321558) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 91269800181786) (lf 138003407790235) (lf 138003407790235)) (lf 3211535)) (node (node (lf 990895282853224588) (lf 9150548930943806783542) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 1157552660871446598) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 108862657576982) (lf 66528037642313) (lf 66528037642313)) (lf 3293515)) (node (node (lf 12483674284) (lf 9298276018015710412876) (lf 12483674284) (lf 12483674284)) (node (lf 8707854109071898132620) (lf 91270472073254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 1099005863434027112) (lf 16443662515) (lf 16443662515)) (lf 981894683016511560)) (node (node (lf 133603213615283) (lf 141303082975340) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045651) (lf 1107976777194455078) (lf 64327672045651) (lf 64327672045651)) (lf 69827243630683) (lf 8855364983772758523934)))) (node (node (node (node (lf 11208302727) (lf 7379517376979811090472) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 141304022532218) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 129751902421006) (lf 135804250415315) (lf 135804250415315)) (lf 68727732019261)) (node (node (lf 115460667555987) (lf 9150548926545760272430) (lf 115460667555987) (lf 115460667555987)) (node (lf 8389107765) (lf 1157560354500165658) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 97867675353126) (lf 8523604059) (lf 8523604059)) (lf 3391773)) (node (node (lf 1319065) (lf 9298086856935755857978) (lf 1319065) (lf 1319065)) (node (lf 118210990497927) (lf 1157554862176436328) (lf 118210990497927) (lf 118210990497927)) (node (lf 1007723) (lf 1098968479367594010) (lf 1007723) (lf 1007723)) (lf 3195235)) (node (node (lf 103915460010125) (lf 9298239993616737894484) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378728590) (lf 1107994369112064070) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135041812513849524) (lf 9003056051943247773766) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7600959357463881646096))) (node (node (node (lf 900812294652502150) (lf 8855364989270316662824) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015642841255) (lf 1157562552718147598) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384981) (lf 1062939681543258126) (lf 14564384981) (lf 14564384981)) (lf 140204578889951)) (node (node (lf 972878685320454280) (lf 9371909858729212428340) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 801732003941990438) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 137450899849266) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 127005875314855) (lf 8855355999663247949896) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874766045382) (lf 108861047504966) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131957301805228) (lf 1107976778805067814) (lf 131957301805228) (lf 131957301805228)) (lf 3441009)) (node (node (lf 3288719405) (lf 9372026973210245202010) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 11946524722) (lf 16174948557) (lf 16174948557)) (lf 140204310323415) (lf 9372026936926361485336))) (node (node (node (lf 43433863667727) (lf 9372080988917983051816) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 17248698450) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 1343510) (lf 67626072694811) (lf 67626072694811)) (lf 3187075)) (node (node (lf 837756402579759250) (lf 9150503894947532996662) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564861) (lf 1157536166854606898) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 134156257230956) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 128104447402149) (lf 9372062992111659581512) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315497035) (lf 13288669254) (lf 7315497035) (lf 7315497035)) (node (lf 1974385) (lf 1126008769500627014) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 11879653521) (lf 17248092182) (lf 11879653521) (lf 11879653521)) (node (lf 120410953375891) (lf 91270472106022) (lf 120410953375891) (lf 120410953375891)) (lf 136905775554793) (lf 9371729702649489375262))) (node (node (node (lf 927837191354310790) (lf 8855337970971087274030) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11584834534455804051482) (lf 141300532297750) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956933029609626) (lf 115459056353306) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408145)) (node (node (lf 34636696838159) (lf 9298140897932261146678) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663171) (lf 1157559257941311558) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098120) (lf 129753378816022) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3162451)) (node (node (lf 1417261) (lf 8855401038958056620110) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 115459727884370) (lf 5436465223) (lf 5436465223)) (node (lf 16846315731) (lf 1108019659758551156) (lf 16846315731) (lf 16846315731)) (lf 981902379597906006)) (node (node (lf 133602945163411) (lf 141304022499450) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269854716114) (lf 1098976175009464370) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 13946306041455445885018) (lf 9298140884738121613342)))) (node (node (node (node (lf 13356032135) (lf 9150404808059149271080) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675520925874) (lf 90170759168014) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804653068487) (lf 747675606019391502) (lf 135804653068487) (lf 135804653068487)) (lf 139105067245789)) (node (node (lf 47832447049751) (lf 9372026949020989390894) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 108862658322502) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 127554489745446) (lf 14967070935) (lf 14967070935)) (lf 3522847)) (node (node (lf 11544101029) (lf 8855401027962940342330) (lf 11544101029) (lf 11544101029)) (node (lf 8486466157489772093634) (lf 1099008062255956076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 9076545766473557393434) (lf 68727060930667) (lf 68727060930667)) (lf 3342691)) (node (node (lf 1433647) (lf 8855419057754612645974) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1126010966644834378) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 9076861044835752968266) (lf 69827109511223) (lf 69827109511223)) (lf 8855364976076177129488))) (node (node (node (lf 112711552868493) (lf 8043744278822639026216) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096552530086) (lf 1343521) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711885013) (lf 9076545759876487626766) (lf 16711885013) (lf 16711885013)) (lf 9445881521099733975230)) (node (node (lf 50031738724379) (lf 9372026952319524274228) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1157536166049300518) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 135253218738246) (lf 1826977) (lf 1826977)) (lf 3391797)) (node (node (lf 127005338427527) (lf 9150512912042392404040) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 135249326571638) (lf 1663051) (lf 1663051)) (node (lf 7584178223) (lf 945853789289201714) (lf 7584178223) (lf 7584178223)) (lf 3211639)) (node (node (lf 3288702993) (lf 9372063014101892137072) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 15570403432) (lf 16174948497) (lf 16174948497)) (lf 9372063017957968363702) (lf 7896026204447548293148))) (node (node (node (lf 96216999387271) (lf 9371864818334892130348) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639129) (lf 17248911468) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 13556596758) (lf 138003542139083) (lf 138003542139083)) (lf 3318163)) (node (node (lf 981886983952621714) (lf 9150512902146787754038) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105535) (lf 1157554858552557618) (lf 2105535) (lf 2105535)) (node (lf 16577798375) (lf 137455463252086) (lf 16577798375) (lf 16577798375)) (lf 3227975)) (node (node (lf 97318121808009) (lf 8855401037858544992332) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 15838806124) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279994892218925104) (lf 1098989370759610442) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342715)) (node (node (lf 32439284441139) (lf 141299190661170) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 115459727917138) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9445854497302006923448) (lf 9150404802561591132190))) (node (node (node (lf 10035389090458612408334) (lf 8043699246124900122670) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685107355) (lf 141302814277654) (lf 12685107355) (lf 12685107355)) (node (lf 8389369947) (lf 135250265948186) (lf 8389369947) (lf 8389369947)) (lf 3227927)) (node (node (lf 105014032031887) (lf 9298276005921082507318) (lf 105014032031887) (lf 105014032031887)) (node (lf 696393) (lf 1157540566511796298) (lf 696393) (lf 696393)) (node (lf 136905372803303) (lf 1062940778772611094) (lf 136905372803303) (lf 136905372803303)) (lf 3293523)) (node (node (lf 1351139265865973805) (lf 8855419053356566134862) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 6375989323) (lf 135250937184374) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 9002902911963730853926) (lf 2007157) (lf 2007157)) (lf 1135039060579942512)) (node (node (lf 1089971177462849682) (lf 17248124950) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134155184283858) (lf 1098987170125742150) (lf 134155184283858) (lf 134155184283858)) (lf 139105067229371) (lf 9372026940224896368670)))) (node (node (node (node (lf 92919001325703) (lf 8855274917277769089064) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339772796951) (lf 1157522970298957838) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270019068102) (lf 6125012664882062114830) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445872510601273245884)) (node (node (lf 1252047979033116695) (lf 7527091336166825705524) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 141301338374226) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 137450094542886) (lf 14967038159) (lf 14967038159)) (lf 3309863)) (node (node (lf 30239724216359) (lf 8855419042361449857082) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1157562559026380908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792233005) (lf 9224480007033692536858) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 11879702695) (lf 9150666042126304673878) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 90169484083214) (lf 5436416017) (lf 5436416017)) (lf 1684415537923153974) (lf 9372026932528314974224))) (node (node (node (lf 112161729937549) (lf 9371909852132142661672) (lf 112161729937549) (lf 112161729937549)) (node (lf 1107989974287311014) (lf 11141390374) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 9224173755661961019406) (lf 16711884953) (lf 16711884953)) (lf 1056895)) (node (node (lf 102815008792731) (lf 8043618185729653817398) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 1157554857747251238) (lf 12819292335) (lf 12819292335)) (node (lf 1810593) (lf 134153975529546) (lf 1810593) (lf 1810593)) (lf 3391803)) (node (node (lf 1035927981531652230) (lf 8855401035659521736776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486246157188972619) (lf 747675612596191246) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8523702351) (lf 1107983375874834482) (lf 8523702351) (lf 8523702351)) (lf 3342711)) (node (node (lf 7583703057) (lf 141300800765985) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 16778363002) (lf 185823237144659) (lf 185823237144659)) (lf 9372058511608756486326) (lf 8855419025868775440412))) (node (node (node (lf 96217938911367) (lf 9372026947921477763116) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416524441) (lf 17248993398) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 16375513110) (lf 138003676356811) (lf 138003676356811)) (lf 3482023)) (node (node (lf 1279072875734892573) (lf 9150539923744552026166) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1515697) (lf 1157560356110778418) (lf 1515697) (lf 1515697)) (node (lf 16577781927) (lf 1107970178647539734) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 8560118009301034123428) (lf 9371927886321861476428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323533) (lf 11006967830) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153054011328954544) (lf 1062964971787092050) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3383707)) (node (node (lf 168229171806259) (lf 141300801273930) (lf 168229171806259) (lf 168229171806259)) (node (lf 1744981) (lf 137449960472698) (lf 1744981) (lf 1744981)) (lf 69827377979451) (lf 7600959365160463040542))) (node (node (node (lf 97316511015049) (lf 8043708253324154880046) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845889723) (lf 141304022384662) (lf 16845889723) (lf 16845889723)) (node (lf 14832853197) (lf 13288898630) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 8191210140627843104910) (lf 9150485882748046737466) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 1107996569813041226) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465800) (lf 1126010965704917014) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375457)) (node (node (lf 12684992677) (lf 9150666037728258162766) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 1044926382142717990) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 8707908129171172032550) (lf 68727329169461) (lf 68727329169461)) (lf 7379409277394614468624)) (node (node (lf 64325255864371) (lf 141298385387558) (lf 64325255864371) (lf 64325255864371)) (node (lf 65427317907539) (lf 1126010966913269834) (lf 65427317907539) (lf 65427317907539)) (lf 1144052860663513306) (lf 7600842277067709333544))))) (node (node (node (node (node (lf 1597587) (lf 9297942731852075089960) (lf 1597587) (lf 1597587)) (node (lf 134702591025331) (lf 141303083008108) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 11007016974) (lf 65426780905495) (lf 65426780905495)) (lf 2072701)) (node (node (lf 12013756563) (lf 9371900848231422787630) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1157540563290570778) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 16375906420) (lf 16980353229) (lf 16980353229)) (lf 3244315)) (node (node (lf 270353) (lf 8043708259921224646714) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 1157559258746617938) (lf 127007486189767) (lf 127007486189767)) (node (lf 893035) (lf 945846092036718618) (lf 893035) (lf 893035)) (lf 3514795)) (node (node (lf 15906218125) (lf 9372081009808703979598) (lf 15906218125) (lf 15906218125)) (node (lf 122609439694991) (lf 945853787410153522) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461982863572) (lf 8707809056576439468082) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7896026197850478526480))) (node (node (node (lf 756688309946753158) (lf 9371846801737359360040) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 93694038668630720082395158) (lf 1157554856136638478) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901717) (lf 909817294212382734) (lf 8120901717) (lf 8120901717)) (lf 8523833407)) (node (node (lf 101165808427144) (lf 9371765743541136310324) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228341791) (lf 137449960644730) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 129754318340146) (lf 17114587295) (lf 17114587295)) (lf 3506473)) (node (node (lf 100617059377319) (lf 9298239979323086733370) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 1147016) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127393965) (lf 1044926384021766182) (lf 139104127393965) (lf 139104127393965)) (lf 3309935)) (node (node (lf 12819226767) (lf 9372081014206750490710) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 10335911962) (lf 16174948559) (lf 16174948559)) (lf 140204444672215) (lf 9371864807339775852568))) (node (node (node (lf 25840603766799) (lf 9298239969427482083368) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 17248600134) (lf 3825639465) (lf 3825639465)) (node (lf 52232909905947) (lf 9224470993237368012814) (lf 52232909905947) (lf 52232909905947)) (lf 2105597)) (node (node (lf 120407194820755) (lf 9150485880549023481910) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 891810593559330866) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 137453047332946) (lf 1712289) (lf 1712289)) (lf 3473729)) (node (node (lf 97318121824421) (lf 9150666034429723279432) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860593516738) (lf 1343624) (lf 119860593516738) (lf 119860593516738)) (node (lf 1648386740367212590) (lf 1062958374717325382) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3473785)) (node (node (lf 11879686313) (lf 141296774742030) (lf 11879686313) (lf 11879686313)) (node (lf 133605361361107) (lf 90170289389594) (lf 133605361361107) (lf 133605361361107)) (lf 113643749955258445950812216) (lf 9372080982320913285148))) (node (node (node (lf 927828394321764486) (lf 7896026214343152943150) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33539064487963) (lf 91270269943830) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675210) (lf 97866870046746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303)) (node (node (lf 1302559) (lf 9298122883533751631926) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 1062958374515998790) (lf 2105505) (lf 2105505)) (node (lf 66528037642281) (lf 111061680865302) (lf 66528037642281) (lf 66528037642281)) (lf 3342667)) (node (node (lf 1425580) (lf 9372062994310682837068) (lf 1425580) (lf 1425580)) (node (lf 1062970472298815628) (lf 97867541839922) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16846348531) (lf 1126027461198299240) (lf 16846348531) (lf 16846348531)) (lf 1144026468625399884)) (node (node (lf 133602810945683) (lf 134151224230004) (lf 133602810945683) (lf 133602810945683)) (node (lf 7852433491) (lf 1125991175703969830) (lf 7852433491) (lf 7852433491)) (lf 69827243630651) (lf 9150512888952648220702)))) (node (node (node (node (lf 13355786375) (lf 7600878305864728363048) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 17248141326) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 137448483930126) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672658288700)) (node (node (lf 30238650343447) (lf 9371909855430677545006) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 1157562553523453978) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 108862791794726) (lf 6376087583) (lf 6376087583)) (lf 3440925)) (node (node (lf 1319057) (lf 9371873833230728282170) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 1157559260223012968) (lf 127008023109831) (lf 127008023109831)) (node (lf 876619) (lf 1107975678622351386) (lf 876619) (lf 876619)) (lf 3228003)) (node (node (lf 130303739076749) (lf 9372026969911710318676) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480378695822) (lf 1126008767621578822) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982617780) (lf 9224434995226674561094) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9150485859658302554128))) (node (node (node (lf 900812294652559497) (lf 9150512894450206359592) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802505322675) (lf 1318934) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564384969) (lf 1098968478562287630) (lf 14564384969) (lf 14564384969)) (lf 140204578889919)) (node (node (lf 1269787) (lf 8855419039062914973748) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1157522971909570598) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 111063962566726) (lf 1827033) (lf 1827033)) (lf 3277107)) (node (node (lf 127004935774343) (lf 9371864833728054919240) (lf 127004935774343) (lf 127004935774343)) (node (lf 972891882211819656) (lf 111060070760522) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 138554371571884) (lf 1125991177314582566) (lf 138554371571884) (lf 138554371571884)) (lf 3457393)) (node (node (lf 3288719401) (lf 9372063002007264231514) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 13288702022) (lf 14027432081) (lf 14027432081)) (lf 140204310323383) (lf 9372062965723380514840))) (node (node (node (lf 1216014782356914191) (lf 9371765739143089799212) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639513) (lf 15570575464) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 11140382742) (lf 67626072629275) (lf 67626072629275)) (lf 3219847)) (node (node (lf 981871590655615122) (lf 9371864823832450269238) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 945853789087875122) (lf 1564857) (lf 1564857)) (node (lf 1892547) (lf 135255768875116) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 101716168335497) (lf 9372081006510169096264) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 13557104714) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194665) (lf 945866983428735050) (lf 7584194665) (lf 7584194665)) (lf 3195259)) (node (node (lf 16174686377) (lf 11006967841) (lf 16174686377) (lf 16174686377)) (node (lf 133605092909203) (lf 97867541872690) (lf 133605092909203) (lf 133605092909203)) (lf 136905775554777) (lf 7527091324072197799966))) (node (node (node (lf 1187857) (lf 9150485876150976970798) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025091610) (lf 141300800765974) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224362949183415074970) (lf 127553684439066) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440913)) (node (node (lf 52231030431767) (lf 9150666024534118629430) (lf 52231030431767) (lf 52231030431767)) (node (lf 1728707) (lf 1157560357452955718) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098088) (lf 134151425392662) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195219)) (node (node (lf 164930771091501) (lf 9150548944137946316878) (lf 164930771091501) (lf 164930771091501)) (node (lf 44535523106831) (lf 127554355789928) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315699) (lf 1126034058268065908) (lf 16846315699) (lf 16846315699)) (lf 1080983770423492698)) (node (node (lf 133603213598867) (lf 141296774774798) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960776315090) (lf 1107983374264221746) (lf 120960776315090) (lf 120960776315090)) (lf 13946306041455445753914) (lf 9371927861033094037534)))) (node (node (node (node (lf 891803995215036551) (lf 9371765736944066543656) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1098981675520925860) (lf 141298251186190) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571270) (lf 801718802353143822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131196)) (node (node (lf 1252030385236410391) (lf 9298276001523035996206) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107373) (lf 141300533067846) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 129753513033766) (lf 14967070927) (lf 14967070927)) (lf 3211559)) (node (node (lf 12080971941) (lf 9150548933142830039098) (lf 12080971941) (lf 12080971941)) (node (lf 7896134315035445444742) (lf 1157559260491448428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930637) (lf 9076599809669085937690) (lf 68727060930637) (lf 68727060930637)) (lf 3178857)) (node (node (lf 3154436111) (lf 9150566962934502342742) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 1126027459319251048) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 9224434997425697816650) (lf 66528440148023) (lf 66528440148023)) (lf 9150512881256066826256))) (node (node (node (lf 112711552966797) (lf 8855401018067335692328) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 1343649) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 9224119712466432475150) (lf 14564368537) (lf 14564368537)) (lf 1153061709118423230)) (node (node (lf 50031738740763) (lf 9372062981116543303732) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 1157540564095877158) (lf 12819325103) (lf 12819325103)) (node (lf 1810649) (lf 137452242026566) (lf 1810649) (lf 1810649)) (lf 3424565)) (node (node (lf 819750800968704134) (lf 9298086864632337252424) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12175328519692063703115) (lf 137448349827194) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8523751503) (lf 1044932981091532850) (lf 8523751503) (lf 8523751503)) (lf 3252619)) (node (node (lf 7583703085) (lf 9372081028500401651824) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 15838838892) (lf 1728595) (lf 1728595)) (lf 9372063017957968232630) (lf 9371765730346996776988))) (node (node (node (lf 113809185431687) (lf 7896134299634698403884) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622761) (lf 16375881844) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 14093533206) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 1286173) (lf 9298086854736732602422) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 1098976176418750514) (lf 1548465) (lf 1548465)) (node (lf 15638257863) (lf 90170288455702) (lf 15638257863) (lf 15638257863)) (lf 3260743)) (node (node (lf 101716168319113) (lf 9298122895628379537484) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629963) (lf 16375677044) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057856689) (lf 1107996570014367818) (lf 132507057856689) (lf 132507057856689)) (lf 3375485)) (node (node (lf 1378133375436881971) (lf 108862456791110) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8929188018558074372242) (lf 127554355822696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2056315) (lf 9371765731446508404766))) (node (node (node (lf 10035389090458612408334) (lf 9298077843139431333934) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16845873339) (lf 141303082745878) (lf 16845873339) (lf 16845873339)) (node (lf 8389369933) (lf 137449289236506) (lf 8389369933) (lf 8389369933)) (lf 3277079)) (node (node (lf 855771900802187406) (lf 9372062982216054931510) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 696397) (lf 1157552661139882058) (lf 696397) (lf 696397)) (node (lf 128108608430249) (lf 1125991174495322134) (lf 128108608430249) (lf 128108608430249)) (lf 3342675)) (node (node (lf 11879686309) (lf 9150566958536455831630) (lf 11879686309) (lf 11879686309)) (node (lf 5302214671) (lf 137449960439930) (lf 5302214671) (lf 5302214671)) (node (lf 68727597867093) (lf 9076689888258703278118) (lf 68727597867093) (lf 68727597867093)) (lf 1144046259834699888)) (node (node (lf 1089973376486105234) (lf 88521021947930) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134155184308437) (lf 1107994369380499526) (lf 134155184308437) (lf 134155184308437)) (lf 139105067032763) (lf 9298275992726942973982)))) (node (node (node (node (lf 110512261111943) (lf 9150422822457658785832) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239992635415) (lf 1157533965415399438) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568621101254) (lf 6567734522651896659982) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2089087)) (node (node (lf 1253401) (lf 7896026217641687826484) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 141302814769256) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 108863597101106) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 1324087980348211239) (lf 9150566947541339553850) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 1157560360539963508) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408012) (lf 801732004143317030) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3244397)) (node (node (lf 11879702671) (lf 9298239994716249522262) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 747675612864626702) (lf 7583965201) (lf 7583965201)) (lf 1684412239320891446) (lf 9298275985030361579536))) (node (node (node (lf 918828892453732493) (lf 8855419032465845207080) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974220161190) (lf 17248337958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 9002902898769591320590) (lf 1794139) (lf 1794139)) (lf 1056893)) (node (node (lf 102814874558611) (lf 8855274924974350483510) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325175) (lf 1157559255793827878) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 135253487173706) (lf 1777873) (lf 1777873)) (lf 3440955)) (node (node (lf 1384489) (lf 9150548940839411433544) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 891790800672309262) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523702319) (lf 1125997774384349234) (lf 8523702319) (lf 8523702319)) (lf 3375481)) (node (node (lf 11879702701) (lf 141303753916449) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 11007000598) (lf 185823505580115) (lf 185823505580115)) (lf 2039929) (lf 9298140883638609985564))) (node (node (node (lf 113810124955783) (lf 9298276000423524368428) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622825) (lf 16778535034) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855819) (lf 16509747222) (lf 138003407855819) (lf 138003407855819)) (lf 3514795)) (node (node (lf 121508719730843) (lf 9371900852629469298742) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 1157562555134066738) (lf 1515681) (lf 1515681)) (node (lf 15503777959) (lf 1125984577425457174) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 8560118009301034123400) (lf 9150666036628746534988) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629901) (lf 91268592222230) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 1098993768806121554) (lf 16577896691) (lf 16577896691)) (lf 3506559)) (node (node (lf 102816619602099) (lf 115459526557778) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973385299) (lf 801732002532704294) (lf 5973385299) (lf 5973385299)) (lf 68727732002907) (lf 9150485867354883948574))) (node (node (node (lf 114908697059465) (lf 8855364992568851546158) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550824091) (lf 1157516374034399258) (lf 12550824091) (lf 12550824091)) (node (lf 16980353243) (lf 13557334090) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 999903581619609742) (lf 8043699252721969889338) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 179225630408775) (lf 1157560357721391178) (lf 179225630408775) (lf 179225630408775)) (node (lf 1117024664621465768) (lf 747687708432056346) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3408225)) (node (node (lf 11611185293) (lf 9298239990318203011150) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 1062940780652232742) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768820) (lf 9003074048749571244070) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7895918111459421437968)) (node (node (lf 11363716799950966136882) (lf 97867340546098) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003847) (lf 1099008060846669932) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663513274) (lf 7895990182247599030312))))) (node (node (node (node (node (lf 13020315782) (lf 9371729708147047514152) (lf 13020315782) (lf 13020315782)) (node (lf 103915996995749) (lf 141303619879028) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 91268994875406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084845)) (node (node (lf 14161240211) (lf 8043744282121173909550) (lf 14161240211) (lf 14161240211)) (node (lf 4094124085) (lf 1157552657918656538) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 16510124150) (lf 14832738461) (lf 14832738461)) (lf 3277083)) (node (node (lf 1319071) (lf 8855364999165921312826) (lf 1319071) (lf 1319071)) (node (lf 113812943986823) (lf 1157560358258262098) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255283307) (lf 1044925283839049754) (lf 8255283307) (lf 8255283307)) (lf 3539297)) (node (node (lf 97318390243469) (lf 9371909876321398472788) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480378728646) (lf 1062958372838277190) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135043461982863540) (lf 9003074055346641010738) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 9150404794865009737744))) (node (node (node (lf 900803498022609030) (lf 9371864816135868874792) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 135802102669491) (lf 1157559254183215118) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 945846091231412238) (lf 8120901705) (lf 8120901705)) (lf 8523800671)) (node (node (lf 118759605141657) (lf 9298059832039456702516) (lf 118759605141657) (lf 118759605141657)) (node (lf 8523341883) (lf 137449960382586) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 134152364916786) (lf 761937) (lf 761937)) (lf 3391789)) (node (node (lf 96218610196615) (lf 9372026955618059157562) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125705) (lf 11007000712) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554573168844) (lf 1062940782531280934) (lf 138554573168844) (lf 138554573168844)) (lf 3342703)) (node (node (lf 105015105872015) (lf 9150666044325327929434) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 1343628) (lf 14027448465) (lf 14027448465)) (lf 140204444672183) (lf 8043744270026546003992))) (node (node (node (lf 43432789811215) (lf 9372026945722454507560) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 13557309514) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694859) (lf 9224480000436622770190) (lf 67626072694859) (lf 67626072694859)) (lf 2105593)) (node (node (lf 120409073901723) (lf 9371846809433940754486) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 1157533967831318578) (lf 466993) (lf 466993)) (node (lf 9445732885817342951584) (lf 135255500439656) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522881)) (node (node (lf 101716168335525) (lf 9298239987019668127816) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 11141185574) (lf 1679437) (lf 1679437)) (node (lf 1648379043382935598) (lf 1098987171736354886) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3506553)) (node (node (lf 11879686289) (lf 1319048) (lf 11879686289) (lf 11879686289)) (node (lf 120410819158163) (lf 747682209934393370) (lf 120410819158163) (lf 120410819158163)) (lf 113643749955258445145505848) (lf 7600842271570151194654))) (node (node (node (lf 927837190414786694) (lf 9150404811357684154414) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34638576115739) (lf 141298384551958) (lf 34638576115739) (lf 34638576115739)) (node (lf 8191345281055680184474) (lf 108861986488346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293455)) (node (node (lf 17044242358287) (lf 9371909859828724056118) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 1157554859894734918) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129453998121) (lf 115459727441942) (lf 62129453998121) (lf 62129453998121)) (lf 3391821)) (node (node (lf 1523884) (lf 9372081008709192351820) (lf 1523884) (lf 1523884)) (node (lf 1695823) (lf 108862658117702) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1099008062457282668) (lf 16577880275) (lf 16577880275)) (lf 963883583041880142)) (node (node (lf 102816619585683) (lf 141303754063990) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771155) (lf 891810592150044722) (lf 134704738771155) (lf 134704738771155)) (lf 69827243499579) (lf 9371873817837565493278)))) (node (node (node (node (lf 11208351879) (lf 7896026211044618059816) (lf 11208351879) (lf 11208351879)) (node (lf 846777897163571364) (lf 141296773808142) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976631495) (lf 693632409685639182) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792886373586534460)) (node (node (lf 47830836387863) (lf 9150666020136072118318) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 141298385584166) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 111061815083046) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 99517413531813) (lf 8855392020763685584954) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151111) (lf 1157560359734657128) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266891) (lf 1125990077131866138) (lf 8255266891) (lf 8255266891)) (lf 3260771)) (node (node (lf 130304812884109) (lf 9372062998708729348180) (lf 130304812884109) (lf 130304812884109)) (node (lf 999912930287337614) (lf 945866981549686858) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 9224471024023693590598) (lf 2023543) (lf 2023543)) (lf 9371864802941729341456))) (node (node (node (lf 95118293082253) (lf 9298086847040151207976) (lf 95118293082253) (lf 95118293082253)) (node (lf 135801968418983) (lf 2105366) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 1107975677817045006) (lf 16711885015) (lf 16711885015)) (lf 140204578693311)) (node (node (lf 32437673631771) (lf 9371927873127721943092) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 891803996489564198) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 129755660517446) (lf 1827025) (lf 1827025)) (lf 3309875)) (node (node (lf 100617059360903) (lf 8043708267617806041160) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769480) (lf 129751768432748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135039063399170220) (lf 891810593760657458) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3482023)) (node (node (lf 3288719377) (lf 9372081016405773746266) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 13557137482) (lf 16174948553) (lf 16174948553)) (lf 135805189939383) (lf 9372080980121890029592))) (node (node (node (lf 1216014783430770703) (lf 8043699245025388494892) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639157) (lf 17248878696) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 11945787414) (lf 121510733439179) (lf 121510733439179)) (lf 3252619)) (node (node (lf 981886983952629915) (lf 7896134305132256542774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 1157540564901183538) (lf 1564849) (lf 1564849)) (node (lf 1990851) (lf 137454792163436) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 128105521160359) (lf 9298086866831360507980) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504266) (lf 14093975634) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584194641) (lf 1044946175231066186) (lf 7584194641) (lf 7584194641)) (lf 3219847)) (node (node (lf 16174686353) (lf 17248321672) (lf 16174686353) (lf 16174686353)) (node (lf 133605361344659) (lf 108862658150470) (lf 133605361344659) (lf 133605361344659)) (lf 136905641238745) (lf 7600878300367170224158))) (node (node (node (lf 1225005489071464462) (lf 9371846805035894243374) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 11585104750433446281242) (lf 141301337702422) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9224371956382669815962) (lf 129752707727386) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457297)) (node (node (lf 86441664369572614550798358) (lf 9298239977124063477814) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5704884297) (lf 1126008769299300422) (lf 5704884297) (lf 5704884297)) (node (lf 1621357445551554600) (lf 135250937036822) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227987)) (node (node (lf 1351139265865973805) (lf 9298122896727891165262) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 5302214727) (lf 129753379045484) (lf 5302214727) (lf 5302214727)) (node (lf 16309182643) (lf 1126035157779693686) (lf 16309182643) (lf 16309182643)) (lf 1144034165206794330)) (node (node (lf 837769598330101906) (lf 1319052) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1098999269854716114) (lf 909835985775837254) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 13946297033705294348346) (lf 9150666011339979096094)))) (node (node (node (node (lf 92918464454791) (lf 7379535391378320605224) (lf 92918464454791) (lf 92918464454791)) (node (lf 1499191) (lf 747686058359308302) (lf 1499191) (lf 1499191)) (node (lf 999917878962176198) (lf 1107963581577740302) (lf 999917878962176198) (lf 999917878962176198)) (lf 9445872513900345000124)) (node (node (lf 1252047977422454807) (lf 9372062977818008420398) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107357) (lf 141300801503306) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 134151559610406) (lf 17114587355) (lf 17114587355)) (lf 3227943)) (node (node (lf 12081004709) (lf 9298122885732774887482) (lf 12081004709) (lf 12081004709)) (node (lf 8486430125394151096454) (lf 1157560360003092588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 9224173762259030786074) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)) (node (node (lf 4228243471) (lf 9298140915524447191126) (lf 4228243471) (lf 4228243471)) (node (lf 7583965261) (lf 1126034056389017716) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 9224471026222716846154) (lf 69826975031351) (lf 69826975031351)) (lf 9371873810140984098832))) (node (node (node (lf 94568470151309) (lf 9150548923247225389096) (lf 94568470151309) (lf 94568470151309)) (node (lf 1107989974287311026) (lf 1343617) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885001) (lf 8707664921597154050062) (lf 16711885001) (lf 16711885001)) (lf 1153061708849987774)) (node (node (lf 1270064576834289691) (lf 9372080995515052818484) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325087) (lf 1044926383820439590) (lf 12819325087) (lf 12819325087)) (node (lf 1810641) (lf 127556905664586) (lf 1810641) (lf 1810641)) (lf 3473719)) (node (node (lf 1035923583082487942) (lf 9371873840927309676616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1486246156383649867) (lf 9530572814) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8523751471) (lf 1062947379601047602) (lf 8523751471) (lf 8523751471)) (lf 3277175)) (node (node (lf 3288670225) (lf 9372081032898448162936) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 16375709812) (lf 50033618231379) (lf 50033618231379)) (lf 9150697582724241866934) (lf 9371783744745506291740))) (node (node (node (lf 113810124972175) (lf 8855419034664868462636) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622745) (lf 17248977012) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 15570108438) (lf 122610245066955) (lf 122610245066955)) (lf 3416479)) (node (node (lf 10478164998020239958042) (lf 9371873831031705026614) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548449) (lf 1157559256599134258) (lf 1548449) (lf 1548449)) (node (lf 15638257831) (lf 747682203089190934) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 128104447385737) (lf 8855419052257054507084) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849485) (lf 16509894774) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011597586640) (lf 1126010968523882570) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3391869)) (node (node (lf 168228903354419) (lf 141300532838470) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929206032956583854226) (lf 129753379078252) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 69827377979499) (lf 8043618172535514284062))) (node (node (node (lf 1225023082331373585) (lf 9371864819434403758126) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 12819325107) (lf 141303619682326) (lf 12819325107) (lf 12819325107)) (node (lf 8389369885) (lf 11141414950) (lf 8389369885) (lf 8389369885)) (lf 3293463)) (node (node (lf 999887088878043278) (lf 9372080996614564446262) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 178126521466952) (lf 1157554860163170378) (lf 178126521466952) (lf 178126521466952)) (node (lf 136905372803241) (lf 909824986230177814) (lf 136905372803241) (lf 136905372803241)) (lf 3490135)) (node (node (lf 11879686285) (lf 9298140911126400680014) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 891803994811842598) (lf 6375989319) (lf 6375989319)) (node (lf 68727597867061) (lf 9224263840848648126502) (lf 68727597867061) (lf 68727597867061)) (lf 1144052856904466556)) (node (node (lf 1089973376620322962) (lf 141297580081178) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 1126008767890014278) (lf 1761367) (lf 1761367)) (lf 140204578660539) (lf 9372080983420424912926)))) (node (node (node (node (lf 110511187435657) (lf 7600959370658021179432) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258023) (lf 1157536164438687758) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 9224065669270903930894) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8523833463)) (node (node (lf 10330573028833030774806) (lf 8855256909476329340980) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 141303083204716) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 111062620389426) (lf 14967038111) (lf 14967038111)) (lf 3408169)) (node (node (lf 161631296618535) (lf 9298140900131284402234) (lf 161631296618535) (lf 161631296618535)) (node (lf 5973286983) (lf 1157562559563251828) (lf 5973286983) (lf 5973286983)) (node (lf 13429788193594314407980) (lf 891803996690890790) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211631)) (node (node (lf 97318524477583) (lf 9372026971011221946454) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 801718808393170958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1684415537855774774) (lf 9372080975723843518480))) (node (node (node (lf 112161730035853) (lf 9150566937645734903848) (lf 112161730035853) (lf 112161730035853)) (node (lf 1515577) (lf 11946696754) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 8707773007988211138574) (lf 51133398278219) (lf 51133398278219)) (lf 1056889)) (node (node (lf 120407060603027) (lf 9297996782744185028662) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819226783) (lf 1107976778603741222) (lf 12819226783) (lf 12819226783)) (node (lf 2105561) (lf 137452510462026) (lf 2105561) (lf 2105561)) (lf 3506491)) (node (node (lf 57727649128487) (lf 9298122893429356281928) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982156300482) (lf 909805199181824014) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7181295663) (lf 909835987386449990) (lf 7181295663) (lf 7181295663)) (lf 3408249)) (node (node (lf 11879702697) (lf 141304022384673) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 97865930522646) (lf 185823505596499) (lf 185823505596499)) (lf 66528440393833) (lf 9371927859933582409756))) (node (node (node (lf 113811198697607) (lf 9372080991117006307372) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622809) (lf 17249026170) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 16778215446) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 990895282853224602) (lf 8043744286519220420662) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 1157536168196784198) (lf 2105529) (lf 2105529)) (node (lf 1108013067185733798) (lf 91270471270422) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3244363)) (node (node (lf 8560118009301034107016) (lf 9298239989218691383372) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1062970472298815690) (lf 97865662087190) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846332147) (lf 1108000968060878930) (lf 16846332147) (lf 16846332147)) (lf 963877533244899358)) (node (node (lf 100617462112403) (lf 141301338144850) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610195) (lf 891803995080278054) (lf 64327403610195) (lf 64327403610195)) (lf 68727732002875) (lf 9298077834343338311710))) (node (node (node (lf 7674638256168252850316) (lf 9150512897748741242926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845856947) (lf 1157522971104264218) (lf 16845856947) (lf 16845856947)) (node (lf 14832853149) (lf 14094205010) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 270367) (lf 9298077849736501100602) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 1157562556744679498) (lf 179226167279687) (lf 179226167279687)) (node (lf 1080992019110232232) (lf 801730903960600602) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440993)) (node (node (lf 15906218149) (lf 9372026966613175435342) (lf 15906218149) (lf 15906218149)) (node (lf 114912858267791) (lf 1098969577671262246) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 9076861025044543668262) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8855148803294062952464)) (node (node (lf 11363716799950966136882) (lf 141299190693938) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 47834326425623) (lf 1126029658610942060) (lf 47834326425623) (lf 47834326425623)) (lf 1144052860663316666) (lf 8043564134837543878696))))))
set_option maxRecDepth 524288 in
private def p28422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38d61808e338caa1b62341c0e7016e013c341874f0cc538c609e81131545226e44d81229413087c5048dec9c5f192432384fb09fa0c7409e82fd023e38b636b86f90d3538ae2af85849c53192432384e709d223b2713c8db0601389627384e91335388e1fe8e1f860238061df88db8da21d3c37646df8e6a1b7a0eac6450c8607542ff85fb0abe15942b5856d11b62b5c56d8acf07ca38047108a9195a638245484e018e1e194437883bb080229a246dc4b9097e0fac169811905be08d41318e0113f2387c52d86470c8637b410f86af0ca61bcc46d4e1f963a087c70f49f98c9219142948e09030a27e2700cb07043e3802710c5050991387e56b8b151c3714146ea49ff87de237246dc3e50776236c2c888dc8a670f9470841d59c3614cc25c84b103aa119c175843d09a2157c2b685f9159e2b5c0b383e5077a1bc4328870f09921414569818513fd38762b684d09c37191432184cb0bfa09fc70d4e098c9219147044e1b8a6629026fbc13d022514ce0ea843d0c8a190c6fb84cb0bfa098c2998df1149538662a68b029c2f150429b88d09be3132c0e886470c8a0b7c16c8e17077e0ef41fb83db0b0a38640ed86ab0c9a1a54090813d1be22a8270cc6470c86085c10f85b51639385e26586470c8a190c37686f30c9a194c36886af03b6076410b821f03f2161c58e84d909a616d45758b0d07ee380a70ac3f7077d379e2bb85751303076442ecdf90779166e37c86f28a67098c2cd843d0a661abc32986f307ca0ef2299c263097212c4233843d0c92191c322864303b214cc7098e15136226dc29b8535112a26040b0833d0a5221744b185191bcd38562bc8e109c1f383c2644e138af6384626483bd1c1f1c3c6ffc7230de114ce0fc86490c8e191432185051c1e38442998e131bfe225a709c5730c8a190c25f84b90af215dc1f789909c23192432386450c8626cc2bb89b49c1f14142b986490c8a12fc25c85310a7a383c2bc857707de262a707c1f90c92191c322888f1bff05842948117153d166e26586490c8e1914321859b09b2134c5708b011c02085c2da83f71c061b44326870b1bfe1322704c17f0a51380e19082fe9c0319243228dd51bff1414581852902fe2a6a2cdc1d10232192432382df05a608d4583821f03b61aac356864d0ca21a5436887330e1e37fc58085bf0b3638044764dff8c92191c32184d515c20484091813d0a060c7417e85390a8223c26fbc1d503a212e425884670232192432386450c860b7c1698dff0abe15942fc82351bee2c1c582821f1c062b847048e0d0b7e2c0427d84fd063a04f409086950d36193432986ab0dae075c17f85770b2223da704c21f0c92191419e85271c122c0a701c11905a60bac1718e03070606a40b44e03960e087c08c81d105a60b7c11a8e031c1a16fc58089df8652277a706c6490c8e190c47a88ed0a6a234a701c4bf096210641894df7897212c423386490c8a380c6fb8e09162a149c1ac8a069c1714d44674e098a0a381e264870b0c9a05a434a8e069bef380c08c81d105a60b7c11a843d1bee194434c81691c0f064c0914df78c8e191435686f103ae37dc1de4e0589921a543a7870a9c07087c52d4e018a6213226ffc1d5097212c42338dfd85d613426fdc3bf03b637e637986f90d5d37a60ca81229bc30dbc5764ddb843e37562648ddb03b5374e323864305be0b4c11985b283ab1914321856b0bfa117413f843d0c920754565850d1baa2b4c6e985269bab2b2c21e89f38696378244fc3c7000d075622e843d1bd2144451c8dd513e607542b586450c8617f444f8a389bef15e4451c57b11e5227e0fc8263022a04f4090889b8d2a193435581da83ab15ac22e86450c8617f413f81d5087a37a428884b90986046451c8dd506c60b6416f82d3042627cc11986490c8a226c44f8515114527ce10e89f29beb192432384c3097e135419685029be3084c08a41d5887a37a42888a391baa0bb432386450b0a161c1e083c703f237c40ea4a098246367c35541d584c6130c25882e505c60b4c0898161000e0754008800901f20e1c041806883ab37d4504821f03a937d632386430b6a085c0eac1d50d56193434a8123032a28326f8c1f9027a043c6f881649be7075c355864d0d2a04826f8c2630326047c34a864d0d5607626f7c21d14f1375626184b906be37526f6c21f03b537ae38784c89bd319243228de915ee14a40bf8a969bd31924322850d1b820d1c2938de7953e28146eac4b905ca0b640be8dd49bcb376c2644de38c8e191416f82d9041e161a6f0c5091b81377e6d086de9bbb13240ec8ddb8e1e376639186ac9baf01e400480669bab037c01f4dd3868e37026e8c597112d373e2cb8dcd8b2a260a6e5c6470c8a082c2c34dc99b7a0cea6e3c2ed09a1371637c86e29b870d2c19c4dc19b7a0ce26dfc011000d210e32486470c8621244218537100536f632786de9b770c046dccdab0db91b6e36d8db78e961b2a6dac6470c8610442d848918c92191428c851b112136ce09e811c9b6300240034daf89920c046d6c70b1b571d3c368464f8c9e36a638684c890c3191c322886110fe15dc4404da792f214dc4b94da5882e16c26d1c5190a3626a26d0c7350e19367e3a786949b3b0dbc18048b18c92191c27484e71161366e32386450c8616d40ee85869b33130c25f83030655) (q (ReplayFast.packedGroup 6 0x196c34586a70cfa1b1438080a101da1ed401a884d0a2e0a3c0b740ed8c8a190c47b863909620b941698477052212a406c82c901da02b407c87d4872f0b1c321864911e2191447b84c309720e5c28b8515109a23341b28033006a1e243da8105037611dc14884a70cd6195c34580da9d77029c3d144a780661e2408284a6872f0b1c321864711ea1924478864511ee18e44f18b0b065227fc1cb872b0cb21d047648ebb11ba15d421285c89d77190c32388f5058e278c7648b0b0652192447889ff072e1cac32c86a11d7610a43d1802302862052764c24b049a205401187a29d770b1c4f18b0b0652190c32488f113fe0e5c39586590e82191c47a8639097e12e42e4857307e90e5e16386430c9223c431c84c3097212c42a9839707220e7446688d70f120d9403c838c93ff06e40dd881500421e223b0c1bb094f0e7403b42c78c86191c47a84bf0972129c163842507da2372394c44d15e50b1e25386490c8a149c294864309720b9416c8761058e1ed401a80e2858f3b2428886430c8e23d432488f10c8a23dc31c84bf05ca0b7c23b82910c1e13d43ab82c70496093432b88150f461ca4055855300460e6446347618c86191c47a864511ee12fc25c85730aea27fa27ac29108ee1724307873f0eb21d5a253c6490c8a149c2948ec90a22190c32388f511e223dc31c84b905ca0b6427a8815049606e43b08ed50b921cfc3a086570cb21d5c3958553094e0e743078789052200cc75d4ed58c86191c47a84291da33afc3d147618c8a190c32388f511ee0b7c16c85730aee229470482148ca3130c17282e30066020a27ac6490c8a14a476486430ec2191c16f82d9027a13d42b0858709a2043c107808903ee098c54e84d709a60b8c16f82d905a62a3c5518eb10ca239fa366c6f90d9913d632184f50c92191429482df05b23b443a6ced311491946090850b0d2a1a6432686510e9a1cdc2f8859f087a0fdc1ec4ed18c86191c47a88c7084e192432285270a523b2428888f70c7215dc14582490b921cfc32b87570c1e11dc3da8035140d13d632486450a52190c32388f511ee1d8416f8ed51da213d4268856f1cee22942bb86490c8a14a40c28a069da3190c3b086490c8a14a476a8ec90c8e23d447b82df161a15dc4528e7701123b4276ac4c3097e158426884f51db13b26321864711ea192447887610c8a130c25f84e109ca138c40a88c71d923b542b085291db33b2c1954ed59daa190c32388f50c8a192447884e5102a0b7c2948e771c12190c32388f50c8a23dc4528ed78aee2a8276acec90c861924478864711ea138c46384e5102a13843b0856f011207cc768c6490c8a0b8c16f8529021e057c00e80069d9319243228ec90a52190c32488f10c8e23d4272881505be0b647688ed3821e0852340c65f0d013b46321864711ea191447b88a51d9f15dc52b4ecd806a3af2764c6430c9223c432388f509c6231c272881509c21d8432284c3097e14a41958ecb0ac63b22765c6470c8a0b8c16f84d10b0e1374087815a9d9312fc25c83ed0c86191c47a864911e2139440a864505be0b642c68ec7821e083a762ca5b0b7e293a761ce570e7d3b0626486cb0e961c2275fc4bf05ca0b7c0534ebd89720b9416c80e29d77038c3da4eb985b20b4c0ea82849d6315ac75842818ada0a0404281f69d6f0dbc5784dcb8ac6372a75ac0c9000d3ace70281229d63191432185fb08c20752719c69d1c660bfa757c21d11353ab604380069d57192432285269d530714087815886370ba418d4ea787520cb2752c4b107193a8e16984b101f502f605e80069d4315a41194e9f853a3a7608480de947328e451a82e69d3715342a34127824e06a200ac5b5002a16cc2678567000e0c2c20b4e998aba16ca74bc2e9060e001a74ac1bf02c516d62da84cb0b713a4e2d884cf000d3a462b285b09d1f197c3834e8d824a08ca745c4a90d161d6437e4e898212121c01a80e08e07197438184a88ce31d3c3384d619ac211246ab4e878eb21aca742c0b70dde1a1639a86849d070ed40454e8184f605a273fcaa515520b9a73ec10b1cd612fc173468d81b6080434686b58e861ad273dc56509a139e62af84d09cef043c14d8210814b042c05240f5820e03d273aca3b147a0b9a739c4850c3539c61748e6f8026001a736c4dd09a139ae08580a88cc7198c3a786dc802b133426d84d9002a001a734c6df0ddd399e0278e659cbe1b4a731cd9f0db938061ff8e0105fd398602786971cbf1cd43324e5d85d60d1272dc08918fd396613f816886270ba41894e578eb21a2a396c2c90e5a1cbc3624e55816e1a1c32886e10675394e3ac87289ca31bbc727c7350ea139360be80369c97082c5db4e498ad2134238dc74b0e35391e325871b0a393916702811e9ba71c2c26449af81122ec2494c6990ceb1c8c33a481d8c92191432189850a6e25f240dc4b105ca0b4c06280f8902f192432286431132224c28a88768bd312e42588089010a11a22f2c44b1c45177e26182e505c600cc03f45d78c8a190c2eb85df0bca17a44d745e38c92191c40e881709c6206a2eec5671ba5175e32286430bae24842ee89288baf178c2eb891e9c870bb4720c089000d38b671682fc9c7f1be436b46558d3a0efc32a86f49c7b001c004815c9c4b19243238e249c770cec6dc82fc9c73195434e4e378d3a) (ReplayFast.packedGroup 6 0x132c2c3820f0c86258441381b912ca13842b9801b0c72144c75f87a5085217243a086590d86040c0008967036a145c42984b905ca03b40fb816104fa21dc06f82a90f720a4416445138c8619143b2800703fa191c25f84b90a26158c044866987da1612289c1fd003e129e16c82df0733083c0b9437385be0b4c11b41ff850a05a200dc01f0c861d94323896505be0b6412582490486209c45480ed0036001c0ef820e83fb07f40e8801f0c8619144b382d90046138432389650c720b7c75f82150f4a22a4214824d03fd09be26182e505c60b7c00b84a702b107fe2bb828b03fe172435987590e7d006e323864312ca12fc16f824d0f4a006c73541fd8c8619144b3801f0c8e259416f82d904223b5c45441b59d56007c54f40418c92191c26b815109f900be3218eab0c922584322896705b20b8c00f81910a25008e323864312ca19244b08023104e13945274023803e191c32189650c92258401782e305be057c0ad800b004624b42718a9c80473aac16c82e3003e06443218765000e1b9c32389650c8a259c32489610c7212e417282df05a60084011878f00721e9408281bb073a01dc214824d0cd219b433086590d721d042e2858f01be02b404280bd017e083c11b890112b622a4076828903a61784137402f803e3aac321864712ca19144b3864912c20b8c16f88530a2e2c2c27184e5125a209c0af802100821ee401d8ebc803f00bc089817d003d01b66d684c8805f190c32389650c8a259c32489610c7200bc49684270732138c0368853021e22a42bb828b0492172439f86570d6607f40b98b0d0faa13ea0b9c6470c8a12fc25c85870b1a15841f6406d836a145c14781730aa6394c353402f8c8600bc010806d0f1d00be75586430c8e259432289670c92258401785771152043c1b9402f803e191c32189650c8a259c036878f005e1ee401f84770522043c454824902021a32017c01f1d56190c32289670c922584017837390a6145c4f1406d80da0dcc00fceab0c8619244b0801f0e8b1534529470984023a1c33d46a380260572289c8530a2e281203ac4c305ca0b8c0108082803f190c25c82e505b2007c28980e30f71007e03a86430c8e25943228967097e12e400f857507ea2542307c6450c862b4c556860715ba17f40cbc28303a9007e50186490c8e190c4b288270496140c365801e80eb280c36586430c8e259432484b905ca0b642b980e30f72144c41385030496007e321864512ce0b6425c82e501c61ee414884770202007c3c786490c8625841ce81b90c8a259c31c82e305a6050c34f86a10cae19643ab866d0d86183c03a82c90086065c0d48816803f192432189610372191c4b2863909860b941718083003e050c3d286a30852196c3a285c88a27190c28988a914063aac32289670c92258426182e505c6043c0ab885301060102365c6490c8e135c0a584fc8a27280c75586470c86259432289670c920b7c16981f90aee144c58a8dcb0b0e2b4c265855d09fa2c5c0a5864b8f6a2aea289c6470c8619144b381f9140619244b085130f12161c26584fb09920c740fc86450c8e16341ed87090c961b2c17b47d583a20b7c16984d709a62af458e87b5846a1e8e10f80ec8f13191c32189650c8a259c2bb8a068d5b1ab40ec474d8e121322395c4c91bbe0cda373c6470c862594322896705be0b642b98577042a22a227ac68b0eb219ea253c00f0101035616f82d90429010606a816b0a2e0104502447593ae0c844f04403801e001a1a7c2e305be38f2076c4bf09720d3c07683f4858f130c25c836482df055c08940ed8c861924478864711ea03b446384e3084e0e6432288f70c7212fc17282df0ae605bc42681b50a2e154c39586590e82100c2e4416f88ea191c322864901da13ec26585870a0615cc163864305c60b6408781911da2190c32488f10c8e23d407688c709c6109c1cc8639049a17243a0865902de040c33687b5005e1e240dd807682df190c32488f10c8e23d407688c709c6109c32288f70c7213d40b785150f1200cc46644758ae6190c32488f10c8e23d407688c709c6109c163864511ee130c25c8b0b0a2e145442688cd06ca00cc01a87890f6a05bc1258249102a22940878a9c869f191432188f70c8e23d446e85750c9223c407688c709c60b1c26184b905be0b6417788cd06ca11d41cb8b150a2e213401980350f121ed41a7824b04921d3440a44758972130c16386430c8a23dc32488f101da231c17788cd06ca191c47a84e3097e0b9416f8b0b0a2e213401980350f121ed41a78403849a3aea1cbc6490c8e19142c284cb09f50dce0be803a82df191432188f7052211dc32488f1073a06ec082864711ea18e4172816e869f191432188f7052211dc32488f1073a06ec082864711ea18e41728575084a05be2e4873f0e82195c32c868b0cda1bfc06c8073095202b407480431d461f52076c4c3097e0e5c27083310c861924478864711ea0e5c272881509c20b1c32288f70c7227fc764802300421e8c3c4810308520e7407688cd08ea145403b866b0cda19bc32b86590cb61b9c33e8701069e0284254837311ae366447385b508062c5a076c6430c9223c432388f5072e139440a80210f12008c3d18ec913fe0b1c26184b906ca190c32488f1073a191c47a84290206191447b80770cd619b433786570cb2))) (q (q (ReplayFast.packedGroup 6 0x27e3e1847701b613d404f41418c86191c32489b3097e12c417282d3028216544cf8419010e03e20a0c6430c923afc3d584bf096203a40438a7908320502074c4b105ca0b4c07c40b989720b9416c80b901bd014601686430c923afc3d5877509620b9416f82d905a60144003826b02e205b4074821282db192432386450c8612fc25882df05a6372c0b682330b0a03b4048899f0786105c3d6841882e3192432386450c8622cc0b886450c8619244da86471d9e26ca135c6430c923afc3d58051005a1dd40038645136a191c4d980eb116615dc52b8ebf00a2190c32487ab005a1dd400380eb0c8e19140b8c58702db192432184bf09620b7c169855d0ac208ec20c88c6828302444cf40eb8c92190c25882e505be0b64169820f01d3077c04280ed01f202343f94071811a03b2037cecf1165014617182d300a206a401680710c86191c32489b31d7e1eac126842902060b8c16f8043139601e4050879b004a009c33e83290cb2056c336817d00de06cc42d405194ce190c3248893032a01445074071805a190c323864913663afc3d5824d0852040c32289b50eea18e425f84b905be0b6405080070cfe19743a3807109c217242b985750aee263445983ef00ef022410940718c86191c32489b31d7e1eac12684290206272c050867d0cb21bfc33d86570d4e1a2c25882d305ca01c407e87f3141e29ac5338a7314c6190c323864913663afc3d58429020619144da863902fa216c147816d02e206cc09f801f0f36211c00d8021006225243e1832308ee036407484a880e3299c53580770326272c021802d0c86191c32489b31d7e1eac1268429020601e4050879b004a009c33e813d063a196408f866d0d3601c432983930dae0bf203bc6430c92224c028c9cb0086190c323864913663afc3d5824d0852040c03c80a10f3619f40d786590cda01ba016c6430c923afc3d58775005a01dc008805300aa25fc0288a6b06de29b40b28033068101463218649005a3afc3d5807700a21fcc02a897f0922014c44982ad0022002400788d709c2010c32389b3049a10a40818645136a18e425c82e505b223342c785c70e7a1cfc33086570d1e1a2c07880ad01be1f0c23b80da80ef190c3238649136609342148639098612c417282e305be0b4c040800d0016006400b80fd0eae140c3f98a731446233404680eb01ce163c0768a870b8e08cc39e86610d72074432286430c9226d413e8927051209aa016c6430c920b8c169879b005a0504004800d001600744a4839b0cd6138403b81a9112501de321864909620b4c17280fd0fe6191c4d98ebf0f56093421481030c7206bc0228077141e19b446686590b1e1d042e3466b8c92190c0a0800b05c61e6c016801d12920e6c16f815b0c86192475f87ab020619144da817d10b60a3c0d9816d00ee1a9c3ac866a828300b432186490f363afc3d58141115223c44e289d70c92190c26184b1071a0de44bf48f18002192432187750c8e003c1a789cb119a134c27d48a98c86192475f87ab0f3600b40a088a5897e130c19641b585c60b4c093414180021924321864709620b9417182df05a6004400980fd02ba1fcc26a88a909f6267c74b808f12fe011c507402d8c8619243cd80011d7e1eac0818847036e00b40da81410cb219b403b806f0726010c4bf8e97114905060db86430c8e19244d9824d0852040c31c84c3097e19f43508741014223c419784e10282171c08c858f119923c600086490c8612c417282d31d2e00444bf89c501fa011c3f9402d8c8619243cd8847036e3afc3d586471366093421481030c72130c25f8009001a002c01688f500ee19b432c867d0e8223c405048f58c86192426184b107260e344bf48f1919a0cac2c784e10b8d237608180a300ee19f43a1866c91af130c25f82e305be057419781b4919b192432184bf09620b7c169841d0476231e4cf809101d922a6324864309860b94171830f001a25fc040879b008e2712452c6430c92130c17182e501021e6c25f839b065a252243bce8b01b121be12685c501461d1c42fc7050cfd214e571836f15e92136437888305f6223206dc29101b5209e55e8a7705be0b4c11d8b1d0f13088c07647578c92190c3ab84e30f111d5e32486430eae2522337c6490c8a14a232dc65b0cdd20961b789828eb71d6c347464d8c9a1b4417e48178b3e205635587338e9e1cca3eac2691ba91ee653a8ad305be0b4c11b8b170f6b0884076468d897e12c420c868d00451eb6323864309b216ca3d4c2df05a608ca3d2c2e305b200e40c8468d8c92191c321868c84df12c425f84150c8609bc4a0878f95ce2c0c1fe8b1684df19243228643129a14544a4401f8c921914321801f04de26d2325cad3162e0b7c169864a8f1313a4423476586962bf23abc4e510491b9e3d685950f511ace198894d09c62782346c5130a2a26cc28cc595133d144e32386450c8626dc2ca89a484df146442f41fd913214e44c2401f8c92190c00f41b985c60b7c16c82d3001639f20dac6490c8e140c32189b3108e252427489e080472b6c6f78ac0803f145428d885a8037006c0fe85730046138400f86470c86259432489610c72144c75f87a5020610a42e487410cb219b40da826f0ec21e3a0dac0230c92191c16f82d309fa135c269823b05b20b7c00f81fd0c8e008c322864909fa) (ReplayFast.packedGroup 6 0x190c17284c309620b8c16980810f3e005400980fd0fee271402281a91131005600c84c305c60054324864709620b4c281838d024e02863228643130a02e401640198c86191400a84751299005600c86430c8a261400086450c8600b432384bf09620b8c1698539113206a40dc812f0016004c3d788f7002a0e6202ac6450c86191c4db802d0c7215cc30684e101423afc3d78103049a10a42e487410e8619b402a801702e5006626184b1060e0e3200bc6490c8e0b9426182e30102006400b850280ab19143218647136e15cc0508ebf0f5e093430684e10c7210a42e487410e8619b4081802d008606ec3cf805300aa07f20ddc1bb073a01ca05cc539113102ae17284c305c6020c004807e8143183427085730c8a190c32389b70c9218e417284bf097212c416f82d905a602ac02080b90652028407187c51d7e1ebc12684290b921d043a1866d04d601d427e84d3083a08ec289426b820200b4322864302e50286322864305ca12fc16f85530c1a13842b986450c86191c4db802d0c72040c12684290b921d043a1866d014205ce3b0879e814319143218647136e10a412680ab020615cc30684e10c7217243a387050cfe028405c83290c920b9425f84b105a601e401080fd09fa1fdc269808f083a269205cc2d905be183405586490c8e140c0ab864509f6132c2c3820f072e190c3bb84bf097209aa055c6450c86191c25f860d0eee12e432f80b909aa02ac0b985630b0a0fb41e1800682e705cc30686450c861ddc25f84b105be0b64169820f029608cc0d584190ac21342055c60d0cbe1354321864505ca0b7c25f80ab0f5e1ddc32384b90a5e158c13585848cbf229432f452f8a5e15742d8452f8c8a190c16f82d30a5d197e32286430c8e0b9416f84bf01561ebc306864909620b8c169850309f6134c26a84d702b2372c11a88f7073310741cc465d8aba19a232cca7307fe2c0232bc4c30ca712fc195460d8c86191432389b7005a130c25f86b30c86191432389b7005a18341268429149e138c272894d109600843cf81bb073a2372306c6450c860b9425f82df0aa7029c3d7452f846e144a28cc5611bc5144e1cc88f689eb157426984d0891b130c258838a803f1924322801e805f00bc3248645091a007e00f801a891b130c25c866f06c911de13e81f687331914321851308ee26921c9cadb1bf62c1a074c4d5066102e6324864709e900be07482e9098612e41c98dcb02fe0e643d480ed0172192c003848d005d13d626a84fc8923191c32186e6891b021c346439981d20e4c0bf8dcb05d213741cc801b000e021c246855d09a1123601686450c8612fc25882e505be0b4c20c87b9014e08dc28a80ed0a2626943d78477812229e21ccc17f058d0e4e16c82e905be0e4c26e84d10ac60e621c9c2e905be0b4c2538563010a09f426881f709b208ea074c2e90c8e191416c82d301c203a414285630b0e078400340e98abe0ba426881d509ba27ea070c4b905b20b94070864307360e4c07489f701b7036c3df87b7016a1ec206dc0db0fb202c449044738a9a2a1a1cdc6450c86157c2fe4393897212c4234856105d2191c322889f0b090c8e2f48006854b0ba41c1834482e302d454640ef8cbe1a4a075c4e504961cb42a940db816602bc3f640b98aba1eb204fcab9161e087c568401f8a5e007a038c05d026901be25f84b10832105c26c8316805b00b44f8405d85be0b4c11984db046d014602e8ea2803f007c502402f86ca00ba016c6450c8619244da864713663afc3d5810308520934028809f00a2190c32480b90fe600b475f87ab02061dd425c82e505b2037c05680bd00de001c4938755017e0a9433089ab0d1e1234077406f8c8a190c32489b50c8e26cc03888b30aee0a2c01687750c7202f40038927017e26ac23985e10c19014632286430c92191c03880b90fe63afc3d582df05a6023c046899f01da014411b85a90b0e01ba028c6490c863afc3d580b90fe6023c4cf8051005a1dd425f84b10556390420c40718c86192401687751d7e1eac06d8051055601c46e580070112077c075817101d901c606d86430c9202e43f9802d1d7e1eac3ba8323000e077c0388a768647036c3218649005a19144da87750c8e26cc25f84b90aea263472083ee855b3b1452b42ab8c8e190c26d822f051f15a42d9426b9c820fb206dc0db05be0b6410781b382fa044a06dc05105be0b6410782130d960524087857301b506ae32386431d3105c632186470c9226cc25f84b114f2106428c416d8ac2161206dc6450c8619244da885b051e02e43f98051005a191c4d98ebf0f56093421481030eea18e426184bf05be0b4c198894908ea137418b80db024a224c15681ab05921b0c32c87410b8a163c11b40db8c8a190c32489b5051e02e43f98051005a191c4d98ebf0f56093421481030c7203b409d808d0556036c3cd81b30592028436181418e8619f206dc4c305ca0b8c02c8080817300b432186490eea02e400380d989620b94169808501f102e616f82d301b608dc01686430c921dd400386430c920b4c25882e501f202b42c7864713663afc3d5824d0852040c32289b50c7202e43e1806f08ee0a442b980d91d86171206dc0510c86191c06d84db0b661574037c6450c8619244da864713660b7c16c821300dd036e076802d0c8619243ba8141000d)) (q (ReplayFast.packedGroup 6 0xb6416984d305c60b7c2d788ef1cea0b4c25882e501f20b6414286490c8a23d447b8ad111f223ec47e89250bc617641e5891a91fb133432486450bc2176c4d483cb069e19b433748fb8a9a2a4247ccad114fe059c32486450c860b8c16f82d9005a153456985271c123a240ad80db0eae0f2c33648f7843a28ba2f1c4cd0c8e0d3c33685e310b6139c27288fa91eb2b7410e8a7a91df0b6416982850dae2b0c5568a7d117b142c3ea46d781da0fdc0b48193099a192432281230d361be436b830105fe0d9c1b78535063a22f447785db16222bfc3d68e5d07960d3a075c8c50c92191425f84b105be0b4c11a886501d61054011884d01da239447088f50c3e14d429b86a7158523d616982df046a03b45908ac115b62c1c47a80ed0c92191c32281930a6e05a447788ed04c61f662ec87d88eab2ad453e861f07fa112c4cc40eb90ca0b4c16f8235098612fc25880eb010e1074011881301da0e1c46a861f0eaa2bfa47ac5db1135235616982df046a008c076864516422b0456d8afd06de22fc2ed88d481d703ac0c982d305be08d447a802305c60b7c16c82d301da187c56181230d3a1b043898e211636382473f48f580460a42432c2d305be08d45788aed15621e8c56347b18da60e46285861f0e6a1c842a4429196422b0456d8a8b04d2226a075c2d305be08d426684cb098612fc25882e305b205940b48285010e1074011881307b20e1c06380c100d201ac055800902fa00cc0ac80eb098612c41c380ed0c92383470b85910f6103ae07686490c8e191431c88e5119e219447188e10fa21ecc464880f07220abc0d880ff05221454075488b909a222c576484d90d62132462c4c309620b8c1698a1903520e3446248f18f8616d246bc4cd087a111c1a28a1e917f192445f48c582d2098c50d805d118923364c1887f118f14dc4bd46e78c92190c3738878918b1924507821d117f226c70b80ec9177204451548b783263aca459c193113522a602e84170b6922963238643005a268c2718940913f233c44cc59312d9224e32486471336164c470488b95c221b62008a6a8f8f1d5c3e38537106921ae1fe840514dd20d6324883490d313342014867899a36fa3d8c8631bc22bf2011c7b114ce008c1108aac90b71d5c32486470cde176c2f1892309d223e2337c6490c8e1914337484b8c92191408d8537108a176441e478190961d5c2ec861f0f021cf2426cb0707fe29e23e4c4b1097e10743248af116222c8453d84050f9220d641a8e251275212e42587570c3e1e065838a7907fe2bb23abc6470c8600b43ab878109ce252a425c6490ffa187c5768b07077e1bb43a786d106020bfc29a8e25106921262f88e51077d211e3e386490c86210c41c836705f6213429a886a9087299c1ff8ab49073048c34d869d0df21b0436b872705fa151c27184e710851f1e32486470f8d207e402881f111d201627284e710d91ffe3228643100e20142ec87fe9003223c400881f89d221aa409c4cd0996117c1ec481185a60b7c11a8a191452286c3d1c61f0f45202e3968b0e8ffb191c321802d1346139441d47f796422bc432484bf0962107453d8405044223823f9c33d0a4d1f666f38df08f931924322854d1636149c1ac8a0a8f8f222c3fe84e511111f1602e85b48f6f136426586470c8612fc25885b50f6e07da3e1c2171ba91efe1fb8dae8f6f022420b47b59c1e0efa3d6c6490c8e1eb471488c309ca231232acb2115ba2c2410f83fd0caa048a3d8c023043e088c53447af9642282456e409f9572027c44d8ad08f5b192432388111026138c40547ab9c0a04823d4c8e1101e1394471479f95fa2b7c32184bf096229b420e840511191e6e415882d09c6207a3c0c6470c861d5c4244777843a37523bac61f0a911d5675b875515b91d8626680068eab2bc425f84b1083a29ec2028221119d07f6323864303f91d06324864710fe21f427188688e7f1014539473d8c8a20e4712893e8e5b29cc568861f0f691c7e25884bf083a19243218b2115e23adc53d84050dcf25c429b896a83fb07f437385930b222192373c6430c8e07f4076859511191ae63a7871e8d670b7c1698235013e03b2353ce3702451a4e27188368d1f087c567468d932e176c4cc468b899619fe16f82d30cf519f638984c88cf708ec0fb466f9362211427489468cdb1334097c4c3097e04ba335cabb162e087c56945e78c8a03b445d85d9117d17862f385e1002919862e489790cbf176c4bb460d86de2b9a2e4c6450c86241448685d91215154e322801b11fe176447e45418a6a1e0402387c88a73130c25884dd070d14be2a085390059144e32486430fce1f8c29b87c68787138c4ba439992b2255c28b884e872f13246d682fc84d721a449b8537126101461728050849b125c31b41fd90ce374444541bb875211ec26341b9876201fa071c10901c501562b4808907b1005600a86450c861ddc4e4800900aa001a03bc5650bf90156322864300aa12fc25c83f51322191c4db82df05b2295c2bc83e5116e01dc52541739c660482097c00700120cba093c1a302d1006626c80188173289c51185bf145102861258142802b005402a86450c86191c4db8777097e12e416f82d914ae0fd44c883e50af2292c45b8e41042500662b38db4802b12c416980150016003426182e3071a06a405040158c8a) (ReplayFast.packedGroup 6 0x19b4266834f0c8e190c2da82170cbe39741a18367016205a433f8193108619643aa85e310b6178427188fe8163190c32385b5042e134c26581dd1b361a34421850b0cb222dc28582d309620b9407c82d902ca20e474486470c8602c439e8537002a1d5c4d68577115d1cf632486470c8a26a430788ad134e15de2bb8b0c816302c43ab8a8708962c02058c6490c8a14dc2ec866f0fe21f040588a868d1b190c32385b5042e134c32486450d1a064c0b085290d4e2ae455d854d10691a3632486430f8e2a1c580844b110e266429b89928cbf0b4c25882e501f2130c1c3868d1086142c39e81930cbe048c34e86c10e4e1a6c37c86e30a16191c3aa88b10a8e138c273882c8e7b130c25883870f6209ac429852f108d09ae324864304d51a3626184b1070e1a3441d88530e7a1d5c71285d9106520ee322864312de25c42ec89688f6301ac00484748d1b191432189411272176449f4051896212e4234801f09a6191c32182e5097e0b7c00080a7082e16d410b81e702d2064c0288e5d06ce016434687551586210c33f47559c5a048a346c31d004e11d233fc6450c861a342f089190bb2245a028c4bf0962105c25c846909860e1c0288b0914f62bfc1ff8eb70a1a36ba028c0511086048c34e86c10e4e084432fc36f15e60ffc53642118bae19142a485c90bc2197a028c6490c861a342f08919122614d4481401f8c8612fc258867f082a007c04285e9042201440c9801f0bd2021433f8901109a1d5472e836714b61ec418048278e6a1c823aac01f0cfe21342f48085097e12c420a84c3070e1d5457e8a8b160e0dbc3f4c44912d11d5600f84b10cfe213404289010bd212fc20a86430eaa1a342f0861f12311d5633f801f010a07843aa4051803e17a404284bf096219fc20a864302d2078452d875500a22bc23d3c61f089610044cc4755897e12e426586450c8e161c1f784b1082a190c480884d0c3e005441389870af622aa345c2230802237a00fc01f04fa1a2a00fc4bf096219fc20a8643097211a400f821195e22bb4028cae11502187c225886d1331007e25884b90cfe11a402884cd003e3974029c05f000d007e33f8051120212c425c8469097e1054324864505ca130c16c838704221a2c0b08529003e1d8402980df006d007e26184b906c6187c00f421195fa2c1c1b78447109a25a2028c67f02d2098c13e805115e22bb45708a810a16187c225821080a319fc0b4827d096212e42348165097e10542668901120a0144046861f000e132c32182df05a6002411d884d03e607f40768ea90153046c41d408d8c861d52028ce5d05ca12fc16f82d315162c1c22587610012014411d884d14f202a43f488df011a1e9a482c4bf0962105426182df05a60e1c454823b109a07f429786e6915319243218afd160e0dbc22388a8920312c425c84690996191c3228b2116120ff447c8e5d06ce0c04368874f0dda0eec1ed858507ca2c7a47cc8f91d6e2bfa47fc4e7107d23ee55a85e514f923e65908b09151a2bfc2248e228cff133426584b90962022447c83d507b223ec33f827d08d6192426f84cd0c8e12fc25c82e305be1d84004805f06823a9c28181591b960fd247ec0ed0a6a238233fc4cb011219fa47dc0890ec2132c044816509be0b7c1698009047607cc7548df491f312fc258841c91632a1c57a88a78a1e113419d464f81d6130c25882e305a628ac50c8a1d0c9e134c0d4838d144605a413e8a11116210f445382630a16134c51186490c8e190c2da821709921c2c386874f0e6a1b4434a8751024604842f8852f0a6e0bf4462c4e912f522c626686490c860d1450f836f089a22a66d3887a914f0fdc0b482630a161924323843d09921c2c386874f0e6a1b4434a875106020bfc2f8852f0a6a223c274811e8d1b1914321868d1221193e0758a2b145228742668643098612c417182d303520e340b4850b0c3e098c3278345143e0dbc4bc827d089a2842327c43d042317c4327875081d7231407582110a3120ae1318dd4903f142c26448098a1636ba3e2c44b0f691b5e56182e305be04f40ad811f1c121a7458d86ad8d82141433e460f8c92191c4a189a709d220f228cc6470c8612fc25888a88423134c266821115622b8c5638519010e01741a7866d0f5a0874535451995e22b1c55882d905a60a14540816904d2064c7578a6a8423134c26684cb0c92191c32286430f8a021c1a7866d00ba16d447786d70a16183c55c8aad103e084413185190cde20040b085291576181c2648abd0e1e161c39181f90d5920063248647100114662a68abb1c122a3a108c4cd069e19b455c8757155a191416f82d90bc6216c0e985db0a9a2aec70485190422229c4588808903f142c1fb852f1b5d183e043866d099a0d3c26586490c8a207c5688757105623e447d81610a522b4c2a6866f0c1e23f456b48fb8c92191c47d880091f323ec42d481f810e19b4266834f0c92191410e8a730eae20ac47c881f02c214a453a854d0cde181c53b88fd8226146240fc6490c8e23f422f881f0ffd23f626184b1070e29b41b7874091f313341a7866d043a29cc42d854d14ea3824531482b8c92130c258852f1096046c29b845f070e20aa36bc3f70f5a2ae456886d704c6226c0ed852f11eb38d435848ef95862c4447a87ac8f8b191c32188ef0f8923de1348a8691df)))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc36286b70592089414580911155007e26586450c8602ac00f40d585a60b7c11a802311de1eb4405401f81aa007c26685e30cbe179a2f1c01f01aa136426685e28cbf007c06a84d50c3e00b44338a230a9a28947048a148c9f187c07687571572088c53945e79b7e28aa2f1cdbf14510f1e1e3872915090f1e225844715050ab63238643005a26b4272884081ab007c26c84cd0996191c32282df05b20b4c00080d5046a22ec156881b07860e0c1a080650bc6021c1e583c7050a008c18a858502ce03b4109803300ea04547068aa30b22382c44945e3899a0f0c1a084d905a60b7c11a84d50996191c32284c3097e12e425884690192059c011803301da0fb41b285851c1238343278b11164216fc58f43c3897212c4235808708c90ab615280e189b20b4c16f823505b2038404382850046297c06fc5e70bc2037a070c4d905a60b7c11a84d5004603b40708ac30c3e2b02070c2d305be08d401180ed096212fc20c864701c22c445908b0914f6100444988e30a6e139436b880e81c303b4324861f15b62c1c57e844701be23a413185371135037e32280ed0bce176c47540d5803e136432184bf096202142f48089083203545158a111452283c3d38a2081ab136404285e90112036c15280d481b712c425f84190c862b0c53e8ac114ce1e9c55a40d585b20b9425c808501be03642f484d909aa190c15680d516222c3c06d8a8681ab13642f4808909960b7c169823b03e212c425f8419078603545908a7b0d162c2206ac4cb09b20b7c169823b03e2059c16c82e50972021406f80d90c8616bc2a685e301aa03845448b1701b7187c06d40e182ce021400084d9030a0384327c61f1545178e704817d140916be3248645005a26a42ed891a8787136404484cb0c8e191425f84b90cd2022404280d51c1203aa156c4d9011212c425f84190bd2021426a8643055a2c445878a8714e61e9c58042ad89aa136404285e90112132c322864703c2161c1e185e301d61d143248647055a269a075c5af01d61534016861f14b5178e3248645098612e4293818506c10f0e26a84d9096212fc20c82df05a608ec32482e3022e056c1e185e30a9a00b4474883d1326165c71845e38c9219142948a9e87870f0c2d7ca8d1612112457f43c38c92191429480eb0a9a00b430f85d91c622112075ca8908962c0a058c6490c8a00b42ec897c803f132c3228643003e02ae2fe828303aa28f2028c5051bd5007e075864f003e134c028827d010a02ac3ff8af0815703ac327801f00a209f43db85af042e05a40c984d3010a19b4266834f01562b0c5888a7b0f8e0ffc584881315fe3adc1908754815703ac327801f00a209f43db85af042e05a40c984d3010a02ac55c81230d361a7437c86c10dc61bcc39380b110262c0432c867f042310f41df40b18a1605a40c984c309620e1c4298af5042210f419a83471d560d2c58540ab84fa1edc2d784d3010a19b4266834f02d2191426184b10eae178c42d85db0a6a01541c380610f62034a02ac82f09ce24d2028c0eb0c9e007c26984cd0996191c32282e509620b4c0288089069e19b40558af115622b8c0588055087a1ffc131865f078203e42c283c28cbf0b9425882d301f2197a3ffc66d099a0d3c57187ff10b5197e21e84cb04c6366c1e1c06915d61fcc573405589a62b8c044866d099a015472e85af105a014c323865e81631d5c5408af10c8e130c25c84b108d60e1c56f844d0c1e14d41e1892e8157193c0758051011202ac0584839904e1b4a058c4cd000e00244f540ab81d6193c028801f09a6132c323864505ca12e425882d3016210f423580ab07ee16bc1e087b701f21614131806910662c2c3f98b0c9067142c389c4c90e161d3c3688e0280d3192432285270a52061419e816100d102ae21e808909a6191c32182e509620b4c2da821701f21ec455c80ab0326048c34e86c10e2620e40b388331c422c2a41cc4d30996192432282631b36058458685290fe62c2a055c43d09a6132c324864502ca05a41318d9b161a1fcc5858527030a0cf4034c06b015601a23f9c50b0c0e38842f78e4f0e191ec6269866d099a0d3c3ab88390f62211c42d85350fe5211e26586490c8a366c0b08abd0a522aec2a686070cdd1fce33684cd069e1d5c32486450bc6216c2ed854d1576149c19e832112691ec6269866d099a0d3c3ab84cb0c9219140b48d9b157a1ec440085350a9a1d043f98aba8f6319b4266834f0eae1924322852f0a6e19bc3038abb0f62149a41cc4d30cda13341a786430c8e16d410b850b116e1d5c32186470b6a085c2858847100214d441c48478a1614bc32647b1867a1ec4135464d89921c2c190864c8163007c02884cd00aa0fdc058850b1cba0d9c6d74833830a280a416c75710961eb2058c0510112007c266805507ee134c336834f1012214c3ab85350c1e17643374051803e134c26684b9096211a40288af115622b8c5708a810a16112c058834f0cda183c3ffc54d15ce382454a40b18c8e190c25f84b1082e16d410b81e71c0d014625884b908d2007c26984cd00a20d3c0588ac316121ffc1ff8a7a8fff134c588866d097e12c420b87c78eae191c32185b5106a085c39ec5370a6a1a9a058c4bf0962105c058468d8a9a25ca32fc7ff100a20022bbc7570f5a14dc425860f156a112c53e40b189a6) (ReplayFast.packedGroup 6 0x1924321852f0ca105c600f804300d2137416982e30352136425f84b102e209ac20c86e684d7007c02182e305ca130c26e82d30352059426a82df02b605f403f815d001a0c140cbcebf004d05c600f804300d2137416982e3035205a426c84d50c860364373830902e22ae458781951106187c0cb8b1082e309ac32486470a721d5a06cc01f0086137416982e30352136426a864305be0c14186808d15722c3c0ca81fd111a08d430f828b162101a6258801f008601a432184cb0c8a03642fe8283097217ec23384db097e10541728ea3111605c229cc6d70dc61d020b8c4cd0962130c00f8043071a0d0426d84d70c92191425f8171026204a40b085290d1a1df4195808c82e3007c02181650cd2177c0b887e1008a1e4206cc06909b6222c06c405590b61d5c29a805481b301a429c8169026604a4098816701b212fc25884db082a135c25c872f0e4e11923bec37915c51c9e26684b10986007c021838d06821c9c00f80430bbe0b9426184bf05be0cbc05380248e8b192432386450c86240c4b5897112da25bc41484e50bb62c42397c4b10986007c021838d0c8e190c72e867f05522c84394c89f12e114e603484db1116036416c82d3050a12fc258806909b61054261801f00860e3426686490c8a14e4098813302c214a434682a91d6a0d12393c7c9011a202a346c6470c8625c44b688cf0d26164c58b453981b20b641698285097e12c403484db082a130c00f8043071a13340b286e705520d041a285df018e19a40b8c04900961df206cc4bf096201a426d84150986007c021838d09960a2c29c8169026207dc04285e901b23974154888b12061f842f1817112d114e614584bf096201a426d84150986007c021838d09ae192432284b904fa11a472e82a90a3214e40b085290e4e1a2c055878f078e1a32393c5e30d262c6a29cc4bf0962105432286430dce220c440887b0bb202aa28cc4b1097211a425f84150c92190c0c986e701560f1c6d340698a7201a428c460f8c8e183a379c04305a60b8c0d484b109860e343248647157219b413587570dae1b8e29b88c48daf1924323879a8a73007c02182d305c606a425884c3071a01a416f8235097e105432386450c8605a4131853910ca1b140cc80ab06f206540fe888310fe220456d87d9160d14e600f804305a60b8c0d4816900d20a0c29c8eb90cd91b1602182d305c606a425884c3071a12fc20a886506f21b9a35bc6490c8e1ea202ac85b0c8e191402a85db1032139448446a9827a3912055caf101562c820ccc19915811a4e324864512d625bc28b88548d172b8c58783fd1601179e32385e68a7301a426586450c8617ec141843d1d722ac429c8ac08cdb0de455846698c92190c43c8651911214d44464069896212fc20b801f00d212c42618043071a12e414582d305c606a40b4827d08d2397415484cb0c8e190c2da8d9b0ca20774334887b10c20f1c58f46698cd206545584669832a210a32fc4b1097211a4324864710fa21fc43d87fb078e139458846518962130c021838d05521b9a307c801100a200c27187f880d301a4576801f0086130c25c84b105c60b4c1458b21071a06a40b4827d08d2397445445e78c1e20fc27188228bc7191432184b9096225c44b7883b0bb611a413e890283332ac41fe8ab4811b191c04681988a73388c55a449189ca2c2a23ac61f0c0e0052154c37506f22b7a06dc4b1097211a402182d305c606a416f823b01b606540fe428b89961914321826f84fe17f2112c22314de1794530415f9562088c53540a98122190c0af80a911f506c63c280450fa1057e32380910b2623ec08d883680d3007c02182e305a606a403440ab87fa2c22048cac3044629ea034c2df05a608ec034408d8c8e20d4712869280d312c425c8e5902d209f423484bf082a007c0fe819515620234561401f941a007c00781a30122190c26586450bfa0a0c2fd82e509620b4c034845d0a7203e40354069803e190c2658645012217f413f84db05be0b4c11b801f09b6068c007813500d202ac0a489e68157007c26d8aa280d3007c0d1800f026a137426d86430996191404885fd050617ec0b284b10972119c25f841509ae192432382e509860b8c0fe80691c1205240be832f0106019c19e8475015609bc29b88930b222512055c649003614dc4954069803e190c2658645012217f414185fb096212e423384d705ca0b8c16f82d302be03e400f81a302ca003c32184cb0c8a02442fd85fd05c60b64031806900f20642048c01f099a02ac0078091000d02ae00f84db09ae192432281b081230004055801f09b6137426b8119099a0b9426184bf09620b8c16f82d905a6068c0b28169050a032404380c3014e105402e806b00c604d41c383430066194403a8149041e296c0fe8e7f0e5a187c45280ed012221ac1108a6a8157007c26d84d70c92191405581b19456288c514861f005a15345128529030a27b2055c0ab011221a400f4199906a24f427288208157007c26584b9096202ac2f4846904fa05a409881f68157007c26d84dd097e12c420a8643098602ac5158a1d071a28a451088d70c3e0ff44cc40ab803e068c007876102d2007c26d84dd097e12c420a81d10232079c0f08ebf14b607f404885370c3e224c4358af08123190c31c8015005a03b424881b10552040c12081990d52)) (q (ReplayFast.packedGroup 6 0x22402484cd05be056c0ae8dcb021e21840038b0d003a1d02025c133003e010c16982e30352012a099c52f05ca007c02182d305c606a40b4827d1d46059425884c3071a01a40448049099a192432382df02660c14269815b02ba05f403f800703620074197819515710cbe19780450f16138c3c9432f8fc6138c3ed4305832a2b02099c2d305be163c11d813285171f9c022879683631f9402287948267007c02182d305c606a40b284cd0962130c1c6828b097205a413e858f026611ac1a085df05ca3a8c25f841d011a191c32181b1113225c2099c0690112133426584bf0962036620e83d8811b191c321808d1b9a03b2046c5910b2e234a02ec6571571012e25884c3003e010c1c682df05a6163c11d86508093007c02184c30962036426b84dd09b60e340258049161e1df4046805d02661d82098c2830bf9017606c84d70096012426d8b0f02d204c41418b1100ba1cb2098c4d709ba12c4261801f00860e343be82e51d4619a2046cad100d2007c0218539010e01745398a870442039c3e7404981b2137425884c3003e010c1c684db00d201240c9808d15da0de406d831d0cbe0bf404386d314f22a2c39a80e70cca013a046c0d9009204cc09884dd0962130c00f8043071a01a426683050eae036c3d682a90b2e0d1404683cb000d0c1606c84dd0986135c3294071880a153453a40498096036426e84d7098612fc024832f001601c2025c0d909ba12c4261801f00860e3426d84d700d2022432f804b161e2bb41bc80da80970a2c06c84dd0962130c00f8043071a135c0258ae30efa2c44285861f0aea064c098854901da1c9471f83048aeb007c26e84d70efa12c42618043071a190c172816904fa3a8c54385750fcd012e06c80690112197c26e84b109b612fc3ab804902621eb42cb841d01190126172801f0086133403480d909ba12c4261838d01b60aa43978ea3068219240b2860f0bbe0124025877f0ef6139c3bc465f89ba135c26684c3097e0cbc281c00b000d036600f804305c60b4c0d480d8813f23dc04f43978cbe1a9a184c7d3008e1e1a182c6470c86373c18040e18fba011c3c640db8c921b5c06d84e909ca24c206dc6490c8e25ec273893281b301a400f8043099a1924323864305ca059406c830909aa13645608b0f032a183c18280e106ea2bf41a0872f0bbe3a8c2a080da8613036400f8043098612c418483971582134c1c6866d01c22ae21cbc30901b205a4034801f0086133432486470c8a190c26184b11d620e5c75c838d0e5e0aa444180e1110221f432b84d30a062bb45908afd063a14c42ec8e3a8caf007c15480691d62191c32184df15c62c4457a85310bb20cec36e874f0da21a541808de907ee085c2da439780d23ac400f830901b205a4324864704fa195c269850315da2c8418e83790a160e5a32bc4b10986007c021838d05ca3a8c32b860f0efa19a654385130aeb039c539430981b205a400f8043098612c43348ab11582134c1c6866d0de60c7417e86d10e9e1b74385872702d2007c02182e504fa1a3206cc06901b215d426a879103fa1cdc1848eb10c1e2ae23c8c58f05be0b4c11d473789aa07f4184860f0c9e2c422bac0d90b1e007c0218643098612c416f82d30aea0e3433688830ca2187c11a828b15851cbe22f83448aeb03642c782df05a608ec25884c3003e010c1c680691d62133426586470c8a190c0fe865105520de41a28af10782187c2c28015112e22142ba8aea8ca3218c32386431106164c43f40d982d2007c324864701b21354281831d0ca219a4558866d05fa1b443a786dd0e161c9e3718283103e2b0a371c4cb0c8a190c16c82d3050a17ec156843d1566143419d465f8b22234a328c0d909aa12c4261801f00860e340b482e504fa3a8c334866d0ca10c4626184b91c1205f41b240d98b1e05a400f804305ca197c334852f01b20c44141868d9d46194653e851301ce299a06cc3050ca20362334c195003d197e2c784de855b01a426581978c8a190c0b8c45d0bf503ae391873681c3192432387fb10fe139443e40db805a225c272880680d3007c021806909ba0b4c17181a909aa133426184b905be05940b48197055a056c0ae8e0902fa003400383650682036c04582830192038206dc2ad05be01a426a84dd05c6065c266817107ee007c02182d3035205940ad817d09963b2c25c8e0909860d941a0816904c61364145827d01b62c3c5908b1d162e03ac3f942ad803e010c03484dd05a60b8c0d48169055a197c1418eb91479197e03484d905a6137416f82ad046a065c00f804305c606a40b4826302e20fdc26a831103fa2b0456d802311350c4632386430a5e065455c8ac11586187c016898309ca20c2156c197003e010c03484dd05a60b8c0d4816909b2135425c84b1051609f42348e5d0622065432f837515ea2bfc57e861f078e0ab2188cab915822ad45598ac3088e187c1564197803e010c03484dd05a60b8c0d4816509aa0b9426182df060a0c44334815b02ba05f403f81968cd3007c021806909ba0b4c17181a902e20fdc26c84d505be19440ca860f161e07f410b823502460a2c34e8b110d82142c33e465185be0b4c55c8ac10eae165c30f87ad1586396411a453985ca12c416980fc84d7118c0ea417180d2136425f84b1083205c400f804300d2137416982e30352) (ReplayFast.packedGroup 6 0x27c04382ed0232005c26184b11d6213442b7812b0e5e0e341a7812f01a904ae08c82d305be007400b82ed09a215bc11a85611d62191c26184b1070e04ac57f8add16422c4458f8eb7043e16fc469412b898612c41c38119003a3ac400b82ed09a215bc43285610a1604ac5878afd06de1932096c32105f904ae08c82d305be08d432386430c3e1acc076821f15ae2b2c2df8824813f04ac75c811903aa0b4c16f8235003a0bb400b86490c8e13442b081690326027c096850b15ba2c8458f821f0b7e03b429888ec825b0464264870b0e9e1a54011812282570074088c2ed002e02ce2b784d08153187c016401d8232191432184c3097e0074267832b016602a4095811102622192095c4bf09860cac08c80b3079605a2088c193022102a60ea80a88167001426782df05a60124054827d0cf502a625c84b105d6119432180a915da2bc430f83c70edd02a625c84b105d611942618387097e105447c83c70ec61da417d876a803b12fc25884150232191417182df05a602a400e8235016602b40b481930352010c011888b01da048c45c88e50d360a9c2ed82890df209b433b86bb0eb21a440888aed137229ac31380f10135044608c802305a60b7c11a84bf096210544458649025502ce08c82d305be08d425f84b1082a12e416c81d508d221940b48193013e059c0888add11f22a3459087af015619541a1821f01663a243d94111896212e40ea846902320b4c16f82350c92191c2eb867f01be04b45458b0715b609a4225891d12361394722401d802e13443238643097212c40248563003a11a42898110803b012405484bf0962105408c82e305be0b4c042816903520d3c11d888b003a12c408c80a902d20b4c17181a9010a0d3c25f8415025e193c3c08b0e8a330214069805b000d144e08c80a9009205a40c984b1097211a428c834506ce144c59080ab0089144e0548049096212e423484bf082a144a28cc4b1097211a425f841511f2144e445867e815312fc25884150232192416f82d3015208d475c828310ca0f2c0c98023111604ae47e812a8797046475c8283097e12c420a886505a60b7c11a82630796144c29781fd15b6008c45f45138232219425f84b1082a0f2c44586e68797046416982df046a12fc25884150c920d9c011888b0256078e076853711c102a600b84d10c8e190c25c84b1009209f42b18469015204465768ae315e22a045708aeb0c3e16fc22589ac815312c425c804904fa11a400b84d103da130c0548111068a0594029838c8223192432280a90a52012413e801709a2078c0f481ed0ac6098c08c82e305a623e41e583c703520d3c088850b09921c3439a87510bde2a5c55086070f1e183440440a9896212e4024827d08d2005c26881e903da0464261816101521d3c36883cb068a0d9c75282fd06020d3c18e868b015615dc30740a9896212e40248469097e105408c84c30e160f2c1a283671d4a0d3c40f8b21162202ac0fe80a90d6d0f2e25884b908d212fc20a84c3070e23e445481fd0a5e1462197c8f503b50c166d586aa855b005c3238643097e12c416f82d30466105c2dc428b850617fa137c32105ed08965608ab10c8a190c25f84b1082a2ad40cc83010da21d3c35586ed077e0eec21e822503b2098c2f085ff158508961ed86470c8a07e42c68abd0b7e15ec4d041b18c8a190c141826b0bfd04b61fe868e8257008c44586a68253005c717409f9622027c56840698df2199a02ec4050601012e2b48da480931914321856d04dd011635382250121007e22583be803b2c8458880910d6d005e03484cd002e0b7c26e804905c613540ae800d02b6001c04384d90096008c169801f008606a40b48e0904c63ae455d8e1b1559005e00b8049025204b403484cd02d23ab400f8017009204b402584cd0996191432182d905a60a142fd82ad0552001c25884c3003e010c00b838d009204ac09484db00d20f2c19786e6802f012c034801f0086133426184b105c60b4c1c681a902d2005c154866d0e5e3ae200bc01f00860b4c17181a902d212c4261838d00d21334172801d008a021c397828300ba03f400b405d89a6007c02182d305c606a4024813d0c8a190c1828ac115fa2c844418881023e142c2ec869d06761b04372401785a6012c16f84d3046a007c02182e30352194432486470c86005c14581b10b26385a00bc01f0086133400b8006808b0b4c02582df003a134c11a801f00860b8c0d481690962130c1c68eb915622b04371808d1b75007600f804305a60b8c0d4816902ca12c4261838d0096012403484cd0996192432386450c860b9416f815b02ba1504704817d021e01fc2c380451d72021c3978007003a0654441888110fa1d0402e404580860b4c17181a90c922ae455d8abd0a26153443080450f25011e3e880470f09150600f80430a71012e0248069099a0224025812d000d0cbe17280431d46144c0468a8b01ce29e2025c0690112012426682e305be012c26a815d02670034003404b8962130c00f8043071a0b4c17181a9099a0b940b2816904fa3a8c099804b05520d042ef801f00860b4c17181a90c92190c19780470a821e0a197c6490c8615043e5404b8266007c02182d305c606a40b284b109860e34024813d0c92190c441887d00960cbc2698ac10a623912197c01f00860b4c17181a900d2))) (q (q (ReplayFast.packedGroup 6 0x98c0b4812506560152112c50b044a0de450d412f8c86191c2da84b109860e3402584b908ca0aa41568263025e2c2453d83ff0ca61b9a06cc4471c3d007625884c301720e34038804b003a0b8c1698ac3155a2ad40d48a190a160de40b4826301b20fdc70f843d088e397455940d98c8e190c47840b980e2012c00b82d905a6036405c81a3001e16e40b48263050a0cbc1b382ac865f0bac1a280c700d50ab610b82ad16122b7453d83ff065d0ab610b850b1baa08965678a6902e30ffc6d740d980e2012c00b86470c86130c25f84b105b20b4c1c380b90346003c0b4806b050a030c20b8e92817301c4058c2ad0097005c3238643097e12c402540718c8a190c06c80b100e215ac0b840718162195c06c82eb00e2007426184b105c60b7c16c82d31586178c142816902ce068c1c68341062239fa058c0d905d608941a2843d0cc202c45878b0114460de471140b181b20bac112866100e2199431384bf0962105400b86490c8e02c41bc8a2114520ff43278535133639e405c40b181b20bac1128345087a199425884bf082a02c4583888b1c3d02c626184bf065602c2332c071003a199456146618cae01c400e86610bbe199606c82eb044a0d1421e84bf0962105400e80170c92191c3218ab91582066455a83bf0de21c8c38784d10abe2af42df84c9133614c44d146618bbe2b0a112c6570962130c1c683670bbe089232fc0171bf9089632b801d15720894556465781b20bac00b80b3003a01c40248ac301b2130c2588657071a189e51583790c4d195e1758017034616e40b481e708050366038801d002e130c2588387013e036432b82ed0bbe0aa40ad865e81630234324864701b602c409286e70e821644463465f96422bfc28687bf05be0b4c11b808c8caf036400e8071013e130c25883870c8a190c25f84150bbe0aa43138657050617fc21e8373011a2bf42868dc88caf01c400e809f01b2177c1548657160e2bf4545850d0892372232bc071098612c41c3801d013e03642ef82a90c4e190c32284b908ce17fc13184bf082a023410b849107fa2b3c579850d1ba9124632486470c8a25b4373896b024a058441486930a521242313c4bf09621054324864716422c44055808d12da1b9c4b584e5024a20a22e4c4c309620e1c57f8eb70c4d036600e8071013e130c2588387097e01245908aff0b923adc2b7808901b207dc20e8a7b0e3e101443c8653824a1d122e4c07100922c8400e809f098612c41c384bf082a172415480ab0dce189c046812504fa1d12313c4b10972119c25f841515fe2c2405587e91519172625f84b1082a130c1c381a31cb22bfc0558eb70dcd1506176815b8ad6134204fc4c309620e1c3228643097e0b7c1698ac115662b0c286836f009208d404684150ad617ec21e8dc8811b023432386430e5101c626184b105b20b4c2ea854100e2027c2e485e3050a05a40d1838d096212fc20e84c30656056a2eec2ed002e0f3c268415b8c8617740ad83791452194c30f8321128117765878a730c3e1014327415b89620b4c17280fb0162187c5148a8b14f2039c19087da8163191c321802d1306138c49b409f803a130c25f82e305be2ae4560861f005a153455d8e0902b60cac3ab4071896212fc20e801d098612c41c38627013e177c15485dd0a160b7c16982371016023457e8dbd06760cdc05883471d5601c22eec50b0c8625c430f85dd15f9027e00e8541098612c41c3862705da175417284bf09720b64169856f0112036420e83d908d6100c07e80cb01c60aa404f86510caa01c439f8b0e80e315340388b168cab06140b346539452101450742a985520dbc50f46518c8a190c4b789030bb625c2313c6470c86130c25f8ab915822acc30f836f005a260c271832b126d178e17684c309621cbc2ef838c8bbb20ec180843d0bad1726088854081b302242b782ed097e12e4258827d08d603622a0c88b0a8217742e484bf0962105426185e30cfe05a421e81a3071a189c327c643098612fc4b8837914460cac45245e385d612fc25884150986098c2ef838d068a10f42f186278c3e2c1c514860d86f2387a2f1c50b0c8625c41bc88491441177e00b83730b71177625f84b1082a007417182df15722b040cc861f02561ff4704815a8b9312fc25884150baa007426184b9070e11942ba888b0b91175e6dc833a8b93130c258838710760aa4297836f143e2bf40d1861f0f3d15d625c84b10baa119425f841503322acc1b7883a8a83005c2bb82eb09a215d42bb84bf096210542ea84c30ac617240b481a3071a222c2ea854101720de42f145c9802e130c25c84b104fa07a42348e5d071a16e60d1800f027515de25f84b1082a130c1c3888b097212c42ea84650c8620ec33f836f04fa2bf41e3861f133115d625f84b1082a007417182df15722b040cc861f0a821ff42df815b1b962af22a0c5d50c8e191432184b9096226844d185db0bb224544ca851384fa11a21e5c0ed164229ec3fb84050e790e5e07686490c8e130c258838715fe385c75b8396869f06c40ea401d8232005c00e834f0bba0ab203bc1d5050619143218076825f17242f0812e869f007400b86470c8612fc25885690b62371c20b409f805a1924322809e8513181c58641318d5a1a72097c6450c861982095c02d0d661534325409f920e176c4be401d803a) (ReplayFast.packedGroup 6 0x15fe1f2857e8dcb087c0eb46e383920e3a36dc1f902291b5e6f58dd91ba6367c10f86c9824204f436446d182ae0452364c68902291aee26b86ba8d8f0dc419b46c58892370a332c4010cc91b0e1fe82fe8d830e9418b46bb829604da35bc20b03e518ce2248da909221b7c2cd86328d67055c19484fe8d6302240fb46ad9cb634ca354c2e9000d1a8630185fb05320ab211ec08903e908e611e82cd04711a760c986a88d2b00245b1469384423752348c00d16c51166111821f182911462288459098d1a3e38d874c8d1b15ac196468b829e04da313c3bb0dde1bac36f8db7066e189c17b468983f2075a343c36f0e5519ee1d2838e8cf30cec33bce69077919b630e859e8cd308442ff46678a9a13ba314c4490c511996111809a8cc301b46ce46598446048a32bc0eb0ba5194e2cd83bb05e60bfa328c34b0e55193e30e85fc8c7f085c09e81388c2f185c248463791b60eea106c251046d051e1068147022918d60fc85888c67177c19d83f706ce0c6a318c449062e0c641b383f70c530cec73485de8c4f0c741b383168c27157c30986008c37374c399859c8c331814291816b022d185e2cd83ba8c2b383c2ef460d9cd20ce22f1c3370db60bda2efc449077d17761b883008ba7167c1df861d087a180a2e8c63f10dd1726449802c8b8f094474645c58c7e171a06bc10101ad15de31d8628820b18fc2e24073820a01ca051c103014515d638286f68ab71b0435845598d8219e21cfc6f9073d155e37c86888a631c8c34345198e6a1c72289c74f0e2d13263a5873089531d2c38a44918e22132220ac70709510f6638084a887af1bfc25443d58dfa12a21e9c6fb09510e7e374839e81e303fc078424d8c8609320dcc10d03710f463228e728797095473b43978a5e2072041c10d01050206086808080ff043403f434185d60d0207ec10701f903e608380f8872719242ad438f8c9215621c4c6490aad0d1617683d486870bb41e9433f85da0f4218cc2e906310c561748314862f0ba418b432f85da0f5a196c2ed07b1029e08580a685cb0bac19f42c985d60d0a156c6450c350aa632186368523191c2e9426b8c8e174207bc10701ed03ee08380fa844b190c31a41ff8c8618ca0fec6430c61078e32286188363191430b41ab8c8a18520ccc0170355057e1508e88825f0b2436187430d4104a616484a91d1e1b1a092c2c90d921b1a088c0790075036603c806481730ff406c40b3899236843904045871e12bc1c4401d808a007402fc01700a9007602282ed002e056c00e40538a1a141457b404b8a1a0cda020c50b0ee9007600e8041008a0bb400b804b01662192025c04505da130c25882e305b20b4c029804b00be0e340d4872f03fd017e25f84b1083a0114029804b00be0bb439782d905a60a140b4819300460b4c16f823501da38341488591011a14d4449405f85a6012c029804505da0b6405c845f050a05a402f85dd000d02e6029804505da0d0c025801d002e192432384bf05b20b4c05c8285010e13ec6d88ea68173012c16982df046a008c06f8add07962b0a058c19302d102ae046852f03f9027e109811680a7012c26184b1070e12fc20e82d305be08d446a8023011a03b41b7861f15fd012e0888045802e191c32184bf09620114025801d0082014a048cdd5159d014e25f84b1082a011402484c305be0b4c11a8053158e2bb4558821f03aa03b40d88387011a383429a85911125014e029804500920b4c16f8235097e12c420a86491116008c07688e1012210f41358ac1156a14d471140918092191432185ff04c60a0c0ea8aad0a623752029c0450092175400e80170c92191c04f84fb09fa0c7409e888b004605ca022c01d008202c400e8041008a2bc4576861f15da0b7c169823b02be03b2022c05301620112029c0410039011600e80450083005c3248647098612fc27d804106590116022801d00a622ec3628379033206540944053808a0b4c17181a90962130c1c684b900a60bac1a2851302d1014e02282d305c606a425884c3071a12fc20a857701560aa43734045802e02e41758045001e16e409385df03ce001a022c4bf0962105432482df05a6011411a805315862b7459080ab043e03b439e88e080a7011416982df046a12fc25884150c8a008c44580ed11ca187c2ed85d90725011605c82eb0962007400b86490c8e12e416f82d905a601141a284690bd209f40b3823b09fa13440f785631da5011605c84bf096210541b38053024a02ac5618b210c920b7c169823b0122078c022405385d609f4042805302d10496285888b1b5d02e626184b1070e049409380710bbe0b9425882d30171049625c84b108ca130c1c382df05a6049411a812f15862b74590821f072d04be16982df046a15d4097836f15fa1e8c565412f897e12c420a888b1075049625c84b108ca130c1c384bf082a15dc0558aff0b923adc13e86e70ece146200ec01d148902e613e80f880e3068c007806a803b01c400b801d00ab159c6e3401d80e2005c3238643097e12c400e804b8aca369200ec4bf0962105c00e84b1098602e41c680710c8e190c2da804b16221964511837909221942025c071003a190c32380170b62133c25884c301720e340978345087a012c5848a7b14560ffc306404b80e2191c32184b109860e342da8217009612fc28582251baa)) (q (ReplayFast.packedGroup 6 0x2aca1dcc2e9051b005c0ad40db89c202ec06d40d7863a005c06b8013051a0c5a1cbc2210c350a364fc8017098612c402482ef0716049c569813b00a6098c3e140d785d201bc18e89f9002e191c322864305be0b4c55d81d509a2012403b82830abe15ac3a08ad3162e19ac11a85ff02ce2c5458181931c5223cc3d6843d0dce0f2c34d88a10b3615ec1de406f80be007417480d70a0a0e5c00e82e900de10f4271802d051a017c282801d09c20c7457f84911b8a0ee405d836702da0cda1dcc31d13d6003475f802a851b005c322864309a217fc024855f0aca098c141828d03aa2b0206bc9f9002e2c6c06b84d0872f007418e801700260c5c18c82e905de04ec2d484d0872b159420c42ef898612c40d1838a8487002c121428d8b7e164c6ea8ad684870524015406f80be27e400b806f1636035c00e82e909a1035e4fc855f0aca2c542df8b168177005c17182df017501be282806f00be05b400e82e901ad05b61a58afe81af0d2c00b84d10abe159457c85bf0ec901be6e0806e81770c5c00686a280df27e426184b906be017c57f84e3063a138400b86490c8e19144ab8deb1bfe1c844ed800d06320fdc0378af30ad600641e085850efe2bf2037c6470c8a0ee43ac83db1c562be202fc9f90c92191c32284c3097212c42ea8599005a1ca4283806f0bb2181c02f80bb06be255c23280d71b8205b457c40d78c92130c25c89f906be12c44ab8465005a005c3238643078a1e142d889530b22370457e40bb93f2192432384c309720d7c4ae405f80de166401685d90baa1924323805f134e12e425884650c8e19243b8801709a2192432383c505de262202fc06f0e52166401685d90baa005c32484b909620b64169805f015a11ac3b685af050a13442b4861f0ec9017e39484e10b3201bc016805f0c421d9430386470c8a12fc25c834b0e422be400c865c80bf1ca403780d70486109c1ca86090c720f5402f8e570175090e1a589ba81af0d2c54140bb89721754258831d0b321ca4016806f0bb2182430580bb08ca181c27080170c8e19141a5872115f2276c2b08585001a1e1418c40bb8c92035c3dd405f8e5201bc30484270c720e5438184e90a36181c2cc802d0bb2175418e8649097e12e4258805f017611943b285910832264a05dc06f0e52166401685d90c9212fc25882df05a60bb404380bb01821d942c9859111d2264c11d8e6f083902ee394806f0b3200b42ec85db0baa19242d787650b22244c3c282ef121d017e3a385d5097212c42c781050486092405d805f08c902ee32482df05b2179c2d7885711d222b40ee8ec680df1ca42838599005a175418e80170c92191c32286430c7212e425882d30cde26c43b98427078611944d485e109160f1c3a68925015a1c6c28e851f072a11c40b58787051a1f0405d87f100de16c42da85690b8e0592146c101051a21da037c639098612fc25880ff05620f4c3ad80f100860e2c20b806f072e1dac44847878c921914258802d0c8e26c425f87650b2210644ce40ef81de10521e1c5990786138418e87870cdd0f0e2ea86490c8a0b64169808701120f0c142878f935217844924787803a1914324877305c60b7c3c38e6f02b91e1e00e86450c921dcc00b84c30962003418b8db107151d0e00486f28e5316644fc86490c8a2bdc39487431352111c58180a900be2c5a3a1c6450c8e19242cc8729136200b42ea89f9097212c42328743162e16fc2c88b15133a15843c285848e8712e4258846513f21e4a394c9f915ee143c2cc802d002e191c32185d9003a1d0c30f8b1700322c0c33e8deb0ab637fc3948ad30ad238542d847298bb2176c4fc86470c8a1ca40ec8b1503f215742c34743803a27e401685d50c92191c25c84b1134e119400c87908b331e3c18e84e30a9a007428789f9002e130c25887450716004418c83f71ba637ac3998dff0b322c5c00c87431605166630f85988e8b005c3c387448a5f005c1b387870a5d1e4e00c832115cd1e4630f8b168d1f1a3c291478f93f2153457b478d843e1a9a3c5cabd03aa2c7a3c3c76b062d1e1625c84b1078211923c1cec105ed1e0614186548db704f436d477f8b7e2be205ec001003a0ba425c82d9017a3a723bec4bf0962022420c477b8c6e0c020cbc56b032d1de600a857b131d1dd6073804e87930c6c1e48e5c8edf38fc17e476b85c60b4c008801303511d8e1f286168ec3065408f475987ca0ee23a8c18502c91d3e044832c8e97008404047458a5e1924323864311991d0e22383be8e4f37940eb45a98b521c9a3a0c28302d11cfe56b8a77043a2af239eca5707ca292a03ac0170706019c03a83168e6f2c1c30f8b088e6b09f40b447319622187c587472d90ba075a394c5db1bcd1c9e25f84b105be0b4c11b856f08311c8e0a4871c8a5f14bc32486470c86223c29a88968e432bd41908ade8e3f0d641a0471d801604da307c60f0a5e036a1cdcb0d07362c4238bc47908d50e3e0e1838e8e2b004c09d47118a9a1a3c290470f8b7e13b2386c31d09fd1c2e0e080828e0f0ff41804705813a00aa380c14b0d7604e408a824f0dff0aec11b46b394e629c4173467b82ae0ca43598113062e072433d46fd87ee0f6c1a246fb88c2021c34646f982d637da37bc22103b51bce1768eac8de303e403546eb853606f417346e98292044a373c21f0239) (ReplayFast.packedGroup 6 0x740238017096212fc20c831b06ce01bc029850903aa29f455a80ab158105ce023801705de04ea092c02d14bd0416029802d02d9040603c8026818b0a0c0b340c38802185a048c02d012212c416980f90c8a190c06280c30bfe297a078c4c3097227e41af40ef898612e44fc805306be006a055c4010c51014e4fc8017003a0ba40168b1b00a6056c581405393f200b458d806f0c8a190c05580530922166c2ef8a89050619a2055c9f901562c5c2008a7481c3144c39984f10c7e1672055c02d13f22c6c00e82e9002e39ea02fc447011900b64fc801d005a017c26184b913f20074016835f0c92005c32384fb06520b8c16f84fd0baa01bc258801b0c3e04140ac80ab0eca15ec00c84650176111c0be80e08157130c25c89f906be175425880ef020211ac055846481df041426184b913f20074016835f003618943118649002e191c27d806f0c8a18e417182d3088211342ec895f12c614dc2a7853510ea253c0d480610606010c3ef895501fe03c421180ee820b00740168649002e191c27d83290d96273a00dc3d500350386324864501c2213c42c851510ad0406324801b0732154c4ab81610a6e21ca070c16b0c9219146d1839880bf192400b864709f60ca44f1402d803a00b400c89f900be2c5c30f84e3012300741748047000d017e00e802d0032024402f806f0a1e191c32280e102022c741a5856108e21612080c0910153153405440e18c0e005400e802d00320244037850f0a9a187c6d485190eca1472048c01d005a006458789f9161601bc26184b906be0d2c30f801a805b00b4527408d9b521b7c6f58dff011a0cd2016c06f005a111c525402d89721754258846500de143c00e82e9008e27e4324864501c22c0c2a68007005a16bc4d4873704c6181c5828199042e079c04840e180be12e42ea84b108ca01bc287801d05d2011c00b86490c8e191431c80db0a9a00b42d789a71352187c31186250c16181c3048dd31bd6124470885131bfe109400384ef017a092c1df87bb020a0fdc08087470e920c6c381812506ce0d240db839e81b727e452940bb93f20d2c58140ab808e1bca046c3671c2a0c6a023c01d008e005c32486470026023411a830f061613ec1898ab8811b011c00980111432130c171800d010212c416980fd002e192432382df04762b04046830f061613ec05d8ab900be036c3ab87ad0b260382046c04700262b0416f82d30476004450c806f091a0dd4046404780de27e400b86490c8e130c25c8119008e13f427d801d00220c1c18581b506be08d40558a29162e1d940ca837510e102ae16f82d3023208d411d80aa80ef10141118172808f007408c806f09860b8c16f800d002202040ae8077060e0c2c02389c5023208d416f82d3023208ec18489cb0446279a184c6490c8e0dd4468880d09ca234a023c2df05a6046411a823b096203f432382e305b2288c3598b0f011a088c07680470b220c2203bc00d13c2046403b8235061e0c4e17182df001a0574274407785c60b7c08c800d02ba130c008808100de0b4c11d8077061e0c4c02f80db0eae1eb41e3837514510f1e25882d301fa191c111859301c2283a189c9f905c60b7c16c82d314462c2c3598b0f0a12088c1e24077802212c400b84c307160c4a037ca9700de276c5008149036501be03789f915ee14140c98ab31c8a04f454b81b3140101be00e86470c92005c03784fb0652276a037caf500be2acc4fc8af70c92191425c84b105be0b4c53680770a9a00b44a3806f046608ec024801915fe11942ec894280df1924461821d04462b2c0378afc80ef29b457a8ab313f22bdc324864705be0b4c03b83030a9a00b411a8afd0476088c476859111c108d600b86470c860b7c16985b51d4216c203bc07700220ba425882d300d603e400380c302d102ce0598e9a80ef2acc00b86470c8a190c16f82d3003a0ba41e38acb0b8e2bfc26881d500ee157c2b582830e822bf411a8af915e617fc0c9821f087a048c076869b0d32166c6ec83bf077a075c2c888a28b8f287c1e38acb0baa2acc25c84b105be0b4c5368233043a171c23280df04c617860ed86ab1b3e37a22e3c0ed003a006430f8afc878f007455982df05a6012457f83c700322bf430f8a6d04761e222ccc91f015e1ef21e3c4b9009212c42328aff003a0ba450f89f915ee005c32282d301fa29b42cc827d15060f1c07387eb0c0e2be42d4c56309a1166625c80490962119457f86450c86163c54183c701ce1fb43f585db0fad163e04280d28aa7191400d89590bb6154a1ccc6490c8a0e622bdc34b13f2281228dc16b0a41145e323864512c6145c42844ed88920ef2029c9f900a513a600b83170ed6183a271c9f901121ee2245c3e5131511c61ed8782884f059c1648263087a17ba20ec3671d350f56016851500290f4e0fc83db0b190a2601680150a9a0a221e2ce051bd10f0e30f8848878310043da428f80d2013a06bc45f0591017e02f801c80df005c3238643051d017e02f8a5f0782035c28283b900de0c7426184b10a5e1d141c580110c92191c2a68017097212c46d48dd3104e144c74d84ed032604f43a0813703aa119c53e8ab50892269a1e0c0d70a0a0ba4037831d002e130c258854d0a5e1d141c5801106320fdc26885651b52374c57e88270a261ccc74d84ed0b3a064c09e811b026e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e470c40158032015c17182d30046007402c81a902ca12e400a856f09621cd423482c902d207b472e8e970ac615a432480170c8e13ec1a3816b0036297c28582890e221cc202cc01500320074175838300220c8c72e401b80ae00542b7802314be27e428582e305a62c0c248859b003600b40d4401b93f2297c2858057002a15bc5818da91c9e15a458b861f02d21cd41318a89089617c200ac02314be27e42858057002a2b4c55d801b0ace2c0c02c8dd30922367c2cd8de9005a289202cc9f9043a29d200dc9f9162e187c32540158046016400a801d00de0b8c32480170c8e13ec19482df09fa056409e8a5f0a160b4c6e984911b3e166c01681a9102205943b083111582187c00d402d803a006400b8383002200b472e406f80b20ed402b80150ae201bc0118a5f13f2142c00c86470c8a04ac398854d1b5219f424885191c9e156c2cd808f0bb617640ec83d30779005602b855d00de008c52f850b002a181c03982890bb61cfc6ea407380462af452f801d0a16006400b86490c8e0b8c16f84fd09f60ca409e81591c8a064c0ca8165144e05f40088074802b005c3248647015213f409e8073002a008c52f850b00322af46d485191c9e391429b808e8153297c285801900e62c342a6874d1b521c6c727808e80e7008c52f801d0a16006417182d30e9a1c6c039816b0a460d1c1648341087a0e0c3f981a904c605a2039c023003a006452f82e305a6059c0b2826303521fcc1c1843d1cb901be02c8a5f003a142c02b8019002e1924323806f0aba2b5c3038da90a32393c03984fb15a21534047c51f0a3a05ac1a3842680e72b5c1da86490c8a12fc25c89d306522b441f5854d091501be00e802314be27e400b86490c8e2b6c30f812b09f60ca44e9405980ae297c02c8acf0ac2159c56b847515b5016600e8017003201641c1805700220f240118ab500e6297c285864905be0b4c11980ed1c2e3aca02cc023003a006402b82eb002e192432382e305be0b6416981a902d2098c142806f00b2159c39780071d2e003427d815d01a9016617182d3004606a40b4826300b101ce10e8a6e80df021c02ccab5144229bc017c21d0bc1008e02b802302d200740098017027607a416c837305be15740394023803a004c00c82eb000e12fc258806f076a023c20c808f0346007400989f90032015c00b84c309720b7c16c82d30632008c0b081ed050a02f406482c9046e04e4017803706c9008e00e8013002e0c6418d8023011e01bc1da81a314be27e4285801900ae191c32284b909620b7c169816700b215c4054843d08d20cf405f8237027200bc3d2810f0b1a0f6c70840a981b601bc04783b500ae15c400c81670046068c29c8a5f13f2191417182d9059202a476680ab019e06443658473089616643f54059802a015c52f85e903d619fc06f859714b5008e047806f01b6015c52f86070046158c2f481ed0efa2c7402c8a768047023c03783b501b6068c00e801314be27e42858019002e12fc25c84b105be0b4c0118469019202fc0b38419046e0c6c18c8139067a0c7409e802f0f4a1b2c05d402f89860b8c3a54023811e01bc1da81a3003a004c00c8017098612fc25882e305be0b4c164802f02c202f420c8237063204e401189f9058d02ee048880a805f015c06d806f011e0ed42b8801d0026297c4fc864905c60b640b380ab032200bc36585db0bb2246c2a68a02815705f425340a98c9219143c7408f80ae157415582df05b201ce10982e305be0b641698a39022e05f44f8406f81b6015c0378567149501be52d8a5f0152187c00a860700de2c043658a9a80df015c52f82df05b20b4c2b0856f079e021c56b8a77046e0a1411080de80b3100433f40578cbe0062029c5071bb9012627786f90a41011e0b58164805b0c6c21e8e148033006451740238e9600da00cc01d05d2191c322808f003200b401180491341008e016801900a6008c047801d05d2192432385150092266a016c105004500660118053005a05b40118019080201bc05580ba80330fdc016801d008e0fe402b801901562c8202bcb0901de2c1a023c02d07ee03c400e8047002e0c6c029802307aa123c037834d0692023c32386450c72130c258870307b21d7432d8577058a0ac4157838b008601cc02b8515112a01643ce40578c92191c3f780570f3103c64df89bd01df005c32386431d2102ae1dc801c8047130c25c89f906be008a024c017097e12c4146839509a1008e0118049011e014c01689f90c92191c26184b906be257428b817d14150126078802d1552008e047801d05d2011c00b8647097e12c416f82d300920a342688565046e1064465831b02e6008a048cdd30a26199a047c01d05d2023c1468124811f00741748017011e39ec092408f808e0074174800700de014c284802d002e12fc25882df05a6106418d8367011e08dc0428049151a2c240558b20811f00740238017096212fc20c831b06ce03bc03780530a1200b4322808f16122c84200859311ca172428a872a811f00740238017096212fc20c831b02e60ba404780ef0c8a0b7c16c804909a2008c2af81990506084c0b3817d154616444728ed71139023e048801d05d2011c03789f9002e130c25f84b909620b7c1698363024a0124268856b0aca106411b831b02e6008c053857b0f421f3404788c88333) (ReplayFast.packedGroup 6 0x6e20eac1030ba104960d081248177142405d417382e60752085c19b0215129e26984a688e3003c23844a18ade1d3a158c17f05610b9e2b182e680af134c02b40a98ac602a21cac27d0b1d08ee26e823a871312841c4431189aa0e520ffc2c303fd097e082831081df0224077407584be01d2177c2b905dd145e2b786b0847b15bc11e451582fe045a013c02704b7096c05344838546120c0f144fb85d239b2277c379032a1a9a237c271033911b623784ab08d913a620282fe89cb209c34b42998ac616220d8c2990be606c2271c18d0225133e24b8224898f13dc1c940e18b7e0382261c4db09a107a630085ff0aca07a225fc61f0b3d12e61ac82c8896304340848036894f172c27e449f8d7215121e3c507078d12361fe878c8917169c15442538002054426b8139005614041298074832306f40c8448988f6184a23ac3e51909092e1d1824a882f124c20b4473820603fc1ff809688e3068c09b41c7838e020a235c37b1cb9053e1ba8195029d0e8e18c83a30635114600f844b1d090e8616483a11cb911062af86110c010e961d28392885b09f40b341ff894a07fa213c20b0ac6162a212c2eb0e5d06760d2819d0035108e04281f5049e07da074c4ad095e0c6c07483148257098c0b340bf8566045c095811480b30e842b580590ad61a3405f832e883f14143a6441d8abe184430085fd05820932173c227040a07c216fc2cb04f60b9c16f441b904e3a6a1fdc5051ae100e6086810900710fe6285849087df082c08a43e383f2098c0ec43df8a0a1c421e1c50b07850f661318eae87ab142c6f543d3863a04f42804107821a041c1e7c011070601921e5c5cb0b0d0f262b384d0878f181c34743b9821a12ec1ac803c873f172c280425584aa093c09c439b831a045a1ccc0cb01c711fc07143958652003418b426b89fa13fc21b82590b0209ac2b48212871730140738c60825b0de4096438985d20bac1d28386853f133c2c28589053e095400d4373883e12b420d43639c7e194a1a7c44b0779062e218842b0631061e0c3818b00350d361c1834086930a2c36083928663137400980ed063610b4198433b89b639ea191c3ff07750c4e1ac818d00750c460a4800b09ae1aec08a86e9051f04e415d824f0029095e14787248373002c0dc82570229090e0be8166837300940dc8242835706ac15684ab08fa0aa4301424b86620c620b0c16104950c3e0b3816902f605d40d0801a86172f74157c17d055d0c2626a8157001a044c0bf867a860f134c73d42af82ca059c03782ae860705f40bf836485df125c2fb81fe85cf0b0415c8168821f0aec08742e3858207a216fc5ff0c06157c15642d98682397418b831b036f124c0db42af82fa06cc14682af022d0b4e22386788563059c0b28113022e0aac14982b0858f1354006867a855f0a4c15742c585060342158c2b5055f06fc00d42ab822e0954089429782aa044a14ac15502290a360be81b304aa045a076c01301d90a2e1d783928513052413ac11305360452125c14b022508ee009831a846b05ec726829d022d07ae250822483d3128415441d589ba1c520ddc169052a05920dac1b50912033a0dbc42d005906d614185ff0c06059c067855f05460ab432a80e283330d84295419784ea059a01ec1850caa00f4060c29701823a720b9c4dd002605a409b8165056604ae128812a82db05a4095816482b3127c07e414f8676198c027412b838a0a5400d4125826a043e1598168821705d40b24105821a042c0058149004903ee08681070346018a078c3ff1c3d03be2b7834481db137418b40df8a5a14a41d5839281b7127c07b40d581360c04064c5590db102fe21580bd8936007205dc34b066d02ae15b8499018e03e2054c20b03e1023e03c811100720a8474e40758876029a039c45d059101be0b282b502cd016623d8481065d015e0a782290271005600a86ea80a30054228402d802a06ea00ec015098d006e00a82e680330e4c1c481c3002f05e40b24015803200540cb80170c92191c00e802d00362c044ef84fa8037007400c8015069e065c0168ab5002627e45818505002e0bac268855f160a1594583801b0b7e374c28986b90e1e13ac09e831d026e14bc037402d802a005c00c82eb09a2159452d8059002a005c00c82eb09a2157c2ea89f9005a2c543c580570bf2059c0b4816b032601cc028839a80e7141400c87111ba60d1c35c841d0681015e00a801700320bac268855f13f22c542828e5d05920d9c1a38057161a1c446e9816b0d720594037c1931d35015e00a801700320bac268855f0baa01643c580518d962a82016c02d00ae2902016c07304c601bc06d83e307be191400a86430bfe10f400e801902d21dac0c9816700b2005c17584d10c8e18e425882e305a614140288dd31bb237fc35c83bf005a0fdc1fd80fb03520c6c03a8367050e07ec70985790a8e15243fa854f0aa20a9c07f812880eb00542af8057002e191c32181d7042e165c2ca8139079622d2037c645002a190c03982630bfe10f403783bc80e7005400b801905d613442af819713f212fc25c83ef00e6294c32386430a0a01446ea8dd90b2e16543bc81d880e7006400a8197002e0bac268855f01b6141439e861680df37fc02880da80b3005400c86450c86118c14540578032005417580171c39008e1b383408037)) (q (ReplayFast.packedGroup 6 0x1bfc02980891b52209c3a684a9000a13740ad80010a9a0cf41e68ca91956187c5a486a30a890f3626e8001079a1cda029c089010e19f471c851d011219f471c805309b21e346268c4f0ee231723c6c0890f1a1e3e51f82af17551e3633e8e39097a1e2e51d82af1751014e0008089000a056c3c88053079b04f4048831d06320f346fe4053822a044c0fc805302fa2eaa37fc089010e00140008c4b18f231843c58c7709ba153420f815b1b5212a4644882704d20cf43498c86881f1e3420780891b52209c3a684a909ba00042a6833d0f1e045409c813704aa1bfa3c7c4dd027a0524048831d062e171c5a6440f8112021c000867d1c721e3c1a5840f0a3b1b2c63284bd0e21103e3958dc106ce10f422687910ad61d3438d84a90a9a012428e831d0c0a0c5c18a84d9081e18043cac5fb0f270ae415447918cfa38e46558c9b097a317a3c7c67d1c72314c64f84bd191d1e366258c7d06961e2c63b84dd000a1cac1b3823b079a13423c5c08918f2150e33e8e390a851e2624283648f0b000408a8113027204dc39b825503be0aec3c24787855e05f42584785959a00523c1c0fb034605ca3bfc375066d12f610e87270db60482257c4af097a106418a477d953215423bcc17d051a045c0f08207033a058a39bc1150e6e04e23b9c2af17d91dc66ed821f04c61c9c0b481f9032636cc08a433d8ace104419e476d82920fba3b5c34706811d96627808518911d460be87490485106e34781950a0a106c34b47478ea21d1c32a45c786ce148a1adc35b0b8d0fa6286867c80a3007402883e9067d1d8623184b887b319541ec87508aaf155c0ed4027804e00a23aec50d06ea37223adc50d09211d6623182c8829b066c0a64757843a35c20a6c1a102990cf618c833d06351d2e00087308c9f181432745b58e96319a12bc50504ad0a7614e845b08a616d23a7c74f18f1095e12b8e9a8ea728d40c9819502e631da3a7c08518c11d2e0428c9c8c4f11244f945e38c4e0fdc18c831b063a0d9c2f1474982ca1d1e13188b28e8b166c39c429d9cba0a74164440d881a0c9c18c473f81ce0ef22dfc5bf08020e5a1dece8507791cf6702868e8e6f085c0fc87268e630e0c08382d8821312ec2628109021a39341b2468f843a37a20dbce5d036e0d022a8c2d902e60d9c3474543843a154219ec31d06ce13ac2a185bd0c3a16c20f5c5b7057a07aa0dbc33d01da06dc11d472f844212fa192c325081a0c62306c5090c190d7e25a84bd06be023a394cca50112330a306c34b0c1917760568e8286e30dc42eb85dc8e4b327c0428c688e4302b4045471587fe177a388cc91010e318a387c0ad03a23a0a06cc0e501b10d8e04d80b503b50bee1a584911b820d8c1db82fa8e0b31b40438cc08e07087463b46f98642029a375c08718fd1b9e661808718dd1b2e624808718a91836224860d09d91b061b8852289db0f9427646699c72156c2bb44a381ce19a207cc4a301f11ace33d808918c91ac61f28c5a8d4f0f9419146a383261c8a350c0a711b60c8a150c2a102cd18de1ff83e50c6e029a347c19301651a1e10e867f8d361abc2bb467b994202146354557816e155c3574435886210d408046799cce0bf2337c45d1cb917462e88e5c8cd7101411080d48cd3101404d457588c63972290c5750e8d011e02385208ccf04f43824023868e008c17e43e787ce0cfa32fc5070fa901362f380e7009919762de84f08cb7141c248465383261962328c13b04a204da325c21d0c8d192613484508c8f026c33a86710daa1bb42c64645892238fc09643d983260f622bfc6070afd0136732804c8c87112c2838e10845308a409d4241812e026c12080a28c7f1b6437a858c8c731414665462386422db2310c5050a1635a230dc50519291856110881680a709a4029460f8ab61d4a12dc0790002096a304c27f02cd096e080825b0051029605280248ba300042e843d187a218022e8c0790ba2126403245f38896142c70845e9845e16e22e8c0010ba1179e1ff83008bb70f9465845d987fe389c19142e7832e09fc72c82e70339174603c8dd700ca172615f80f888730ffc30a40a787fe0bfa052c0a5014e10e4014403b806e00ec2438e9c82ef05dc0b345c786ba00722dac353003a0dec1a0429d87020d4a040c001065200aa01ec359007a1c7a01fc29d053600fc16a829d0536020401b403d892a00f425b838c8b5f0a6c14981668b4f37e41dd45398576005201fc03f075a00da1a9c3530a7116661c0840f01d112ae282834b0d0d02f672e83a10179053600d822902990fd625584ad07e9165e0058138829b053409c40f7893203da1d3c2bf01f9063e28284908313063c0c4801a807b125401e83a70719165630e85b28b27112419c459188f21204164433586960cd22c7ce3f0b361636180821186ce084472e423d84fe08f22c0c3670621016622e807300b239722bdc3f70c2d15e6006832906310fce338809887e30fcc25a83f08aef02c40ed457187fe1c4a17dc5090696124436682f70a460bec1b145538aa6143c2838c3e8aa731042848c428aa33754058c12304c602c20cbc181032d153e134844b1bf514e61ab801c8a6b09a422589808a5f117403984b906ae1a821dcc3b9097102ce28280b2829f14340a7426b899609aa048c505012114ae26a867a8a47142432841b98292) (ReplayFast.packedGroup 6 0xb941118121027a0454089817d1c950b9652c82af17710b6637686f51b3e156c09086db0dc9036628280d881bb2b643b940478092136426e84cb00a6011c625874f18ee321c28284010442376c6f582631bfe03ac2e984bf1911011e02484dd00a6136426580dd05ca14146f58dff05b21d940238401068e0c641df42d989960b62172c2e50e4a14241a5804681bb014c02484d909ba132c0db850501ba3172094c08518c5011e3b284011b5237ac6e986170a3203ac6cf83db07ca04a411186590b3e064c29b804685cb141416cc0dd1ba631346cf8770858f045c1f18166836f31cc0428ca88253322c27c8c9681c30f841ee812881bb0cdc64c840101860f6c1f2833704420e5c64b872700bf16f431a404981c2017c0248c7680bf037402480530a0a06dc02f82d9058e321c20087c485b3037405686a300a5017e06e80ad00a60ed402f86ff1bf90b1e02f80490a220004552817305b2064c1b380b31aca0b1c5ba41b78092312a06ec05f1bfa01240298c4b0e9e14140db8c8901ba321c200822104d737ac0efc0eb097d037663080010e62301451a875302e60b640cd81a106ce0dec1c080fd0166320402b83250036007413980dd08aa033a0dbcc4b000a39ec643855f08ea030a048ca17055e2e72024c05300be03840db830905ca02440248c92836f0b940488b4682130b640848340809314141728091000201241b380b3032605940be8ba88093107c2a684a90e3637ac6ff8048812300041b4826b0cf62d44000836904d619ec0db8367000202cc0c9813b026e077c09e8117012205ac17883de84d714440008dfd06620a3c35d84c5071e09aa198c0ad1bfa00041b481b706f60cc40c9836701662d42198c17302d205940dd82d109760a1418185f9059106de19884c5036d0b96172808518c600041b4808516850ede4e882af16510b961db878a80930c5c18d831d07ee012417283be84d70a3c0a582d704d604521dbc511000237f41db828f0d76052c16884c505ba0e3c09c84fd0b4208da1dbc3b700020da44e38550876f000405dc36916a1023629085c480bf014c07080bb076e017c00083690696142400285e3082a39e41a58509011a111c5ac441587ca00041b48b5480bf0d2c28480050002178c1f28c971cf2017c64d440f8802169c37b43b7991e00045a68369820a103a06cc54d009102ee625850518fa0d2c3ad80bb1b8a1dfc60240bb80a60d2c28280011b5237ac04686df0cea178c21f8443076e0f740008a33146e02ec1b38369082a1a045a2824101b22e9a0f2c55d0c31038607081e501d90b9621e834705c90c6621e82c881db28b407641e581c2079418c46198b9616220f2c50503ca141419b878e83cb37f40f281ed022a1a740b443198c320c6402980e118a60d2c28481190ca60f9462d83cd0eca0744000808d088e1e42329c61900a6314c1a585090bc700042f1461981c2014c00083190c3214241a586cb0dd61c140428509000a19f471c8e7b0e82194c65446eb8d96014c07083190c320d2c28480010dd61c1602f86b28dff15a404546eb8d96014c07083190c32142400284d11cf638742af8d1504ea329a365c0e10632186428483368d6732ac0428c748c33141419b87248633038418c805289f3082c30c8426863314146d486df0d8a1acc28284910b3602b41da8001011632fc321801f07b60f941fb8cbb06320fbc1058299063a04f427c8091196d1ace05686a3876a00142d4ce1d011515de0be811681c3312c070874f043a1d3c2a2c5050a5719f46ea84bd9c7202c2070c0530a0a19f471c855b01c212f405683b5000a022c64486430b5211d225ec0051c3a13442af85651a7234ec13ac3e50185038610e85768103172c2d8405380a6038404084d51981020613a80e100a614ac6608001010212f2295c27501c2014c28880011ab2348c5b582c78652054409b84ff00520ecc1c74275858e038402982750002312c35685050cfa38e4398868f184d0b1e0708053058e396c13accc1169e02060ab832904ea020219ec6eb1a090b1e07080530a220cf42848d9118fa0b1c5c7433d81c2014c2888001067a151462b852b169d15162888001198214ac2a2433d81c2014c6ac8d4d067a2daa33dc001029604e40ef81148b8f162424185868a8b0cdc5c244bd93ba0a3c5bc41818302058a1e6c0051cf109d603a850081c3014c04480e109ba13546498c571946147464040e180a6144400083cd0112021c02985110002038463086b30e0a09d4282833881c300042888089097a038413a852b168e144400084bd01c214ac044851d169109d60a5828f02720454089827505a2131416e82130dc6129c11b451d8a0a0cda070c00502b6022463c8c8904a631dc0708b44897b02240298001194632045268505066e324c5a8840f85121c8c0a486e9027204540de82bb04aa006a1e6cc4b18ae14ac5a0433d8b8e0c42147c6bb02960454147811284a7087432f423b857a08ca070c32904a5014e282805301c208ec26e878502922d3a11dc23b0d9619ec19cc711066f381425e423b815a292404582af135d03b61578ba281c3014c62586ad0a86348c26e80010efa014c3568c4b0dd634142a18d2309ba12446e28dd3000a000463e834b06720cdc2268d6106ce134473d80ed0476157c6af831d07ee03846ae4053881e))) (q (q (ReplayFast.packedGroup 6 0x11566268c9b051632621dcc2230802066218ac02d00be0424083804719060b8c5d3410789ba13641688047020e316418a8ccf0516333218acca50c1205f45da42d18e9e011c25781071949061e2858d56821300b402f84dd09b213540c384b302110a2e22583b88213011c168828b021234c4224850d1c22143422482e185ea3702168c6b3036e04a43b2872504eb100422a418784ea017c26a84d909ba011c1458109030e182413f818505c20c541688bd0862b314c3588314830f017c26a84dd008e00b426c8275051604240c38d3105a311d46434187808e00b402f84d904ea0a2c0008cf70892143418a8dc10d620d1c3088186851713f462c427580be13640168047051609fc04281b70eca1c94637850d05c209d2145c05f09aa13740168047194a04243a7405f80be0a2c01680470a4237f40f6853705a2320a29bc167048605fc5da4521800a3874259c085008e12cc2908c83190e312c6448ba70e9e0e2c200865504c61142290c4af0b4e12dc27ecccd08ea32e2259c047083212cc643874f08ea31f2259c4b3096f0ac40bf84b113dd12ce5288779176912be042852118dd10665d18a2d0ef2312a1dcc50b07810a2e0028e4900bf00b420c8c790562017c1dc89fc8307060c1398166830f135426c852d0a4e072414583a5095e0e4a0aacbb5190629445a9820b07de045c0aa818704f208b611680a8811f12dc04744758a1a13f213ac27518e10f566ff83d488ab088c22a4419808e329206fc4cb0c2211042fe80df059e09321e6c74902cd0e5e30785f0869304f4386433d86b214b2171c1850caa12e41ac85f50a5900b60e88721008e00b419e86e685b30e6c271826b83f204f46f94109820e0062058c0b11bd900b61358109005a011c16c84cb18960874343859b190e100417183ba864f14f42cf42e38802320c23a82e3062f066464442d984d604246258317080208740238005190619fc2cd83bb08ea39e464484bf05b21cea18bc02d0212321a18ac4490a1a3842171c4010442184417082630dee37ec355843d0e6619b42fd42e1883a05a2135c26b021231da135c26b005a042426e80471906321c110840105b21bd439d83bb097e11d41e68c8885b3156c37b826305a319545d3426b8212312a0ccc50b04d5030e2a5854680a7030c110840100a504260cc810909ba041c0238550820f0ac408382d084970b6432b41b58c221e5422041a1864e0c520b9c6110b1504260cc80010e620b840b980470212087460581951136098c1218bb482e700b40e8800105620b44259824a82130b840cc8047192a0004084838103a200b4398804706d20ce41a4817303420b8c07e808b036a0c5c2fc42e183320b841cb424b89820da419c824a85c30004398804702321544168c2b102fe0b4417081a902c90e5e023839719e629941584397805a0744023800106d20ce41a482b118b10d2625984c10497106412542dd843e37a20ccc199008e0b7426a850d003232e216ec199008e0b740e8805e85bb143465c4199805a0b741a481990996135419b8c991926100411080c30b7e1c9c1cb83db03f216f42c48c9689fb11241e0419983320cdc1a442d9843a0b6222ac447097e1d141df419985ba0744023805f192900661588199098a006202fc005056205fc02f84d10976131408b84b106c2160c2964349805a0b7433e8e3918ba1dc462642dd83a200b426e82dd0672000408583490bf20666158817f03310ce6000870085bb137427e82dd09ba0004270810b056205fc1a4819989761314258819885bb137408c80470a6d0b5e2858b74813f2adc158405f856205fc16b82dd013d00b60e8802d0672136400284d10aca1c84285805e867b2924158833c8673074439083388853039c05b4339805a174c26c8001067a2d3c1b48338882714342858d94881b112433b859286272cb45b489d9055d0b4e21481d48427359c58982af17f900fe58c8d69055e2ffa016c03f09b20014268855d0aca0744000808b042600b4285850d197d0aae5ac850f1699084e0238316807f074404584d90ba617e400284d10aba07440008213005b1d2c01f840d005a043608689ef062628d2109c4d90ba6001426885650826194c2fc821306ce0b4c52382b118f9084e000857b063500fe5a28b25031a0e6c155803f0425104e26c85d30bf20014268855d07ca11d41bdca5505610c5e2858cce805b1364000837b062e0c6c72e8341082600b21bdc37b0702115400e465380022d6464483690c6b0cdc64d45f9808e00046418b5306d20cdc64a45e3827a138a2e9c0470b8b312c2d3cba318b216860c684b1056115465da8a51055d14de0008c8319e60da45b0452194620ac228dc50f088e14ca22ac35508aa0b2227eca2d0002315c1478c4a89f3326c2878c8e8887142c62f443f8a16143467d4225893a08920dac28308c606d40f44415807e083a094c129191507ae63680851945017e662808718e9014e393839707b6017a024c1eb0b61011e023804909b213740298c4b190e10042828c77044636a40618deb1ba614640758d9f0b3e196429b819302ca0bd428d43e3880208846f58dd50cea37fc33280b5077d0cc657d82af17f10c9655f82af17c50c665f48ac9055d011e023804909b21374029878b01da141418c80c305c90c6605683b5011614146e98d9f07ca) (ReplayFast.packedGroup 6 0x84c64182f3011507261718355174e0c0c15880c513e9027e168801903a2027c25987390d5e0ffc03b85d50d0e051c11086f70b3e16740eb82a7050e092413686bf0d7a217c35a82010d4e170437680a381460fca04fc2d100ee0014183833b062a12cc04f83210c6e1a1c64b8ba90392186a04fc2d1000a01dc259833b013d0bce14180c50c260c0a173c005060e1c4c0f540dd8a1a32da06ccd751ae635c42008221081e157c30883bb04c61bb42fe87330cd9006606e83e501b202b41da801905ce0bcc25983151c021a6c39c844918fa32f418c8c8f01162d343b68cba86330ffc11183270cb10b9e06e83e507b6036403b82f3062a380421e82c9074217740aac15505ce109c10584850606045a173ca5508a90b966c384b917d50a6607381950cf105565d3850505c6320a00cc70f01ba0f9406c80ad00ee0014183829905e60c54700844918fa0b9c28282e50032055214cc07701ba0f9438783db01b202b41da82f3062a12cc38c825786660b9c00283070116149c12b83ef041604f432e829885cf120c12b837b0c71029e1ff822105e612cc70080a70d5e1b5437b8675016a026a06ec0d906461bb46d586f900ee037405683b50a4e001426b85a884af00141838c85146a31f46408ba705c639641738155032630141c5837904ad0b9618c8d3081bb0364387854701b20c8c3768d9f00ee176418a82e501ba39640c9865906171e2c63b42e585ca321a06ec0dd0a7e3474555830a8a7f14fc32c40dd81ba34ea2a3c3230dda36ac37c8077000a0c1c293ca4d19020abc5d944198bb20c8c376873307fe088429d409f80ee001418383150d0e349404f85051af50366387807700be03621d2c58b0b0a07e42de81d7102a16720f6cd1f155e0abc5ef410982122e2206ccc7b01b218240be8bac83931c7c1ac86110a4e14b40e483a4820714146a240d9958a106203bc0d918be01dc06c86b301b2322408183ff000a12cc34d86af0e7207b464d854706421be431b86a10daa33441ee867507da334c110859d0dee02640eb85c3050e1c2405145478002332426b84fc8a7714ec2cf44fd86d227a427e410380be32d406cc10300be31442e285070a26036462e4513892238fc1fe82ff05e6185a06cc05f18a21714283874d0992374c2898da90a32124471f8b411896151c62b832105fa0d9c06c836f068e0d046294547800a055c27a811518b607e42bf41ed843a1b22081c05f03da142c18a40ff8462069c09d409581fe040c04a453d97c234a41cd8d7c851f362c6b98d4715d20a3a0a3c147193114de63b8c930a431b445a34147998e0ce4643410b820a0524144810b028e0496092801a89fb0a3c1b48b94898714346ab44c186f230c2259ce3f0b36029c179832289072fac69c8ad5055d0f0e1fe83c280ef01dc2ee4325864a34aa19ec55d1bf906c619e8655097211f40d84455855e2eda19ec1850679110e26b828e887315742e5858488332f9c1578d2e87e31d5c67c433989ae0ce200fc093003d0fb62ae84c28377068c0dd83ec807b00f425c43ed824e16e4159828487ab15a42698dfc8773143c170431587fe185c6e98dab05e6029a130c15709c501de04281d100be098403b87650e4a31d42da82ab87fe111c1b78e1e80ef0b4403b8261062a134c1558c53087e0b8218ac0051c9201da170c44905c23842168c05f03d90a2e00284d084c301dc2b4808503a2017c6fe84d303da0a2c1ff82ab04c231d2155c3ff055637ac3898dff003e3322155c50b0a0a2974168428b8886315c2488e3f025a106460041ed94862eb41578c7a80ef01dc0e8805f03d901de03b805f010a0744145872518ea02e42da428b851610040f38475197d0a2e1558c5081730dbc05c41e189ae04260a8847080ef01dc02f808503a204243b28c750b6a10040f083e518e2158c6fe84d704c320cc0f541e183a2017c2da8765010a1a8419081eb09ae19ec630410980ee04240f0826107ca10041458a5d19a2158c6fe84d719921c4c28282d1999e0ac4644428b88960b42130c05f051632d20f0c077021210041da805f06e602141dd86ed1bfe36ac0f0805d06ce39741a0847b08d212b424b83ed130e14ec6f541e180be32d402f8a430c8632bc1588c7a8213017c6288c5f07fa007c3768dab02121ac42b18dfd09ae380c62b410998be190c2e2407780be074408481e100ee32cc0db8c5d19a632f41ff826080ef074402f807718a21d94155cc5f18a60ff41304077810a074402f8223080201dc3928c750b6a111c15582d185e6380203bc4010446017c1688077055700041dd86170d421bb418e86711b3e0aac04c866702410b4665a8cad04c3007c2878e0e83c307446468129189a13e421c8c8e82130ed402f837303a204240f081ed996606dc62e8cd307fe079e1ea801e83c3074402f81e118a21d9462f83fd003e17946ff83671bd6141c62c871f174507860428223080207840f3819918e9079e02f81e700ef0f941798e0100ee112c09e8cd107de32220f3c4010446066465a41e18802088c1da83bb0dda19c46cf873301321964090859d013a064c09e85bd037605940b481e703c209dc0f688d904c20fc42c883ed0b0e13042418179003504260e884550251017e1da805e820f142c69e405f805a017c26e8109020e1364168831508aa312c64383b91911)) (q (ReplayFast.packedGroup 6 0x640298e7100a6007c0578057080208842a781250142135c73c8003023a097c23a8d3e80af1004110805701ce026c33886ed0bb60eea057cd4904be2e2a050c2eb09ae39e204ac4d702a2165a02bc05707ca103c1318127167a097c611405789ae042461e4053803e015c02984d505d239e405084010442153c644812900320ba426a8e79080208842a78c89066e025405b826304862cd2050cc8706122d5a029ccb3080208842a78053196a0f8c04a826302d2157c11084010326107432c810304961a6204ac22108021bdc44d86ab0e660c9a029c221080215cc6bb855f00a614141fd80d90c220f6c1d24057803e015c05783e509c20064095815f0802088420783bb04ce099437686f50ce2367c399855b013202540eb824703f2028429080dc8143167c2ce8659024218ec0d6812f0141057e643833109da1bd42ad815f03f2075c10e832482bf045c08a817d02ae2cca095c4d505d2051c003800d023e1004110840f0776098c37681690ce2367c0c9809b01ce196459d411f96e61e1c59940dd88ea3482061cdb1170102be02b83e503a2007c11c83b506e602b406184010442103c1dd88d904c61bb4338809b016a02bc46f87b308f20fac21888c102ce0bc40af88c8818735243c38bf480af006402b81c8816f0ba4099405785d2001c006803f96e22cc44f282ae803f00fc00f80b700ae030c174833a818711240618b4b0b96134c0a8871d094e14041d7838e8187159426984d10c22000c06182170272054408e4057816e007c01f80191ce2037408c856509a61384268800300ae0a3c27686f50ab6047412f815115262f3c09c82170462076c0c4812a823b27542218b6681bb03743068d4704be2e2206ecd4504be2e1a05bc01f007e02dc0b680dd043a323206ec5650892030c3088caf06961424362840d0dc20f6c6ec86890c31030e21c80c307b607e439640b7803e05b401f80b71ae62f7c68f8b770c1a055c2718d70816f087401f81c90c1a13b437686f51b3e156c0eb81db03f2098c0b481670326047409e8115179e06146a2401f823e0ba400f801301270064003401f823e00fc05b801f01ba06dc0498c9a836f037426985df07ee15e45ac4093843a1bb437a86711b3e156c04a81db03ae099c13281f90242091404940dd8892037205bc03f0c1a13b437686f50ce2367c2ad83b9016e34b45f28d8104c22e0a05bc21d012a076c0eb826704ca07e40fd809389c20484091813d035a04540a18aa7025d007e668844904d2143c04982f50b261b842988dd91bfe02dc00f81da8127143c0498535081a153c0fc834b043a14f208fc03f023e0ee4092411f8892047c65a80dd8a1e06dc1ed80dc823f07241f2860d09da1bd42ad811f03b6075c13481f91a9636341cd8bf6823f08741f88d77023e347a0e4cd4717e62e240aac157036503761348154807f00fc06e816d85d20c1a06ec03f0376037469f40ff88e2068c07f816c83770bac18341b78b961574134844b09a60d3c29a86ef0dea07e4727855b0186076c30282170b2a17b20d8c269069e01a437a855b03b60874610411f84d20d3c29a86f503f2156c1cd81db043a2f7a034c26908961cfa01fc03f07ca047c03481b11b12365c17483ec83630bac1f68cd080d301a46c48d9705d213d2034c4d30362134c6fe81470aba360c62280e70d1e065434d8069009e16045cb41b1867a363a08fc03f07ca0f6c22582690a16047c65d81558aba186421c81f90c0a076430785ee823f055408f416185d6100a0aac2eb07ca134c00c8dfd0aba39bc2818b88823f09a4285877707b6134c0e881e707ee047c2ae85cb0c3216dc2d8824f0475047e1f28d730af22dfa01fc11f007e0fdc26984e101260494009857909fa2dd2092cd4b04be2e32049c44b04d20d3c37a855b03b6024c1de403f823e0fdc269803f0be636242bc8b92807f0fdc2f982eb09a637f427a81250a0a32d42bc803f03622cd20a3c0110e61049631a812482531e1c5f241259a9615e45ba411f8776166c248850b023e32fc26982eb07da04a417584d1024a188208fc3bb0b361244282850b023e35e4209821d0e8e2fea08fc3bb0b361244282850b028e047c01f414785d6134c6fe84f51ad206c45ed4129829606cc5fb801300ae1aec52e8161061d049605681d1036206ec5cd80e70c922f6a08fc3bb0dea156c0bf82c6818715741e54077818601da085c6110a5903b674d883905f90066085801901d9042e00c8c4a81bb1e1c5f7408b9a9e30940f08b6880ef36ac6cf82fd0692047a02fc3fd043e19a431f40198116006403b872500be16d404fc50d062901de02f8019011616d404f81b709661a6c18a80770e9e0374094810b03d60c8435086371c020f6c21e82c9074205543c7410b800a0ce426b8e1c81bb088c32c8121032604f43a08e5903662f2204fc05f0032022c2da800500ee0c1c0f586f90d9e12a419083ff0e9e0ed42a382e70c6e38041ed8505087a095c25782c907420bcc172408b85a2072425986af062a022c34380dd064218dc000809f0a1a32ec189810b18f90416144810502921ba40ba812481bb07440a3822103ae07e429b80dd0672084e2868c7c839301dc00282d101160cec18a84b30d0e027e2868c8e811701dc168809f0642380421e83a1059218dc1ff871303a200641da81c90a0a) (ReplayFast.packedGroup 6 0x52121c56d0485062e26c8411065a0d1418d83a3092a11e40c5801c8103134c040424384fe03460fa80d103ed090602e83050ded03f607383ff08a10346127816902ce043c00a40cd819a03f4068423b88c60b120a2c4a1017a0512075c05d080a1b54075872e846702140fa8423002908c60e6822984a2006a05dc1cd098d002e00580ba84370a1415a81648313125c23240398072062207ec2b701f900ce1d68032841b0a4c15a801a83d315d4231828303d101b603686c2840f185437b420185b60e4a0fdc62316cd07b622982c881d3125407441eb81ce39820f3c21d024624a404d414384e6050a0f0c50b078907662a6849f1ba502fe149801a807300e405f4131807204c205ec0390179042601c8108829b00e40a641d580720d6a05dc0390175014601c8050839300e414e4059807201620e3c03906a5071601c846e833b00e40ce40158072005200ec0390039006e01c801a806700cc0e341b789b639220d6c56b067d04361b788a6807300e40d684c5097604342588364821b043425d84c5007206dc1b04039807227ba0e1c013025d06e630f88e6836f00e40d684b081db141407641b38ada09fc0fb41b184fe145a0d7ce33024506b626284bb060628d20d3c2eb1b6105760e2815c8313158c35b4139827206fc09d416d8396020a0afc2bb056a0b341658215041e158c0fb415b846608dc26d813680ff0ecc03f415382fa058a0a8c17502a6044a05fc563041602fa0a6c24f0c1214e472c414b8296343c68284471a05052e6b0844d089635320a2c56f01120cba05ec591017905060a0846c82870a84065414188d211ec1a040f982f6081c08b406380c603e40334135801e04d203fc1cf00fd02fe05f81f482630aec0e1801a8213132c164832f065a120405ec42b01790416149820e82031b8c27f40f581ea08743a8801901ea040410e867f025612cc2a28bf0820704c46f44101843a04bc00683cd025605f408440f5843a03d4259867e81eb006463d8095025d02ee26d814c80a315ac02840a780160412051c2eb02b502462b5852e80d30b6c0dc405789b617a2027c0090201013621e80d2803f01a41ff804f0122015c00f83210df21a8431b8e010d9e1b4c36a83e107ba029c22284490952397c33a8dd906c6085c10d804d0146002c0078b3e81470f6c00c8007099a04e409d8369027a051459f89d9172213c40d385bd053d007e02b8091003e0064051800b16a1028e00384cd017502860078007099a040a02bc04f00d20ffc02b83210df2380425986d508921abc33a80f506c50246027806907fe024419086f90d4218dc70086cf0da61b541f083dd014e111422484a91cbe19d46ec83630436028c0268c2501b232f2048c04f00d20ffc00f80a11a9d013e03483ff0032013c04883210df21a8431b8e010daa0f74053843d0cea37641b1821b02c2050a026c47307fe039c026809704820db40ea814109d619041eb41438df21b5433a86d31cbe1b3c25483210032397409783670016013459b4091809e0bac00c8503003e2d42027c06907fe028c02b83210df21a8470086370daa029c21e86751bb20d8c10d821d0df21b5433a86d31cbe1b3c25483dd064200640978e5d06ce01341db8009012101361ff80e7009a013c04b81af03aa23741ce84ea80af01a400f80571925028e03483ff01460c8437c8e010daa19d46ec870306c504be17580068147028c034411d802613741b4406980d20ba400c8e6f023904ae10e812982fe049608b826b0225047e3a38b6e823b01a41748019000e03fc3c3800d1652270410e82b1021314ac2828b2e81ff0ba40038095801a2d12034c09500d203fc266800306d21e1c59540ff803203fa034c09500d2074400c8d3f16ce11240058007099a040c3ae8c22820716e4238812701b20acc1064095812a2eb40be824302ca098c0c98eaf03d902560348d3f1a3e2f3c10e87470c4e3512045c2eb1cf501a600c810303da087445e83cd0a5601a4045809482070bac07fc00700162d2a07dc0130f0503d610e8c8e81bb18442fd40d989b6003c0d180fb045203fa057c74718550256282810317e22b94157408b85c605fc5e740699a962bbc1578bf680a7087416c403f875e1b8a00fc01f00a601a406e8069076a007c17c803f06e6014c26b83ff0032097c0a8800b0e3a025415d84d705f21384056847101ea0114003875f0ece039c1b7808a80d300fc029801f0032058405783ff023e036411080e70c8d00fe029801f007e01a406ec0dd029606cc59240dd87fe02845b44069807e014c26b801f04be054404a821707fe153c38e819308e201a406e80e7013619cc72f8379009d03760058a131736065c0a640699aae130c2608628807f006402980af02c20bac27a803f07ca0364034830713d22cd41578b7481b3270c59182af167102be175850280a7138400f805700a602bc69580a70832144a051c05718ed014e270801f00ae014c05180af815e055c5a340af83662ea2051c3ff1a42028638a86ed1b563672029c4e1003e015c00c82eb014236c402940a1803e138402b82eb09ea02841f284d31cf6028c048878700d22f92051c1b11a5902865f087871a51015e1ff821d09661a6c35781230242076c0eb81ad04ca09140a186a50d3e217c74382010d4e18dc376831f0145014e1db8b62803f)))) (q (q (q (ReplayFast.packedGroup 6 0x31820ddc26301a506d6059802b1789046e0e0818e8167118c3ac82830e8203140da81e9058217fa015c3b500562d1402fc2eb003236c2015c11b005609440dd805f016506ee00f8c10816707c467782e3037633a40598cea84a300ac07a8bbc823700ac00c801f025e046c5ad408b89b2022a08dc00d19c500ae015811b1a660bac00c8db116c908f624881c18b3638fc1fe858c823700ac175811b16d6396c6d8411b803200ac17580ed9b622d12064c1a7164d026e6d88b66812f13540a3402b980a070411e802b1a6634d41908ce107fe039c37c863701921b3c36a84a90cea026c04b82d309e2046c1bc8678805708f40e0802b03da356419082e31cb2356c0c980ec8383301411e82511a660bac67080e703820c1c69d425189c215b40e38242849b019459c423d847a34cc697801900ca2d9211ec02b03da35041718243008e356a0f6c0190485071e0bc828a805704640158bcc803b00741a08e5d08b6071a00ec385003a071c0f641c183821564332421585d617446d841f187fe039c32540b386f202ca018c03102c900ae2b6802a832316b40f8402b84fe182472c81bd03520b2c166810f005606440f88611042901ee03d819d1d01072610f8544812311740e4809109720b24256823c80a3132c22e824d1cba0e84186838100a1093620483e6847b0aa416582b907a101060ca8040836f0ff433040dd88e216e4128810f046d000e06e8003036d00162b6828b0009066610b8198827715a409d81f6836701dc6e94005800a06ca117c217024101de35c807683eb087c1118cd8829b0e4434b4005829a001470e414d8ada09fc0a681f483cb07e40f2832283bf077c36a40dd8ad208bc06e41e587b60792090cdab1b3e0bfc1e9812084630474124420f87ea1c5a099c2e9008e04ca106c2c907421e2205ec567065e02f412f42098032011c0168d84840305fc0b341ff85aa06a200ec37d003907be2b7808901a107ae19683430ac20fd20eec195141107661d4832a8213021c08440298c0200a42fd4191832205a2041c06701061c2c16786f083ab13542a041cf869a11ec15241cd831e0de43b7410988be042206fc45701bd072e282841280f7006c0ce800900f6018a064c4e904460324251407589a601d20e0c3fd0c7d042e0ca810a804738fc366802305ed037606e81f2836b0a8c292819082730b3c09c419b84c610f4214418983fe032c069847f031100761c2801c8163087c05841799902134c26b8c87003205e4691819b043e2f4c3a385451ab5066e00c86ac82f305e40448c7882f305e466f821f177a1d1c2a28cea82f3088463b8ba70e8e151464141738156049c1b382630481056e10e82211a5504e60e58062826314140ec410b83d61a3a082c21f1bb612f433e40ab9cba01c4055812681bf113c00e40758b9601d42db82bd099d037609c81f6818311fc06040c7837a070401d4099813224a409140bf864209bc37e82fe80b7118402d40bb8a1a08f2040c509066901fe04281ee80eb1574040406f89ae1a2a035c08508ed005e0cd801680cb00340974031838201bc0d4402b85820ad42fe4029893a1e4a012c601092e17f200ac55f0c2205cc2c28259004a0a6c0bc801b04f617f40b482c1002900962af86110b0a042c29483ab01be0bac17680250052129416180bb0c02122400e85cd049900a6308855f0bfa037423d8499018e119a012c55f0c22161429480df000605cc12c8025005218042fe8497057a122a014c29305660774098823102b500960b9855f0c22161412c810b0a52037c0158029004900ae17482eb075618442af802b006217f40328495070d0196001806b00ca0704106403187560bac23d836105da000c0028389092e17dc03284670062032a015c00301ba11041c48293057201ac03281c1003500a617682e906e610bc20b85a501b9009608586110a520eac2af8585017e009401484390b9e06d423d801c805301fc2af86110b0a042c29483ab01be0ba40158003022600a403a407f8216184429483ab04a900ae21b832a805300a4015807f0876075203ac0df05d6042c30885290756157c2c2817304b201d423d841506c101d6308855f0b0a05cc12c81050881009606f8003000a184429481730abe1614104828103ee09e403a826b039a073c01d8025164902fe06f84cd0216184429483ab0abe16140b982590402155405f8497041e17f413c826a840312b410085bb0521083e30885290abe16140b9825909ee155408980bf092e04142fe40bf81ba110431780be81bf157c06f84d0840312b410040df8c2214a42af858509e602ec30085fd0b46037a05dc27f02e6157c308858505260964107810b0abe18442c28529075602ec08940df85de037a11ec36f0bae36720d8c1b1029a08f2119c27d0e6a08cc0b3426b840a082400d4267872e1bda132c4d905d60f22130c505083e1534723425f8ace0cb2125c73504960e5212bc0850ad209f406841ef84fa07ba09bc01309ba04da0acc405044613ba033c0650b92019a02dc2ed05061d0400380d300b60afc0ac42018c5608041484255839a0e4a0b9c55f02e502ce0ca80b281bb157c06e422586f2176209dc5b70b660ae41124139827204ec12a820c849701841d340ed86f203b211ac235007500e6044803884932c943c38b44848f083408b42458406) (ReplayFast.packedGroup 6 0x4c1e6817b00b601ec14a81f903ae156c1f440478062321a019c031002600cc07d84b7008e35fa029c01300220e0c0a3834d054a073c033404780260ba402380c2806700c400980971a5500c6018811d189600c40298033010608840ea80f68107014c11080830e8e2e9a041c22103aa004c0e58ddb0cfa1eac1318e39027a19640c98163168a1354188832906fe0402019c031023a0302018c031012a00cc04186d70026004421f814707060d3415281cf00a2019e22b810900ce1e1c1d683648107312c019c095043e00cc3a383cd02fe2e9a03ec50d030d00ce04a821f0062020c19b80130022072c1e6814707060d3415281cf0212115c033803300fa0c0a041c0310c42025433e8e390cb2064c10f82490f5604f4009801105d22e9c0038079010e020c05240958026025c04a80cd096e337a066c01305d233cc0238db116b9025600980310442025407d805109f20304415820080a3004c0088383084a0142060c01301f631da04ac01300220ba407d8095192900ce0098011070610941a685990066019a04bc4dd01b9020e16680628063020c10f803101620f341f480970e8e05fc5e84097802600441748cb9012b011c0034083802603ec62680830062004c07d8c8e8107088400980fb0ad614343498263012a2dec0418b7d04022d8a04ac0130a1a1a4c13180fb026632541008c768107141420f8dd50e36098c0b3816902d6064c2a681310c9e147a029c097002501461a082a50e3e0d4422b80df010610240d0403180260e0c337402f80f22e9a009c013005e0254029808903de051403280c1164a05f40188e4c805f014c1328051005e033460e8c0f012a306c0c5820f183d0146017801300a21e1c5cf4051805e025402882690a16035c60b8ddb1825035e13481d9041e30ca028c02f012a004c0288c35188e11643a88ba080a300bc0298051173102b630f8206805f014c01780cd0316025413280ad19b6346c68a82331a2502b601780cd031602540568cd719ba07d40f040ad805e03340c58095015a345c0a68d10815b00bc066818b012a004c11080ad0466040a066c0530026117c06b8087084a0e843c38381019a121c25b8364820707fc0be8bc6815b062c029801303e20f342f0817502fe098c0b481a9057e040c22f808701a500be02982650026062c056809503fe05f40e1802f177e2f0413481dd189900be0178bed029a2f72017c269025600bc5f141ff82ca059c15a81ff0435070e04a818b1956062c669818b0026070c67a821f0ea22f0a0e1c18b002608840e181f18316326a0e1c7511775062e029801300a211740398e5d08d612dc0518365061a12040d640f781ee0cda08ec309049103de09481ca80a7004c0298787175d0256118801381ee022408e824d023a03dc0448013038602540c541c380ca2dca009c0f7023a004c0448c4b003a05340328b74802703dc08e80890025040e0818d1881ef31e40e1811d01ee07c46108c31041e30420f8cc8903e208cc62541f185d2004c043804719fa337c09281f08027004c097420f8a16150a0e1cc791896047407b8c890386083c2b384fa841f011c0438c6103e309a42858ba7190e320c30f84b9087a099a0ecc50b0d25053611181e08257142c1348692823b014c63e40f7974e014c0288c7c80a70924029800d01121aa2077c4a1041e03ba029c0530f1e31e2029c24900a62e9c2868ba3066e0472029c787049200343798c6100a631dc60280c51895014e029856b09f5036e06d80f70d19014e1748053024b13641e4411d823a2ea2029c125180205340928249001a0474603812b03b21bcc0298c3918763074111844d13e61eac2f18c3680a7003409581d90de608740298c03181a197c60541d9866e2e7a0a6cc05024b0ed40a6812503b22d7c0f88bbe83b304940a682490476047462681d918b908ee0928ba283b3087c3a84125829a0ed4092824903b207c600682e9000e1684099872883b32eac092c14d03b208ec0f8821d024a0cdc284817f17fd08ee10e875083e3143c19b41d9829a0764124811d193507660a6824903b2047464c41d9801a0ed4174822103b204743888006829b312c0f8823b1a7a34ec1ba8195029a196211dc50d0e7908ce10e81e083e331e4286801303e23222009c0130d2107c63798c6101ce09a422683751ca907660738269089a155a095c3330a1e154c0958c3a82bb04540ae8116837f09f41ca80f9073104e60df8138818f0b54063400389b6000a074c49301d1062e2b3818a80ab134c02a41b580d608cc15d87348367090c5e6417986ce19320bbc01918fd023e0ec808f0655035618e875480b7021c02d40bb889202ea030c36f091900fe030803f094d033e0ca837903650136072804c80b7016c37d404b86ea012a058ce390ab602c2062c37502150246202822301a9022e073866a80ef17f423e82ac80c3134c1cf402b86f2065403b401d80c200ac5d38059014605e4270845d000201442b58119003a137c205833f086a2d12030c02b174e016422e80a302f239741b381450972320c6258c05083631e2015c02b18fd00d623187590aea00d40594051814615ac0458051012100ae0da802b0eb215d42318177006b0a0c3a080c500c200d4067417782321d641ab84630ec20a0c3a082df02ee06a20f4c759047600d4062402b8056)) (q (ReplayFast.packedGroup 6 0xbe41b780bf19ca354c02b83ff004634841df84d30b96020c3764017814a0ffc059801702960f0200bc763002e02e4055401784fa355c6a98563033207da001c00b002e007c19981d105f2000c1ea8022803f010c12182f9007a01ba00bc00b003e090c618850b06660bac0e882f9006a30bc2b4825701a2306413b8271089614cc616803109ea006c0118c29002e15c41908046806b090c618850b07fa1d8c616856301a206d41318c1908960f0a00fc2f900160744199816100460f540058161048600d41c2801f0a1633c46b78d2d07fe088c18b401f86ce090c00f80491ade33bc0368d0c8093090c6258c7700be322200fc1b50496158c21e8533003d00d600581610486397421e80350ac6007c29986210e3e032201ac24305d603441318db116ea0f0c5b9401f99da35ac6b6805f1a51002e0058c7e802b06541bc821f00960bc43aa400b806a012400a8213017e05c405f8c050c9a007c0058ba700560b842918c610f02320a015cd4f016a3482005cce504920b842918c610e82002c0cb818317ad007e60280bf003e14342828d551aa20ff4030877a803f124471f805305fa355400ec2f10e550056175801d002a34742818b64802b02b4175802b003e3064033822507b60f946858e79002a136c027402b8056141402682e319d500ae175806f005601c6281824880df08f4643404f9a12046c686404d803a0bac59385031795012601a8049017e01f42488e3f05fa0bc43958c7c809300d417c8c4b062a00f6285803d0c4100ae6088cdf1ba60de4326802b19d100f601e8bda806b31fc01a80491a620dbc286804d19c20ffc2f3876301761b4c69c8c610dbe209c2af82830e82064c2a4861d0c0617f421e8611010234da026c0c319c1012601a804907fe007c630804d013e1d040c98283024e348410e81e7035e0264072831d013a050c06980cb16d2013c071404d806a012400f8c6107fe01f42b88763009a027c1ff8d4f1aa6134c2e580a11a42087409086ab0dda07940eb404d87fe0244059800f034601341b3836f00e2355c6a780f3016e01bc11b4049806a0124672850d05c231842558ceb0f022ef2030c3db07ca00546a94049806a018403e8ce519e20dbc223864d0a66387c6748ced07ee134c2ae85cb00ea01243b484f480c300d406080a100c214346aa8d2107fa087c05886d90e7614ec1804061819e0b8463087410326018467740cf9aaa041469040c1806a0292055cd57036e35ba01ac2f905d60ccc06783ff006a02ac69d80d91a3a008c00e84f5020e1d8c69c40ab8382035c1fc8d3c806b033c1ff82eb003e03d405580d919fa00d4696850b0e261d8c06640ab819e007c17c8373015602b403381731a1902ae0608173015635bc1b3850b02e1035e0e0818f1a6e0b8c0d940cf85d636c45ad40cd9a4a13d4694405f8446070439c805e80bb101411181df00b9030e69e82ab1a6100ae269802a8183074411c815b07fe18fc71c855b03b6098c0b48193034a048c0fe8d2b037234b205ac4d3019d0136078866b048202d4131804d18c102fe1b7837918490136078804d0cd502460e8823901660ffc05b8d571a5a0dbc0788091048210f407281ba816f088417c83730c3e026c4738263031102ce6b782ab1aa9018666f806119c902b60f480b2814b339c6778cf10172339204dc4050159010616e84e50081020e117813a80ff33940d38c1080cf335467f80f519f9017e1fe84be80830de4020405386f21c1a023cceb039a3042011cc7d004631dc00e850b191100c61138046804731f4029803100ce008c69a8d43003a3594683844b003214cc6b1856301a2098c5b68ce901e203f41b38c29042a2f52011c053004634bc2b88ce08047019c0188053004600746a58d0108960bac5b380190a6636a46a386850ac603446d8826319c610a461140238062014c011805f092238fc2b8812d1821008e00e807f16ea008c32683670e3e2c9a011cb6f092219341b38341068e0dac1bb83df04c205ac31e860b02ca059c0c981c51c8a04c411f89cd03f604fc31280e1004501fe2488e3f025a2ce2036c44b01e1019e018805318f23204033867d1c72095c6a48735032619646714067810a019c12b81a7064201b45b94067810a10b439a81bd0352043c0af807e80a7019c04180531a6202562b781b480a7019c041805318f1020e6a08d331a9a35640418645184d020e04281a716d5019e63e803100ce34bc6a08d010106308c00e8d4b19c636a40f08685042e145c0cd814481070224175809a80cf31fc0188c79011204bc03380951a0e30a41bc8195010633a204bcc311ade056467840958c8a3012049c3790531020e0f7814504c610f4341406780122db4044856f1ba612443268dab0d9a0d9c3b580be806300c469040538ade04246fe403180621a5468e8e431a46014617580928063308468f83790c9a3492016c02d016e004c25b8208805b02dc00c802d0061012e16e8e63009500de03c818d0736044401b835d1d3d00b6009802d016d00c6699801385d2049400980111c8600c2023c20503e500ce008819f027204da018c0310066092425b8133176900ce00980110de6014c124403198f200c4019804718ba0144033405382fa01e411a405180a2014a033c21d0252019c28e8d9280cf019c0e5833680cf08743a88b33043a) (ReplayFast.packedGroup 5 0x5d474a8112803b159413d862d002f01dc3014015843a19fc1ff858e802302140df400f80d20002006c48106c9002e287844d06e1001e282850b17fd000e1ff8deb02e237fc1084001800231fc00581ed002a000c007800718c2052c0068c05029e039c625400d98fa001e0038b45001a0142007c00705d231dc00c8503000e0ba47378b62800700540038011001e01f4630801718fa322431984d90005005e00a800b000e003c630807d18fa31dc00884dd034600cc23885b90c621944115801b00c609c41d88021030205b2007c00f07060a940a08499005e0f3a00ac0070016021407f40018002004c63d400f80220e0c15280e90281002e5a2802d000f000463d4003989609d46434001800600040448243001e14341b7800700060004005809518c2005408686dd1b56007417e40158a1a0dbc6188d2d19e2065404982f10eea198c363400f800600040448243000e000c00081d105f2002c011800f1aae02fc6908ce500ba01546aa400f80020f540038c8718ee30140ac8c4a8017022417685031689001e00182ed0002022407640018006001c02d856b002e0ccc1b7850d18c2002c000828b18962e9c63c8249032e003c63b80c5043a301403c807b00760b340c2806306be064c06a825a801f135c3268c80801731e40018007002e003c199850d06de0be400580450c9a016c630800f0016005406d801f06de12ac0158031018a0154692403198420f64615402b8472056c3e780e7015e308200fcb9b018a2f2a00ac00b05da30446268ce9002a0c1c677400b85da36c400540178006001c2b5801718fa2e9c22e81c705c6397464183670a0a193200bc05918f9001e001800706de14346258c79191203ac643864d00aa3202007c2ed00e1002e5938b6316b612ac10e811e800f000c003800b010e312c63c8c05191231841bc850b0116003a005cc7900060bb40388007002e142c0058d21017e3094020864d00563552005c003000e0bb403880170a160be401a864d049200f400581ff02d606146e980311b56367c39982fd05e2312c3478d27078e007a01ec00317362f2c5ea804100aa2f6201ac2ed00e20d9c1bc842506822e6c59c83590061005e6ab8c311a5a0de404b8cf1002e042c68740078006001c0438c4b18fa2e9c63c82491912318410a850b04d20d9c04d800f8c9a00d4643400780060bb40038db1001e2d6c5b28b6305ae150a01ac567038d00c66108c2b1832094c03f401f9a5a033466f8d2b080a1cba00bc08708be02f2005c08708be10941d0838d093607aa001c17718fe002c1218003001601f400b825718c2052c299801f01e20b84672401f83a2))) (q (q (ReplayFast.packedGroup 4 0x391428f821f0432074c2738407011a15f2009cbaf0026005e25b8bb480270014008c509066e2e8a006c0550ad6117403983a1041a003401481ac8017117403983a1001a15ac22e80a3035a08342fd85ab09bd001e592802d175900165d580038006001413f8200800b000c13f80f9000a02a472c82bb003e08a41f74005800615b407c827f002e002c00282a903560092002c003000e0012005c2c11cb1001e13f856d01f2182472c8017003a09140c840038006001c10586d10aee2c92003c003000e082c2b1851502a2004c08b817b0b8e006c0118277045a0a42003c0030416158c28a8119022e04540ae825d0b8d000e25b800b04921e1c0088bb100320194003800280230924008800b00562eec2878bae80572ec401584910b362edc2768bae805731a463a851b18e100463c3801080072e8c0018bac8023054413e801101f21cd40b382bf048a0a5400d4023896a10cc0f184268027080c14a400b8ade06d400580231749002e0118013175a002c0118039176d002e0d88023001607bc0a284b704c610f45dd87f31769002e011802b01120bb46d88baf0ae60ccc07783f71776002c5cc402b964a008e2b7802304fa03e4146806b02a6007c15d801a804704642bb81ef02fa05942d7820304ee067406381a88043055c01f816e803f) (ReplayFast.packedGroup 3 0x2eac19b8c5707be0d1c1a081791759002625b8787175e1e1c5da801100063294002800d000632740048ca10a120bea004c00902aa0922004c003193a1b04604800916910036016824880131d0c03c8009006e0d7c0478026801704cc59240078f0e000c00582f9000d002e3c38bad176e004c0058003175600545d1400b802e004c0018b251756006c0b58019001614440068bb08017004c288811900162ec200cc01d068e0d041648367087a00645dd401d878e2eea00dc15102ca059c14b82468033196c28386070fe638fc6d4874d1ba6150c13182fd0602146472784c91b3e05a40b384210bd6064c0b5848f0246)) (q (ReplayFast.packedGroup 1 0x2c92001c003000100160a480a7022a003c12781a30269000e3c384b7176a002c5da8005000607245dc4003976a14140018009000e0924010801b02d6) (ReplayFast.packedGroup 0 0x60c2c0008787000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28422 : (runProg 6 (evenMask 217) (s28422,get4 s28422 0) p28422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h55 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s28422 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z5336,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1333 u10 10) u18 18),(R Z6072 u6 6),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2205,(R (R (R Z7037 u10 10) u74 74) u75 75),Z2205,Z2205⟩,(R Z3156 u117 117)⟩,⟨⟨Z404,Z5564,Z404,Z404⟩,⟨Z1511,Z6316,Z1511,Z1511⟩,⟨(R u112 Z2385 112),(R (R (R Z7209 u10 10) u18 18) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5724,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6632,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2678 u114 114),(R Z7402 u18 18),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3761⟩,⟨⟨(R u85 Z1129 85),Z5835,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2014,(R Z6816 u4 4),Z2014,Z2014⟩,⟨Z2976,Z7626,Z2976,Z2976⟩,Z4822⟩⟩,⟨⟨⟨Z186,Z5376,Z186,Z186⟩,⟨Z1376,Z6144,Z1376,Z1376⟩,⟨(R u48 Z2247 48),(R Z7082 u18 18),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3223⟩,⟨⟨(R Z590 u4 4),Z5595,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1559 96),(R Z6392 u18 18),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),(R (R Z7241 u10 10) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3510⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5746,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1821 34),Z6712,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2757 u50 50),(R Z7493 u18 18),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3821⟩,⟨⟨(R u85 Z1185 85),Z5860,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2058 112),(R Z6900 u6 6),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3029,Z4993⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5411,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1419 32),(R (R Z6192 u10 10) u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2303,Z7151,Z2303,Z2303⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z654,Z5666,Z654,Z654⟩,⟨(R u96 Z1607 96),Z6444,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2483 112),(R (R Z7272 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613⟩,⟨⟨(R Z1014 u4 4),Z5778,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R (R Z6748 u4 4) u10 10) u74 74) u75 75),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2807 55),(R Z7532 u18 18),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3860⟩,⟨⟨(R u96 Z1235 96),(R (R Z5954 u4 4) u6 6),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,(R (R Z6930 u6 6) u75 75),Z2110,Z2110⟩,Z3055,Z5188⟩⟩,⟨⟨⟨Z346,Z5513,Z346,Z346⟩,⟨Z1463,(R Z6236 u75 75),Z1463,Z1463⟩,⟨Z2340,(R (R (R Z7188 u10 10) u18 18) u74 74),Z2340,Z2340⟩,Z3341⟩,⟨⟨Z721,Z5694,Z721,Z721⟩,⟨(R u96 Z1655 96),Z6576,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2628,(R (R Z7309 u18 18) u75 75),Z2628,Z2628⟩,Z3666⟩,⟨⟨(R u85 Z1070 85),Z5813,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1972 u98 98),(R (R Z6774 u4 4) u75 75),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2927 113),(R Z7551 u18 18),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4512⟩,⟨⟨Z1286,(R Z6008 u4 4),Z1286,Z1286⟩,⟨(R u34 Z2141 34),(R Z6968 u6 6),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3115,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5350,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1340,(R Z6096 u6 6),Z1340,Z1340⟩,⟨Z2217,(R (R Z7042 u10 10) u74 74),Z2217,Z2217⟩,Z3166⟩,⟨⟨(R u65 Z452 65),Z5573,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1523 32),Z6332,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7214 u10 10) u18 18) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3447⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5729,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z6652,Z1799,Z1799⟩,⟨(R u49 Z2687 49),(R Z7406 u18 18),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3765⟩,⟨⟨Z1137,Z5847,Z1137,Z1137⟩,⟨(R Z2026 u119 119),(R Z6853 u4 4),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2996 u114 114),Z7775,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4848⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5391,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1395,Z6164,Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R Z7089 u18 18),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3234⟩,⟨⟨(R Z616 u75 75),Z5624,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1577 32),(R Z6400 u18 18),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R (R Z7246 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3540⟩,⟨⟨Z969,Z5752,Z969,Z969⟩,⟨Z1854,(R (R Z6718 u4 4) u6 6),Z1854,Z1854⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7498 u18 18),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3827⟩,⟨⟨(R Z1199 u119 119),Z5864,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2067 112),(R (R (R Z6904 u6 6) u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3041,Z5046⟩⟩,⟨⟨⟨Z310,Z5416,Z310,Z310⟩,⟨(R u32 Z1426 32),(R (R Z6206 u10 10) u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2313,(R (R (R Z7173 u10 10) u74 74) u75 75),Z2313,Z2313⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z663,Z5674,Z663,Z663⟩,⟨(R u32 Z1642 32),Z6502,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7282 u10 10) u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3620⟩,⟨⟨Z1018,Z5785,Z1018,Z1018⟩,⟨Z1927,(R (R (R Z6753 u4 4) u10 10) u74 74),Z1927,Z1927⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7537 u18 18),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3864⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z5964 u4 4) u10 10) u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2121,(R Z6935 u6 6),Z2121,Z2121⟩,Z3078,Z5231⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5543,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1485,(R Z6252 u75 75),Z1485,Z1485⟩,⟨Z2344,(R (R Z7194 u10 10) u74 74),Z2344,Z2344⟩,Z3392⟩,⟨⟨Z739,Z5698,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6590,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2648,(R (R Z7314 u18 18) u75 75),Z2648,Z2648⟩,Z3694⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5823,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1980 55),(R (R Z6798 u4 4) u18 18),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 Z2934 113),(R Z7560 u18 18),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4632⟩,⟨⟨Z1293,(R Z6026 u4 4),Z1293,Z1293⟩,⟨Z2168,(R Z6984 u6 6),Z2168,Z2168⟩,Z3125,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5359,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,Z6112,Z1355,Z1355⟩,⟨Z2229,(R (R Z7054 u18 18) u75 75),Z2229,Z2229⟩,Z3189⟩,⟨⟨Z522,Z5582,Z522,Z522⟩,⟨(R u32 Z1535 32),(R Z6360 u18 18),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R (R Z7220 u10 10) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3462⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5738,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1810,Z6672,Z1810,Z1810⟩,⟨Z2734,Z7412,Z2734,Z2734⟩,Z3773⟩,⟨⟨Z1147,Z5852,Z1147,Z1147⟩,⟨(R u48 Z2038 48),(R Z6860 u4 4),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,Z7797,Z3005,Z3005⟩,Z4877⟩⟩,⟨⟨⟨Z288,Z5396,Z288,Z288⟩,⟨Z1404,(R (R Z6174 u10 10) u74 74),Z1404,Z1404⟩,⟨(R u112 Z2279 112),(R Z7094 u18 18),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3259 u119 119)⟩,⟨⟨Z622,Z5647,Z622,Z622⟩,⟨(R u32 Z1582 32),Z6416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),(R (R Z7262 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3561⟩,⟨⟨Z980,Z5764,Z980,Z980⟩,⟨(R Z1870 u98 98),(R (R Z6728 u4 4) u6 6),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u55 Z2789 55),(R Z7514 u18 18),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3842⟩,⟨⟨(R u32 Z1210 32),Z5869,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R (R (R Z6910 u6 6) u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3046,Z5072⟩⟩,⟨⟨⟨Z331,Z5478,Z331,Z331⟩,⟨(R u96 Z1444 96),(R (R Z6214 u10 10) u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R (R Z7179 u10 10) u74 74) u75 75),Z2327,Z2327⟩,Z3324⟩,⟨⟨(R Z669 u69 69),Z5683,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1646 96),Z6512,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R Z7291 u10 10) u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,Z3644⟩,⟨⟨Z1025,Z5801,Z1025,Z1025⟩,⟨Z1953,(R (R (R Z6758 u4 4) u10 10) u74 74),Z1953,Z1953⟩,⟨(R u55 Z2844 55),(R Z7541 u18 18),(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3869⟩,⟨⟨Z1254,(R Z5978 u4 4),Z1254,Z1254⟩,⟨Z2130,(R (R Z6951 u6 6) u18 18),Z2130,Z2130⟩,Z3101,Z5252⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z5551,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u85 Z1497 85),(R Z6270 u75 75),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2350 48),(R (R Z7199 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3424⟩,⟨⟨Z748,Z5704,Z748,Z748⟩,⟨(R u34 (R u2 Z1725 2) 34),Z6600,(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7319 u18 18) u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3703⟩,⟨⟨(R (R (R Z1120 u6 6) u18 18) u21 21),Z5827,(R (R (R Z1120 u6 6) u18 18) u21 21),(R (R (R Z1120 u6 6) u18 18) u21 21)⟩,⟨Z1990,(R (R Z6803 u4 4) u18 18),Z1990,Z1990⟩,⟨Z2942,Z7600,Z2942,Z2942⟩,Z4712⟩,⟨⟨(R Z1302 u81 81),(R (R (R Z6036 u6 6) u10 10) u74 74),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7004 u6 6),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,(R Z3131 u57 57),Z5308⟩⟩⟩,⟨⟨⟨⟨Z174,Z5365,Z174,Z174⟩,⟨Z1362,Z6120,Z1362,Z1362⟩,⟨(R Z2238 u75 75),(R Z7068 u18 18),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3208⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5586,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R Z6374 u18 18),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R (R Z7225 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3503⟩,⟨⟨Z936,Z5742,Z936,Z936⟩,⟨Z1815,Z6686,Z1815,Z1815⟩,⟨Z2750,Z7482,Z2750,Z2750⟩,Z3799⟩,⟨⟨(R Z1169 u21 21),Z5856,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2047 48),(R (R (R Z6884 u6 6) u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3020 u51 51) u57 57),Z4898⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5406,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1410 u75 75),(R (R (R Z6180 u10 10) u18 18) u74 74),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u112 Z2286 112),Z7126,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3264⟩,⟨⟨Z645,Z5657,Z645,Z645⟩,⟨(R u96 Z1602 96),Z6428,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2479 112),(R (R Z7267 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3589⟩,⟨⟨(R Z986 u81 81),Z5774,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6734 u4 4) u18 18),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u55 Z2797 55),(R Z7519 u18 18),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3856⟩,⟨⟨(R u32 Z1219 32),Z5918,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6915 u6 6) u10 10) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3050,Z5164⟩⟩,⟨⟨⟨Z336,Z5501,Z336,Z336⟩,⟨(R u96 Z1452 96),(R (R Z6226 u10 10) u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R (R (R Z7183 u10 10) u74 74) u75 75),Z2333,Z2333⟩,Z3333⟩,⟨⟨(R Z695 u6 6),Z5687,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1651 96),Z6526,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2615 113),(R Z7296 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩,⟨⟨Z1036,Z5809,Z1036,Z1036⟩,⟨Z1960,(R (R (R Z6763 u4 4) u10 10) u74 74),Z1960,Z1960⟩,⟨(R Z2890 u119 119),(R Z7546 u18 18),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3875⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5998 u4 4),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2135,(R (R Z6957 u6 6) u18 18),Z2135,Z2135⟩,Z3108,Z5267⟩⟩,⟨⟨⟨Z380,Z5560,Z380,Z380⟩,⟨Z1505,(R Z6288 u75 75),Z1505,Z1505⟩,⟨(R u112 Z2375 112),(R (R (R Z7204 u10 10) u18 18) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3430⟩,⟨⟨(R Z773 u75 75),Z5713,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,⟨Z2674,(R Z7365 u75 75),Z2674,Z2674⟩,Z3756⟩,⟨⟨(R u85 Z1125 85),Z5831,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u55 Z1996 55),(R Z6811 u4 4),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2962,Z7611,Z2962,Z2962⟩,Z4768⟩,⟨⟨Z1307,(R (R Z6048 u6 6) u18 18),Z1307,Z1307⟩,⟨Z2193,(R Z7014 u6 6),Z2193,Z2193⟩,Z3150,Z5330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1335,(R Z6080 u6 6),Z1335,Z1335⟩,⟨Z2208,(R (R Z7038 u10 10) u74 74),Z2208,Z2208⟩,(R Z3157 u117 117)⟩,⟨⟨Z405,Z5565,Z405,Z405⟩,⟨(R u85 Z1512 85),Z6320,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2386 112),(R (R (R Z7210 u10 10) u18 18) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3443⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5726,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z6636,Z1796,Z1796⟩,⟨(R Z2680 u114 114),(R Z7403 u18 18),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3762⟩,⟨⟨(R u85 Z1130 85),Z5836,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2016,(R Z6817 u4 4),Z2016,Z2016⟩,⟨Z2979,Z7631,Z2979,Z2979⟩,Z4825⟩⟩,⟨⟨⟨Z187,Z5377,Z187,Z187⟩,⟨Z1380,Z6148,Z1380,Z1380⟩,⟨(R u48 Z2248 48),(R Z7086 u18 18),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u55 Z3225 55)⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5596,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1560 96),(R Z6396 u18 18),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),(R (R Z7242 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3512⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5747,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1824,(R (R Z6713 u4 4) u6 6),Z1824,Z1824⟩,⟨(R Z2759 u50 50),(R Z7494 u18 18),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3823⟩,⟨⟨(R u85 Z1186 85),Z5861,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2061 112),(R (R (R (R Z6901 u6 6) u10 10) u74 74) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3030,Z5001⟩⟩,⟨⟨⟨Z300,Z5412,Z300,Z300⟩,⟨(R u32 Z1420 32),(R (R Z6198 u10 10) u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2306,Z7166,Z2306,Z2306⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z656,Z5668,Z656,Z656⟩,⟨(R u96 Z1608 96),Z6448,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),(R (R Z7273 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5779,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R (R Z6749 u4 4) u10 10) u74 74),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7533 u18 18),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3861⟩,⟨⟨(R u96 Z1236 96),(R Z5958 u4 4),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2113,(R (R Z6931 u6 6) u75 75),Z2113,Z2113⟩,Z3061,Z5189⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5524,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1466,(R (R Z6240 u18 18) u75 75),Z1466,Z1466⟩,⟨Z2341,(R (R Z7189 u10 10) u74 74),Z2341,Z2341⟩,Z3384⟩,⟨⟨(R Z723 u74 74),Z5695,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1656 96),Z6580,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,(R (R Z7311 u18 18) u75 75),Z2645,Z2645⟩,Z3668⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5814,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1974,(R (R Z6793 u4 4) u18 18),Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R Z7554 u18 18),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4572⟩,⟨⟨Z1287,(R Z6012 u4 4),Z1287,Z1287⟩,⟨Z2142,(R Z6969 u6 6),Z2142,Z2142⟩,Z3119,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5353,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R Z6100 u6 6),Z1342,Z1342⟩,⟨Z2218,(R (R Z7048 u10 10) u74 74),Z2218,Z2218⟩,Z3167⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5574,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u32 Z1532 32),Z6344,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2404 48),(R (R Z7216 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3452⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5730,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1800,Z6656,Z1800,Z1800⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7408 u18 18),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3767⟩,⟨⟨Z1138,Z5848,Z1138,Z1138⟩,⟨(R Z2027 u119 119),(R Z6854 u4 4),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2997 u114 114),Z7784,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4860⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5393,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1397,Z6168,Z1397,Z1397⟩,⟨(R u112 Z2269 112),(R Z7090 u18 18),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3249⟩,⟨⟨(R Z617 u74 74),Z5642,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),Z6406,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),(R (R Z7247 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3555⟩,⟨⟨Z971,Z5757,Z971,Z971⟩,⟨(R Z1865 u98 98),(R (R Z6722 u4 4) u6 6),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7499 u18 18),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3828⟩,⟨⟨(R u32 Z1203 32),Z5865,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),(R (R (R Z6906 u6 6) u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3042,Z5053⟩⟩,⟨⟨⟨Z320,Z5417,Z320,Z320⟩,⟨(R u32 Z1431 32),(R (R Z6208 u10 10) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R (R (R (R Z7174 u10 10) u18 18) u74 74) u75 75),Z2314,Z2314⟩,Z3318⟩,⟨⟨(R Z665 u69 69),Z5677,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1643 96),Z6504,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2512 113),(R (R Z7284 u10 10) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩,⟨⟨Z1019,Z5787,Z1019,Z1019⟩,⟨(R u34 Z1930 34),(R (R (R Z6755 u4 4) u10 10) u74 74),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2840,(R Z7538 u18 18),Z2840,Z2840⟩,Z3866⟩,⟨⟨(R u96 Z1244 96),(R (R Z5968 u4 4) u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2122,(R (R Z6946 u6 6) u18 18),Z2122,Z2122⟩,Z3080,Z5234⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5547,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1487 u21 21),(R Z6260 u75 75),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2345,(R (R Z7195 u10 10) u74 74),Z2345,Z2345⟩,Z3393⟩,⟨⟨Z741,Z5700,Z741,Z741⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7315 u18 18) u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3697⟩,⟨⟨Z1095,Z5824,Z1095,Z1095⟩,⟨(R u55 Z1983 55),(R (R Z6799 u4 4) u18 18),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u113 Z2936 113),(R Z7564 u18 18),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4676⟩,⟨⟨Z1296,(R Z6028 u4 4),Z1296,Z1296⟩,⟨(R Z2183 u98 98),(R Z6989 u6 6),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3126 u57 57),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5360,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1356 u74 74),(R Z6114 u18 18),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2232,(R Z7055 u75 75),Z2232,Z2232⟩,Z3190⟩,⟨⟨Z531,Z5583,Z531,Z531⟩,⟨(R u96 Z1546 96),(R Z6366 u18 18),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R (R Z7221 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3467⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5739,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1812,Z6678,Z1812,Z1812⟩,⟨Z2736,Z7421,Z2736,Z2736⟩,Z3774⟩,⟨⟨Z1148,Z5853,Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R Z6862 u4 4),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,Z7810,Z3006,Z3006⟩,Z4879⟩⟩,⟨⟨⟨Z289,Z5403,Z289,Z289⟩,⟨(R Z1407 u75 75),(R (R (R Z6177 u10 10) u18 18) u74 74),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2280 112),Z7105,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3260⟩,⟨⟨Z628,Z5649,Z628,Z628⟩,⟨(R u96 Z1599 96),Z6420,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),(R (R Z7263 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3564⟩,⟨⟨Z981,Z5765,Z981,Z981⟩,⟨Z1871,(R (R Z6729 u4 4) u6 6),Z1871,Z1871⟩,⟨(R u55 Z2791 55),(R Z7515 u18 18),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3852⟩,⟨⟨(R u32 Z1215 32),Z5870,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R (R (R Z6911 u6 6) u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3047,Z5132⟩⟩,⟨⟨⟨Z332,Z5480,Z332,Z332⟩,⟨(R u96 Z1445 96),(R (R Z6216 u10 10) u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,(R (R (R Z7180 u10 10) u74 74) u75 75),Z2329,Z2329⟩,Z3326⟩,⟨⟨(R Z670 u69 69),Z5684,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1647 96),Z6516,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2603 113),(R (R Z7292 u10 10) u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3645⟩,⟨⟨Z1027,Z5803,Z1027,Z1027⟩,⟨Z1954,(R (R (R Z6759 u4 4) u10 10) u74 74),Z1954,Z1954⟩,⟨Z2866,(R Z7543 u18 18),Z2866,Z2866⟩,Z3872⟩,⟨⟨Z1255,(R Z5988 u4 4),Z1255,Z1255⟩,⟨Z2131,(R (R Z6952 u6 6) u18 18),Z2131,Z2131⟩,Z3103,Z5255⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5554,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u85 Z1500 85),(R Z6272 u75 75),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2351 48),(R (R Z7200 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3425⟩,⟨⟨Z764,Z5705,Z764,Z764⟩,⟨(R u34 (R u2 Z1727 2) 34),Z6604,(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,⟨Z2659,(R Z7327 u75 75),Z2659,Z2659⟩,Z3704⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5828,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u55 Z1991 55),(R (R Z6804 u4 4) u18 18),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2946,Z7602,Z2946,Z2946⟩,Z4716⟩,⟨⟨(R Z1304 u81 81),(R (R Z6040 u6 6) u75 75),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7006 u6 6),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3138,Z5309⟩⟩⟩,⟨⟨⟨⟨Z175,Z5369,Z175,Z175⟩,⟨Z1363,Z6128,Z1363,Z1363⟩,⟨(R Z2239 u75 75),Z7069,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3210⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5589,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6376 u18 18),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R (R Z7226 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505⟩,⟨⟨Z941,Z5743,Z941,Z941⟩,⟨Z1817,Z6688,Z1817,Z1817⟩,⟨Z2754,Z7488,Z2754,Z2754⟩,Z3810⟩,⟨⟨(R u85 Z1175 85),Z5857,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2048 48),(R (R Z6887 u6 6) u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3021 u51 51) u57 57),Z4900⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5407,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1411 u75 75),(R (R Z6182 u10 10) u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2287 112),Z7127,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z647,Z5658,Z647,Z647⟩,⟨(R u96 Z1603 96),Z6432,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2480 112),(R (R Z7269 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3591⟩,⟨⟨(R Z988 u81 81),Z5775,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6735 u4 4),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u55 Z2801 55),(R Z7520 u18 18),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3857⟩,⟨⟨(R u32 Z1221 32),Z5922,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6916 u6 6) u10 10) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3051,Z5183⟩⟩,⟨⟨⟨Z343,Z5505,Z343,Z343⟩,⟨(R u96 Z1456 96),(R (R Z6228 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,(R (R (R Z7185 u10 10) u74 74) u75 75),Z2335,Z2335⟩,Z3335⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5690,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1652 96),Z6528,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2616 113),(R Z7305 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3661⟩,⟨⟨Z1037,Z5810,Z1037,Z1037⟩,⟨Z1966,(R (R (R Z6765 u4 4) u18 18) u75 75),Z1966,Z1966⟩,⟨(R Z2891 u119 119),(R Z7547 u18 18),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3881⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6000 u4 4),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R (R Z6958 u6 6) u18 18),Z2136,Z2136⟩,Z3109,Z5269⟩⟩,⟨⟨⟨Z385,Z5561,Z385,Z385⟩,⟨(R u85 Z1507 85),(R Z6292 u75 75),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2376 112),(R (R (R Z7206 u10 10) u18 18) u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨Z774,Z5714,Z774,Z774⟩,⟨Z1770,Z6622,Z1770,Z1770⟩,⟨(R Z2675 u114 114),(R Z7376 u75 75),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3758⟩,⟨⟨(R u85 Z1126 85),Z5832,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2004,(R Z6812 u4 4),Z2004,Z2004⟩,⟨Z2965,Z7618,Z2965,Z2965⟩,Z4774⟩,⟨⟨Z1311,(R Z6052 u6 6),Z1311,Z1311⟩,⟨Z2201,(R Z7015 u6 6),Z2201,Z2201⟩,(R Z3152 u117 117),Z5332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5338,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1337,(R Z6084 u6 6),Z1337,Z1337⟩,⟨Z2209,(R (R (R Z7039 u10 10) u18 18) u74 74),Z2209,Z2209⟩,Z3158⟩,⟨⟨(R u65 Z449 65),Z5571,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1515,Z6324,Z1515,Z1515⟩,⟨(R u112 Z2388 112),(R (R (R Z7212 u10 10) u18 18) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3445⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5727,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z6644,Z1797,Z1797⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7404 u18 18),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3763⟩,⟨⟨(R u85 Z1131 85),Z5837,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2018,(R Z6832 u4 4),Z2018,Z2018⟩,⟨(R Z2993 u114 114),Z7713,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4843⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5381,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1381,Z6152,Z1381,Z1381⟩,⟨(R u48 Z2254 48),(R Z7087 u18 18),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u55 Z3226 55)⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5597,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1575 32),(R Z6398 u18 18),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),(R (R Z7243 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3514⟩,⟨⟨Z967,Z5748,Z967,Z967⟩,⟨Z1852,(R (R (R (R Z6714 u4 4) u6 6) u10 10) u74 74),Z1852,Z1852⟩,⟨Z2780,(R Z7495 u18 18),Z2780,Z2780⟩,Z3824⟩,⟨⟨(R u85 Z1188 85),Z5862,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2064 112),(R (R (R Z6902 u6 6) u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3031,Z5028⟩⟩,⟨⟨⟨Z308,Z5413,Z308,Z308⟩,⟨(R u32 Z1424 32),(R (R Z6200 u10 10) u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2308,Z7171,Z2308,Z2308⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z657,Z5669,Z657,Z657⟩,⟨(R u32 Z1629 32),Z6498,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R (R Z7277 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩,⟨⟨Z1016,Z5783,Z1016,Z1016⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R (R (R Z6750 u4 4) u10 10) u18 18) u74 74),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z7534 u18 18),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3862⟩,⟨⟨(R u96 Z1238 96),(R Z5960 u4 4),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2115,(R (R Z6932 u6 6) u18 18),Z2115,Z2115⟩,Z3075,Z5192⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5526,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1472,(R Z6242 u75 75),Z1472,Z1472⟩,⟨Z2342,(R (R Z7191 u10 10) u74 74),Z2342,Z2342⟩,Z3385⟩,⟨⟨Z724,Z5696,Z724,Z724⟩,⟨(R u96 Z1657 96),Z6582,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2646,(R (R Z7312 u18 18) u75 75),Z2646,Z2646⟩,Z3670⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5815,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1976 u98 98),(R (R Z6795 u4 4) u18 18),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2930 113),(R Z7556 u18 18),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4620⟩,⟨⟨Z1290,(R Z6018 u4 4),Z1290,Z1290⟩,⟨(R u34 Z2144 34),(R Z6970 u6 6),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3120,Z5289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5355,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1348,(R (R Z6104 u10 10) u74 74),Z1348,Z1348⟩,⟨Z2223,(R (R Z7052 u10 10) u74 74),Z2223,Z2223⟩,Z3181⟩,⟨⟨Z518,Z5576,Z518,Z518⟩,⟨(R u32 Z1533 32),Z6348,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),(R (R Z7218 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3454⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5731,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z6664,Z1808,Z1808⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7409 u18 18),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3769⟩,⟨⟨Z1140,Z5849,Z1140,Z1140⟩,⟨(R Z2028 u119 119),(R Z6855 u4 4),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2998 u114 114),Z7790,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4865⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5394,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1399,(R (R (R Z6170 u10 10) u74 74) u75 75),Z1399,Z1399⟩,⟨(R u112 Z2273 112),(R Z7092 u18 18),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3250⟩,⟨⟨Z618,Z5643,Z618,Z618⟩,⟨(R u32 Z1580 32),Z6408,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),(R (R Z7257 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3559⟩,⟨⟨Z972,Z5760,Z972,Z972⟩,⟨(R Z1866 u98 98),(R (R Z6723 u4 4) u6 6),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7500 u18 18),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3829⟩,⟨⟨(R u32 Z1206 32),Z5867,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),(R (R (R Z6908 u6 6) u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3043,Z5055⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5453,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),(R (R Z6210 u10 10) u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R (R (R Z7175 u10 10) u74 74) u75 75),Z2315,Z2315⟩,Z3320⟩,⟨⟨(R Z666 u69 69),Z5679,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1644 96),Z6506,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2513 113),(R (R Z7285 u10 10) u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩,⟨⟨Z1023,Z5788,Z1023,Z1023⟩,⟨Z1932,(R (R (R Z6756 u4 4) u10 10) u74 74),Z1932,Z1932⟩,⟨(R u55 Z2841 55),(R Z7539 u18 18),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3867⟩,⟨⟨(R u96 Z1245 96),(R (R Z5973 u4 4) u18 18),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2125,(R (R Z6948 u6 6) u18 18),Z2125,Z2125⟩,Z3081,Z5249⟩⟩,⟨⟨⟨Z353,Z5548,Z353,Z353⟩,⟨(R Z1490 u21 21),(R Z6264 u75 75),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2346,(R (R Z7196 u10 10) u74 74),Z2346,Z2346⟩,Z3394⟩,⟨⟨Z743,Z5702,Z743,Z743⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6596,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7317 u18 18) u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3699⟩,⟨⟨(R (R (R Z1116 u6 6) u18 18) u21 21),Z5825,(R (R (R Z1116 u6 6) u18 18) u21 21),(R (R (R Z1116 u6 6) u18 18) u21 21)⟩,⟨Z1984,(R (R Z6800 u4 4) u18 18),Z1984,Z1984⟩,⟨(R u113 Z2937 113),(R Z7565 u18 18),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4696⟩,⟨⟨Z1299,(R Z6032 u6 6),Z1299,Z1299⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6990 u6 6),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,(R Z3128 u57 57),Z5306⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z5362,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1359 u74 74),(R Z6116 u18 18),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2236,(R Z7057 u75 75),Z2236,Z2236⟩,Z3206⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5584,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6368 u18 18),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R (R Z7222 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3500⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5740,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1813,Z6680,Z1813,Z1813⟩,⟨Z2748,Z7442,Z2748,Z2748⟩,Z3793⟩,⟨⟨(R u55 Z1167 55),Z5854,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2041 48),(R Z6873 u4 4),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,Z7811,Z3009,Z3009⟩,Z4880⟩⟩,⟨⟨⟨Z293,Z5404,Z293,Z293⟩,⟨Z1408,(R (R (R Z6178 u10 10) u18 18) u74 74),Z1408,Z1408⟩,⟨(R u112 Z2281 112),Z7106,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3261 u119 119)⟩,⟨⟨Z634,Z5651,Z634,Z634⟩,⟨(R u96 Z1600 96),Z6424,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2477 112),(R (R Z7264 u10 10) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3566⟩,⟨⟨(R Z983 u81 81),Z5766,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1892 u33 33),(R (R Z6730 u4 4) u6 6),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u55 Z2795 55),(R Z7516 u18 18),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3854⟩,⟨⟨(R u32 Z1216 32),Z5871,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R (R (R Z6912 u6 6) u10 10) u74 74),Z2083,Z2083⟩,Z3048,Z5137⟩⟩,⟨⟨⟨Z333,Z5482,Z333,Z333⟩,⟨(R u96 Z1450 96),(R (R Z6222 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2330,(R (R (R Z7181 u10 10) u74 74) u75 75),Z2330,Z2330⟩,Z3328⟩,⟨⟨Z671,Z5685,Z671,Z671⟩,⟨(R u96 Z1649 96),Z6522,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2604 113),(R (R Z7293 u18 18) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3647⟩,⟨⟨Z1029,Z5805,Z1029,Z1029⟩,⟨Z1958,(R (R (R Z6761 u4 4) u10 10) u74 74),Z1958,Z1958⟩,⟨Z2879,(R Z7544 u18 18),Z2879,Z2879⟩,Z3873⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z5994 u4 4),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2133,(R (R Z6953 u6 6) u18 18),Z2133,Z2133⟩,Z3105,Z5257⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5557,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u85 Z1501 85),(R Z6276 u75 75),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2362 48),(R (R Z7201 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3427⟩,⟨⟨(R Z771 u75 75),Z5706,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u34 (R u2 Z1730 2) 34),Z6608,(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,⟨Z2664,(R Z7331 u75 75),Z2664,Z2664⟩,Z3706⟩,⟨⟨(R u85 Z1122 85),Z5829,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1993 55),(R (R Z6805 u4 4) u18 18),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2958,Z7603,Z2958,Z2958⟩,Z4720⟩,⟨⟨(R Z1305 u81 81),(R Z6042 u6 6),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7007 u6 6),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3141,Z5310⟩⟩⟩,⟨⟨⟨⟨Z177,Z5370,Z177,Z177⟩,⟨Z1374,Z6136,Z1374,Z1374⟩,⟨(R Z2240 u75 75),Z7071,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3211⟩,⟨⟨Z565,Z5592,Z565,Z565⟩,⟨(R u96 Z1557 96),(R Z6380 u18 18),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R (R Z7239 u10 10) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3506⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5744,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,Z6704,Z1818,Z1818⟩,⟨(R Z2755 u50 50),(R Z7490 u18 18),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3813⟩,⟨⟨(R u85 Z1177 85),Z5858,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2050 48),(R Z6888 u6 6),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3023 u51 51) u57 57),Z4901⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5408,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1412 u75 75),(R (R Z6184 u10 10) u74 74),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2295,Z7142,Z2295,Z2295⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z650,Z5659,Z650,Z650⟩,⟨(R u96 Z1605 96),Z6440,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),(R (R Z7270 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3593⟩,⟨⟨Z989,Z5776,Z989,Z989⟩,⟨Z1899,(R Z6739 u4 4),Z1899,Z1899⟩,⟨(R u55 Z2802 55),(R Z7521 u18 18),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3858⟩,⟨⟨(R u96 Z1229 96),Z5946,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6918 u6 6) u18 18) u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3052,Z5185⟩⟩,⟨⟨⟨Z344,Z5506,Z344,Z344⟩,⟨(R u96 Z1457 96),(R (R Z6230 u10 10) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2338,(R (R (R Z7186 u10 10) u74 74) u75 75),Z2338,Z2338⟩,Z3337⟩,⟨⟨Z707,Z5692,Z707,Z707⟩,⟨(R u96 Z1653 96),Z6532,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2617 113),(R Z7306 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3663⟩,⟨⟨Z1040,Z5811,Z1040,Z1040⟩,⟨Z1970,(R (R Z6766 u4 4) u75 75),Z1970,Z1970⟩,⟨(R u113 Z2921 113),(R Z7549 u18 18),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3885⟩,⟨⟨Z1281,(R Z6002 u4 4),Z1281,Z1281⟩,⟨(R u34 Z2138 34),(R Z6960 u6 6),(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3113,Z5274⟩⟩,⟨⟨⟨Z386,Z5562,Z386,Z386⟩,⟨(R u85 Z1509 85),Z6300,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2377 112),(R (R (R Z7207 u10 10) u18 18) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨(R Z775 u75 75),Z5720,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6624,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2676 u114 114),(R Z7398 u18 18),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3759⟩,⟨⟨(R u85 Z1127 85),Z5833,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2007,(R Z6813 u4 4),Z2007,Z2007⟩,⟨(R (R Z2968 u50 50) u57 57),Z7624,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4778⟩,⟨⟨(R Z1329 u18 18),(R Z6058 u6 6),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2203,(R Z7028 u6 6),Z2203,Z2203⟩,(R Z3153 u117 117),Z5334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z5339,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1338,(R Z6092 u6 6),Z1338,Z1338⟩,⟨Z2212,(R (R Z7040 u10 10) u74 74),Z2212,Z2212⟩,Z3163⟩,⟨⟨(R u65 Z450 65),Z5572,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1520 32),Z6328,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z7213 u10 10) u18 18) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3446⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5728,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,Z6648,Z1798,Z1798⟩,⟨(R u49 Z2686 49),(R Z7405 u18 18),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3764⟩,⟨⟨Z1133,Z5842,Z1133,Z1133⟩,⟨(R Z2024 u119 119),(R Z6851 u4 4),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2994 u114 114),Z7724,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4846⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5389,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1390,Z6160,Z1390,Z1390⟩,⟨(R u48 Z2259 48),(R Z7088 u18 18),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u55 Z3228 55)⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5615,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1576 32),(R Z6399 u18 18),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),(R (R Z7245 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3528⟩,⟨⟨Z968,Z5749,Z968,Z968⟩,⟨Z1853,(R (R (R Z6717 u4 4) u6 6) u18 18),Z1853,Z1853⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7496 u18 18),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3825⟩,⟨⟨Z1191,Z5863,Z1191,Z1191⟩,⟨(R u112 Z2065 112),(R (R (R (R Z6903 u6 6) u10 10) u18 18) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3032,Z5042⟩⟩,⟨⟨⟨Z309,Z5414,Z309,Z309⟩,⟨(R u32 Z1425 32),(R (R Z6202 u10 10) u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2312,Z7172,Z2312,Z2312⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z660,Z5671,Z660,Z660⟩,⟨(R u32 Z1636 32),Z6500,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2487 112),(R (R Z7281 u10 10) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3619⟩,⟨⟨Z1017,Z5784,Z1017,Z1017⟩,⟨Z1924,(R (R (R Z6751 u4 4) u10 10) u74 74),Z1924,Z1924⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7536 u18 18),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3863⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z5962 u4 4) u10 10) u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2116,(R Z6933 u6 6),Z2116,Z2116⟩,Z3077,Z5227⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5529,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1478,(R Z6244 u75 75),Z1478,Z1478⟩,⟨Z2343,(R (R Z7193 u10 10) u74 74),Z2343,Z2343⟩,Z3388⟩,⟨⟨Z735,Z5697,Z735,Z735⟩,⟨(R u96 Z1658 96),Z6584,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2647,(R (R Z7313 u18 18) u75 75),Z2647,Z2647⟩,Z3672⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5816,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,(R (R Z6797 u4 4) u18 18),Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R Z7558 u18 18),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4628⟩,⟨⟨Z1292,(R Z6024 u4 4),Z1292,Z1292⟩,⟨Z2165,(R Z6983 u6 6),Z2165,Z2165⟩,Z3121,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5357,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1354 u74 74),(R Z6108 u75 75),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2226,(R Z7053 u75 75),Z2226,Z2226⟩,Z3184⟩,⟨⟨Z519,Z5581,Z519,Z519⟩,⟨(R u32 Z1534 32),(R Z6352 u18 18),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),(R (R Z7219 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3460⟩,⟨⟨Z920,Z5734,Z920,Z920⟩,⟨Z1809,Z6668,Z1809,Z1809⟩,⟨(R u49 Z2698 49),(R Z7410 u18 18),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3771⟩,⟨⟨Z1141,Z5851,Z1141,Z1141⟩,⟨(R Z2029 u119 119),(R Z6856 u4 4),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2999,Z7795,Z2999,Z2999⟩,Z4875⟩⟩,⟨⟨⟨Z287,Z5395,Z287,Z287⟩,⟨Z1401,(R (R (R Z6172 u10 10) u74 74) u75 75),Z1401,Z1401⟩,⟨(R u112 Z2274 112),(R Z7093 u18 18),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3253⟩,⟨⟨Z621,Z5646,Z621,Z621⟩,⟨(R u32 Z1581 32),Z6414,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2474 112),(R (R Z7260 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩,⟨⟨Z979,Z5763,Z979,Z979⟩,⟨Z1869,(R (R Z6726 u4 4) u6 6),Z1869,Z1869⟩,⟨(R Z2786 u114 114),(R Z7513 u18 18),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3830⟩,⟨⟨(R u32 Z1209 32),Z5868,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R (R (R Z6909 u6 6) u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3045,Z5056⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5476,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),(R (R Z6212 u10 10) u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R (R (R Z7177 u10 10) u74 74) u75 75),Z2326,Z2326⟩,Z3322⟩,⟨⟨(R Z668 u69 69),Z5681,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),Z6508,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2518 113),(R (R Z7286 u10 10) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩,⟨⟨Z1024,Z5794,Z1024,Z1024⟩,⟨(R Z1948 u6 6),(R (R (R Z6757 u4 4) u10 10) u74 74),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u55 Z2843 55),(R Z7540 u18 18),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3868⟩,⟨⟨(R u96 Z1247 96),(R (R Z5976 u4 4) u18 18),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2128,(R (R Z6950 u6 6) u18 18),Z2128,Z2128⟩,Z3092,Z5250⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z5550,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R Z1491 u21 21),(R Z6268 u75 75),(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2347,(R (R Z7197 u10 10) u74 74),Z2347,Z2347⟩,Z3395⟩,⟨⟨Z747,Z5703,Z747,Z747⟩,⟨(R u34 Z1723 34),Z6598,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7318 u18 18) u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3701⟩,⟨⟨(R (R Z1119 u6 6) u21 21),Z5826,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨(R u55 Z1989 55),(R (R Z6801 u4 4) u18 18),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2939 113),(R Z7566 u18 18),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4708⟩,⟨⟨(R Z1301 u81 81),(R (R (R Z6034 u6 6) u10 10) u74 74),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R Z2185 u74 74),(R Z7001 u6 6),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3130 u57 57),Z5307⟩⟩⟩,⟨⟨⟨⟨Z173,Z5363,Z173,Z173⟩,⟨Z1360,Z6118,Z1360,Z1360⟩,⟨(R Z2237 u75 75),(R Z7066 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3207⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5585,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6372 u18 18),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R (R Z7224 u10 10) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3501⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5741,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1814,Z6684,Z1814,Z1814⟩,⟨Z2749,Z7443,Z2749,Z2749⟩,Z3794⟩,⟨⟨(R u55 Z1168 55),Z5855,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u48 Z2044 48),(R Z6882 u4 4),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,Z7816,Z3018,Z3018⟩,Z4882⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5405,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1409 u75 75),(R (R (R Z6179 u10 10) u18 18) u74 74),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2285 112),Z7123,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3262 u119 119)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5652,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6426,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2478 112),(R (R Z7266 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3577⟩,⟨⟨(R Z985 u81 81),Z5767,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z6731 u4 4) u10 10) u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u55 Z2796 55),(R Z7517 u18 18),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3855⟩,⟨⟨(R u32 Z1218 32),Z5872,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,(R (R (R Z6914 u6 6) u10 10) u74 74),Z2084,Z2084⟩,Z3049,Z5147⟩⟩,⟨⟨⟨Z335,Z5499,Z335,Z335⟩,⟨(R u96 Z1451 96),(R (R Z6224 u10 10) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R (R (R Z7182 u10 10) u74 74) u75 75),Z2332,Z2332⟩,Z3331⟩,⟨⟨(R Z694 u10 10),Z5686,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1650 96),Z6524,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2605 113),(R Z7294 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩,⟨⟨Z1031,Z5807,Z1031,Z1031⟩,⟨Z1959,(R (R (R Z6762 u4 4) u10 10) u74 74),Z1959,Z1959⟩,⟨(R Z2887 u119 119),(R Z7545 u18 18),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3874⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5996 u4 4),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2134,(R (R Z6954 u6 6) u18 18),Z2134,Z2134⟩,Z3107,Z5263⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5558,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u85 Z1503 85),(R Z6284 u75 75),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2364 48),(R (R (R Z7202 u10 10) u18 18) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3428⟩,⟨⟨(R Z772 u75 75),Z5707,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6612,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2672,(R Z7345 u75 75),Z2672,Z2672⟩,Z3722⟩,⟨⟨(R u85 Z1124 85),Z5830,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 Z1994 55),(R Z6809 u4 4),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2959,Z7604,Z2959,Z2959⟩,Z4732⟩,⟨⟨(R Z1306 u81 81),(R Z6044 u6 6),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2189,(R Z7008 u6 6),Z2189,Z2189⟩,Z3147,Z5312⟩⟩⟩,⟨⟨⟨⟨Z185,Z5374,Z185,Z185⟩,⟨Z1375,Z6140,Z1375,Z1375⟩,⟨(R Z2241 u75 75),Z7081,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u55 Z3222 55)⟩,⟨⟨(R Z588 u10 10),Z5594,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1558 96),(R Z6384 u18 18),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R (R Z7240 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3509⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5745,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1820 34),Z6708,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R Z2756 u50 50),(R Z7492 u18 18),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3820⟩,⟨⟨Z1180,Z5859,Z1180,Z1180⟩,⟨Z2053,(R Z6890 u6 6),Z2053,Z2053⟩,(R (R Z3025 u51 51) u57 57),Z4903⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5409,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1413,(R (R Z6190 u10 10) u74 74),Z1413,Z1413⟩,⟨Z2300,Z7147,Z2300,Z2300⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z651,Z5661,Z651,Z651⟩,⟨(R u96 Z1606 96),Z6442,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2482 112),(R (R Z7271 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3595⟩,⟨⟨Z996,Z5777,Z996,Z996⟩,⟨(R Z1919 u69 69),(R Z6740 u4 4),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u55 Z2803 55),(R Z7531 u18 18),(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z3859⟩,⟨⟨(R u96 Z1232 96),Z5950,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6921 u6 6) u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3054,Z5186⟩⟩,⟨⟨⟨Z345,Z5508,Z345,Z345⟩,⟨(R u96 Z1458 96),(R (R Z6232 u10 10) u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2339,(R (R (R Z7187 u10 10) u74 74) u75 75),Z2339,Z2339⟩,Z3339⟩,⟨⟨(R Z720 u74 74),Z5693,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),Z6572,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2626 u119 119),(R (R Z7307 u18 18) u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3665⟩,⟨⟨Z1041,Z5812,Z1041,Z1041⟩,⟨(R Z1971 u98 98),(R (R Z6768 u4 4) u75 75),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2924 113),(R Z7550 u18 18),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4232⟩,⟨⟨Z1283,(R Z6004 u4 4),Z1283,Z1283⟩,⟨Z2139,(R Z6962 u6 6),Z2139,Z2139⟩,Z3114,Z5283⟩⟩,⟨⟨⟨Z403,Z5563,Z403,Z403⟩,⟨(R u85 Z1510 85),Z6308,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2378 112),(R (R (R Z7208 u10 10) u18 18) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5723,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6628,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2677 u114 114),(R Z7400 u18 18),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3760⟩,⟨⟨(R u85 Z1128 85),Z5834,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2010,(R Z6815 u4 4),Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),Z7625,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4780⟩,⟨⟨(R Z1330 u10 10),(R Z6060 u6 6),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2204,(R Z7030 u6 6),Z2204,Z2204⟩,(R Z3155 u117 117),Z5335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28422 ok28422)
