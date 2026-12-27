import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s27345 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 900803493189935128) (lf 2113570) (lf 2113570)) (node (lf 11879702671) (lf 6862963501421172195358) (lf 11879702671) (lf 11879702671)) (node (lf 14027448463) (lf 88520215658510) (lf 14027448463) (lf 14027448463)) (node (lf 1153058410180837560) (lf 82471291142166) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 113809185431687) (lf 8043537100045640073232) (lf 113809185431687) (lf 113809185431687)) (node (lf 93694038668630720082395158) (lf 8855256902879259574312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151127) (lf 141299189956646) (lf 5839151127) (lf 5839151127)) (node (lf 3293443) (lf 9224317882944665042980) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551489900678) (lf 7600842268271616311320) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341807) (lf 7379535399074901999670) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 945830694041583624) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 1319069) (lf 6862972507520915324956) (lf 1319069) (lf 1319069)) (node (lf 4899512329) (lf 7896161339924160348238) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930667) (lf 9002686725987477143566) (lf 68727060930667) (lf 68727060930667)) (lf 3490145))) (node (node (node (lf 1188989886728962057) (lf 1116985074618007587) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686313) (lf 9297978755151535980574) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 88520216461326) (lf 14027448465) (lf 14027448465)) (node (lf 140204578660539) (lf 7453286328980669349910) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 82208726765350394861289480) (lf 8855337954478412857360) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639513) (lf 9371846801737359360040) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 17248583748) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 1098993765584617510) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 7822347312344609701912) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 9150666024534118629430) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 7231862342004387381256) (lf 6376054815) (lf 6376054815)) (lf 3522871)) (node (node (lf 12081004709) (lf 7379535384781250838556) (lf 12081004709) (lf 12081004709)) (node (lf 58829979639883) (lf 9150666042126304673878) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399170220) (lf 8707664921597154050062) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3309933))) (node (node (node (lf 111060205011083) (lf 6420151563962208682000) (lf 111060205011083) (lf 111060205011083)) (node (lf 100067639189650) (lf 9150485867354883948574) (lf 100067639189650) (lf 100067639189650)) (node (lf 117661972979858) (lf 137449758998548) (lf 117661972979858) (lf 117661972979858)) (node (lf 139105067180253) (lf 966682) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 115460667523219) (lf 6198808653873847435288) (lf 115460667523219) (lf 115460667523219)) (node (lf 94905178124558541550665754) (lf 9372062974519473537064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 2105462) (lf 16711884953) (lf 16711884953)) (node (lf 3162391) (lf 115462277578826) (lf 3162391) (lf 3162391))) (node (node (lf 103364831715468) (lf 6346391615862070296604) (lf 103364831715468) (lf 103364831715468)) (node (lf 1564833) (lf 8855419042361449857082) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 9395404812) (lf 761937) (lf 761937)) (lf 3342661)) (node (node (lf 101166882300068) (lf 7822338307344378200092) (lf 101166882300068) (lf 101166882300068)) (node (lf 42336231399437) (lf 141303082745889) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011597390000) (lf 882795691481792532) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3309943))) (node (node (node (lf 774704907479523466) (lf 6198817656675055681552) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915996995749) (lf 9150566932148176764958) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 129753177489434) (lf 119311307530437) (lf 119311307530437)) (node (lf 1056895) (lf 945846087204519972) (lf 1056895) (lf 1056895))) (node (node (lf 1252047979033067543) (lf 6641539518842936737816) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094009373) (lf 9150485876150976970798) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 141304022384758) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473693) (lf 909824989183164466) (lf 3473693) (lf 3473693))) (node (node (lf 86441664234464075638292494) (lf 6862945485923151052828) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 178125984563269) (lf 9298113886230101524552) (lf 178125984563269) (lf 178125984563269)) (node (lf 9445732885817342951584) (lf 7231925394598193938444) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195219)) (node (node (lf 130304812884133) (lf 9150548916650155622428) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 141296639574028) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554908508340) (lf 16778215444) (lf 138554908508340) (lf 138554908508340)) (lf 3506557)))) (node (node (node (node (lf 9799024774) (lf 1116976278524944408) (lf 9799024774) (lf 9799024774)) (node (lf 3288719405) (lf 7600842271570151194654) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 141296773840910) (lf 14966972559) (lf 14966972559)) (node (lf 69827377979483) (lf 738672810179985430) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6420178585566483398790) (lf 7600833256674315042832) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855785096552530070) (lf 7822257249148155150376) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 103367511432038939215151126) (lf 141301337702438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3416479) (lf 14093533222) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301653) (lf 7600878297068635340824) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 9150422830154240180278) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 675614712641273864) (lf 14832804045) (lf 14832804045)) (lf 3359023)) (node (node (lf 319523) (lf 8043564128240474112028) (lf 319523) (lf 319523)) (node (lf 4899512329) (lf 9298239990318203011150) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930605) (lf 90169483231246) (lf 68727060930605) (lf 68727060930605)) (lf 3195235))) (node (node (node (lf 92919001391241) (lf 1116992771199516707) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 7600896314765679738910) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 10804838420) (lf 14027399313) (lf 14027399313)) (node (lf 138555311210682) (lf 945838393039405078) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 82209907429036952849055752) (lf 7822347307946563190800) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 8855364989270316662824) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 14093533217) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 111062620389426) (lf 3211535) (lf 3211535))) (node (node (lf 1270064576834273307) (lf 9371873814539030609944) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516157) (lf 7527172404258653405242) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 882780298319020040) (lf 14967070935) (lf 14967070935)) (lf 3375425)) (node (node (lf 1324087980348203042) (lf 8043618171436002656284) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1486246157188972619) (lf 9150666044325327929434) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 17114734799) (lf 945833994992893966) (lf 17114734799) (lf 17114734799)) (lf 3457393))) (node (node (node (lf 42334217707533) (lf 7895891089861657165840) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579237) (lf 9371864810638310735902) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 17248206870) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445872513900345000124) (lf 1098976173398310938) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 46732801187861) (lf 7379400274593406222360) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 7527172396562072010796) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909905947) (lf 97867340365874) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375385) (lf 137452510462026) (lf 3375385) (lf 3375385))) (node (node (lf 990895282853224588) (lf 6862900449926877265948) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 9150666026733141884986) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 7748308127873434304524) (lf 1827025) (lf 1827025)) (lf 3293511)) (node (node (lf 828759099802157192) (lf 7896134290838605381660) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100344827939109294114947084) (lf 74769341095944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528305913909) (lf 311316) (lf 66528305913909) (lf 66528305913909)) (lf 3449251))) (node (node (node (lf 918828892453732493) (lf 7526983229984559317008) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460773) (lf 9372080983420424912926) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 137447611514906) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105599) (lf 115459727441956) (lf 2105599) (lf 2105599))) (node (node (lf 118207768879251) (lf 8043492068447412797464) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 9298086850338686091310) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 6051171642093026263048) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490079)) (node (node (lf 122606218043535) (lf 7895963154052764991516) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924391109) (lf 9298239987019668127816) (lf 116561924391109) (lf 116561924391109)) (node (lf 8121098281) (lf 801718802353127438) (lf 8121098281) (lf 8121098281)) (lf 3342675)) (node (node (lf 1062952877965025444) (lf 9150566931048665137180) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886822541) (lf 10805673996) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440148023) (lf 107760058925076) (lf 66528440148023) (lf 66528440148023)) (lf 3408255)))) (node (node (node (node (lf 1122313) (lf 963856087935901724) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 6715425577628246376478) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 9529729038) (lf 5436465169) (lf 5436465169)) (node (lf 68727731871803) (lf 107762206408726) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7600842271574581174406) (lf 7600842263873569800208) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825655861) (lf 9371783751342576058408) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962176150) (lf 17247944742) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3547567) (lf 16778215462) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107194376) (lf 7379535382582227583000) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 9371846809433940754486) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 7231799291609604079624) (lf 14832738461) (lf 14832738461)) (lf 3162419)) (node (node (lf 1315075283132653602) (lf 9371756723147742019612) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 114362699776136) (lf 9298122900026426048596) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104396091597) (lf 107761669537806) (lf 139104396091597) (lf 139104396091597)) (lf 3342691))) (node (node (node (lf 756688309946753158) (lf 1117009263874179107) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11289668611578937106466) (lf 9150422816960100646942) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1522266157846528083) (lf 2105364) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329366077) (lf 7919157274) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114910844559501) (lf 8855391997673941401616) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416524441) (lf 9298113868637915480104) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 15839010924) (lf 14564384969) (lf 14564384969)) (node (lf 3457297) (lf 11946344498) (lf 3457297) (lf 3457297))) (node (node (lf 33537051025429) (lf 9371900836136794882072) (lf 33537051025429) (lf 33537051025429)) (node (lf 499761) (lf 8043699252721969889338) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 115457848393736) (lf 14967038159) (lf 14967038159)) (lf 3506497)) (node (node (lf 2751782949) (lf 9371783744745506291740) (lf 2751782949) (lf 2751782949)) (node (lf 120410416439435) (lf 9298276037806919712880) (lf 120410416439435) (lf 120410416439435)) (node (lf 2089135) (lf 882787994900283412) (lf 2089135) (lf 2089135)) (lf 3178869))) (node (node (node (lf 95117487743115) (lf 6198808649475800924176) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412501) (lf 9150512888952648220702) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 141297311465494) (lf 64327135158293) (lf 64327135158293)) (node (lf 14093889002893577470046) (lf 111058593857562) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1243039680132513813) (lf 7895909108658213191704) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 137451705688242) (lf 7896161321232462676012) (lf 137451705688242) (lf 137451705688242)) (node (lf 67626072629275) (lf 1126007669787672644) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490073) (lf 137453047332946) (lf 3490073) (lf 3490073))) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 8043699260418551283784) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 97865930522636) (lf 1810641) (lf 1810641)) (lf 3244363)) (node (node (lf 59927477723149) (lf 9371873816738053865500) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082829) (lf 17248092168) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675407238955171892) (lf 7919157268) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3219847))) (node (node (node (lf 43433863553039) (lf 8043492064049366286352) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 8855220874082240544808) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 990910679573217476) (lf 11007172644) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162371) (lf 137449960325156) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488019) (lf 6715371531134182948888) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 9298239972726016966702) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 639585921796259848) (lf 8389369947) (lf 8389369947)) (lf 3227941)) (node (node (lf 999903581619609742) (lf 6862963500321660567580) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14228750533) (lf 9298113888429124780108) (lf 14228750533) (lf 14228750533)) (node (lf 197920146980904) (lf 1098956382188765198) (lf 197920146980904) (lf 197920146980904)) (lf 3490133)) (node (node (lf 8707709976289488437388) (lf 9372026939125384740892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 945844441829752844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1684415537855774774) (lf 134148338384916) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 684626310546522128)))) (node (node (node (node (lf 40134926082057) (lf 963857187447529502) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 6863008537417445982238) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 882794047180668942) (lf 5436416017) (lf 5436416017)) (node (lf 67627146502203) (lf 134150485868566) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 26939175854093) (lf 8043618164838932889616) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639449) (lf 8043681228427855724584) (lf 3825639449) (lf 3825639449)) (node (lf 122060220809366) (lf 17248436274) (lf 122060220809366) (lf 122060220809366)) (node (lf 3227913) (lf 1098986069003108390) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161576584) (lf 7896107267041817853976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 7896161326730020814902) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 74769341038600) (lf 8523604059) (lf 8523604059)) (lf 3326259)) (node (node (lf 98967590600869) (lf 7822239228152575868956) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663051) (lf 9372026969911710318676) (lf 1663051) (lf 1663051)) (node (lf 138554573168844) (lf 9530425358) (lf 138554573168844) (lf 138554573168844)) (lf 3342697))) (node (node (node (lf 900812294652559497) (lf 1144050653250650147) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102816619602099) (lf 7822320294045380313118) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 141301337702420) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672121417788) (lf 13556596762) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7674638256168252833928) (lf 9298239956233342550032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576115739) (lf 9298122875837170237480) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 17248977012) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 129755526299716) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569877) (lf 9298239960631389061144) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788214909369626001440) (lf 8043744288718243676218) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 137448081276936) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 3825541129) (lf 8043681221830785957916) (lf 3825541129) (lf 3825541129)) (node (lf 119860459298954) (lf 88520082333708) (lf 119860459298954) (lf 119860459298954)) (node (lf 1974385) (lf 97859890528276) (lf 1974385) (lf 1974385)) (lf 3342709))) (node (node (node (lf 112711552835723) (lf 7600761199080276983824) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 8855392005370522796062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1056794) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816735) (lf 1126034055449444378) (lf 17114816735) (lf 17114816735))) (node (node (lf 47832447000599) (lf 9371648634557661675544) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 8043618181331607306286) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 115459526410322) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 16375529588) (lf 3277083) (lf 3277083))) (node (node (lf 34636696838159) (lf 9150296715071022415900) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 7822347338732888768584) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 129751768203276) (lf 2105561) (lf 2105561)) (lf 3391821)) (node (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629963) (lf 1157540562082611208) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104664330421) (lf 14093533204) (lf 139104664330421) (lf 139104664330421)) (lf 3391869))) (node (node (node (lf 1216014783430656015) (lf 7379454313390888255504) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 30239992635415) (lf 6863008542915004121128) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716100) (lf 311329) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3227907) (lf 7748542328248197529636) (lf 3227907) (lf 3227907))) (node (node (lf 6715326495144419672198) (lf 7895963151853741735960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 74769340989448) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 270365) (lf 7895981168451274506268) (lf 270365) (lf 270365)) (node (lf 21878194248) (lf 9371927886321861476428) (lf 21878194248) (lf 21878194248)) (node (lf 7315742795) (lf 6567716508253387145230) (lf 7315742795) (lf 7315742795)) (lf 3375457)) (node (node (lf 11142112670088899641358) (lf 7895963155152276619294) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302214671) (lf 1098966829160628236) (lf 5302214671) (lf 5302214671)) (node (lf 113643749955258445950812216) (lf 10066542614) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 711652306357305368))))) (node (node (node (node (node (lf 1138823) (lf 927825091356811288) (lf 1138823) (lf 1138823)) (node (lf 12819226767) (lf 8043555122140730982430) (lf 12819226767) (lf 12819226767)) (node (lf 14966972619) (lf 725162012908371982) (lf 14966972619) (lf 14966972619)) (node (lf 140754200232120) (lf 1125982378402201622) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 96217938911371) (lf 9150341744470226436112) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 9150404808059149271080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 107762944606246) (lf 65426781003799) (lf 65426781003799)) (node (lf 3318163) (lf 11945787430) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551422750854) (lf 6715425574329711493144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341791) (lf 7896044233139708969014) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 1062924286098046984) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 1319065) (lf 7379481341585722294300) (lf 1319065) (lf 1319065)) (node (lf 663625) (lf 8855392031758801862734) (lf 663625) (lf 663625)) (node (lf 62129722712109) (lf 675618017350172686) (lf 62129722712109) (lf 62129722712109)) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 900815587817930787) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686289) (lf 9371765731446508404766) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 78073983582222) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217690) (lf 9224173760060007530518) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 82209907356971112272592904) (lf 9150485859658302554128) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639157) (lf 9371864816135868874792) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 13556596769) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 115456640434214) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 7896134288639582126104) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 9372026953419035902006) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 7748371176069194350600) (lf 8523604047) (lf 8523604047)) (lf 3359035)) (node (node (lf 30239724216359) (lf 7527109337371195686940) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486237360290627659) (lf 9298239994716249522262) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2089201) (lf 9002812826777043746830) (lf 2089201) (lf 2089201)) (lf 3285391))) (node (node (node (lf 1155085) (lf 7379382255796850196496) (lf 1155085) (lf 1155085)) (node (lf 102266662445202) (lf 9371846796239801221150) (lf 102266662445202) (lf 102266662445202)) (node (lf 119860996235410) (lf 141297310810134) (lf 119860996235410) (lf 119860996235410)) (node (lf 139105067180221) (lf 16778215450) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29139004497941) (lf 6420169582758764707864) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393267) (lf 9372080988917983051816) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 16778215457) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 129755928952906) (lf 3211543) (lf 3211543))) (node (node (lf 120957017759884) (lf 6420178592157042720796) (lf 120957017759884) (lf 120957017759884)) (node (lf 2105535) (lf 9150566947541339553850) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 82472767504396) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162439)) (node (node (lf 96768365985928) (lf 8043699236229295472668) (lf 96768365985928) (lf 96768365985928)) (node (lf 59928551710733) (lf 1157502079175065608) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 945846087204503572) (lf 2007157) (lf 2007157)) (lf 3342711))) (node (node (node (lf 918820095555379338) (lf 6346391609265000529936) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702859460787) (lf 9298140884738121613342) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771155) (lf 10805493786) (lf 134704738771155) (lf 134704738771155)) (node (lf 1056893) (lf 97867541135396) (lf 1056893) (lf 1056893))) (node (node (lf 1252047979033116695) (lf 6862900447727854010392) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107757) (lf 7600977388355065577518) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 5534653800828964536328) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3490077) (lf 1125997771565744178) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550798358) (lf 7379454319987958022172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521434181) (lf 8855401035659521736776) (lf 178126521434181) (lf 178126521434181)) (node (lf 876579) (lf 7748434228663000907788) (lf 876579) (lf 876579)) (lf 3227987)) (node (node (lf 130303739076749) (lf 9298122869240100470812) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1157507577001721868) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135043461982617780) (lf 882803388063301652) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3539325)))) (node (node (node (node (lf 9597689991) (lf 1134990677302861848) (lf 9597689991) (lf 9597689991)) (node (lf 3288719401) (lf 7822203200455068467230) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 738678859104550926) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827377979451) (lf 10066640918) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7600770206283894702214) (lf 9371720687753653223440) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 104465954169010) (lf 8043618178033072422952) (lf 104465954169010) (lf 104465954169010)) (node (lf 119311441748119) (lf 134151224066086) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 15838576678) (lf 3449251) (lf 3449251))) (node (node (lf 31337759285257) (lf 7822239225953552613400) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341879) (lf 7896107283534492270646) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 6051207670890045292552) (lf 16980353237) (lf 16980353237)) (lf 3408175)) (node (node (lf 417827) (lf 9371729701549977747484) (lf 417827) (lf 417827)) (node (lf 114912455598217) (lf 9372026966613175435342) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 7231862345302922264590) (lf 62129722466349) (lf 62129722466349)) (lf 3228003))) (node (node (node (lf 110511187435657) (lf 1117002666804314147) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 7822257243650597011486) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 17247289364) (lf 16174948497) (lf 16174948497)) (node (lf 139654822838458) (lf 11006148634) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 79724190736521) (lf 9150512881256066826256) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 9298086847040151207976) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 14094180434) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 115460666966066) (lf 3244303) (lf 3244303))) (node (node (lf 1270064576834289691) (lf 7896161310237346398232) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516153) (lf 8043681238323460374586) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 97865662087176) (lf 14967070927) (lf 14967070927)) (lf 3408193)) (node (node (lf 1384489) (lf 8855274910680699322396) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 9372026973210245202010) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 738672804676943892) (lf 17114734767) (lf 17114734767)) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 8043465042451602014224) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834789) (lf 7822347315643144585246) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995624981) (lf 1157522970835828758) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445872513899808129212) (lf 97864454127642) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1243022086335823893) (lf 7526974227183351070744) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1126004373065261234) (lf 8043699245025388494892) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694859) (lf 141299190513714) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408153) (lf 129756465823826) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9372026955618059157562) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 9395453964) (lf 2105567) (lf 2105567)) (lf 3342663)) (node (node (lf 1417261) (lf 8043708243428550230044) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 88519813152776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675407239156768852) (lf 107756703236116) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506553))) (node (node (node (lf 1171471) (lf 7600770206279531741200) (lf 1171471) (lf 1171471)) (node (lf 846777897163571364) (lf 6715398561528040243240) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134704738771141) (lf 141304022384666) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105597) (lf 129753378816036) (lf 2105597) (lf 2105597))) (node (node (lf 100615985504407) (lf 9297870665461944008728) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107357) (lf 7896161322331974303790) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 639585916427550728) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 855771900802154638) (lf 8043537106642709839900) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 116561924391109) (lf 9372026963314640552008) (lf 116561924391109) (lf 116561924391109)) (node (lf 7583899689) (lf 882783596853755918) (lf 7583899689) (lf 7583899689)) (lf 3375445)) (node (node (lf 1062946280693858444) (lf 9298140883638609985564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960629901) (lf 17248124940) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826975031351) (lf 1062960569982205972) (lf 69826975031351) (lf 69826975031351)) (lf 3473791)))) (node (node (node (node (lf 22541666230281) (lf 1116978477548199964) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 6862999530218191224862) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 10805690382) (lf 7583965261) (lf 7583965261)) (node (lf 69827243630683) (lf 111060741341206) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 7600842271574514024582) (lf 7822203192758487072784) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825655833) (lf 7600959370658021179432) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962176150) (lf 11945787425) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3383707) (lf 882803388063301670) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507017) (lf 8043618169236979400728) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325111) (lf 9371864823832450269238) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 7748308125674411048968) (lf 16980353181) (lf 16980353181)) (lf 3195187)) (node (node (lf 1315079681179164706) (lf 6863008536317934354460) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 118760746287240) (lf 9371909876321398472788) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104396091565) (lf 111060204470286) (lf 139104396091565) (lf 139104396091565)) (lf 3178857))) (node (node (node (lf 900803498022609030) (lf 981902372551442467) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1378131176279400482) (lf 9297996769550045495326) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 185823237144659) (lf 97867339808788) (lf 185823237144659) (lf 185823237144659)) (node (lf 114852675792889672658419804) (lf 137447141064730) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7674566190327676371080) (lf 9298113855443775946768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 9371900844932887904296) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 17248911468) (lf 16711885015) (lf 16711885015)) (node (lf 3490065) (lf 137450899849266) (lf 3490065) (lf 3490065))) (node (node (lf 51129237069845) (lf 8855401009271242670104) (lf 51129237069845) (lf 51129237069845)) (node (lf 466993) (lf 9371864826031473524794) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 129751499767816) (lf 17114587351) (lf 17114587351)) (lf 3522881)) (node (node (lf 2751782921) (lf 7600959364060951412764) (lf 2751782921) (lf 2751782921)) (node (lf 119860593524939) (lf 9372063014101892137072) (lf 119860593524939) (lf 119860593524939)) (node (lf 1695919) (lf 945838390622994452) (lf 1695919) (lf 1695919)) (lf 3195253))) (node (node (node (lf 112709673787531) (lf 6420169578360718196752) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661720085) (lf 9298086841542593069086) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 17247289370) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457138711704186634616894) (lf 115456640434202) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1237015) (lf 8043483061248158040088) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 9298122878036193493036) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 1098989370558283850) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522841) (lf 134156257230956) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870927) (lf 7895918118056491204636) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 8855355999663247949896) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 107761535320076) (lf 2105565) (lf 2105565)) (lf 3260747)) (node (node (lf 11068316686594672459788) (lf 7896161312436369653788) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849541) (lf 801729253485199368) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028053) (lf 11945787412) (lf 139104933028053) (lf 139104933028053)) (lf 3244411))) (node (node (node (lf 43433863667727) (lf 6346436645261274316816) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 9150368779262130241576) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 11006910500) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3187075) (lf 7748515306650433257508) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532435) (lf 6862945483724127797272) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 675614712372822024) (lf 6241869853) (lf 6241869853)) (lf 3260709)) (node (node (lf 8191210140627843072142) (lf 7527046286976412385308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5839118409) (lf 8855419052257054507084) (lf 5839118409) (lf 5839118409)) (node (lf 197919609782312) (lf 78073244581902) (lf 197919609782312) (lf 197919609782312)) (lf 3539285)) (node (node (lf 1433647) (lf 9372080982320913285148) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1157540562351046668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 1126034055449444372) (lf 2039929) (lf 2039929)) (lf 1080943082922598416)))) (node (node (node (node (lf 1188972293469110281) (lf 1116979577059827742) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702697) (lf 7379517371482252951582) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 909815644944941070) (lf 7583965201) (lf 7583965201)) (node (lf 13946297033705294348346) (lf 10067296278) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 44531361898509) (lf 7600959357463881646096) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639541) (lf 8855337967672552390696) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 13153894433) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 107760058925094) (lf 3260681) (lf 3260681))) (node (node (lf 972878685320454280) (lf 8855337958876459368472) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292335) (lf 9371900852629469298742) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 9127018504) (lf 6376087583) (lf 6376087583)) (lf 3391797)) (node (node (lf 98967590600869) (lf 7896026204447548293148) (lf 98967590600869) (lf 98967590600869)) (node (lf 50033081294923) (lf 9372081013107238862932) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168812) (lf 137448483930126) (lf 138554573168812) (lf 138554573168812)) (lf 3457387))) (node (node (node (lf 9597722763) (lf 5756068777307456864272) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 7896107270340352737310) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211795902611) (lf 129753177489428) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792886373586534460) (lf 14093533210) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013723795) (lf 9372026932528314974224) (lf 12013723795) (lf 12013723795)) (node (lf 67624193450011) (lf 9371909852132142661672) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 966689) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 134153572876356) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 9372026936926361485336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 9150548933142830039098) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 5534662810227242549260) (lf 778333) (lf 778333)) (lf 3227973)) (node (node (lf 97318121808009) (lf 8855337961075482624028) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593516682) (lf 88520216551438) (lf 119860593516682) (lf 119860593516682)) (node (lf 13577380161132188794928) (lf 7919058964) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3211639))) (node (node (node (lf 112710479126669) (lf 7822122127965194256400) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593222676) (lf 9298113863140357341214) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 2105370) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816703) (lf 137447141720090) (lf 17114816703) (lf 17114816703))) (node (node (lf 47832447049751) (lf 6198817661073102192664) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 7600959373956556062766) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 141301337997394) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375389) (lf 137455329034356) (lf 3375389) (lf 3375389))) (node (node (lf 52228882882575) (lf 9297870667660967264284) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 8855365006862502707272) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 134149814779916) (lf 1777825) (lf 1777825)) (lf 3457357)) (node (node (lf 130304007577765) (lf 9298113862040845713436) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 1157554855733985288) (lf 121509793849485) (lf 121509793849485)) (node (lf 138555110105300) (lf 15838576660) (lf 138555110105300) (lf 138555110105300)) (lf 3416479))) (node (node (node (lf 1216014783430770703) (lf 7600815242275805528080) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424633258023) (lf 7379517376979811090472) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1318950) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 909817292601770020) (lf 3252619) (lf 3252619))) (node (node (lf 7895918115861830975622) (lf 8855193843688383250456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9298010295745849426076) (lf 9371864822732938641460) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369933) (lf 9126969352) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 270361) (lf 8043555121041219354652) (lf 270361) (lf 270361)) (node (lf 21878194254) (lf 9372026965513663807564) (lf 21878194254) (lf 21878194254)) (node (lf 8255266891) (lf 7231799294908138962958) (lf 8255266891) (lf 8255266891)) (lf 3408225)) (node (node (lf 1360121175547961358) (lf 8043537107742221467678) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 52232104534031) (lf 1157559254048997388) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905641107641) (lf 801723200399687702) (lf 136905641107641) (lf 136905641107641)) (lf 756688302966595608))))) (node (node (node (node (node (lf 1204359) (lf 963853888912646168) (lf 1204359) (lf 1204359)) (node (lf 104465417232526) (lf 6862972508620426952734) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439694991) (lf 1157507577135939598) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056315) (lf 90170020102166) (lf 2056315) (lf 2056315))) (node (node (lf 113811198697611) (lf 9297915697060171284496) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107957911) (lf 9371765736944066543656) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907479) (lf 111061479538726) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326211) (lf 13153894438) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 8043618185729653817398) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 1098953083653881864) (lf 16980353243) (lf 16980353243)) (lf 3457325)) (node (node (lf 1319057) (lf 7600842270470639566876) (lf 1319057) (lf 1319057)) (node (lf 729161) (lf 9298113889528636407886) (lf 729161) (lf 729161)) (node (lf 68726792478797) (lf 9529671694) (lf 68726792478797) (lf 68726792478797)) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 1116988373152940067) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686381) (lf 7379535385880762466334) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 1157562552718147598) (lf 16174948557) (lf 16174948557)) (node (lf 139654890217658) (lf 882787998256103446) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 82209907429036952849072140) (lf 7600977371862391160848) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 7822347321140702724136) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 13557309514) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 134148338384934) (lf 3293453) (lf 3293453))) (node (node (lf 1270046982769180699) (lf 8855364980474223640600) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325151) (lf 9372062982216054931510) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 738665113598590984) (lf 6375989279) (lf 6375989279)) (lf 3391803)) (node (node (lf 1324083581899038754) (lf 7600896313666168111132) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1486246156383649867) (lf 9372026971011221946454) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1974479) (lf 801718806916775950) (lf 1974479) (lf 1974479)) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 7600743184681767469072) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266796662930) (lf 7600977379558972555294) (lf 102266796662930) (lf 102266796662930)) (node (lf 119861130453138) (lf 10066599958) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445872513900345131228) (lf 882803388063301658) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610995) (lf 9371765739143089799212) (lf 138001528610995) (lf 138001528610995)) (node (lf 51133398278171) (lf 16778535034) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277079) (lf 134153975529546) (lf 3277079) (lf 3277079))) (node (node (lf 120958896832669) (lf 6641539521041959993372) (lf 120958896832669) (lf 120958896832669)) (node (lf 1548473) (lf 9298140900131284402234) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 6567716507153875517452) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 101166412497032) (lf 9298077833243826683932) (lf 101166412497032) (lf 101166412497032)) (node (lf 44535388872717) (lf 725157614459142152) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867093) (lf 1098968476816801812) (lf 68727597867093) (lf 68727597867093)) (lf 3408249))) (node (node (node (lf 918828891648401546) (lf 6862900443329807499280) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 9371927861033094037534) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785989) (lf 17247944730) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056889) (lf 107763145932836) (lf 1056889) (lf 1056889))) (node (node (lf 87421443301523) (lf 7379409281792660979736) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107741) (lf 7822347324439237607470) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 76974940848136) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3359007) (lf 945863681806843972) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550798350) (lf 7600815248872875294748) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521466949) (lf 9150548940839411433544) (lf 178126521466949) (lf 178126521466949)) (node (lf 23757406242) (lf 675618010907705358) (lf 23757406242) (lf 23757406242)) (lf 3277139)) (node (node (lf 130304812884109) (lf 9371909845535072895004) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 141296639623180) (lf 130306960629957) (lf 130306960629957)) (node (lf 69827109511255) (lf 945853783786012692) (lf 69827109511255) (lf 69827109511255)) (lf 3359103)))) (node (node (node (node (lf 10134560903) (lf 711654505380560924) (lf 10134560903) (lf 10134560903)) (node (lf 3288719377) (lf 7895990176750040891422) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 88520215805966) (lf 5436465225) (lf 5436465225)) (node (lf 68727732002907) (lf 945838390623125526) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 7600842263877932630150) (lf 7379481334988652527632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855785096552530070) (lf 8855274917277769089064) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122609976631447) (lf 141303619682342) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 16375513126) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107210772) (lf 9297978751853001097240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228243487) (lf 8855337975369133785142) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 675614713446580232) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 8855401042256591503444) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 9529769998) (lf 68726792233005) (lf 68726792233005)) (lf 3260771))) (node (node (node (lf 110512261177481) (lf 1117004865827602467) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 8043618172535514284062) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 270356) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 882795691481792538) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015053) (lf 9298086833846011674640) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 9371873823335123632168) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 17248698450) (lf 8120901657) (lf 8120901657)) (node (lf 3408145) (lf 129754318340146) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 8855392002071987912728) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 8855337977568157040698) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 107761266884616) (lf 17114587355) (lf 17114587355)) (lf 3440961)) (node (node (lf 26940786663461) (lf 9150422815860589019164) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455051) (lf 9298276025712291807322) (lf 113813212455051) (lf 113813212455051)) (node (lf 16174932143) (lf 10066509844) (lf 16174932143) (lf 16174932143)) (lf 3506545))) (node (node (node (lf 1207006483456327693) (lf 9297843639466133225488) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 29140480991253) (lf 8043708244528061857822) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 945844442500841494) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872510601273245884) (lf 1125997771565187098) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1243039678521868309) (lf 7600761203478323494936) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 137451705696443) (lf 9371864818334892130348) (lf 137451705696443) (lf 137451705696443)) (node (lf 50033349713947) (lf 909834887673495620) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424537) (lf 134154512400466) (lf 3424537) (lf 3424537))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 9372062984415078187066) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 90169349013516) (lf 1826977) (lf 1826977)) (lf 3162443)) (node (node (lf 33538124849165) (lf 8855364982673246896156) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 9127075848) (lf 114912724082885) (lf 114912724082885)) (node (lf 1675407239156768820) (lf 115454224154644) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539321))) (node (node (node (lf 25840603766799) (lf 7822131135164449013776) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 7379481348182792060968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 90170758316068) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105593) (lf 134151425392676) (lf 2105593) (lf 2105593))) (node (node (lf 118208171548823) (lf 9371657641756916432920) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 8855419035764380090414) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 78074452492296) (lf 6241869909) (lf 6241869909)) (lf 3178789)) (node (node (lf 999887088878010510) (lf 9297915703657241051164) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13691846853) (lf 9372062992111659581512) (lf 13691846853) (lf 13691846853)) (node (lf 8120770601) (lf 909805195020632078) (lf 8120770601) (lf 8120770601)) (lf 3391829)) (node (node (lf 1062952877965025420) (lf 9371927859933582409756) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898132676) (lf 882794047046451212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1684415537923154006) (lf 1098993765584617492) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3506559)))) (node (node (node (node (lf 40133852274697) (lf 819741997224189982) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 7896017198347805163550) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 17248141326) (lf 5436448785) (lf 5436448785)) (node (lf 69827243630651) (lf 115458787917846) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1187857) (lf 7822239221555506102288) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 7822320299542938452008) (lf 8120639543) (lf 8120639543)) (node (lf 118761685926038) (lf 11946696754) (lf 118761685926038) (lf 118761685926038)) (node (lf 3178761) (lf 945853783786012710) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278472) (lf 7600959361861928157208) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325103) (lf 7822347328837284118582) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 675614718815289352) (lf 6376087639) (lf 6376087639)) (lf 3277107)) (node (node (lf 1315079681447600162) (lf 7379517370382741323804) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 118761216090248) (lf 8855419056655101018196) (lf 118761216090248) (lf 118761216090248)) (node (lf 132507057627309) (lf 115458251046926) (lf 132507057627309) (lf 132507057627309)) (lf 3211625))) (node (node (node (lf 900812294115631238) (lf 1144046255204073507) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1378133375302656034) (lf 9371783745845017919518) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 185823505580115) (lf 141300398063636) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792889672658419772) (lf 11945787418) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7674638256168252850316) (lf 9371900831738748370960) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 8855401018067335692328) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 16375513121) (lf 14564384921) (lf 14564384921)) (node (lf 3522833) (lf 111063828348996) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025421) (lf 9298122867041077215256) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 8043708259921224646714) (lf 1056825) (lf 1056825)) (node (lf 14967038111) (lf 134149546344456) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 2751766537) (lf 7822320292945868685340) (lf 2751766537) (lf 2751766537)) (node (lf 981897982156300426) (lf 9372081028500401651824) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114456239) (lf 82471291109396) (lf 17114456239) (lf 17114456239)) (lf 3277173))) (node (node (node (lf 95118293049483) (lf 6862891436130552741904) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524299797) (lf 7896161313535881281566) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 270362) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093889002893577273406) (lf 1126029657402867738) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 30238650343447) (lf 8855139800492854706200) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 9372026947921477763116) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 111061479899210) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162395) (lf 15838658668) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915343) (lf 8043492070646436053020) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 9298077857433082495048) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 111060070252556) (lf 1810593) (lf 1810593)) (lf 3293515)) (node (node (lf 11068532865974057410572) (lf 8043735265026314502172) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130305886871749) (lf 882794046778015752) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028021) (lf 13153894420) (lf 139104933028021) (lf 139104933028021)) (lf 3342715))) (node (node (node (lf 1215997190170869775) (lf 6420223621556246741008) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 31339772796967) (lf 9297942731852075089960) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 17248321572) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195139) (lf 9002893903664964468772) (lf 3195139) (lf 3195139))) (node (node (lf 118209782210711) (lf 7379454317788934766616) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 74768535683080) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 1318945) (lf 7600833263271384809500) (lf 1318945) (lf 1318945)) (node (lf 179226167328840) (lf 9150566957436944203852) (lf 179226167328840) (lf 179226167328840)) (node (lf 197920146653224) (lf 675618011176157198) (lf 197920146653224) (lf 197920146653224)) (lf 3424599)) (node (node (lf 26941189316623) (lf 6715371534432717832222) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1062938032141598732) (lf 1695823) (lf 1695823)) (node (lf 8121147509) (lf 137447141720084) (lf 8121147509) (lf 8121147509)) (lf 1116971880478433296)))) (node (node (node (node (lf 1188989885655154697) (lf 1144001175226703902) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702673) (lf 7600878300367170224158) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 945844441963970574) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140443) (lf 137449020801046) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 26939175854089) (lf 7822320286348798918672) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 9150485872852442087464) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 13154656324) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 1126007667169984550) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 9298059816646293913624) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 8855401025763917086774) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 882780298318921736) (lf 6376054863) (lf 6376054863)) (lf 3424565)) (node (node (lf 11544101029) (lf 8043600157037493141532) (lf 11544101029) (lf 11544101029)) (node (lf 58829174317131) (lf 9298140915524447191126) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957301805228) (lf 7231925395697705566222) (lf 131957301805228) (lf 131957301805228)) (lf 3178861))) (node (node (node (lf 13624254603) (lf 5829855753602429288464) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 8043681222930297585694) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410819158163) (lf 141303619682324) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067245805) (lf 15838576666) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161207443) (lf 9372080975723843518480) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949019) (lf 9298239969427482083368) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 1319030) (lf 16711885001) (lf 16711885001)) (node (lf 3293461) (lf 13154304068) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280076) (lf 9372080980121890029592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 9298122885732774887482) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 78074720927756) (lf 778329) (lf 778329)) (lf 3260741)) (node (node (lf 101716168319113) (lf 9298059818845317169180) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 10805583892) (lf 1679437) (lf 1679437)) (node (lf 16175177937) (lf 137447140966420) (lf 16175177937) (lf 16175177937)) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 8043483056850111528976) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 9298122870339612098590) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 111061479538714) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153061709118423230) (lf 11006165028) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1252030385236410391) (lf 6346391613663047041048) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074909) (lf 7822320302841473335342) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 129753177571436) (lf 138003676356811) (lf 138003676356811)) (node (lf 3391773) (lf 16778215542) (lf 3391773) (lf 3391773))) (node (node (lf 52231030431767) (lf 9371657643955939688476) (lf 52231030431767) (lf 52231030431767)) (node (lf 46734412161093) (lf 7896161336625625464904) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 9396207628) (lf 2105553) (lf 2105553)) (lf 3490125)) (node (node (lf 130304007577741) (lf 9371900838335818137628) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1157559253780561928) (lf 130305886871693) (lf 130305886871693)) (node (lf 138555110105268) (lf 16375513108) (lf 138555110105268) (lf 138555110105268)) (lf 3441021))) (node (node (node (lf 87420906365063) (lf 7822176171160722800656) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633258007) (lf 7822239234749645635624) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054867) (lf 1056806) (lf 6376054867) (lf 6376054867)) (node (lf 3260675) (lf 9002956954059747770404) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551489900690) (lf 7895981166252251250712) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 882780298318872584) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 270353) (lf 9297933718055750565916) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 1630370142566047818) (lf 7453160223793056235534) (lf 1630370142566047818) (lf 1630370142566047818)) (lf 3440993)) (node (node (lf 11142112670088899641358) (lf 9150341752166807830558) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448523) (lf 88520082243596) (lf 14027448523) (lf 14027448523)) (node (lf 140754200461528) (lf 882787994900316182) (lf 140754200461528) (lf 140754200461528)) (lf 783709901133471768))))) (node (node (node (node (node (lf 1204363) (lf 1080947480969109528) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 7379481342685233922078) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 88520215707662) (lf 13893197967) (lf 13893197967)) (node (lf 69827377979499) (lf 7231862349700968775702) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 113811198828687) (lf 6420241635954756255760) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642841239) (lf 7379535391378320605224) (lf 105015642841239) (lf 105015642841239)) (node (lf 7986667543) (lf 115459526115366) (lf 7986667543) (lf 7986667543)) (node (lf 3350935) (lf 13556596774) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 7379517368183718068248) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 8855274924974350483510) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 74774709698568) (lf 14832853149) (lf 14832853149)) (lf 3506477)) (node (node (lf 303139) (lf 7895990175650529263644) (lf 303139) (lf 303139)) (node (lf 598025) (lf 9371900865823608832078) (lf 598025) (lf 598025)) (node (lf 68727060930637) (lf 78073244631054) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))) (node (node (node (lf 110512261111943) (lf 963870381587218467) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653521) (lf 7527109338470707314718) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 17247191060) (lf 16174948553) (lf 16174948553)) (node (lf 1144052860663316666) (lf 909809596020375574) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 82209907429036952849072136) (lf 9371864802941729341456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 7896134297435675148328) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 17248632906) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 107764085456946) (lf 3326221) (lf 3326221))) (node (node (lf 1270064574955225115) (lf 9298086838244058185752) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9371806279240076607646) (lf 9372080996614564446262) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 9127116808) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 1324087979945549858) (lf 7822257242551085383708) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1486246157188956235) (lf 9372081014206750490710) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1974447) (lf 882783600209592334) (lf 1974447) (lf 1974447)) (lf 3408241))) (node (node (node (lf 42333143965709) (lf 7822104113566684741648) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 8043699237328807100446) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 10805755926) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345131196) (lf 945853783786012698) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46732801155093) (lf 6862891440528599253016) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222637234) (lf 8043618180232095678508) (lf 104466222637234) (lf 104466222637234)) (node (lf 67626206978075) (lf 17249026170) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326231) (lf 13556957258) (lf 3326231) (lf 3326231))) (node (node (lf 990895282853224588) (lf 6715326497336932417564) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 9371927876426256826426) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 7231799293808627335180) (lf 1827033) (lf 1827033)) (lf 3260743)) (node (node (lf 101166882300040) (lf 9371864809538799108124) (lf 101166882300040) (lf 101166882300040)) (node (lf 59928551661581) (lf 141296371138568) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 90167872618516) (lf 68727597867061) (lf 68727597867061)) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 7379409277394614468624) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025317) (lf 9372026940224896368670) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 137447141023770) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056881) (lf 111061680865316) (lf 1056881) (lf 1056881))) (node (node (lf 100615582834835) (lf 7600770210677578252312) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107381) (lf 8855364992568851546158) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 7231754255613330292744) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408159) (lf 1126007667170394180) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614550765582) (lf 7822176177757792567324) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 9298122893429356281928) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121098313) (lf 9529622542) (lf 8121098313) (lf 8121098313)) (lf 3293523)) (node (node (lf 846773498580074636) (lf 8855419025868775440412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 9395511308) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827109511223) (lf 97864454127636) (lf 69827109511223) (lf 69827109511223)) (lf 3383707)))) (node (node (node (node (lf 10134610055) (lf 819740897712562204) (lf 10134610055) (lf 10134610055)) (node (lf 3288702993) (lf 8043564129339985739806) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 141296773939214) (lf 7583965263) (lf 7583965263)) (node (lf 68727732002875) (lf 97866601611286) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 7600842271574581174410) (lf 7527055287578597376016) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 104465954168982) (lf 9150422822457658785832) (lf 104465954168982) (lf 104465954168982)) (node (lf 122060287959250) (lf 10805493798) (lf 122060287959250) (lf 122060287959250)) (node (lf 3514795) (lf 966694) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107210760) (lf 9371765728147973521432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 9150485880549023481910) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 82472499068936) (lf 16980353229) (lf 16980353229)) (lf 3506479)) (node (node (lf 29140078370853) (lf 8043591149838238384156) (lf 29140078370853) (lf 29140078370853)) (node (lf 118761216090308) (lf 9150548947436481200212) (lf 118761216090308) (lf 118761216090308)) (node (lf 13429788191944845393964) (lf 97866064740366) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 1117005965339246627) (lf 110512261243017) (lf 110512261243017)) (node (lf 32439284441139) (lf 8855274911780210950174) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1318932) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732084845) (lf 311322) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97316511015049) (lf 7896161305839299887120) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622837) (lf 7896161319033439420456) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 15838576673) (lf 14564384981) (lf 14564384981)) (node (lf 3440913) (lf 134152364916786) (lf 3440913) (lf 3440913))) (node (node (lf 15944730714125) (lf 9298113859841822457880) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 9150485882748046737466) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 111059801817096) (lf 14967070879) (lf 14967070879)) (lf 3473729)) (node (node (lf 22542605918217) (lf 9297996768450533867548) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221707) (lf 9372081016405773746266) (lf 120410282221707) (lf 120410282221707)) (node (lf 2089167) (lf 801723200399654932) (lf 2089167) (lf 2089167)) (lf 3539313))) (node (node (node (lf 1207006484530167821) (lf 5829873768000938803216) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 64324987412517) (lf 8855364983772758523934) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 1157540563022135318) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 1126007667169984538) (lf 2089087) (lf 2089087))) (node (node (lf 1243039680132481045) (lf 7822122132363240767512) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 137451571470514) (lf 7822347323339725979692) (lf 137451571470514) (lf 137451571470514)) (node (lf 67626072694811) (lf 1157559257807093828) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473689) (lf 14093828178) (lf 3473689) (lf 3473689))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 9372080998813587701818) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 9395552268) (lf 1810649) (lf 1810649)) (lf 3195211)) (node (node (lf 59926403915789) (lf 9298086840443081441308) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 10805641224) (lf 130306155323595) (lf 130306155323595)) (node (lf 1675405039931916340) (lf 134148203528212) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3187075))) (node (node (node (lf 43432789811215) (lf 7895918111459421437968) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925874) (lf 7822203205952626606120) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9003002018649834406084) (lf 11006148641) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105585) (lf 11006820388) (lf 2105585) (lf 2105585))) (node (node (lf 118209782161559) (lf 6420223625954293252120) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 6567680476157833232392) (lf 6241869901) (lf 6241869901)) (lf 3195173)) (node (node (lf 999903581619609750) (lf 9371702679952213475356) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14228717765) (lf 9372081006510169096264) (lf 14228717765) (lf 14228717765)) (node (lf 197920146980936) (lf 1062927584632930318) (lf 197920146980936) (lf 197920146980936)) (lf 3424597)) (node (node (lf 1062952877763625100) (lf 9298239962830412316700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 1157532865769537548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1684412239320891446) (lf 115456640434196) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3539327)))) (node (node (node (node (lf 40134926016521) (lf 900806791724818462) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 8043591150937750011934) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 801718807654973454) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 129752439291926) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 9346855575561) (lf 9371765723749927010320) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 7896107275837910876200) (lf 3825639465) (lf 3825639465)) (node (lf 122060287959190) (lf 11946434610) (lf 122060287959190) (lf 122060287959190)) (node (lf 3211529) (lf 945863679390810150) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320454294) (lf 7822320290746845429784) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325087) (lf 9298086854736732602422) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 738665108095582216) (lf 6376087631) (lf 6376087631)) (lf 3309875)) (node (node (lf 99517413531813) (lf 7600878299267658596380) (lf 99517413531813) (lf 99517413531813)) (node (lf 972891882211803272) (lf 9298239993616737894484) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104127393965) (lf 129751902421006) (lf 139104127393965) (lf 139104127393965)) (lf 3309929))) (node (node (node (lf 900812294652502150) (lf 1135043453861691427) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1378133375436873762) (lf 7600959365160463040542) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 185823505596499) (lf 111061479538708) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792889672658288700) (lf 13153894426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674638256168252850312) (lf 9298122862643030704144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 9150548923247225389096) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 16375881844) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 115461874925636) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069837) (lf 9371909843336049639448) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056817) (lf 8043735281518988918842) (lf 1056817) (lf 1056817)) (node (lf 17114587343) (lf 9127772168) (lf 17114587343) (lf 17114587343)) (lf 3178821)) (node (node (lf 3288670217) (lf 7896107269240841109532) (lf 3288670217) (lf 3288670217)) (node (lf 113263389532298) (lf 9372081032898448162936) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654084542638) (lf 213012) (lf 139654084542638) (lf 139654084542638)) (lf 3309941))) (node (node (node (lf 112710479093899) (lf 7379400270195359711248) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 8043735266125826129950) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 1318938) (lf 64327672045589) (lf 64327672045589)) (node (lf 14093889002893308837950) (lf 134148338384922) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 47830836387863) (lf 9297861658262689251352) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 9372080991117006307372) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 1157559258746617938) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244315) (lf 137454792163436) (lf 3244315) (lf 3244315))) (node (node (lf 52231030431771) (lf 8855148809891132719132) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 9371864833728054919240) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 115458116829196) (lf 1777873) (lf 1777873)) (lf 3342667)) (node (node (lf 90673421238059478307602444) (lf 8855392004271011168284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 945844441561317384) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641074869) (lf 13556596756) (lf 136905641074869) (lf 136905641074869)) (lf 3375485))) (node (node (node (lf 1216014782356914191) (lf 6862945479326081286160) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 34638307680295) (lf 9371729708147047514152) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364932) (lf 90170758971428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3219847) (lf 882795694837497892) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145159) (lf 7600815246673852039192) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 9371765743541136310324) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 738665108095533064) (lf 8389369941) (lf 8389369941)) (lf 3326245)) (node (node (lf 270367) (lf 7822194192156302082076) (lf 270367) (lf 270367)) (node (lf 21878128712) (lf 9298140910026889052236) (lf 21878128712) (lf 21878128712)) (node (lf 8255283307) (lf 82472901722126) (lf 8255283307) (lf 8255283307)) (lf 3318163)) (node (node (lf 34637770711055) (lf 7379454321087469649950) (lf 34637770711055) (lf 34637770711055)) (node (lf 6375989323) (lf 1157554856002420748) (lf 6375989323) (lf 6375989323)) (node (lf 8121147449) (lf 82465922433046) (lf 8121147449) (lf 8121147449)) (lf 702645107102547992)))) (node (node (node (node (lf 1188989886728896521) (lf 1080956277062172707) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686383) (lf 8043600158137004769310) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 1062938032275816462) (lf 14027448521) (lf 14027448521)) (node (lf 139105067032763) (lf 7231925400095752077334) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 44531361882121) (lf 7896107262643771342864) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639529) (lf 9298059825442386935848) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 13154394180) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 1062964968028782630) (lf 3326217) (lf 3326217))) (node (node (lf 50029859676187) (lf 9371864807339775852568) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 9150548930943806783542) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 90169080578056) (lf 8523604055) (lf 8523604055)) (lf 3359031)) (node (node (lf 12080971941) (lf 9371765730346996776988) (lf 12080971941) (lf 12080971941)) (node (lf 58829979623499) (lf 9371927891819419615318) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554371571884) (lf 7453286324582622838798) (lf 138554371571884) (lf 138554371571884)) (lf 3244397))) (node (node (node (lf 13624270987) (lf 6198790635077291409424) (lf 13624270987) (lf 13624270987)) (node (lf 102266796671155) (lf 8855337962174994251806) (lf 102266796671155) (lf 102266796671155)) (node (lf 119861130461395) (lf 10805493780) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067245757) (lf 16375513114) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161436819) (lf 5829873772398985314328) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751533025091634) (lf 9372026945722454507560) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564270233) (lf 1056886) (lf 14564270233) (lf 14564270233)) (node (lf 3326229) (lf 137452107808836) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 6198817663272125448220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 9371909862027747311674) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 639588120819515404) (lf 778321) (lf 778321)) (lf 3293509)) (node (node (lf 828759099802157192) (lf 9371846795140289593372) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59928551710789) (lf 1319041) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177905) (lf 11006148628) (lf 16175177905) (lf 16175177905)) (lf 3277175))) (node (node (node (lf 112711552966797) (lf 9371648630159615164432) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025331) (lf 8855419026968287068190) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 141300800765978) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105473) (lf 882795691481808932) (lf 2105473) (lf 2105473))) (node (node (lf 1252047977422454807) (lf 6420178589958019465240) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107765) (lf 8855337970971087274030) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 134151224082548) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 882803391418892338) (lf 3440925) (lf 3440925))) (node (node (lf 86440483642843358226989070) (lf 6715371533333206204444) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1459212463857270853) (lf 8855392028460266979400) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 137448349712396) (lf 1712289) (lf 1712289)) (lf 3162451)) (node (node (lf 103915460010125) (lf 8855401011470265925660) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1157503178955145228) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355885252788) (lf 966676) (lf 136355885252788) (lf 136355885252788)) (lf 3473789))) (node (node (node (lf 96216999387271) (lf 7895963147455695224848) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 7896026211044618059816) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667603) (lf 2105382) (lf 7986667603) (lf 7986667603)) (node (lf 3285391) (lf 945846089620799524) (lf 3285391) (lf 3285391))) (node (node (lf 7896026202252887867526) (lf 7379481339386699038744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341815) (lf 9372080995515052818484) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 909801896485748744) (lf 8389369885) (lf 8389369885)) (lf 3309863)) (node (node (lf 1319071) (lf 9371720694350722990108) (lf 1319071) (lf 1319071)) (node (lf 598085) (lf 9372081008709192351820) (lf 598085) (lf 598085)) (node (lf 1941613) (lf 7748308128972945932302) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 1360121175480778766) (lf 9297915704756752678942) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 114912858300559) (lf 1125988426924900364) (lf 114912858300559) (lf 114912858300559)) (node (lf 140754200461496) (lf 945838390623027222) (lf 140754200461496) (lf 140754200461496)) (lf 819738698689306648))))))
set_option maxRecDepth 524288 in
private def p27345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a43378b23083619b459284ad02f619ac593804301521ab435786b10d121a2c34687030d9a1cbc3bf810f02ba267c02f8ac50b120b8c0ea415d81a619ac3348b270cbe152c1ab834309fe0b942a1833902ba05bc5114fc986f20d8c7e3cf130e853f1614f82a1150a00bc4874fc3842a085c542802d112d3f0616f863a9f771f6c3ec4fb98dea1cfe3bb873e88df130c23d844480b319a43368b250cde2c8c335855d0ab2159c58880590b32176c136c367071d016602c86690cda2c943358b270cde2c8c2b48a8506a2166c1368fb915ed016623786690cde2c8c3368b250ace2c442b48a85017e0904337866b06aa0d442cd8599032e0724013800900b23de2237c6690cde2c8c3368b250ace2c443358fbb0b36166423783671f693efe3e487dc9f6b19ac3348b270cda3ed4592446f8cd219bc591866d164a15a45428351069611bc66bc19704e11b4e34886d288df19a43368b250cd62c9c57b85c719ae15642a9846f199e2c6c2278c3c9f7719a43378b230cda2c942b38b110aba15647dd838e9f7b065c0e04fbb8cde19ac2cc8669164619b4592856716220d9c2ed4fb98b8e32e27dbc3610e6f159439b87cf0f0d3ed658d85c519713ece2ac835706a2045c006811a9f63154c1ab834b02912ea61a583430cee0b2a5bac66f0cda2dd42c38ba89f5f19bc33585988ecb10dc33ec0010eca1e8c33e4f678df21a563e786948e031c047b383788a6f19a429b85609f5b0c5c0b8497d9f5a0b6416a897c9f5b25c417189ae9f57199425085150a853ea62118c2a9f4f0d0c2a581709f4b0bc47d1c18102891f963f287e70fad3e8622084e091bf01c403788de9f3f12dc2394a37883e14ac7cb8a370ac20eac5f7c4b706e1170633784270b812fb65f68bef06b13e762a5854d06b13e6e1b3850907dd3e6633785c09f2f140428183709f2b0eac2054f9391ce01b44804adb8e560ce251bc41f0815281e51b807100de281a51bca3700da2b6a7c1cf8306713e460cb81c89f1f1a443c24a6b950a0c3c5354f8d8fb61c0a7c5c1810a22017c0a34f898fb61db23c0c68f0f02150a7c3c2e31f0b13ec2c681d707961c1c3aec7830eb93e0e3948f818fce1f927bfc3ab09c11b0e3e886c29efb04ac7bdc7630daf1ef436b4f7984420bbc0cb81e69eef060c08c855906b13dd609f825b0dbe1c763e4871c84db065c177826c9ee70bbc1108358822b060c08a4c2b86ce0e5a614cc2918560d627b8c50f0c993dbe64c8c9506b13db663d8c7f06b13dae2bc8dda986330bc61883588233060c08c416b82fe0c5c0b54f599eb21bea7b0c7510ec53bbe3de86aa8caf198428f86568e471f9c3914bd18cc2195a5a7c7db0db91f4e19c87a90f561cba339c6730e991e763de87d28ce719cc3ce858e951f1e242b246c58f461b1230cc5530a960d5c1a184e3017a05ba309c5530a9602fc271460f8cd619a4309860f0c2a18645d74a8d8cde19b45478a870ace2a32309c66b0cd2184c5a3860d169d184e309860716891d263bb87488cef316c33b8cc08ea717a42b683788cef3ce433586690c4a0d0c1aa866f0cee16dc10281f30312188c26182b71ec2154c2a584e1017e19b43a98bd10bea32e478e85dd18ea3bbc12381a503261bb437c4bd180763c3433685590a960d441a18c49051e125c13f8487163d1d4e5f58c311e8e000433fc6790dad19de79c866b0cd2188c2618625056e3d842a9854b09c202fc2ae83f50816329c7b4874f0ea619dc33f87450db20ddc1c38bd100163c0c6188f4717d53da6337866b07520e8c2bc83bd0b3232ca7b0c66b0cd2188c26181890ab2152c26f848f1ed23d84660847f086e1d8433b86fb0e8a06941bc8ba18cde19b45d04f618cde19a40f985b707ea3d846604f698cd619a431184df19591a1e34387009ecf1a1c3a546a98fa21aa27abc3f91ead3d960c48efe8e2b1c5433f8f638cfa0002590c66f0cda15ac2b68b20974315ac2b68ba09ec311fc7afc37b1ebb10dc7adc7451eb31f443b04f578af23c6a3a8c7bd0ea13d561b28f538e6e19cc338c67100013ca60c48f288def1a1c37b4f5187ae0dc27a7c44d1e9b10d47a5c3651e261d7a785c0011e1606527a4c12f0252034436a86b78f9e1ada7a3c12f02513d1600680089e87171c2e282351e833cd421a47678eee1d9a3c6c565086a1e3479fc7a30ec93cf62b286fb0fa21e2279dc3d50b313ce6335866906960d0c16386249e6f10dc11b8f358ece1ddc38b4f338362069a791c18904f6159479182369e6316641de867a9e5f04bc0684f2d9de61c4a119c2330e2619dc37d81a698a309e46284f2b88d2176a794c27b046d3c9e3c685648ddb1f3c37646a18f9e1a8277acef50ea13c961288565046a3c8e3c68f218f461c5233cc7bd0cf13c7e055800b0076023278ec66d0cd609942ee4f1b9dee0ea278cc7770ea919ee1d387510cf63c5e33c80009def3bdc3a84f159df21d3a789c7cf0e6d3c460d48efd9dfa1bea341c5650f1e1a06341868100013c3e05d8f0d801e0022785c6ed0f9e19c2784c12f009d3c1e01d8f0580160022781c03b00113c061bd8eff8e8a3bf633b86758cea000277dc7891df31f443a24ef78cf61e2e3c585649deb1ef43c54ef38fa21bea778c18918fd3bbe0d88c749ddb06240d44231831608c2775c18b04653ba62ae8559071d) (q (ReplayFast.packedGroup 6 0x1a4c57e85c70ee21f3661e80c3028a27c23b8c0e5189219a4337893b02ba0a0c011800915ee1a4e33786690a960d5c1a8834b068609ac11dc23b00b205bc06a8a66850719ac334866f176a154c2a5834b068600ec01e8c0f0cee0b342728c25169618445d5415d989219a4337854b06ae0d0c035817314ce053462d4025817e09ba011c15d0046002c34940238cd219b43378bb30aba0d5c1aa80b7004a008c524415d8cd219bc45d815d0a96002c1a18357001a05cc53380e512760d541028af300da0a0c602415d82ba0d541a881c682bb1dc448f855d02b91dc6334866f11762afc10980e51276004c3368bb3054212b40bd80430016003401c877101521abc34586cd0506043a3b8c6690cde15742ac854b082a10440968b8b08160f5c1c7472182f60444054871f8d9a1f2435746938aba15641aa8351038e0e5448f42838cde19a42ac854b06a20d0c24b828f174a036402c42818d1e1dc2072cfb318a20a04069866f0cd220d43358bb50cda2ecc32f80e51f6a03a407380bb017a299c4f88ba500b212842f482950612319466d8ccb023e04747a18b4b0bf22ea43e682830d221c82140cc5101a6010c33786690aa6152c1ab835506a20d2c1a18009007600f47da8fa713e2299c604828100b203bc5d285210d26047c5d584e50dcb19dc7b646938cd619a43378bb505ca13fc0bc865f06960d0c09e86db0dc61a4c34786e50fc2058c31b83030c0a0b345a542818cd619a43378bb505ca13fc0bc865f0aa6152c1848281027a1b6c37186930d1e1b943f081630c6e146c30284e517550a0618486690cda19bc5d982950cd62ed417284ff0cbe154c2a5834b0686047c08e8bab1696139416386050cee08b431b82810fae1f9c38f4c098cd219bc1ab8fa714ce19ac5da866d176615642a9854b06a20d2c2e185c50b8e2e6457e847304de30240818445047213945a58677023a314a604c6690cde0d5c7d38a670aba152c21c8bab0816047c5c58c0907f2317a628c35706a2156408b4bc18cde19a42ae855306ae0d541a583ef075e00fc1d68bab016a051c7d38b8b117627c4533806f023e30225bec7830da12dee184833896f30b9409f4aa18b8e3f02524c66f0cd229242b38aa0949319bc3348a4916d52d5e5898778964f150c58dc6cd0f921df2346c68d0d612c4e3f386e495f73efc3b74acd82222ccc09f49c78e261eee3e887ba84670624119458d8cde19ac334858d138e2ed2551c0b911752a862b68abe949315a455049c78b162b5a2c6c66f0cd2163248fc66f0cda19a45d98abf0ada2daa453cccb18a232422c6c5870b1a2b52108c6910d6904b648f812d1f5e2c4a096c91f1f5e19a43368b7d0cd62dfc3378b7b06aa0d4456685670ad22d5c55181c9002200b4453812d138e3ec4337866916f6229c20d8faf0cd62dfc566858917820b8c108891f0cbe010c0328b79015200f43568b1b0d121f6431a437586ea3bec2b2491f8cda19a45be866f16f6247c2b48aa2923f19a43368b7d0cde2dec48f856716ad247e5fd8043031a19a43358b7f0cde2dec5938011005a229c0be8217083602a435686890e06247c57d8197159a162417181d6923f19a4593802f123e00b4453866d16fa19ac5bf85c714912c9e5fd86690cda2df43358b7f0aa60d5c1a58b270b8e2bec0cb81450aba0d5c1aa806900ce00ec05b4b2797f6010c0c6866d0cd22df43358b7f0aba15641ab835506a23bd445380b700763ed44e3806709fe0b940cb8afb05363dd40618b269eeb05e47ba4fb586ae154c1a581449deb2fec2a983570696025477a8197028a01a277ac6690ab20d5c1a88afb164e2926334855306ae0d2c52480c3028a271a524c66d0cd22df4256829b0cd62dfc16f866f16f6106c10b817d17f6010c0c6865f0a960d5c1a1825b0e361a2435686cb0e560294086833900d6034c0ac817314912fee7d78355069607b4334866d16fa19bc5bd856716ae15a45518ee9114e3ebc3358b7f0aa60d5c1a58acd0b122fdc0228bfa9dd315741ab8355005a02e25fdc149138d1e1e3c3856497b7159477a83a496f319b43348b7d0cd62dfc1a8834b0b86171c1388afa96671b743ed86ca8f531a343d44b278236247a592c35106962c8e2e1827096371814334866b16fe154c2a5834b06860b342728b330c222de2589c355069607a2096c12d03961624022806917ed2c46005803695ef19b433585dc9323031c0628990958b008c0044a8586aa0d4478281c680b319bc336866916462c9402c85671621288e0cb81e8933f15641ab8351022e3ecc44bc0bb001101662ae8059002205762ac839480bf0d9c23c405980b219a43368b250cde2c8c3358b270aba15641aa83510ad22a1402f8bdb072e07242c48587158a2c4c0cb836715ee178c2e38bdc80bf19a43378b230cda2c942b48a850cd62c9c7e1802f005a243c44b817b0836017c58984fb0b0e057402180a90d5a1a243ac83cb06b63ba20aec6690cde2c8c3358b270b0e01645fb8047133d017e334866f164619b45928569150a00b444b802f121e3f147e180590aba154c02f83f306ce05745118ac5008a267e7d8899e944719a43378b230cda2c942b48a8500b219ac1aa834b03e23ed40cb85e282bb19ac3348b270cda2c9458d85c500b219bc591835506962fdc5fd85890bc62b140cb81f080bf) (ReplayFast.packedGroup 6 0x26611686050cd219bc1a5834305962d2c15e8c5a80a7063404186890fb21c0c33586690cde2ed417284ff0046197c2ae8553032e2b5404d80990b863c7431b863b0afe16345fd83f308d2181433586690cde2ed42a9854b06960d0c1648b4b0c22014a04cc5590aa60d441a5847904de11cc1b680bf01322a1204dc66b0cd219bc5da82e5004615741ab8355016a22ec022820f03a50266335866f004615742a9803f0b360fc2042c0830d1219ac334866f176a19b45d9809d0b86171c57e80990136008c334866f0aba0d541ab80b9117619ac5da84ff02f2020c34486dd013a170c3368bb30b8e2bf404c8b79008e2fec0428b990ab230aa04cc66f0cd202145cc855d06aa0d5c01180b911761d643358bb509fe15642a983510132046c23c893b06b60d9c0968047082a028c1e5409d8cde19a40418689010a2e642ae835506ae008c05c88bb0fb21b743358bb505ca13fc32f855906a218ec2bf809d023624ec0618afd01320e5c1b3812d008e028e2c68bc3032e004c55f40998cd219bc1ab83510ab2046c49d80c315fa15741aa8023017222ec5b5891f0132065c0228ad4813b19a4337855d06aa0d5c01180b9117619ac5da84ff02f2154c5bc804717f60fcc1b3809b96d619a4337855d06aa0d5c01180b9117615641a8811b178e005449d40858cd219bc2ae835506ae008c05c88bb0fb21db436e866b176a0b9427f81790cda2ecc32f85530b8a129431d857f010a2de422f804706b60fcc5fd40858cde19a42ac835706a2031404240998cd219bc2ae835506ae008c05c88bb0ab20d445e18015010b046c49d40838cd619a43378bb505ca05e4011866d176615742ac835706aa1b2c04c8afd010624ec25682a1021e043400880c501722e6445d8013002a2afc5b58085031a065c56a8045072e083c1ad8367025a10547c2408586aa0d440e440838ab20d5c1a88117004619a4336866f176615741ab8355010622ec0af80b8810719a4336866f176602745d2809915fa026c041829f01462afa041c6690cde026457e809d174a1cac0bc866b0cd219bc5da82e50cbe1f1404d83390ef63ecc1a886690cda19bc5d984a10cbe0d2c0418009133e03a413785c30bf1020e334866d0cde2ecc250866b176a13fc0bc80230cbe15742a5808314ce1484186854315e610542088bfb171602141d6840a810719bc334854b06ae03ac02c82ff060e2d2c57980831f59028e1ab83510ab2046c00886690cda19bc5d984a10ef61ab43358bb509fe05e432f802f16d610642a180a70a4201ac7d38a66813b19a4337872b0cd62ed417281790cda2ecc32f80ed01de299c02c829506120ce4334866f01322bf43368bb30ab20d5c1a8811b0136057c45d409b804619bc3348213041e2afc7bc8ad481331cac37386cb0cd619a43378bb505ca05e4011866d1766197c2ae835706aa0a6c349893b013614f425084a9174a2dac62880ed01de299c02c83090672059c03580b51176027433786690ab20d44196821301322afc0b3802f14ce03b408c409d8cd219bc3368bb3013612a45b584a1174a14f4365869312760a6c39586e70cd62ed417281790046197c5f180ed01de299c02c83090672059c109809d157e00bc5e1409b8cd219bc3368bb30d961a4c49d829b0cd62ed42e387c50d5a05e432f855906ae0d442fc86cd0192046c7d981171732004407480090136057c45d8161014602a20b0c0230cde19a420a841917f62dac1b38bc081470044337866906aa0d0c109820d157e2bcc0178b6b0832028c035820482bf00a40158a4881370d5c1a886690cde19b45d986cb0d2624ec2ac86cd022e0a6c3358bb50b8e197c3e285f90e561b9c1728179004615741aa812f01362e9407680ef14ce0164184815f067201ac04c872c81371dec373866b0cd219bc5da84ff02f2008c3368bb30cbe15741ab83550bd201640758a670a42150c0b0806b01361cb605a88ba81d319a4336866f01d22eca366c6690cda19bc5d9866b176a171c1238af7187903a607480e7174a17a402c4693853605e425680c302190a0e0bd84ff01862de211dc17b15990576336866b1e5504f619c810f0e5a03ce3e486cc81cb1cb419c405197ba041c61e4023804619bc334866d1766057402880090176039453380f101e601645d285e918ca324466586771752338415e8b4a81cb19ac334866f176a0d2c0ae802300a200242a98357028a27c417280e5127602ec069866d17660a84256817b0cbe0d541a88343027a1a24365872b021e00440e3828b157e01640db8b7a827b19ac334866f176a0d2c0ae802300a200242a98357028a27c417284ff01ca24ec11d85c3017a05ec021865f0a961b743ec813d0c6e047c302805389c62eaa028c66f0cd619a41ab8355068600ec14182051f4e2bcc533806d1176014c028812d0b421634659423b8cd619a43378bb50cda2ecc2ac855306ae0d441a580bb017a09bc239814515fa2e644c885c71879057601186690cde039449d854b06ae0d441a583431892057414180090d261dc43e6823b04dd1f36337866d0cd619a42ac854b06a20d0c78e82890bb6016406c8ba5087612423b8c66f0cda19ac3348afd0bba19ac334866f176a19b45d985c70aa60d5c1a587cc8d2719a433780e5127631240ae8283004600243358bb50cda2ecc2a983570696))) (q (q (ReplayFast.packedGroup 6 0xbc45e893d08360a8425680a70d621eac3678111018a030c14a8b9b15fe0d9c0cb805082730f5c01e8062823319ac334855d02ba19ac334866d176e008c1ab855d0ab2154c1a580110ace15a45b78ac304b20e3c017802d127a22f40bd82a1095a106c08c80a90e421acc35a86b10f061cd43d587310f0a1b3c0878139028a04b4335866906a20d2c4f980c501862e6c57f836704e2065c03441398cd619a42a5834306ae034c0b98a690cbe154c1a58bdf029205640ad89f3067204e42a141198cd219ac011866d176e159c5b78569158600b445e802f127a15742ac838f04b200441ab85530696010c14d8119029227cc02280c315ae065c57f41198086008c20d866b0cd219b45db893d095a0a840bd812d0cbe044436887830f5a16ec7d889f30232011c56b8b7f032e0d9c57f8b9b0b9230f214dc0230cd219ac3368bb70ad22b0c1aa835103810a56096866b0cd20d5c2a983510696052413889f301862bfa12cc0230cd619a410a8217158600b445e41f18f5a074e3c186b282c3085c20d80a4825b0d2c2a98357028a04b20afc6690cd615740aec55902ba0e545b7415d8cd219ac3368bb70ace008a096c15d0aba15641c786690cd619b45db812d00450576334866b0cda2edc011812d0cd219ac4f9855d0ab20e5433586690cda2edc0ae829f05422b0c017893c82bb00440ae85c30cd619a43368bb70046197c2ac854b02c224f42568569158600b445e82170836074c2fc848f174e07c45bf8367173603140af8c3883e305e427e804701521ad435887350f561e143678543090a043a0e9c0230836085c33586690cda2edc25681790f8e1f2c3e487830d5e1b440548111008e03145bf83671735058633586690cda2edc011802f0ad22b0a0afc66b0cd215642a5847f091e2e9a096c56716dd03a627f8b7901d218ea041c66f0cd6020c0964119804619ac3348589008a27ca076c4ff05ca18ec09d80e98fc2028e3c186e280a7014c4f689b102462572029c053146a047c5a3409f98b6331c15e8c98813b1a4437540518cde19ac09685a10b1a0142042c0230cda19a45a685691521014e090811d14c90146334835506962fdc0f6805110be012c4454051808e01244bf40238cde19a42a983570696008c028814913e1014601186690cde15741ab835506a20d2c1a1805301a6021405c8f77117624ec028812d008e2f0c0838be0810716842c68bf680a319a4336866f17660d541a1834b06a2014c06980851eee24ec2ae8357004602e445d80830cd62ed404e80510b8a171c5cc8afd1f362dac48f80151786011466b8ad480a30274334866f06aa0d0c1a5835100a6034c0428f7700a224ea04ec55d0046020c2a983ef07e215fc334866d0cde2ecc1aa834306960d4402980d3010a3ddc49d82a1095a0d5c05c88bb0cd62ed417284ff02f2197c2ac854b0b86057431d87d90d121dec3e285f909262e94241848517e62f6404f8542810b19a43378011010a2e6462d805301a619bc33485590a960d5c1a8834302de299c08f80a317550216041805301a619ac334866f176a0b9427f866d1766197c2ac85530a960d5c1a883430b8a1294042816f14ce047c5d584e509c2181421686370fba1a2c3b7845d018a0272042c6690cda19bc5d9866b176a014c06982e509fe15641ab8351013a12940bc82a1018a0444599813a8107014c06980230cde19ac334854b06ae0d0c0b78a6701062eac08f851b17ca03b449d80d500b202140618afd01d2188c63540e98cd619a43378bb506960d0c3028611169608e416540858cd219b43378bb3054212b43358bb505ca13fc0bc80230cbe15741ab835502761b7434486cb0ef604442a18011013e2a8a041c05301a619a4337855906ae0d4404e86690cde020c0428b99018a309a041c6690cde0d0c2a5805301a60d5c0b78a670696054408e8b4b01d22e64076893b018a020c30282cc81db014c0698c5081d319a4337805301a60d5c2ac83510147021404ec11712750216334866f0686152c02980d306ae05bc533855901ae2e9421c8492810719ac334866f176a0b9427f8179004619b45d9865f0aba0d5c1aa85c5094a18dc3ec87dd0fc21a24345868f0d961dec3b786e30a86117c5bc83c517f60eac5c58411081a22ec5b580b91dd200ac0088abf12760a7c08840538cd619a43378bb505ca13fc3368bb30cbe0d441a580830d121f6402980850afe2a8431d8b2315f902160118beb010a19a4337802306960d5402981f115aa073c63a40858cd219bc02980830d121f643358bb505ca13fc3368bb30cbe2a8431d8b2515f9014e335866f010a014c2cc4099817e0022029c66f0cd219ac5da866d17660b9404186890fb213fc32f80850afe18ec2e28b990b86014c2ac855300bd0216029808501061a243b6866b0cd219bc5da84ff004619b45d9855d0aa60d541a5809907e60d6c1b38b990b8a129422f80c5127600bc04dc1ed03390266096802306aa0d2c04d809917ed026e011866f0cd20d541a5804b013502660f6858c80a7020c34487d90cd619a43378bb505ca13fc011866d1766197c2ae855316d6014c5cc85c50c7615fc1b783f3025a0d742c68ccf0bc6065c48f4053831a020c34487d90e3619ac334866f176a0b9427f866d1766197c48f805315fa171c14d86370132096204dc1ed15a9) (ReplayFast.packedGroup 6 0x9e01280bf004606a403583b10ab2154c2a5835506a2184c0e081c7092e3c7422284410012009c23c836d053e10ea011ccc1004606a403584930d62027c0d4806b09261ac4011867f06ae0d0c1a8828b0cda02142ae860f0d122a3466385e7095215ac597455d810a0d0c1a8828b0cda15642a5868b092e2c242f2865e86af0d0c1a8802305160094337866d0cd619a41a580bd0d160b1c312809f0bc5008e0d4806b09261ac401280bf06aa0d0c0d4806b040a0ec41ab855d06a20d2c7d382cd048a0a3c3078cc70046020c05b40238b1a19b425480230ace15ac34740238952008c336866b0d6a19dc2b4860b153d1b362fa85ee8d630094335866909be188a355c37b0bde1d1c348c7a30f7d06560c381948d1f27f403688828b4301c4039886e8b1b19b42d04025804a1a3c66040258cd219ac2c6867f0c4a0d0c1a8828b0ab2152c24780248cbf19bc336865e804b19b433485530a96027c2718b3f16762c0c01285e719c119fe1a58343058d19de33686ab1519184e1d8835506a23d140e3460f876215742ac8f45072916362c68cc08b43184c33b8a730ace29b22c6c5590a96123c2c6867f0c1e1684347c47f1959183e1d8835506a2020c0e345a18cda1684358458d8ab2152c247835106860a3c347866d0d9a3c74348860f0b1a32e2348c5590aa611cc336835506a20d2c1a18c89191a1a4461446cd86aa19bc33683510382197c63f860f84fe31222d0c66d0c1e2e842d046b594822b8403688a2846f062c11b46b38fa21d141bb46b18c1e2d942b48a968b1b17d458f40258cd619a42c68025167e182459e46af9de61ce22c6c66b0cd2163459c46138cde19b430946ab8ad22cba349c6e90f061c3a0d4c1a906aa0d0c1a8834b0dc91a4622885f5171d1a3e23f8487189d183e337860e8d171a2c62188a704fa3202254c0230cde19b4254860b151a2d242b68b2c895319bc336866b0951183e55a8ba116c5008e336866900462924307856b16d919de2b4856b15c1186608388f48c272bbc538856d15bd06a60d48c15080e0ec41dd86190c2619da30cc34b06860b34660835506a23db47b7828b013e09ec30c46898cde19b43448b21161a15a45874619876219bc336835506a22c1c58485690ace29e45808a85038e009c30c802d01151a2e453827b04fe312a344c66f0cda2a04541856714f519fe1d8855d0ab2020c1ca46799e7a069a33bca851e1a33041aa834306a20d2c7b6866f0cda15642a58c49092e0a3c13f84870cbf2c7453f8569163d183e336866914922b022f1cb07161215a453c45a18ace2ada2c6cb9d0c162e7a29ec7910ac912a65d88abd0ada2da2012c6170c2200920d4c5530a960d2c1a182cd09ca12a46638ca718b6183c268866f0cd60d541a8834b06863db47788cc103523cc465941a98cda19ac2b287890f1e1f443bb87450df61d540d481a5074e1d4c1de8b75175912a62a9854b09ca0d2c1a182cd03e6331c6538c5b0c1e134433786690b6e3bc41fa8ef71ed1129644788a500e621a2250c06f00e2283a1d8c66f0cd61284659859907620f5465383bd06aa0d441a583431eda3bc462d8677198e13442bd867a894312845f5866f0cd615742a9854b06aa0d441a583430afe07b47b684a5194e0fc41e18c5b0cee331c27284d116ee2dcc2c48aca894b0d541a1835106963db477883b1007e10ec33b83f5075a331c1b6857706fa159477d8376894300f401d84938aba152c24943b18aba152c1d8803d0076124e205843a87633284337866b0aba154c1aa834b17d60ec465383ef0782166465981ed194219bc335855d0ab20e3c1bf8b55159216245a943b1807e10ec1a5855d17d63284337866b0cd215641a183ad076216643118cb3198e0b341e3838f06fe2d445aa861116511216503889a80f7053403d80010cf21aaa21dc66f0cd20d541a182050b6d104e0bc80c5053a04421c9c015041e01143904391850e091418b80f8865b10ac11580b685970e442ab8392853f10747ca429b8846140c2b042958bb2142c32441498302052212cc0bf088903be1728638815f03bc15380ae82bf15142a483f082bb12c4298841f0ac1056e007808882b3150c5ab8166828f05f402384fd027d05160bc82e1008a04fa096c0010cfe049208cc2a1095a150c58d810c815f12d408b4083801a225a017c00b015e06ec01a4025805e046401d866b0cd20d5c2a9834b02be002c0048025028900be2a9855d005e020c1f78119007e057c005866b0cd200247d889f3004b00bc096866b0cd215642a98351069611e45cd80250192031457f893d133e09ba012c66b0cd204b42ac802f0aa611e45cd866d176e0d441a58c3d186a17242268aff004a30e2041c66b0cd20d541a58b7f1f5e07b456b808300963ec44f940518e02069a017c11900d619ac334866d176e008c1ab855d0ab2154c1a58051173612942b3856916de2b0c1ca802d005e004412c88bd127a05f420d80a705421ac43d586cf022203140a2c14513e50146028811900d604b433586690cda2edc011855d0ab2154c2b3856916de2b0c1ca8367004e00b4008825916fe002445e841302fa029c35a87350f0a11cc21d843d174e2ebc2778faa80a30464035866b0cd219b45db802306ae15742ac8553069600ec0a389f302f2159c2b48b6f15860e54016801104b2)) (q (ReplayFast.packedGroup 6 0x8c3ed429b80460a6a0aec02302b91b3e0118a368ac3008c367435980461582168c02306b10b3e167833b05a12d4626183f507752d361de8b4b87ea0eda591cb2314c52d2608f89ae968f1cfc3db4b3f86c62cf67dc8192967706ac0cf4b3986221952599c52706220d5a4a3c95301aa2342462c94701ae2312597cf810ca9280e4e18a47023a2cc2500c94114060484500410982120d5a33cc1890cf12ca60d981a4964b0b641ab40518312121c13f8050954f27e4553806f10fd2c8e5a2811d13d501e635480789643133421a4b1f889a0d8a58ecf271e423baa58dc14b03e6024a51ac60914692c3e01e83d7076d2c362bc8bda8d670fe435945e5888e0d8a1bac5e506e92c260d881a4960f095c0c94b039e8208d2580c6870f312bfe1398247048125fe0d5897e8fd71fac2dd4afd8ef20dea2f6c5f50bd92bde1ee81e695e73ee40ca4aef9f76191a570c6ef1de6069a56bc6690ae92b5677e81a68d670e94359874e959b1a7c3a547eb8f521faa565c03d07ba0eda3e8c37f0fa12b267e383768fa30ddc3e8874295830dfc7db4ab782fa192c324868d01e6029c19981109547000c05a80b3044e00da550c50109c92a4601f8008951b0c840b84a858bea15c2541c0930116087405c4a818176090a146c2a3051929ee241877694f33eec56d4835877e20d2539c27b034d29c613f81a694d311ec533c447088129461a3834d04dd292611081ec94830bbc10c8358911f18ac3128505111d27f62fa857493e709ec77545cd8bea17324f8c4251f3127b61e183bf1ac126c62268dce933f09843b749918976045a4bfc247033d257613d87cd834e06ac3e6493d8d221bf23e6c7cd033d24ee13981a68f7f120c3df491f88fe0de247acf830ca9237e3a883a6917b0aac0e348bb84ca0902455c5c1045208940ce48a784ce067a452c0bf0489228e315862305da1802447c2f30c01222e15485fc8f270ef43c94883817e090a382c3f90e0921be21f847b0e891c16382837690d30dfc1b0485f84fe121c2f74835874e130c221844706c91f9e0d981a68fb7135426d85608fb311a41b847d19e260d823e7cf5306c11f361238eea8d4b1a9402747c98e920de23e3c45108651f1622384348f7f09fc07146a78d4e1d023dec27f1dd91ed636383388f63052c049464f8d22193a1d4cf1507511c2638487c08f0b0ef43c247ab898610da3d1c24f1dd51e7e1be879b888e0dba3cac5ef0ada069a3c9c4c3074d1e461bf83788f1f17bc2f6866106161c6e38d86548c070bcc3014789870e0de23c2c44706e11e0e2fa85ce8eff1c242b2477d87f20e9478a837a8ef70de43bccf5b08651dde08380e10d8a3d8a3bac6810ee31c5c775476f8586090a3b6c62b0c52196c31f83588eb7094477547598a260be40a4475587ce0dc23a9c3f91e011d161b7837d06f11cd612385de8e670e041bc4731889a11446e0472f9cea113c6e2472d836a0642395c7670de91ca617b86008df7113c37d47278f7617ba392c2e903d91c6e3c087ec8d471a8c30947198bea11442e7470d877e0d92384c76708651c161d2837d077a0db2381c6751df20de2380cf61074d1bee7a584328dd70efc1b046e981760912373c4cd086d1b961fc837a8dc716ec3d4864a8c9f17c421b864f098618aa36ec18b1e490e4e20c8392823305ec08c40e982f203a2076c17901d91b6646f8f928827129c209439181760e42077c66301dd1b463328aa08d9f0aac7b9413b82f204ea09fc179027d194e33086528cab198432a46518cc21942050c17d014117e633285f88c6b198c31a4191830e06420c9c187032502a60be80a8814b05f4052411182f60442086c17b0219043e0bd810e8c6f198c31b463b8cc618ea319c6630c6518e633186388b77199c2dd46c78f061ba2000c72700011afe39387188d7b1c9c36346bb8e4e1afa353c7270d4d1a7e393869e8d6b1ddc35e46a58eee1a9234ec7770d3915f63d5857c8d631eac3ad46a38f561c3234bc7ab0e091a3e3e487748d171f243b746898fb61d62342c7db0e4919fe3d187b48cef1e8c36c466f8f461aea336c7bd0f3d19ae3de86a28cd31f443ca465f8fa21a5a32ec7cf0f6119363e787928afb1e6c2be45658f1e15922a1c7850a85192e3bf85428c931df42a146478ef6150a322c7790a850ce639883388c271cbc19c40018d0a00020b1c17702c505960bb8164814f05f40534235831608d20d3c189034d06960c481a482cf05dc0b342958cd60a520b0c17d02c1183e25b8fa88c0719ac7b840b9830a02e2059c185016502de0c280b6816b061405a41438302050a0a0c181028105ce0bf817282df05fc0b7411b8306046a08bc183022d1806335864c8bff19b430145fd8cda18022f1c66d0bfd163633685fc82db05fc0b6417182fe05c22aec6690cb91566335864a8aa719ac324454b8cd6191a254c66b0c890cb60c2832c815f060c05744938a0e3e9221dc2f51f150ec6316862886af0ce42a18f8f0e650d56394833886a30ce439a8732869700ec05580648687062479942c98af615dc761429f8fce1c220d4cef90ddd027e0c4805080b3062c79b40279dfe0dda012c48706f5008e0138f3900460d2c1a182c91982027c02c40238046009405e861280b30d0c1a8828b0cda15642a5868b092e016458185e516110216528806d1155) (ReplayFast.packedGroup 6 0x116e474829d030a05fc08e88710426004c16b81750cc20c146468351067204bc3f781d3015214fc32a40e582fe096c08e88e901ca0a8414cc68f14c1039612d811d02fe06040728301060a283c0a3c5b100a5039612d811d030a05fc43880e5042e116a072c25b023a1c740bf82d70c92156c0ba83510fc60a6450b80e514c22dcc2e185d51ee218dc53140e584b604740bf8299142e23a40c2887102ea1c7416b80e501e60ce40e98cdb1ede297c05183510ee61f8c5d283490aaa162430085c30bb2295c27c8146853305d412d811d0e3a0b5c07280f311d2030c14c8110828f03140a387cf08bd162612d82d7023a19240bf818106920d4c7b88a6301de18dc2e38589142e288c5004cdb802a10645dec11113d704bc054471d82fe199c22dcf6f14bd0a660bf825b023a157c1a982990cce3e6452f429984b605fc08e8ba511d2061443880010ed2005451e801101860b5c2ad81750302157c1a880e506721dcc07980a3021a051c50182991856295a14cc55f0aaa13e409f804307e60d6c66d845a84b723a41a7818502fe05d40c083490aaa0d4c4aa885d06063d6c4f586010b863e2c2ea85d3131e27541698299018e129c5de8c8d12d63dbc4f3821701ca03cc38e811104b600440c681c8991b004c1098c8d02213e2e0c0817f12aa0c0c474855f06a627a47cc89e71f163e4c16a82d312f6263c7ca856912d53e561a4835314453e4e0c0818510ba085c150866502fe25540ba8355053e3e4c036806f131216d44e54f93830207ec2d889889f1f00441ca4f8b83023d6c4f58555069218ac2ac4f5b82fe06044aa830311d20b6434789e905420ec43318181030a21740bf89550c9215340ba855f06a60d042ae80530a4e3e644f3821711e91a3e2ad834f0bfd19262a683410c0a15747ad44898c921a3c2444f85830a05fc4328217145d26b60bf81811462047c4d64a3382fe060451948e3830a05fc432841b082228bc2d48a28918f05fc0c08183118e047c4714f7d82c204bc0864f7793d204745304f71823a13fc53148e982fe06040c188e9023a234a7adc555069218142ac818502fe06042af835300a63d6c5a488991ee2085c7ba4f71830226a42aa83490c0a15645a284ff05ca05fc5168527062219842af83531ee63dc47bacf9916813dc60ba81831226061444c855b069e106c1ab84ad1ee13dce0c189130ab60d3c1508f718bfe2d0a7b7c55f06a63e627b4c0a71ec31a343094f5b82fe060430b860b16452d260bf81810c1228ce5a48a329e870914121831f1e830a8c1474f3988fe1f1a79bcef70e960dda398c5071f451cbe398872e9e67141c5bb467d8cfa10d2015c17902fa05dc427802b12953cc636b8126855b0ab425d811a979306d40d88bc89e5703d429a816e9e4b0abc2eb85fc9e3b088c05c4efd88d611b41ac4efb87aa0ee277bc18900013bd6177826a9de331ac2678f7c883b0ee420e83ba9dd318f4314472d871206d439685731ceb19a4377429583c631d41f4859d052a167a60ac50306de108c60a4bb5862606845da819e9737107452084451736110a6e2c361073a0dda6e0c46106dd3586227843499c32db429583b899b7120421b4ccf839e0642665c1850302018a663c265033d330615b82349973120c02c4cb3801e022a656c38717ad329e0c28183006132861be8032993306140c0806099230fa464e46db84ca178209dc13b02c62c4c36d4c8d81e60392636c1b318d91c5638a823699133c4c3768363018e064a640c0c501862cfa63fc3890bea0d8c625857498eb078c0d0409187020142047c08f00060242635c4cf086d07be283814883d707ac1a381ee98cb0a8c0cf4c5f86fe0dda38fc2a1095a043c24cc71f014d125624c85470929316e036830d02cd086e152821b038d17e615085f897670034081416b817e2ecc122816b062e05c42468c5a976702fc18e8bb302e2316e297844498a7133c21a4c5187ae0db2627c1e103b60b420ecc1d903be0b42625c73f0f2d312620383b6988712cc2c64c3d8d2a007a61cc48108652f061ee81e300c9207e192853902e11fce3f98bc1103d30d61c38107100130a60c581891d05309e29686210ab9309625e84b906dd30562948359181f12c4257836e98130dc41dc836d096e14ac280841f06b12f0e2948bc2980b0f041b04bfb899610d25fbc3bd00992fce0d082ab03392fae0de819e97cb12bc24b4be1877a2f8234fc69f003d2f8e17981a08d3f1a7c3a04be187020d825efc10700412f762fa8b9f0ae92f661bf8362978f137c2224bc389620a6a5e0c013100d2ede1758fa2976b0a945d84bb3863a03d429a81729763088417482d0975f11641b14bad886a1aec3b44bab829a04bc4064ba9829a1fe25d2c35303120d041a783491ed92e862408f5e852b0bcc2c8829506e12e7e3a48796973b038c1bd86bd0e952e6e2578b998a620d625c7c4df07712e2e18b852f02dd17a67798ef906f217a40d34b7f84ca08fa5bdc18904f22b525bcc03b01560d2c0318b7785ea3e8a5bac4b30bfd2dce15985fc96df3e340ea4b6d87aa0eda5b5c2f70b2e15625b2c4c1056a046a5abc22b01712c060d985751602069a080c4c1022d03f607e800502012d5626f83b9000e110a5a9c3e906d929062818509088528de0338063044602da011c02314811db6011876c8fb7)))) (q (q (ReplayFast.packedGroup 6 0x5fc5168c5703020464188830d00a616ac56c41198d1e1fa43328f73014604d40c2889901ca15fc0ba8181027e0d4408c87e3158e01145fc80690b2228640abc4ff0c7504fe0c189130d1e1fa42568665014604d40c2889902fe28b462b80e50afe05d40c0820f041a2b1c56c813f0b2a16ac50c8b3100a613fc31d84150a4e2bba061c2a10725028e0c189130ab6170c051829305421b8c44587e8814703941a485550b86129c5a28553030a22641418ac7008a083c09a8183122605fc5168c570afe156c1a78175014604cc06280c3166e2be42398271144606343f4862b03ae19942568f8d15b616c42d18157061a131457640a38306244c0518569895a0e4e34787e88147061444c8283158e011410781831226315c2ad817f0302157c1c98b2b0146150427e84f90e42280c59b810d802230aa051c1851132060c4898283158e011410785c3026a05fc5168c570ab605d40a2823b0dbe028c00980f3151604345b9814f0fd2199419c44a78ad21fa42e28b370b8e2be40c189130542129c0c2889905062b1c022820f0b8604d462b80e50afe156c1a783490aaa09c423c818d06ce075c595825b0e0d15a62e1855b069e17f2253c5c30ab60d3c59882dd030a226420a8283158e011410785c30ab60d3c1a485550b8e171457c8b3704e211e40c6835b1f0d0a0e2e181851132156c1a78349027e286408c8213151617f43f485c719ae2be208cc13f1432061444c817f145a039408c8b410b2a2cc420a804705061a34052806d00de2b642d68b348507061444c80e5027e286408c8b410b2a2cc4023818312260d3c1a486e105062be413881e317d1046633181851132060c489817f145a315c2ad834f02ea046416ec5fd0fd104fe09a81851132060c48980e5069215542c985970aa62d0459882170836011c27e82dd0dc204fc0628b37094e030c57c44a78aaa156c23981851132060c489834f069209c41378197151618ac51180bf002615a43f48f4301a61c7a16ec1851132106c10b80e50afe1ea42dd413598ae0394197833105c204d416e813105ca2b1c57c8b450b262d0457e81851132106c0c189130ab61c8425384ad166e3c943f44afd958e2be40c288990306244c1a783530022004c7c88a8a94cb18ec20a8aee94c306040c2885d1352315c072820f042e25ec2c989e694bf16445a44689882a011c32386890791031e0638c4093cf05fc0c089e7023a297a51ac54d068215723f4cc570fd22d0a511c34f0ab60d24137888b1149286662b817f03022c8a4f5cf2d034d264e79786b70ce11fb608e898e8fd305fc0c08f768dc7315c0bf8181160a286408f89928ca319742e84649807a0ee2322c407077518de1a983410409184610b85ba8ad305fc516806f00da2cd42d98ad8898b085c20d86e285bf00f41ee83b8853311fc57e41fd83fa18443058a6483fb28d451640e598ae156c1a7818502fe05d40c083490aaa060c32480e503fa048c09088bf109e3dbc4ab866708360a6416f80530c560c142ac865512b61fa47c084f105b23eec3228637095a170c2fe895885bf060407281fd024605fc0908f6f05be255a194cfbb0c710b7e0c0818502fe213c5d2855b069e16c42d785ff1286023c4a7895900e2308460685670ad217a433a4299830203940fe8121024605fc28b894f0a3216bc02941fd830a05fc2af835303fa219416f80e5118e1a3c4d684ad02ea05fc0c081fd129213cc14c84c500a614643c087e10fda19241a485550c5619543288559065217d431b8a32898b157c1a98f9902fe07f414c80e5118e1a3c4d684ad030225242798175098a150c369821105420614432855b0abe3e144d7ccdb0ee7175c7c78a248baf1b4c1088bbc898b03940bf81fd0a2e16bc514429982fe07f42af83530cce0a6216fc41b05333e6451741fd830a0604072811f10aa3dbc4d5841b02fe07f402986610532146c46386490ab60d3c0ba83490aaa19543f6862b0ab228cc2788781095a26b42fe85c30fd23eec3f68175030213c431b878105be129c4c685d7134d07f60c080e5023e07f42d189aa83fb0a64072855b069e16c40fe85ff135907f60c28181023e21544c0806d0836085c333851b118e2e940ba84ad098a1e04322870f162607f462d856901aa2b52262c1810ab606140bf83490abe155427884ed098a26bc4d386010b5e023c60e856708d20e3c4d042998302039408f817f06220c3402985b113010396072855f06a60a647ba45898a4e2ce214cc18301ca244c3478b43095a0a8414c81811352061444c817f145a05d41a48353042e106c2c4845b05ba0b84098813515f22b1c390801314462a2a2c4c1831226061444c817f145a054c0a7830d06121c7c56c8b0509570044009821b1515116e22d841b042e0d5c19c8133026e074c5be8161029a043222dc21708b5046610b84ad05420b9408c845b82ae05540a8833903a62df47be411985ca13fc20d8217095a0a841ab854302a6053c1088161025e046214cc0e502fe060433386611682168c029425b96fa074c2558cda81cb05fc474825b023a0394256829881cb05fc12d811d030a21c416b88e90c92060407289fb0026084c14e845b00a6162452f868f0ad2298238ec29d0426004c19c8c8d03a627aa2c4c18502fe21c40ba85a90b5629340478a0f082212841808bbb1ed1) (q (ReplayFast.packedGroup 6 0x268c2ca859112fa28cc1a887e30c71030e0bf818510ca315c072818101863e14107820d140228142ca8a27082a16ac08c40c380f605fc0c0894909e6061443280a318ae231c150866501ca15fc0ba80c300a604dc08c8415083610445138a2f145216542c885ad140228cc50282e10c720c3c53c411998ae01ec0bf818100a604dc28c894909e6028c46384ad0cca03942bf8175069215543c087e101de04645194137869215543028553169104ce00a8419023b175c2a140c380f605fc0c0894909e6028c62b88c7054212b433280c302fe06044a4818510ca156c0ba855f11c6150c10886d3135d04362bf81750989030e0bf8c5700f6231c05180e50afe14fc28b8a290b5228bc0bf81811292061443282a1095a156c2af86110f5a1ebc12d8772814701ec62b80a3023e05fc090868f1461028e03d8c570d1e05fc0c089ad0246256203dc55b069e01ec2ff87e880f701ec051818101860ccc0bf89550306234c1a78341095a043408e810e821b01ec0518a61143206040c2885d041e25ec0728c571352085c4f38595138613ec198857f0d963eec0868638818f05340aa8b27021d030e0c0818510ba084c4b5834f06a600440e340a382fe060403d89550306234c0c2885d1352315c1a783530186028c0a6806d00de26244e585b5018e0cbc16a82d312f6263c09987e9095a04dc087801100263e444b54137830201ec051817f12aa061442e806d131201bc4e585b51352315c029813702aa0c0c59786c8818f05fc0c08c5700f6028c4aa818510ba01b44c4806f139616d40298661029a26a4181818311a605d40638393095a0a8409e40c7826e060403d817f12aa061442e80a300da262462b8155018626a4181818311a605d4009896b018e1fa433282a106aa3e0432a8146826f060403d817f18ae26a45d28605146a014c30a86828147060c0c0807b11a6061442e80a3002a26e400881358ab6157c1ca40c78306060403d88d301ca156c5b98ee90baa174c4c780c713a9028e1c98181030a01ec42e80a302fe25540c188d3069e0d0438f811d81a60354147899c8187028c0c0807b18ae05fc0c2885d1432030c27d84f714062754086811d0c4e04d40a28137014d05160c1818111a6061442e8ba5002a26e43e7813f86ce334209bc10d030201ec4d48a1905b2198c0bf89550606060c46980e50afe156c1a781750d5a074c7dd83390c6a0a842e182dc826b01ec0c0817f12aa061442e806f139601b44c48c57023a014c08680a3135203942bf85ad0b121fac4f3411d830205fc03d8955030a217409a89cb023a01b42da8988823b01ec0c08a19018613dc4ea817f18ae13ec50189a905b2198c05189550606060c469818510ba05d408e4135830201ec50c80c309ee27540bf8c5709f6280c4d482d90cc6028c4aa83030306234c0c2885d02ea01bc08ec68f0fd20a84309868d014e004400a860f1371030e50c80c3021b18142a6834102fe060462b8a1900f626a4305855d00a5030e0c0807b13520b64331817f12aa0c0c0c188d301ca15fc0ba86390fc6030c1a840a3830201ec4d4818510ba315c20d841113ce16944e540a18b52014a03dcc5701ca15fc5d2818502fe028c474811d10e204d409b810d06560aec180868f0fd212b409f8a191ee203bc3ee87df0fc603cc34681450222175c087812f082201ec050414598ae028c08e817f030a21c44748135026e04341808a0f05fe051450f413f98ae028c474811d026a04dc086868f0fd212b40bf8181060a014c1808a0f05fe287c0c2887105ae03942bf8175027e279c20d81531402165c523804709fa075c3d681d30eba1e0405283c907f616d452641d7830a05fc43881d5883618420a9c41b008a075438381d3015205160088013043627ea09fc17f030a21c40c085910b26291c034804717d104de0c2817f18ae028c08e887101ca0604333866313ce298c2c88593148e01a40238bb8826b06140bf8c5701460474438820d042e283c4f385ab030a05fc62b80a3023a21c410b89e701ca06041078a010b26286431381fd1989043662b80a311d215a462b80a311d2030c0864133869215542ea81198c56154a086c18502fe315c051811d10e20b5c474855b02ea06042af861306a22b6c19c86970d621ea43f18b4f16fa096c51e81190e3a04d409b835709fa04cc27c8a030222043452b413798ae028c08e817f030a21c416b80e50afe14ec2dd89e7026e286431c81fd0b5216ac2508a4c826f06140bf8c570146047443882d711d203942bf81810b2616445008a47008a075c0a28c81079504d60ba80a305ae2b6c08c86130f521a340c2817f18ae047443880e50afe06040528045008e280450185950c22279a08cc18502fe315c051811d10e20b5c072857f0302105420d8a0313ce1654500804516dd028e62b80e5030a05fc0ba8181030628b44898899026a3dcc34787e90cca12b408c8ee9146a014c188845b1682028c2d28b34814705d462b817f145a061444c818312261a3c3f48665095a3dcc09a818101ca04647748a3500a60c4422d8b410a4e028c2bf841100de04dc1078ac70b26286427f87810fc218ea09bc61306ae1a3409b80a48233060c489868f0fd212b43328f73026a061444c817f145a315c0ba81191682085c20d845b02a6053c18683090e3e2b6425586e28233) (ReplayFast.packedGroup 6 0x14ec50a80d5120914ee06d80d911c114662208519088913be2778d71049a368a28cc50108f1145e28284a889e3102c295853104b107960f281dd05a113be12782571ad113a605f824089cf0adc44144c78dea064a262c5010a120ee2253c1b1094d12b600087690dcd12ae13980e4894f09fc0d3893d0d99128601e83fd07a20eda23bc7490ece11d61bd83f50f560eea22dc37f06c63f1c48f441586fe0fee564836287b70dfc0a243cb89be2e3c5cd83ba879311dc2a7847487371d2439f8dc487271abc1b143758af6366a1abc39f0cf90ce6265857b0f190cce0d8837f167d0cc61c081af167d0cbe1ed8358865700f426f8b8f05be0f6c45143118a8e138a184c3b707760ef42618f4c8607130c1de83b885ff198459942dd83162c7216ac17d09890aee0c587648543062c000428398120eda136c1870d01085e029876c81d30b9407440a5842e029212dc2a518c907161ea8ce081db198c07641c3838a0d340e1421b807a2f02077c4ff01dd084e18e8f2a842312e4792420d897a2dca0fec42b16ad07c605f844082030ad408041d78632309a0e9c50f16d505561bf81538bd215d20a3c3bd076d0516226813f923e04f623f8778826f0e241b141338562045a08ec4210169046617b850b0ab10436234836e81cb02ec12040a5883602940f88610818f13a42a284e6818711443c640a7890e0de2051c219040902860f1819c80f70f341b6841f076d014e0bf818118ae030c029807b0142048c09080a70146145c2d7894e814f181451a40a398ae01ec0508121024605fc0c080a30186014c18085b11285028e0bf818118ae028c03d80a10242060c09188bf095a1994072855b0abe043408c8a0105aa029c27884ef09da031c4ad40a78fc615fc0bf81750302150c31c80a712b504660c0818502fe213c0ba81190a86105420d894d0b2a255a08cc17f03020472086c0a318ae01ec050812102fe060c0c08123117e0a840c2884f0cca03940ba81191402043408ec4f109de256c2cb894c821b315c0c0817f00f602840918175014619940908185109e060c45f82a10232280425680e50afe04344ad8593098a255a08cc2d5041e0d42086c0a318ae01ec050812102fe060c0c08123117e0a842568185109e1994072857f02ea0b6431c83510fc2085c107878112ae280420a85951299030e0518c5700f60284090817f0306060409188bf054212b40c2884f0cca03942bf81750c2e146418280c312b613c416c86390fc21f8c3c08351082a106c107894d12ae165450040c3814201ec0518c57024205fc0c0812301ca156c2af80c309de13b4063c94d12a216444ab856704da252a061c0e518ae01ec05081210246029c18285190c2e028c0bf8183030222fc256866502ea1c6a053c181030a05fc4278415083625342c889568143028c332807b18ae03942bf818502fe05d40c088c7095a0a8405085c31dd2029c08f84f310ca28d402985190186005420c8133021a1e04198820f0fc218ec50085931465030e03d817f0302315c07280a11dd2029c08f8a3500a614640c2886509e6170c05188c7095a19942bf8ba502ea030c20a86890f020e6c1cf87cb06ea17e2061c07b18ae029c08f817f144a060407280a11dd228d4029851909e6028c463857f0ab6157c51380c3018e0d6c1c7410d82fe06144328175145e3e1420d811c818f05fc0c08c5701ca0284774807b014e047c51a8053030a219427985c30146231c15084ad069e0d241a98341018e28ac1b38cd109a22d24666859705be28040228bec818f0314088845f1f121b2a061c17f030a21945d280130d02030a053c0e501423ba462b807b118e2e940c2818110aa029c00a89a1018e13bc27684c713461f3c09f89a6818f01ec62b817f030225245d2818510aa231c0538681002a004c072851b014615fc061c797095a19940ba84c50ae5029e0bf818118ae03940508ee9146a014c03d89490a36061442a85c30146231c15084ad0cca15fc0ba80c3018e26ac0538331041e25c42ca85931346299451940a7830205d4463818510aa05fc4a4851b018e26ac18880a7082a046452f89a2818f085c20d80a68187315c07280a11dd201ec2638cc48143315c03d80c70186047c0c084ef134613b44d380a11356028c0c0855b0aaa159c23c83671341031e0c2818100f6315c061811f10aa02844d5851b0146231c2568665021a0392050c185030201ec62b80c3023e215428d80a3118e0a84256866501ca15fc0bf8175027a02844b080c70a86192c3c082110d621f840a38971041e05144d18591026e28cc4be860906ae014c18685ab1301051e09e81810afe0d3c1a4859314661b4466b898c828b06140c088550ab6157c107804901520f2c008801506b60e5c4d04137827a15fc0c085950b2225f431c8a32818f01ec62b80c3023e06040c288550146231c150866501ca05fc20a8411134626942ca89710b52083c0298311026e0462050c0e518ae01ec08f813d030a060442a851b0146231c15084ad0cca05fc0ba80c7082a10444d189a50b2228cc0a286090141051608f8181030a21540ba88c70a3604f4063841513461644519859512fa004c109857f023218e40a787dd01e6043a09ec18109e213bc51985911345031e0098213014f031c2a18211014d04660c2818110aa15fc0ba8541082a))) (q (q (ReplayFast.packedGroup 6 0xdfc6e245d58baa1baa591c4591b912c7659e836092b306244ac4b05880e0c2231dc1890c750b5633382d4952330541b840e98cc603a241ac5791069062e0c589599dfe2562523c1a1148e0672545c2e9058d275631e86229313062c4ea477587ea0eca25fc00b15210e7e0c5877485bf1da43a08988826704cc25f88e3031604cc16f8a8b073e113c22d8e3095170b7c2278a8b0266116c728439f9dee0e7a563c63d0b3d2a2e56382de8f1b1d243c642df826636da0a3c00705bd04ce0a384bf15161a3c09980bb1c2613346b084bf0ed23bdc7054133897e051c3478c291516113c58280bb0266384a582c1331d512a2e25f81470d1e113c58280bb14ae2a2a582c4bf028e1a3c2278c29151700045454147828e113c57ec18b06fe3d4c1b14299945e0fd42278298958f113c0038ac68577041407e41479bbe11fc0a382bb1bad2be63a3874b1e422bd6343895c942f09ec0c58f2305ba2a3c7798a1695c311fc57041479b92062c1bf8007028d1c7623f818b0e3925563b48741089a262225fc6111b6e182425f844f12a92bce1238f2e938f17842ed82470be63bac4e385ee95db16942cc4ae18b5210cc3b087691de61afc50b89f28f9b09e43e64adb82f22b6a50bc247045e285a56dc17b019916a623f85a91e512b6651783f5089e105206ec17702f603722fec37d0bf92b2623f8432958f28bc1fa841495171d043b4800713110aee26682ba94cb2c4c0b345ad8aee16b2531c27d1971298615e8f468a833bdc2a0495592aa375a1cfc44f0ed21d0429e8d61073e0d92249c55116f10b7e16f83dd03c6124c63a4a5f844e02da52bc1891c1529361328c74944718f45114a318bba2fac5184a47848e06ac1194a238bc217742628a22947b111c5004a359ef63d1a517c44f076e0eec1de84c3145d28ce31e85e0946312e42ff4a2f9e963582514c4e100a51fb651487ec918f231c7754a2d9cf215ec7404a2b9d8215ec7684a2983161a02513c2c91dad1c560c58714944b001c0f180a1005a01923b6c2470eda177a511c4b908e1280e13e8a028d1f1a3c6e947ef829a1fbc7b1498f829a263c7b14a1f9bce02ec6da47358be61cd23f7c6c501c502765e88167013a1fba50cce1301763aa208cc5df0232177250bcb3b034d28560c58f3d04f20b744bf81a6942717842ed8a11855e2dd2507c1890d0528162bc8ec89407380413c8e309403091c2f049fb8c5a1b6a4f3c7970add275613c8f108e231c444e5c65d0f0518ee227863a93733a2405e8e0a935f06247aa477584f21dd238ac2790e290bae1758140935b094416e45d787c6175a4d5c107019d26a61c48bde934b0d643ed8467087d268e0da87ac933b14d404546158c2a0d92353c3c7025e1a9c1b249938af2375a4c7c6770255263624187098e121b324c4c365060610d2380c5790e0126061c38107036600821f6c54f0aae0fb45bc497d88a210d2380c3bf0e0125ee1fc8f1a87530fe41d486e492e336b405e8dd892d7386405e8ecc8ccb384405e8eb68ae3199c332857092c31204373495b82f205ec065495986fe17f24aac4cd12a30dfc3834949817a385a4a2ceff0bf91c062668701089a2c824a1c44d08b2376249ec1ab16f51f2e0a687ca8d4f1a9c0274905820a2412489ceab0176385237cc72103621be437687ac920b0df401b490381763842474c18704ae264a471ce35017637e246fc3c71ea9231e35b8710828f051c79b4899844a3e62369c6d30fc5222e2288c388cfb0dfc33e4871878e21a2432c24f049a377242ec44d17b112fe240800706fe12fc5a8870690ab1aa403b46ab8bea121c13e86aa8fdb1c5c11a4697800e1a5c1dd47eb890e09f45ce47e995c21eb20ccc1c703311f2e24380e28f5f061c34147ad849a064a3d5c1af15c2064a3c6c3bd16960dda3bcc37f0e961d043b9c377169a21a2370c4df077a1b82356c3f50d591db62f9857487630ec42e847658362064a23bc47f04f6069c23b86fe8e4306c4390475d8156018239bc1ab14e51c8613c81a68e3f091c0c9471d800e000423ac74b0ed211d2383c4811eba17f2371c1b1160d1b861dd83f50fa11b7e1c6836a898f09b426346d18e562c1a365c381175d1abe37b8b068cfb113c1b144ad890212b2099c4cd0cf900d60998034822b04540184697800a001c35745b58d2e16d458346b187020fea357c0ab0c4e14bc0454627800a001c31346ad83e63c7a34bc387036a2f7a347c0bb1b591a2678988688cab11342278ddc8c970fd41fd463b9ea604da313c0ab1e3e022c190c32102dd185646f873a8863133400087690861051e1fa81470f9d1846227860986fe0d8c7e385fc8b170dfc3768f130c9a0644434858b0ae517f62408378897f001c7af837b09861d0c1dc8f13077a21a208ac115022e12fc01a45f980c201942888fa289230b447ce855b0921175e1f583588bab15e439b45d3968e173a2e3c2af0bf90dd61ba8d928b8b12bc23c45b58d3a1bd22d8cd930af2365a17fc17705fd16b6317861a8b5706542c7866d0de116a679a84328b272bcc1b244938926019a2b4c9c70d990f4618982d0865f0f44197412396ee0192090c569024625140908a168247048c3f64569931a2be408f8a1285db187c17685528acf0eec20e8b988a8715142a384788a831d041b1453f95ea284406b89028a77) (ReplayFast.packedGroup 6 0x1fc28c402f94ae06240c38e5d0102349c0dd802f007236340b9821d06fe0fea08ec1891852061c72e851309d237241308247114a295c05f85630262096422084c31716111c2308161023a0db405c83bd079a349c74389ab074e1d4435c411d83120e2c693811d020e1ffc06d87f882c32e943ed82cc826306240c38e5d185237241328e8d048e11ec425813106fa0de43a189cb1d1d04c60c48187026239720a0c009051d04c605c8c351a4d04760c4837d07160de469388170e85037613285de819706240c38e5d0012144c6148ba51036220a05cc1bb01ba00e2040c1070712200203fc47b00fb0dfc7e440099852144c05f800900fa0a1c08b407d8a2630a405f8009096a04c419f82fd0312061c72e84e9114a09942e38319062a3a3408b811b01a62ecc0418e8f019612342fa88251072149c03e806b02ce1a4c0ff407d8312363403680730fea20bc210811d007a102a004cc290a2604c419f8189030e397405f8ba50012295c143839101ce2cf40078e8f0972349c0e38e8d0bea1a9c1c380b7085220aa004c33b031230a428980bf02c2372403e80091a4e3c1c6a7808100fe050405c41619852144c098833b031202fc6e4807d0012349c7838d4f028201fc4064131817e0c5c34240b98312061c72e8c290a2602fc5d280d501ae203c40882f516ea3a3c74685f51025002619d80090312353c6c68513185238bc0b58141175500260c48d8d030e39746148513017e2e9405c8131001238bc0b5803d029a3a1c0b082f501963a320b0c14d0312144c6148563114a205416280d91d2213441d44131831236340c38e5d1852144c5d28b3d1d1a38bc0b5814d019706246148513017e3a3c25c85fc817306246c68513185238bc0b58ba880fb0cfc19d8189030e39746148513017e004408381c70ff601f43f880b91b1a025c6a780a1198e3a2c2a58e8d101618bc74882c50cb6223c12140b98ff601f43f88017100206240db81b9067e0cec17e8c79030e397463e8513185201ac04080430142331c745854b0b823a3440587f30c623d840b040818676144c61481891a9e01fc0f787f680ff06240978e2e80fb06dc0dc8011067e0bf46148513017e208c03e8f03017207f4403407d80d602540c48c79030e397463e8c29174a2cf4746807d00fe02043fc87fd100614941c381f9003a1c3c14f869b0d8e0d543378165026209540654823865a02dc403c807085215ac40048178d6e26aa1fdc817104601cc1fd4117896a045a425cc290a2602fc5d28189088e11645938e849037067c5d881a08d8309645a484af0a62125a353c8090fea004c410454b8a96180426a850b169112e62ff8b75097211022fec5f51035179e2858622896b12d425d84408a270624744451181aa179a286cc29174a2cea17cc51305f23e8a18ec371071d0a360cb85e0842700f4272416d863a03fc0b6418f968a05260b7817101eb003c07f40f18bb609ba075c2390519039e00680f8815f08742db405b807a002202bc22303cd015626681268057015465480af188a0034286844701ce016c0758c2d089e326c1b7837106fa00ac288800900ae050a02dc055195202bc622850d088e039c0bd817902ea30b42278c9b06de0dc41c680f1063a03d402d88d1085e234c297829a80b714440a1805b042503c60bd817902fa05dc45f883d0a22016c21d802d0292067446e88db11c2063c63740e782f605e40be8177026603c40738c9b117e20f41b8851100b6050a286c055195232ec6168adb0d6e1d7c56442f584ca2ce2109c17b02fa05dc41e8f451e0e00f462a8171194614bc266884a81bb088c0ce40af80aa32a41398c2d01ba1b0436286b70e8e2b6c223844f193617f41b7405584e602bc649850d042601546228c2d049a31bc0cf8c790356037436286fd034d015610980af192630b41268c6f017a0034004850d04a232d45f581a1033e05ec0bc817d02ee31543538055109e00a445f405585ea01540a046a7839602f40ba831d01ea313c0ec8441166232bc5f384470d4e326a109c273015e084c649450d815e324c1398247042730b40bd8179118e032a0a4c2f1029102be616850d048e256c35c86d702f605e40bb8c55024e130c12c8b49042602bc45f8b4f85e22d02286c17902ee220c15b8c55024a1b5435b8b4f176e141c2864b4f985a02fc5a88213169d2d4661680bf02f605e40bb88bf015e2d3e220844715b526a635b8ada83df05240f7850d8a1a2d22233c467088520761bf8f3682cb0c340b243d183660e1c02842a385460f42296c451175a3cba280c63d1dd21894296850109c11e563dd8ef31df211fc13d8795123d14fe3f381b31ece26a229dc53b0a7d179e40a881b0bce20725a5c0bf088a17145a4c0bf08850ab615680fc968f22947a08882862314041888472936326c474b8e9908a2372a4d8cb47136237325a3c459089e3a825a2c0bb02dd2d0e7cc85b68d0b0c7412242bf8d0a0afa59fc2d3167d2d062868fa2967f0a5c1aa4827868e3e8a40cc805104e035440c4b3d800a099459dc24116732ed41214b378d2a06bc6448020966b00145938440966712f42c645538bc2176c25e82af0bfd0bde2ce859905ee142c2a94b3188d21102013c387004d2c9e593836e8a6f107429b83ba96572f0c1e9815d07752c9e1b88bc308852c8e5918e8c8dd7)) (q (ReplayFast.packedGroup 6 0x3272044c54d0abe102c1a080a3014a0214003855b06a6125c5a3844503ae01040f18b42810b06140bf80850112056c2d981fe811331ec0448085001618e66238bcf07a232f2044c085030a05fc04485b3011517de0bf8181130a01b44a744a586fa0ca61bb80010e9502162a6855f08160d0405180a5069e06140bf818106920d4c0c18ca51eda304c1fc869b065221ac422808503c6018c65883bd0af21acc3be83a506fa11ec06b874f188e3bcc07e8273034e06ac00c8039179d02161fc818502fe07d40fb834906a607b45f48085094a0f0464e836d06fa3cda042c57f0302061442c8bbf0ab615341a7817f02ea0d042cb8595115a16dc17284ff0aba17fc65e8605010a18e42fb8a7886531a6c1fc854d02fe06041a483530682060c36c806d129e1c0c0f68be90afe011c52285970b2a294c2db8329149d1c0e1fc81850302060c0f1806319620ef42bc86b30efa0e941be80150e9e2f3c7798033007200340d58c4701b2069a34dc3f9030a05fc0c0818312022244504869b03c6018c65883bd0af21acc3be837d002a035c5e78c470d4f0034019469b830a22440c089850a9a0d241a9834103da2fa42bf804715c6165c2ca8ae90b6e2b9c194c2e509fe07542ae87a70c0a0ca209ac0bd02690e5e2a683490aaa0d0434d41c9985e315c7a48be8826b15341a48555068202ec34d40a586920d4c0f481e70d4e02945a98135030a06040318003069e0d4c0c18187838200c2052cc9d0d4e0d4c1a481e7008607a40e5855b030a06042af818300c6000c01d81870c6e15fc2ad854d069e06142af835303920e5c1bf840b01fe302c5e2872d036a029443c46c787f20dda35cc54d0aaa13940b246b586920d4c57b81e88d4f03741a4835303d232440f3469b858e28a2349c459023900260048ad4804f002401345d58012175219cc00906711a1600487ee8d07002446f4681801225ea33dc009158119d60048f0a8ce300244a24431801210c2256c009095919b6004870281870024061435780120d5a318c0090d0517f600487528bc7002478d45cf80122c322e3c0090efd1706004867a8b0f002453d456580122f6a2b1c0090eed14f600486748a270024338451180123c5a286c0091ec51256004853c890b0024793442180121e1a1fdc0090f150f2600485648563002454740018012000212ac0091e0104b6004812c842300247ab420d869e0d4c0e08ca683ff06140bf8cb283fb00244c741f9870206da0f7c1b518d906e600c884681ff06140bf80fe836f00243e7407f89be01fa0c4c4470239061e1c7803282cb014c1a48341059904c60048680823b00247aa40ff940e03fc446807310cd03fe0c2817f090903761de80ca819f130c15b8052819700241bf87ce81730d241a0807f858e014a004c189030e30a472e80cb00120974152819e8013032c139818900123a3c067807f088e11fc21987610ec63be43dd866d06f217bc1be85f306da037405c8e8c81bb0ef40c481871cba30a42b182650bba068431685970396163c745407f819e0624747836f06fa032c1398189030e397403f8009185211fc1bc87471e7e1a4479c85ef1d1a17cc06e40cf8012062474281330196061c72e8c29174a0bd40c48e8f0bc604c2065c18900fe002461480cb0be606dc7468451023a091c0b287b70d6a1cfc3b380cf0866222c082847b14ae02ec07f800d1a4e1b2c7428c250b8d04760658189030e397408e82b3033d04760c481871cba067c0d081b7019608340c48009085a30a45d2823f048203945d8813314ae0b147428e2f09023a4408e836f099e0c4441941b78312032c0c38e5d001230a45d28265167a2dfc12080e5056e001c52b8cc7034238bc24082b317620c5c18a82c51d22133c7788f5f029a0fd40498d8c82e708840e341658312061c72e8c29048e09942e78e8c82c30c64166413180fe00240c48e85089e10b474683c90bea20c208bcef90f21032e0c481871cba045c614825d17d6349c0cf82b11d1e01fc004842d08fe03940658a56823b0024216836f023a0db208bc1891d1e01fc00481171d1a11442fa88310262091c0a0c7830f6e1d9c79c4131905206240c38e5d18522e94072823f1036295c4c883170632144440441178312061c72e8e8f001210b46148ba504ca2dfc06e80e51036264452b8317092a045a08ec4af0a1211ca08bc00909062062065c495020e201205cc07f00121144384407f8312372201bcc250bfd00be1c38575173e0de2004cc290a2606240c38e5d0012097412d84e8801306240c38e5d1852144c05f80091d1a0994286400980fe111c0048189030e39742898c29174a170c065824704c208447b68dc91d1e17d43c187b30f6e19a435a80cf005e3a142328037105615d42b78367035620b40ce8c4f0e523a2c2c38836806f04140c481871cba0df405c8d27002a00643fa8227104100be0658247031230a40c38e5d1b9201fc223802f1d1e1e0c3db86b5019e041439f800904c23db41b1813706fa349c00681bb006d020636687c106fe1f2203fc189030e39746148513017e2e945a481f1152211ec25c8e8506fe0de43a18f1306c60374591402f801206240c38e5d1852144c05f814109d209941308e8d1eda372408b811d1d0a1164017807f03e100be0c48e8d1b923a1422c8c290a2602fc2a1802f096e) (ReplayFast.packedGroup 6 0x15ec2e04187992a04d41a7834906a60d046628c57057a1c547b64155836205520b1c6f70929056e026866b0a2101260248976827700043a041358062311a085c3f504a903e6240847481731a5428940a3899e1cb204fc44703e1026e0d78192808f1d3c0d24031806232940188047013600ec0bf81350306000c07d847b0bfa304a023c04717d1026e0238031010a32645f440478136011c007820d02fe060c0188135008e003c07c827301360d3c1a4835306823db45e78c71035e0022023cc13013e026c0188085008e034c1a7818502fe05d40c0834906a60d040c18205037e2efc7b68bcf18e206bc04b888110a220fc430887510e613cc170811f0a3608240fb813b02c6042c3da409f81360d3c0c28353030600340c3409b8062021405c817f030604d40d0804700a608e407c800f182600c4042817f030606840238053017208e407e847b0bfa3292018c047069e06140c0834906a6027c0188003001a0ee40e3815b014604e477d809a8147156c2af8395069e0d4c0e38341040a028c1d680dd190606cc5ea415b8ab600c42af800d013e000c023834107720eec1ca834f06a6071c1fa83bd040a056c77d80a3081607bc1d6c17f030227dc4b18a99075a047c603440b8fa22f521d6c18502fe29b44fb806d10f1056e04f8c130172011c0298341069200c400182cd0abe0eec2d786230aaa0ee435a8c9907e6156c006839506de228c2ec80e504e611a40ad809f006200343bb840a806302e405d809f02fe060c07d80f904e600c423d8c1302b71e2c63d40f794da21d400a88ee8063011c07b83b307ea02e40bf8183017603e413980fb08f6156c2a681850abe1a6c018837d091e0e3c5a4846902b60ddc6478c8b0e8e1a4436640f7808e02e40bf8183017603ec2ad854d0abe03dc34d848f071e0d9c5a440f7817202ec0c1817f01f603e4139847b013e03dc198878b0c710cc61c38bca81ff29d4555807313fd03de07b83ad008e0d0405c817f030602ec07d8353013e08142ad854d091e304c5a4860f01fd03de44b80b8813f06140bf80f6808f06140bf8047013e03de0078728813f011c05c80bb06920d0427884df059a091463d809f001a03dc198409f982613c405c80bb18f61e1c02384df06820d24166824504e6027c3c5c18502fe060c098866d04aa1bfc77681a700e601c45e780191079027e63d8787017213c402384df01760d041a482cd048a09cc04f47878172011c278817f0176060c23d80fb001a31ec198c3410692137c166888303e2111c123818503022f3c62b833102722fa4617877f9e5e146635b8512866307c422382470ab632741988c7104ca1462278c4f119561dde23f8cbc8e9f04c437f40478a9a155402384e08e1f3cfc24244f189861cb46554047994a021405c80bb09860d3c0c2817f0692157c1a9834103063db43bb84f1040a304c1fc804707461c3c3a7847b1df23bcc07e80fb06ee09cc00681a7179e005c00c8844808f06140c083bd008e01a45f4477786820d3c1a480b906a63db405d817f0306003c07d80f908f610e4139809f179e19b41be838106de32723b8c2b711491d8e77c82b08e672f141bc873306fa0dbc60c40b9817232523a9c18503020374031472d8a7610da2fbcf470dae144203fc349068201fa0ebc1d7190902e61a7822d02fe0d040c180b908f617da05cc0b9014619b2394c03f080e022a30cc1310ee116ce04280688173186405e80b9030605fc2d980e68173156c2af839501711c3e1fc86e50e133c541d145b3845a16ca381c3d506d902e630c822d069e05fc1a08183051603f405c843906dd102e60e8bd7190e156c2a6834f030a05fc0c0855f06a632b41ca81c7036621e44fb809700de2fc4549813908151a9e0d784c68d3706140c186a68c730e1c5e24619845a156c2a6834f02fe0d040c1848f0bef0a2c07e45b3869e0d04145453b80021da21cfc1310e2d027e0c28183006200cc0d5837d013d0e5e0d580388097334c61b86931999011e0c2817f072e011c1cf804b10c601cc443439f830a05fc0c0885300e6213a023c17f03020124037804712810e5e1cb80470bed0e5e0c281811112012c42c428982fe060c0ff890711ca036c48c41ff83fe2c2c06b8a1a83ff036406a8a3a832f12042438cd88113300c0448bc4814b121c12a40898ac63002042c085014a31ea042c089010a001c001834f02fe0d040c1828b01f102966238089069e0d04144855b0a9a125c05280850112001c001855b069e06140bf855f06a6060c0cb819f0356071c019837d071e14ec1cb8b3103fe014466f8251187d07fe0288cc8832f000c0c28183048e065c018839f0ab6157c1ca818317a630cc1c381b30c3107260e48247073d072649e819e8113021400180070112060c0c281c9006207fc019837d035616cc6268c8700a233622d9c1c9010a060c00181850112001c0ff803306fa19c462341ff8ab615340bf8183091e03ea0e4c1c918f5075e1fc8c0c8393021404480070006156c2a6817f0306123c07d863881130294042808904e631ec001818302fe001c1a78341051e03ec23d8185197a056c0188cc7179e32dc1c385f51601022604280070006156c2a6817f030603e41208245092e022412382b703e2111401d8447098607220adc34f030a0d4c0c181ab038e328404f40a386fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec71e46cf8a7610ca360c4cd014714ec21a407b8d6a04cc75c848101463b5c03d84ad1d8505961b38b7880f7001c03d81648147120405146b5888e385c71e80bd01763b2c75686b51d86133421a87611daa1e5474546b98efe356235ace17017a3b2c05d8ead0e3a3b5234dc2510e2227ca341c1d706ce13741dc416583ae13740b2420586760d1c10246538bea2b5c15845c18af613442e04645959a008231cc5cd0c0e17b231bc47b14ce0d8a307c57b1db5182e2bc83bf0cf517661c481b51639175e3a4873f0ee5173e1fc85ce8b67197421045a189be110a0b7c32502dd157e28f855e8a4f0b94330817905fa23d204ec52700e602722b3c2c50c560c7c12240678006019a2b2c46506e1126613d87e8866f17842ed82670bfd009601288ba866b2adc19a833702231264088415785ca055a29cc523081a1e0228ac17909fe2bbc07740af845602ba147c28b15020a3a087c0d50526043a208c177082201bc29c4489885e145424445398a4a05620b7c53902dd1586211817e8abf17ac329455d8aba157c47c80db11e1157e06a80d714fd15764fc88db01b227d22adc2e7062a05d22aacb6d1df6060c381454d87ae06fa29bc763123d0a6e234829a8a37107c0bf44f39a1606c468644f183620dfc69444d7836233e2248c37f1a4111e615e8d3888ab09e413d8db488a71d8c1bb443d877a15921e5c381166d05c60ca8fb906c505b60b68170875b1cbc7398e7d08b2370a1d2cea71d7e0af471b439792863adc2288dd486d7195475d40a9802e02a21acc12f0759012e07d81030976012a1a9c52f0a6a09621a7c46905a10d2626585e285930b245028a2685a30b442204341800e001404643318942135c0bf42f5836631fa012c02505e90cbe0128b3c85a3009459342a7804a14da151c0250acd0a6e0128b34851300941514283804a206a109c0251655083e01285d6841b00944d241ef804a0f2a0f2c025065d076601281e483af009477e41d1804a07620e2c025189d07060128bb0837f00941414023804a008a0cbc0250fb50616012829a82bb00940ae4183804a1b3a0c0c0250ac105fe012835882eb0094168414f8f7e2c6c3de4139807e191209ac05d1e3903c60ed82290339022601f81c480ff3c4c2104053899a1702025c2a7023500c61fc83a4804b009401886b88093251c4cd4031997a04d462b80490302061409c802506920d0424381310cda0df4166805309861c0c0258031004a3312018c0250aaa0d242ac81310062054461d40318a9a0d04012855d0ab600c424b8181025e17dc4f2860b13c5012e5ff815117e9009662b8cbd0ab600c42a68497004a012c03f8135030a0d3c0bf834906a60d040cb813104aa1bfc1fa808f03e61ef47b6407f978e02fc03f404b809206040c280250272012c2ad80310a9a125c09a8089029a06140bf848704aa168431b8a0c811304d4012855b0062153424b8c21090e14f4286800104aa19b477c8f3f07ea0df40428c1d0866111c23a8003026a121c0c2818300661cca042cbc709be001c1dd4025809202240a783bd07d202140128c1b183e033e2bc8630804b00043ab802519aa33741fc857907490096067853d0d8600043a581350f96009413f81d6819f04d46318c5d18c2301c24385790ef9021601d80851931022609a808918c631742438255026214f41fc86ff1df206fc603404b97fa308461f812f00950226024817501e211a45f48cb7010a00c409a850d0cde14f477c85110dae04c437f80f1088e06140c181c1090e029c01281bf06fa075c067827f14e21b941cb8088838330fc4748f2f18ee091c0d041bf826a06140bf8183014e00941be83f5011e07cc3de8331001600ca0bac0f1088e04d40cb850d1e7e10cc65540f18ab600c42a6849701e210fc09a81970a7a3be43a2804881e3156c018854d092e15540248fa1000a157c1b78395194e0d3c2ff808509c207c41a9817507e203c40d081c081e30d3c1a4826f0c7a03c20c4c7c506d5061e001803282eb10f41b840dd888e30e2024c04901ba32720b2c10b077505462bb83c8809704d42868677009501260248c9c829f06140c085b2809301240a781350062156c1a7855f068205441c7828f06fe0a220a8c031069e0d241a983410921053e0b2803100fe137c36083b2824b0fd4000874b18bd042624082548093012462b40cf826a30dc60d812f0097053409280cf075901260c48165010a01245638085026a144c35080010eae05fc0ba818103062efc6528c2f19620f0409786830af225cc4a6804d1196114c22a83a5041e07440a8814f08220422024c085031201241e08cb70d2630ba024c55b0aaa11e40c28181186e334c025812f08b2012442d4165993a061c2a6855517d205941098752831306140c085b317d1061e0c38043041a07bc6528c9d07820624261820d194a32741e081bf198906260c48b4883df32946628cab099607ba106c20d091f00fc624420d98ae083409a834906820b346098053098607f2205c3811e6d07be64e8cc503de2fa2106c2b700a608342a685550426130c09a834f06920d4c1a084e5007e315c5f48c13075a04bc61843ad829a3cc4288420d99960adc029854d0aaa139428886d7056e014c2618135069e0d241a98341076e101c62b8c3117d2304c097814d024d07be65283c1037f) (q (ReplayFast.packedGroup 6 0x2e9a25dc63d0b46166a24bc38d06de12ec01942638a52125c2a784e484bf097c1318174831f14bc0c7474d89be0eca39dc3d517de1c0a378c4cf146a314a370cb5307d231d40f180a107160e3418e802d169e01a235ec37f0cf61e341e4421b96a60fa45124147807a02840a38ac504351aee3a086f70e723bcc0d38aff032514fe13c853e8d6710a41b646af8dc22e3a190c08b0642023234cc007069d1a0e48780db11d916ce2d98db48caf2a545528373155d0c162f583048c6f1064323461f926224ac2f5890a8c2b26644e985eb13b916ce23f8db2831737a46f78de7031636d227ec4e3076513ee0be817910b513d627a84fb09ee13e44e244fb89ea270427f8b7089eb13d427d84fd13b5115622a8dae892316cc1c084908b6734840d98e5e89af135c67b45ab86fe339a28fc51d0a3e2ab215ac4c1056a17fa2c7ca6b06160c1c53b4519868205220dcc5190372227228cc0170026245a252c8b510da211c44a830f01aa02721cbca8711e6005443b436b872e0dac76644399b8637b41278de4860b0c2c32b41858cc20c145978b3e82bf061426e815e876b21a47e3879086cb095c3c181b10d5e1ee21a6cf2f0ba21aec3dc42a9879a05fa106cb331b8216320f5cb0f18a23d4420f868283af11a42214089811200fc0eb83ff16d905c601f81ee82df11940bf41258b661e0a032c4d10bc5018e0318f3300c904860f183e3158d013e30f8125009e34b423481210bc1013e30f804f0bc20494090c5db05ce0abc1358a1103e1013e0928d1f009e187c26f8d2f09b610e4231820d02422b1c212859a824b187c15b84df1a5e346c26d84c3024a34b40b7844708c633ec00085f70e8233943868d3303c6083c563416f856e178436d82470fda34aa092c46906e20dbc2ed84bd0309048669984470e1a1cfc3bb83c8809f06340e5804f0c5a18f469981eb024234b423487d907ae0b441de8cfb1a5e02fc3bb8d2b049a16aa027c18d009e07ac0928d2d08d217842ed82d1055e02fc77a404f831a05c4177816f03ce0d341128ef50b3202fc0278d2d08d22cc41ef84430bb612cc0cb404f831a05c4177816f03ce08942cc83bd069a3bd405f824719f6072c0ca86f50e7e0d9422385a11a5e013c68d417199f6072c2f085dd088e11a469683b5055213a4695824d06fe05c21dac5dd076a02fc25c43b599f6072c695824d0ce905be0c6816f03b23bd416281e98cb618920b7c2470396097c69581950de63c8466082af0bb611a46968447048e065437a873f06ca0ef42cc84631dd216f40cb404f8396339409783c1009e19ac378873b032a28f41b241218396063431e863f03d20d3419f8cfb076a34bc26f86b50c9202f405f843b1a3634ac77a82c7049a18ac0b78120876b18f4699862d0eee0efc2c785ab0f42091c126873f1a561c3405f8883088e187c2214125839634cc09284c309be34bc3bb83bf074e18543a684470dda28040ca41259a6618a43118319151602fc5a486b5088e34bc1df811c81bf0dfc05cc6370f2101de1ff83b68057129464d837f0a7a3be41bb80b9179a00ac65183b517ce1e0465483f507f2304478f8c7903e63c1c05e80bf188a2624649402b876a2f9c2528c9b02f605f40bb802b188a1acc5e68381003a1a6477780df07ea101c03b8c1081bf05ec2528c9b02fa0e0400e865f0e7200f45f083b6805700ac23d80de805702e45e6802b094a326c0928781195205e40bb808518aa330c28c8c930ee204b205cc4a5193605ec0be838101711ace3c08ca9076a2f9c05e86a9807a3d121dac4a5193605e40be81770d523044359847b18aa143428982550cee1a841fa8127009a130c1de83c1194600fc1da40df82f605dc06f46b398aa1e2c22387a71926129464d817902fa1acc35e8ca28f4f1e0465487b703e11e2e3d38c2c8d671e04654817902fa14642898cc30d422fdc5aa46a982f205f40bb8c550a1a14f428986770d521a840938077009a130c1fa83f9077a0ecc651451982f205dc15e812c894b12945f387b702f205f41b883bd02b512963db84a50a321e2a252c7b7094a0dba28cc6b318de14641fa83f918223c7c0f98c790f7b06c402346b38a321edc3c08ca906de0dc47a8837d077a0fa46518caf0af21acc6088f07017a02fc6228c93142a31e23dbcc2d088e1e9e4d485128a332f340bd81790f4e111c616851901991ed605e82d08f4f0dbc1be817b02fa02e605c801c8f031e04616478b9ea2328a3c0c7a70f02326c336850d06fa19bc3c5405582f205dc02a44ab848e12aa3d3c47f1975153601e854c8f37003c781478b8f362b6a1a4c57b07f20d223c0cc2d0a321e023c3c24701c9037e29e86c301bd1e062278ada8d7b0f040ad40e38d9a038c35e87c28efb34bc3bbc5791a651dce29484e488a70dfc22945cf877e173a3b1c37f123d0be603482f90b3d1d4e05f8024865b2b2c1ee81e30436101c196859c8e8b0dfc336441587f2105221ec3f9087a0dc2043c52f0e8a138c063803f010e140c1db47458a5e2a32399c09710aa14f2397c14b08f6040a144c2e705111ad601e81ee86270c4c0d0819f054a070203dce8b00f63b4c3978ecb0d6a111c76a827f13191cbe03d8ed30d6a3a2c6ed80bf1d5a09e4394c39f0eb51c7600087410e230dfc5d7407b888e01ec76584691d7202fc57e8eac80f7) (ReplayFast.packedGroup 6 0x78c135406d8b5e011631e85db14660abc2ff85570a9e154c2cc80430c4a27540ec80450756040408683ee808b28cc31e85db055e010c2cc8a110bfe153c2a3862513aa154c21d84c309360ad41de82470afe170c302804500da0cfc0ed82190442088c545803903e208e40c784e101fa023c79d83af01520b8c06a809d03ba08ec06280d91afe28bc6bd423b8372344c7a68d1083bb077453e85eb1565077628f80c5060a17ac478409d8c2a08ec0ee858f12ca21444af893f1182005404e423b932a17ac4df41dd8ad6255c4e689ef02ee1494075c40d05c1035606a823112d2277c2b589b681ab2abc5ae856b171902a624d810f0092157406a876b015203aa06ac0d50c3d03ae1498dc3036a3402036c045146618f42ed82af0086166450885ff0c4a27542a981d90876130c15b82b5077a0bbc123857f0c0a05d41448317058a03f41b7821f010a01b40878049031603ac3968d63025e3792075c0eb1c8d062e13e89c681d7298c6dc86fb1c8901b60988717046a383a022ca330c7a176c15780430b3228442ff854f0a8e18944ea855308760ad41de82ef00da01140ba8289062e03f470d4045848e0cfc0ed822104462a2c01c81f10472063c27080fd1e760112036c63d0c4a27540698b8b0bb628cc15785ff0a8e153c2a98a11056a16641de804303160cfc0ee81db0432088411180eb007201240478247151607c42708f3b00da08ea0c5c63d0c4a27540698b8b0aae28cc02182ef0bb60abc0ba8289058a01241b781d9043e062c0428135016a030425f418b8c7a189451985db055e156c4ea8b8b011e010c1778175058a0a2410f8085031601b60368d3f025e361a182cabb15862ab455f896f093a198c207851481ab295406a8b1885fb124400c84f080db0364062806c85c3127406d425f89ee18ca06dc66309ee036a10fc54f0aae0fba0ecc2ef03c60764162826a81b7191c7dd863280df05f424f863680470c8c0114043946618f42ed82af008617fa036c0db00de292c0368ae480df01bc0388a0a81b722a4252889281b31b64422883d00e62102024c049118a036c06c88be80b313dc22f8afb0c65010e25d8a330c7a18941738043085a166c2ed82af098212cc02c823d0b7e0a240ba831701fa030202cc63d0bb612cc25e84c10936151c56384bb13aa140c2618625056e010c216859b077a28cc123857f0b86181402c82390db60b140a48bb70202138412f80fd07ba0f541d782070452087c115803905c20b8c5178dfd0bee351a171cdab1b62176467942e1861e012427d876b01520a4a11dc23b1a0d0a4e4a88dd4847737a42ec8dc682cf135c0da8dbe80b318f42ed8ac70976275451986250086170c25984bd0a8e140c26182e7056e10b42cd82af048e15fc302836f176e09ac0ce81ab0b4a08a41448175038e138418b8bb307ba01640b38dfb1b5e17dc6a24167885a08d458187130e2e3bcc3b384371c1616cc539844f1c49016625984bd0982126c08780e902ce0164581894704631dac05441679d6210dc3b08ef91de629c43b18e9281d310b40c58a630e0e0dfc6f140459a2a38242ec8e24808718f402184bb0c49010e519863d0bb6166c022847b158e1094157857f0c0a1dc42818621176e010c0f88239047a0b14074818f01fa040470a85ff021f126c25e830e8203140c2958f7e81d32d942608101176614bc0bf4043958e28cc31e85db0b361dc42818bb70c420b9c15b804508f6109415782470afe170c302826b0476151c24d84c1097a30942df85a50b4e05d4144831701fa06740d581c705c2137c22083ef0c4e010c1878e0b021e059c4848997162e2c5406280e882cf35dc0d386fd1e4208c41fc8e20821f0bf422a835102ee1484149810f04f638841fc8d78821f389c1fc8d82813b059c364810f11b2230c2f5809c82cf14847c08b130abe059c039898a85270bf429389cf13a223344ba89850cc60c1414982e304123e0a293c527124e24a407787e50609149e0628293170a2e1c5728acf0412149a1a8c35111ce253c0628a4a86a30d441b9894a86a30d4452d80c511d50d4628e866301de14543eb840d1f02157c521430f861e036c06c88e711ca22fc17f88ea861f2314187852101ae1a0c4838909121a198419bc40d0a290c3e50e8a1b14420bfe28e840d0cc61452170c5030986138406083dd097e0b842438db31a9217dc6ff42e19b5238a40fe8e52847718f419b40458c7a176c51982af0bfe18f42cd8a33008a0b9c0bcc5a30c490116519863d0bb6166c3b8863d0bb612cc25e84c109362b1c281859b14660abc2bf85c30c0a12ec3128bb7008a05d42d282890ab60c5c11d8b9117262b445758b5d1256274c5c08b1914aa0b9410484ff02f108ee3b585890152278c4f289b711a225e44c389c91336254c171820902f3103414982fe815305e40628919126e24d449186610c6614e43f04045840e08a410f822b09f61dac0548b6715a624d455c88b713c60a7400c804505c2031411d40a98cc618cc3ee87df0fc61a2c346845d015223444bc8969130e05ec171829d06a20c3c4f240a9818a246447e884911f2011420c80a889f72e4427d8b9315a22abc575892b13a6198c171829d061e29e40774771855e2754774831905ce16fc0ba476b89f213dc4f1458988ba0a063b582811f021f843198a5d0b12))) (q (q (ReplayFast.packedGroup 6 0x77623d8bc683b30fe419441d58af635520dcc0bf0a960bcc3b7419588fe0f243b38c6a831f11fc22886ce831711fc23a40e78e8220d2049c00f012500a601480e682c318840b04181854a0aac274417d87ba123a0bdc285048105de20e83b907b205fa026c671025e1124225866d06521434289842f0cee1a842fb8127009a0ae42084167800e3d446288b0f098a12dc0acc40502fd055e201817e82932c1c39587c681df09ec07741358362040608087ac823f1b444be41118af20f0c029410f898604e2080c26d0de903fe266897c81ef240c75340f384f606c4077c9eb0f4503b60e7867481d7143433789aa808b132c02240e989a605fa06dc44700260daa06cc3870366035e334815281ab086410e85f8818b05fc23883df016b16f42cc40a9836a064a011c49d0045022e2808012809f013c27440198116006204ec03d03d5022e0698a0280bf12dc02f407389ba0cc2037c50505d901b63c08ca880b31b343c185f5150a17342f68575082e13dc18584a306f6108429186070e3500b6214802d14bd015e1c381b30c8a1e22027c00d001e07c40b582ac809304cc75a40458e1e10da021c22702e900560458409002900e63e985ba804713b424440199bee09ec7004017862a08141634015880205fa009c0130b4a28cc0218013044a18f42ed82af05de05d40228289062e005c00a842b056a3ef40ec8f1d162202d200bc63d0aa50056021801314660bbc31e85db055e08940ba80450632275426182b7004615fc2e186050032023c2ff82b514223ef42a7849b0aba00e407e80170cae07645db823b00b203dc00a8049154e03fc03880eb10f101266b28d3b0bee35d200aca9310f6005447b40458c7a07a2011c323062a189200cc043002616541b48a3305de18f42ed82af044a05d42bf85c30c0a196c31289d5056e0b1426185ff056a28442a7849b01fa2edc27a8019037201140878023050208c4074845c803306ac31e85db002628cc02182ef055e08940ba865b056a00e42ff854f13aa2844312859506d207645db80fd09860b1415b857f0c0a012400384b9003234546798d111a26016422786148093010c51982ef0c7a176c1578013044a05d432d86250bfe153c4ea854703560ad401c8595076e013c27040198356176c15a8039011e043c00c8cf1031633ba00cc1ab007203640fe81ff00320dfc68e40458366382a00cc01903fd008e5db8048802f05dc0be8860802718f42cc8a3300860bbc2ed82af0afe170c30285ff056a28442a985570a8e126c022802300da005c04e83dd0876015c0098f7900dd01666848ce3025e33ca009c43b002601640bd80190ad601cc06a80a90a3a103406d80c5117102a64e680a9171103160bd851d01b627bc57884f9018a01c419a40d593be2e8c054c4130da603ba039c8b113ae2e5c5c68b830832198c039405981aa106402c88cf125a24bc49589210cce01ce28e851480b310640be856b127224cc0768924802710ec00980d5122e247448c891b122a05f40794057844604d405a8175001600fc1928092802705ec21d805700260c9440f828b0a31004e0098b5f113a2d745ac8b6115ba28e433384ff00b1004e27c80c5002622845b18b6916b62b7c51f866300b30c3406b84108027199c009888d1136219c207830d00e6227c0bd851d01ae0562009c215053a004c503841b0221015e42b89bb136626dc4de80f31369005e0368a330c7a176c1578043008a008c2ff849b0a8e154c50882b50b320bbc2bf85c30c0a07c436d843b00b20c643108239047a07640c0814900ae00e40378167002e02a44648857137626cc4db89bd136a05ec079c41b01db1474170401781fa005c00c80ed009213ca076c019018a15ac0768b8d1a4a11fc69140ed8ad606c45ca8a59023e346200bc08f01aa036400b8ceb036233a202cc63d0b32010c519843b0db6176c508822d00da0abc02280230bfe126c2a3854f0aa60ad41de82ef0396091c2bf85c30c0a18a410f83dd1e76079c7bc8057040e00e402c806f02ce03b424880f3025e16ac00c801701a903ce5e480f301aa233446888cf0832147417088d681e700640ca85ab0d4a1bd2076c0a91192215c4dd89b3136e26f44da8983134205ec14e86670836147427b8301164902a6076866302ae02a40c7884281db24740628b6081531f743ef80f30f52075448d8b5f0026104a037c23b00de21e454f8a9715362a4c27f810080df01bc0ee84190cc6055c28a87df0f52075455a851d155101be43f887b05fe221202cc039015201bc076887906fe0162037c16704be0314037425f837234742c98d16815300e411d80a904d618d412f82d9134d09ae46b82fd137902a63eb87df0e461ea405481d50ad6215a054c8d505fa02a211dc96512c621444b3896912da1474206817d01b5087e0f884e081db077407682e502ae1f5c3ef87230f52087c0ea80c511f5087e5448a6f06020b020eecab115722aac55e84f902010166428883f10fa2214062805881d71474075418f818a22bc45488b3113a147419b40a9965a2b7c05489ba80df01bc06a41018a3a0b5206ac8491076211442182ff109901be06a89331272235449689251236198c27b80ef0a3a3eec03740d5883616ec3d287230ad6244447f88c901530c0416b82c0813b28cc02182ef0c7a176c157836f043e) (ReplayFast.packedGroup 6 0xeae0d88343199e131c1398ed5048e1554003824086f70dec56441d786a206c40eb8eb70012079c26341d783623bdc00484c704e6091c120800703163af201ac3cd0a120f5426f81d7000e00d20ebc4df03ae2f1c157816e81df121c077435186a20eac1f783c38786106600386ae87df07a475543cf84f606c400443ab86a20eac76781b106fe054e77b853d0f32054a1d5c4df1692111c12c847b07550f0e5e385a108f6111c1d5c255023a0fd41de874c86c31d04009844717b10d460b38ef70a2614f43a08bd9088e11341a8801306c23b540d8858a86c31d2c3b143519d5e1e5476c4167836204cc144407787ae01dc0b340898112004a160c1b1051304c4138c4c70dfe091c0d382730481084e62883d7161e060c324416182c216da0f4c1b11d9e12646ec4163842608aa0aac4df0e9a0c3c2d785e68293055426f8259169212bc15481490cb2228a0aac4df169202fc520850b0e9a16bc311414989be09645a484af07aa0a2415440ef84fe1a1206ece2f003238e406e8e2b1c6a06c471d814907e6390407783ef1c7d052615887951c81037671780191c7205541168e2b036207a41f988e31b6e38ec240814902c638fc37f80130ece03720f4c22d05623bcc0b1ce4114e2238a0aac0191c7238ac0d883511c8238ec0aa8e3f07560df41bf8e3706de111c1b28db682ab390423f83f30026111c36741019e7e193a00cce3902020064318857b1c6500667208e39020238ac0b181b1003215ec20c40199c720404715816302aa06c4158842b1de60b045388dfb003219e20aac1551cb606a62bd8a0e82ab06c40aa8e4f078639120aac1b102aa126413d84a9079d058e71581011c7207a421481b10352396c6dd8e570af6058c58341a9817e0d840d4868704e20d0a1b0cc6718d236f402c8e5883d302fc71581b1020238e425b857b0836396c727837f03d201442f485f51c061ce472c85e506450556725815506fe1ce41588361073a20721cdc28114d21a6a080ce2b073638bc0d88e35020236da1ecc0bd0f3508ee05e823a873702fc715839b07b2316462a8e411c7e36dc717805984ae06c41b28a6900b112de05f835087b3041c71b439b9c5638e41ec839a8877036429e439b9c8238fc2fa8e2f03d30dfc0d881e90aea0e6c3cb43d99c5638e405f842d1c5e0dfc0d8843b07b112a62bd8dbc894b0fe401344a38e923c64382449f87d20d2a160c0bd058112762438562893700043a585131e260dfc6e2863089230954237c46f0bc512261bf87af06520e740db432388821234191447384ae131a238c1310f81119e39382b088bf095c33a445d87c20db2073c00101cd04ee09d836288ab111c22680131c7d112e1e089ae889301fc386443b80261aec2f243c38af60f0a215c2b1092a3bcc37b842b085f09ec1a1442b9c921b8c6dc4271817e09cc2748271114910a605f82c0884f11fc39642c188d22cc40eb82c10ee5107622783fe86a306c41a8404588fe011220dc57b0af2395220cce4d093236f220bc3810ba90556334815484e30894166833d04e1104e2bd8e428823091c273440d8782032a1ffc63106ae04721f9c5791c790fbe21680130116111c15b85a887b338f471d83bf036202fc35d8868879f06c433c43c384f619e21d7cf3f15910eae5ee891e80b3064c37786f30dda3be433487bb0cfe01621c5caf907150e4e23f838717ba1e221c5cae106f71e7c48f43518cf2125413986f70e3e090219bc27b0c3204c412386ff0e6e067a19acb1f189627f2054c3810289026e0d38aff013500be017873501510cc64fe8e7503250c8e509844300260c8a083c29b0d32026202bc10700ad0c962a18aa086471414272431389d20c4c441431f89aa119a156c38d055909ae135816e854f069c1bf8392806b0fcc1f8846908c20a9c4514033806a00ca18cc37f03b10c5e1f48b7882db05b407d414f890600140038ef90d863bcc1bd83f5029d0c56254851708ca2d22187c3b302af0ff40ab430d85ee0bb6213870285470af411a4063807a0a8c17686b300c50a8e2308465054609620acc3ff02b10c2e05e848d001e05a402543058a8a151c23942e188ca03a40bf83b905120b8217fc4610dbd0bf61db83b907fa03a2177c197087d0b8e2ef82e30bb50bb623080e885cb074c5f1855885c70bcc2ac42e1800e1112115c469087d08764f8822b04390b6638b875a85af108c1c7416f895e05ba16ac2210e490b1e298899c8583284c28787d8857311a43ec82b50ac20dba15ac4650ea90abe29988a2855b0e2c0bf42a9853a11943a6851b06d9084e34c87d90426043214ec3d305510a4e0d884988517130c3ba42898a5214c41d94077807e01da142c3df04d50a062b4875a84db11a4009426b87160db212fc3e50ac908f63288420847705fc0cb848d088908e62ce81c506360c7c2db40e78eae039a118ca2f1b91089612282e70481073e0e78d5684473b2c2bb8ed081d31364074421f87b20f3c0bf421d93e222641a385f8843306cc2b9421586fe175a103c03f07aa1cec77d83711f2e022423942058b22180a049c03f091e04e42038503012605a427141ff817e05c20fec47f0dc907ae1bf8536810309fc243808083d3108424a86ed0d0e064c0d381e7848e09cc27441a98af61252054c0a903521e2204fc36308f6027a017c1b5005d)) (q (ReplayFast.packedGroup 6 0xb44230823a883333c42178cee864735ac6ce82931b4d02d602a830f023a04c437a807b016a0c7e2778764823b0d6c20c81b1083502d618f83230c7a111c231811d04760ef405a44438e423672215cd6d1afa1be46cf441b82621bd407387ad1b4110666b580e71add03ce079841903622dea079cd791b0603cc6c044199b4a35e40d883ef8e9e29c21e7c5f51539012e0258440875b3ac45388e0e86f70b04754430f861e0f3c09a8dde86d3384c0778ec686bb01ec1abcdd705263b1a187c05500f60b0475483f90056374c64b81d906fa3ac440e80591d4e043475740e3890e09fc0714275829a1faa138c3f9174108be31285050c01061625183c880ab0b0402a83ee81f306c4138406d850e05d202ac07b00da364c286867700aa04c437f86f51dee1da42668427184606c416083431612131c0c88da504ea09dc104824b045e12b43738355025611f4532406d80021d2c3ab82c100da0fe40fe81d9099a06141be83a3077a0d5c223835d035901b603d860500da3b1c07c8ea8835b0da475e40f982621f0438b86ff08fe109c26480f8830b1334340415d81b61b020a4c1b1127503e613d8a731e5227cc2f881ad0309020e0098eca80f701ec04184df02921ad432483d701f20c3c0ae40f981f2020a187c08309be052432483d70d6a02f403d84191b16381c0778e7682bb1064716403589be001c5c783bb006a0f4c21f815d06dd0526041807b06f6137c0a48007088611842328035061d0dee1e18e64810701ec0418e68839f025c1c381b3021730f4289407b86f6042c03d803d171e0f5c0e78e3686f7020c03d8e3a821701ec0e78083021638ec1bd84df1c6e37e40b1827910ca18621bdc4df017a11142218e3709161234154410b839e01ec0418e3b1c6a137c12c8b491c6e11ec01a810b0e99073e03d8083078638ea0c4c0850e9a122c246821e8107020c0c48e2a8307060c6284189831215340e74309804e347a0e7c309010638dc6db844f039e38d2184c0831c6e36dc308844f1bf206c415384ab066506260418d4b031200043b4874b01060dec7204189810638dc0008741031221c471e418988aa2f62041c42d0105058618483810c95020e041816108ee0f5c587864907ea130c1508188843304bc128845101a1020e10c807b01063992112cb4d0651086603d83ad1cc9058603d8e6300f639a403d842b02c2106a109c3810bad0586109807b026611cc783803f1a3e0dfc2eb86ff0f2e2ca43f3821903e609cc2dc8245044a101c0b0813884271264254807b04263992254c49900f639a403d808386fe04cc01e8671010638143548d1e8933106c23bc47300f610ae732807b085639ba239c07b075b0d6c6a6800101960dfc3a083c706c639ac2238013075910ae77b8428883701ec7344083870207e45a68f3680f710ac041807b007a07a45c783d70d5e106a215c07b007a10ac23b8473171e02fc1eb8ea688e701ec041847288ef020c03d86b508e710ac2a68eb6885700f477b877886a302f40f7408380f6153404140b7946e209c05b4083810601ec01e841b00021de20c4c3290ed20df40c4408380f6153404141cd8d2e3c1a0a9c48104aa1ab43de41079c4a0d4476f408380f6041c03d808302a607321a8c0bb0581073607b82c11d4d054e01e8ad881fb00043a08bd8810701ec07e8082820f120401e800108e9020e01e8de91b6a379c50f83510106341a07ec03d0002062a044c14b01f901ee083807b0112355c07cc4df02710226083807b011200fc6a881b108ee3572044c15300f7041c07c807b011200fc0e681310dea06c409a8b0702ce3aac16fc26d1d5d07fe13d8618839b37640a4cf65039902260ff81b11bb204c426386f504ae333c76580891d9901ee07c810700f604c437a842d040e05240b3c1b1026a333c756407b820e03e409886f500f606c4667853d0cbe10b40b382c10176081c69989811c2d059e09886f50362333c21682071bb501ee09886f5085a00fc25f8f0f040e06c4667807b1c2e0dbc1be8670829305246ed40f981f2354c08380f902ce00fc3578d5682cf03e40b38d531aa2350422781cf849a0cca0b3c0f902ce354a07cc10701f20b7c215803f0d5e073a16fc0f9020e0b7c215cea7083704d46ea42df807e3bdc3a085130cfa10b40d8858b05be0eae06d8dda81f3041c0ff80f91d6e00fc0e74351835e0e042eb809b8dea1bfc04d41cf8a1a19bc288866b039d02360f9808c839f37640e78ecb01b60d444748ecc839f0f1c0e78f0886a3288c06d8af281f3041c01f8ef701f208b40b380f7058107de0c5868714e1073626f8b8f006a21ba083c107039a363c0fac1351acd0736083835103ea073477b874b07de137c437803502ab11840aa41cd8c0a0e640158ea71aa6327c09881b10dea00240c880470c62333c18382750412073420d41f586a2041c1d581f51aa204d46a041f582621bfc1a186f50362064c1488191039a2c240fb81f5199e3bdc0158605073210a465f8631083715f430943ab9d4e14f43ca8ebc83af1374187410783ae041c0d883ab1aae137c0b18d4108e6356a1d5c10702a7075c77b84291ab9041e0eb841b02621bfc37a83ab02a6041c76581498362333a083c1070291054e381837d0362054a145c28b086910a63b4874b06f5106e77b87690e9604c437f86f506f6) (ReplayFast.packedGroup 6 0x37a0fdc3d506e20bdc17681fa89c70e0469b44dd88fe1d1226bc2230c610846268821084ef09dc76344d59c3a15dc70b436986d234ba06fc7410e96037a267c45b1cf5132673287631cd1075e0eb82ac898b0d547334419883239c21aac5791cd509d61fa827485c33ae42bb8ebe83cb35642bb8d5e80e700f403983b90776100c0f24123824619b2157c3551d810aa61548eb483fb119426f82e1055e07f2214c001085113060c28ea886bb0d74754428b80020ca43b4828a897f3acc2bb8eac88ef16f40bf446f87f211ba0eecedd0aee3b52042c66d07ea11ec0424123800e077205bc0b7024628da1c4c003044907be001800503dd060e0c1805a825719dc790812a85f300b417c412b9e7e0af42678c6b025608da0dac389036a12fa095c477025512fe04b810a8977094438c4183800e2c3c1eb818307710ed61de83b485d702b42fc416582ca0dc206ec75905d60374314416588da0592077c0ef0d9d08961c0822503f112de1258ea8895f28ac31844ab84d21782254c1c50b391016271803f0a92101454144a796822d220b8c27f0b0d01de0b880770069128e03d8e5c893311a43ec879310dd124e05e847c88df11bc2fe4253890e094a1bcc38106f1120e1bf837985623be41bc8a6900fd12065a48be504b111f601f8f0c88ef09cc3974079812e01e429e415587aa05545aa413d88fe0f5409e44738a76314a1d6c2bd075911562678f4688931d2c437444382620542103c007040e1552218c3d50fb10bfe17f8e66885f06cc1c942ff85fe397209ec70306e20df4223813d06f10bfe31882ff1cc510ae2278540873f3bdc3a042ff873e0bfa09fc37f089e04fa17fc2ff1cd10f4e22d8dc6873f0f4c1cf44198aee39aa1e9c07b1ce215dc73583d50a9a123c1e78d891a9a073c68f43cf87aa0a140fd8370875b133c2fb42ff80f639c47378e2b099e109a0a6c2ff05f9038e0a680e280c70f5c0318f50811b0fd404a808c87470ac432f8980843f0dfc03f4159807e056410f83b6873f39941c7c37f013d0dee1c3866c813f144c3368f13013d0da62bd8d3886c3113c15e86f08697001c05581e318ea0d2c03083eb1f490d762bc8eac86af1afc57a43558af23b2a196c5791d150c960ea8d5e864709c4733431f8c1e3b1218ac1bb03390c3e2248eac8603375c1288ec485bf0af416f42e5932637aa170c035178d0b7e1cf8f2885af0af438a42d3849a0a8a15fc259064a07c2154c5791d710a7e33c897f05b90a5e13d8a4682e7067c0b981a080ff01fc1b1420b83fe25fc53941f584160c04169829703e90a6e2bd8ebe84fb0efc2e042778af63b72138c57b1ce1061e551818684a709f4342424b8af63aca124c57b1d2107f623082a883f7118417041b987aa0bda06ac34701a9063605e842e82cf06e418a4153879a0dc20a7c50f05c904a61ea859e81f30f4c2b2405f8a12017a073c147065903762838142805f063401740d3878219ea064c02f1cd1016628986951301012616b8493071d00be024802f00d600ac02c408381063b32024c049019206c406981310dfe0eb2024c0dd017e032402481b102621bfc5388ece81bb03e409480dd0582032401781b101ce35447538f0305363abc2da8dd281cf04a416080e7005d04a616080dd025203e616080c903620dfc0288eb08193012406482c11c1e037416080f9005e1e6c6a840f981f204a60d88dd302621bd40b38b0705be3a9a07cc40d03f902e61bf80f90e921cfc05c40dd80920b0475540c9922602fc0d6404980f603740648049049604cc017814f026e3af2084c48314e23d6437340c9805e01ac1248049049600bc03586050d1e06c4098850d098e1bd437f867704a6064458481a711c6082418384cd0d8207ec064870b057e04a2024c35d0091015e0098ec480930124125807b1bae286401780dd0902015c69785130f7a042433881530d4207cc1fa837d1aaa0d041b6812f012a2fda024c07b0092092e138802f00d609263c080598362131c098824904961bd437f879703222c240d3820904ee07ec14f805880ab111c02a405380a61e14360411581560452138c271058201ec06e84cd084e3ac2138c07b06f507f603d8ea883eb1a8c0fd41ad817a383a0a7c14f0ec2258209bc4810cda1e7c218410789862752077c47f09023892073cd511e0e34aa017c07b005e037204dc0e71b2d015669980131a6900be0178055017e02f407781310dfe026a077c1310dfe06c41d6409b826a1c846d64055805e01ec02a80ef03ea04c437f80ef013607641be83f91dee1d5c3a58133099a1b040fe83a3088e0ef40d640ef81de3654256813681df041c48980ef1d9d041e0ec837d07f23bdc3ab874b0266133413881fd07460ef41b68106826f35dc05d8d8e813704d4390897080b315c41aa405586ae364c75480bb06d100be02a830f00b203cc04d81310dea04dc01784ef0d4d00be598846908f600ba09bcd6b1346367208ec387079d03ce1c080010cda1d0423d8a67026d026e0d78131013502d624384a680b30c3c02c805500f60b0421581310dfe02d408e834f01e504762218d7a816b04c437a811d063e00041b04059861e0b0403d80551b2602d409886ff064610647a2869909de115402c81351b49016628986b712b607fc60b80591b4511566b481ff1ae510be142825f0837)))) (q (q (q (ReplayFast.packedGroup 6 0x3af40aec0bd04410156507805505360aa475a8eb702ba38da02ac055141d07b625e8e1083af386c0c6827680ab3bdc02a8dd7025a3b0202ac7410e961baa010c73b07aa1c0c1be81d706523e5c3ba401b803634ac00d805503da34b467d81fd004234d412881ff1a6d07f6698838b1a6d07b600d80551a5a07b467d8d39039204c46878717017a0d3c69a82510546346a0f6c01b19ca34c467d8d39075a346a01ac035069e07f2010c26d03d9006e00d81230a79006e010830d00aa08dc193834103fa0d1c1ad800102621da437f87170416377c2128ecf1b321d6c00d87c683fb055401a81fd0b410d0602a8021061a08dc1a0832686b7355c1c58d5c868f3b641c58ecc868301dc28981310d6e1bfc1058ed91bbe3574767825108a23cbc720432780aa008411b81310dfe082c76c8ddf02621bfc1058ec70262094437f820b0a261adc00087690392386c7208d5d01fe3cbc76784470f690c960d983870ca50c360108055061a3a9c75983250222110c7564325896e18c2186c1310dfe008402a830d064a082c76e81310dfe082c0a88ed4864b044411b430d82621bfc1058edd02621bfc10586310af63b1a174c4cb12f908de75d8dd504a207fc75e411187aa1cec3818371061a0e52081c0cf1c2d00860818021022208dc0f680f285433ab40678ea8846f044401081bf897e18c2088c1bf0206008408881ed066e109409886ff064e06cc01383871652069408583f503e602541a0847c822307b40fc83371d9e3b1c6ae81111c8107e61508eca83db11a41a787d906de00d421183f10a9e0e520dfc021066e077431841b79dba377c1d68e40822b06840f6819e8207015475383371d790216170863080430084042810304da03ca081c085020610c423487d906de0f941ef8107872a151c25884e50455040e042802101e73aac062c4291d61021601080551d4d008602a80f30042000419b8769002611ac236826d088e18f40628ecf0cb2041c21a40219baa144c09886950dfe073c0d9802706f60e1c3f38b291302007c1fa847b004209cc0f980851c2103ce07983371ab9021604a8105010903d61ea81be81e7015407a8001066e1254079827681eb375475f81cf01ea3adc0d9837b16f611ec7088665088211141858493154103d61d68e3681e710c41ea87030e760dc41ca846d0a92107c27e4085868203d2041c42b1d55015e6ec89591b59015602b8ce500ae020c0798055081a34ba02accfb09be00043a0837f10e2040c5d7805480af03cc04180571aa202146aa811503f20e74205405781e6015c041412381b23ac202bc63102460e04000840b03f21d041ce83c706c6375c761844708b2015a091c38102460892042c381010a102a079c0f3036e0da431841b7836e03cc0418325022a35420dbc0f3036e3aa4069c4b701a506de31882770262102c0fc8717073a3ca476482bd1c7104ae6f0857b1bad045624a83790d0e1afc05e87cd1a8503ce0798d2b1a6e346c098847909e903ce041811501e5020e041813302563b042068d568257020c0998d31022b001c11241039e6e0d7c1fa81148107040c0958d571bb234c41c08541036e111c22c83c7010504ae081812b19f604b61bf842a82570e042158d4106b600040db8741078e0eac1b14115877a0eca081c1151aae37647688eab1a620e0471d812f02620af4096840b0cda1c5c38a85f7046e052c1fa847b1c2a130c26882731d82040c00183ba822b04546e9863b1a550456507812b06d200040fc840b0ed20e7408a8dd6825725641748cfb1b6e37846d6850d071204aa174c42b070234e41748ce4822b113c6b081151c72132c72142e986c2346a0ccc34705d2066227dceb509f311bc6c844f79c2611bc6bb429b85363ad227ac7171e5113ce0e3819c89933b342648e1489e3039c17044ef9db615dc76942219dee037a0f6c22103da0d140e340819c260204763422f8cb608ba264c0811d9d0d5e4ac8e1b1c320d5c4aa439f873e2172260cebd0f2a3ada25ec1331c29073e6c88d53039e34b2117c22f0c55062e1ab818a89473b1c7628ec11d6a1134570443d9aaa15e46ac40f187d2078c0508bf30b3a03c40e344258392386a1cdc54d06b90c9e172838b1a62073c6ab42e59a6e073c6ae42df8dfe1c5c4ae42bb843a15e415782a187163b5210ecec107163b1a0d2cd95071636620d1c1a7034a09cc0f9832682c7121c70941538982363a08acb2118a63b22086c6ff0e2e1f3204bc00b022902267b582e480f3109410e401d803a362203acef70ed225f200ec10d1cd2043400e8e6f00021d2c264401d885239ba00dc47b04e6144c34a85111dde025c00d8373003e00740d18105011201d200dc2730a261a5404b80790e66068c0a582bb003503e621880f8821b0a8425182de81f311a40b1815301f203a417184bd02190c2613d839a85430a8418484ef098a10f472e44ef9cba13bc274c26d09d113be191843d9cce10f4274ce6f1cda36fc13d8728887b11a421e430985420c2426284e91ccd0c2672e82ff07f213bc1368e6f1cda00640718e05031a0c22277c32309d313a473142a185be128c73284ef1cce0dfc36382a10e9513be732838f1cc50b7e73784ef1cba398c71582df1ce113be11684ef04e20bfa277c22d09d20bfa276c2a101bd0ea624383a889d302fc23744e78002) (ReplayFast.packedGroup 6 0x68471d80c703a604bc26889c2811f112c0424043810a023c001804306d60ffa047c003095d02160218ebf0536023c75a80031d6e08b404280f7095a38da042c26500063adc2658243056e3bdc3b487d5010a2fea047c0031d6e0dac19c8eb4810b111c4fd861a80d309745f5406584ca05cc19e825b03322dfa025c0531b6d010e02182950095010e1168003008600941978cc703560194214806784ee18c2032c007145637646ab8ed11d8238ec489812f0a1a011c268835900ca19dc0f98d9507ea1ec409340438006010c7608ec91bae3b1422884731c71010e00184af008636dc0958052808710a42868f3f00860c7c0298e3e808703fc1748e5a8083068416a819e80533b1476480851d85008e13f849c8007010c3a98e3f000600a40338035008638e41898247017e0b4422380690046010404c8e411b0a1e0c1fc87b3014a03646fc800d1a3501a60338029000600d40218e390626091c05f82d1088e0fcc0344067808600a41898247017e0b442238753011e07ec0338e3e811f010c71c8413141d01a60928e4080cf390c0428e3c808700a43a9804300ce3772021c0030052010c01a8313048e02fc168844700d2008c04780410efe02646ef8d670f06038c3d98dad01b2003467d408f8052010c0348003006a0c4c12380bf05a2111c0118041013234f46ae878301c61ecc6a180d9001a3392011c31304ba098405f82d108c2119401185bd07be100425482390235008e05f817f032e0d4c20486590ace008c0ba40698052010c001803500d202241898247017e0b4422381251bbd01a605f82d1088e0c4c123877f000600d421e86308087010c3a98ddd008600a4033c0bf05a21d4c1898247088e000c034404380521d4c02181fb00ce00a405f82d1088e0c4c12380851bb602fc16884470626091c04280030d7102163178577047901a63bf8d5a80cf0c4c12380bf05a2111c03380031abd010e0148313048e02fc16884470006010c6af80678efe3782021c0430352375a021c00300520c4c12380bf05a2111c3bf81d50c6100a6014838f1c6d00a6001875300523aec6ee8d5b06fe010a014c38f00d2000c3a980bf1aa6375475a850d0cde19fc348802908f609541fa80671d7e283c1898ebd048e18e2034c38f000600ac3a980bf1aa6375475d812f0086143477b866f0d2200a41c2838308f609541fb80690c0a267c0e48ebd188617d43c784eb08ae17144ec406987320a6c24a406789be1d345208b4a80c705d40e2831480871434336866f08f600a609781f104b2111c26180d1082217da011c201015e023a001c0030626097413080bf05a211843a980231e0e1b84082816b02ce010c014816f058a18a2021c0bf050e2ecc24681568053000c03180230dc202fc78382c90052010c27b82b11df209fc243867908ce15b405340439d8e3b7476a82111b31008e001831304c2072412e80bf05a2118403182b501e2008c025820b047605d40e883e1016201a2014cd8508de38e2011c0bf00060c4c12382d1088e018c3a980230052377c1e88dac805303ac29e80d91c35008e69a8d370efa0492001c00301ce02fc35a838f0109000e00187530046010c0508c7503c606f413081050392082c0144043800602fc783838f1d6a0aa427c4023817e000c783816b0ea6008c0508c75035606ec0de826102ea06dc162865b0e9e068a011c0bf00063c1c3a981870986019c05f80810046010a040c0811d89010e05f849100860dcc04f40679d7a3ad41548e1107523642025c2c90c61010e2fe809a800702fc021899f0ea6019c05081e30302083c066820b02d605d411482270b3a17e41f583e300062d2c0cb848b0095083e03380a1030206ac02181e3017e267c3a981870a7a3bcc0d38273048a0b1403781750452166a105c0bf050e046e162824480cf0e3c154863080871d4c15f81b7091a122c10580a118ea078c107818104c2046c0e4806700d20e44021420b8ea606dc06680bf0592120c16484fa83330b341a282cd04c20662014c0bf1e0e05ac15f81b7091a122c1438029041e01a20e4c731094d06de0c38263057d061e5a485430901057e01d815e82df0ad426d8197055a11720afc17503a20baa0abc26b07c205ba082c17503a20c52066c03b1e1d015613687d908d20dbc77b838d02be1122011c2210551008600d80550046283c0108035079e013619b81dc8043008c1ad8055141e006c01181b700420cdc72085110cd614343378ef70ed2377c65f8ed51d9e013410c8346809b04bc026844708d611b421a80cd02ae130c08283b3077604e41e68367030d0136097837106de154c1de837d11561d64784804d0b06275a0dbc1c9044607941c581b683fb0dc41b7838d053907261ea870306e20df40e48447051638ea0e4c50d0cee3bdc3b483d50e060dc41be84471e6e0fd41d984c3086a37646ab8a611da1008e02a81fd0046072409886ff0e2e257410580bd09da3af2105c3c31c21008e01581c91dee04c43a587410dfe1c5c4ae8ebd1dba39046ef8d5d197e0af41bf88690f2217dc2a083c5004507f609886ff0e2e257475e81d79d9e04b46ef40558036072402a8a0f066e07f40eb8ec70af23b520fec2bb066e09dc10e8ef70ed239047678b21088e004c76c84511bbd01560e480551c22126c709405582621bfc38b895d00aa)) (q (ReplayFast.packedGroup 6 0xa4034857905523b4c22c869b1da901a6020842d004a28540348e1912d61e6a034c029008226b413d8ebd00c3116410f404180063abc6e980291d4e116402084151b1d01060018eaf1ba600a475380250076010463a80a103c606ac155826f05e2018c0308d2b012a1b2c1c0869e8083000c7578dd300523a9c22c835d061d00a601280650006010475483011bae01a476082bb00510196032808a80533b1422880290dba030c24282b7098619fc1d840698082375c76280031d523b1c13d8309050202f40b14041804a010404580690126023c15d8053830a36540298d84812702240c28d66811f010403480250116023c2bc85b11da60fe476a83090d562522047c185053e09ec6cc4069804a022c0018068811702840f183e905f22d4a034c35d02a50106012800300ca01047b58dd3142a012c6d683d91bb101060128065008201a403ac2bb141d01a60208069004a019401d82b507b201d400580ab092e00cc5bc816f055a0d9c163843e80eb01d404585791c2e0f4476a408b942a0a7c13d8e1a80eb1df450a8d0e808301a4012806500060104755835d00a638d2020c003004a00ec1ec8e0f00ea01047824075800600940788d2b06ba0e8a034c025052a0b24507406583c6127c078406380761d7202fc34b1e0d010605e8005000e0ad40558b79092e00cc00a816f00be0ab429a843e804b000c0108dd31d5e0094755818f1d61009600180211d523544012840d1d4d009603180030042006c7578025031a383c77b87c300823ac2031c0030042010e754824b141d01062fa885e804b000c01082a08007000c021804100c60994032809f1446001c012406584ca18f42ee808b058a067c159828280c7010c0328041000601d4034809901260dac2648133133e018c04785668127010c02080750132019400180931d6d01d6032800300e9021605d8084813301a405d80cd133e018a047c4c30145021612e817a80cb010c0208003011e0f54103808500ca3e5c3208567038a04a2047c041011e010c00180990436037405282c50cb618ac3128f9709c2021429585970b2206742db81ab03e6011a047c04101e2000c057808f01a202a4123819f02e60a9403280e5085203aa054c429015102960348063038a0b0c130864305f50266034899f00c60b1432d8567048609143128f9706361384182852b06e208142db406584ba096c12040418082010c03280030132009400380bb03da331c0d5809d026607dc75e409d9d9e3adc1bf80508133099404e81a1033e04540de80e080830104021800306d601d403480d9048e098406381050162143479f8433014a11fc6ef407586d601d4047812d1d76026469640759d9e3b3469882f51d6d010602080750852377a03ac04100ca010c2a6807501b2091c077842901c503be6ad818f1ab901d62148ed905ca01d40878d9881c73b6472084510efd010603280430a9a000c02080af01b2091c447865903fa111c058cdd91c761dfc6ab404180060194021854d058a0b0c020824704ba05d40578315039618c46ec8e3b0002144c3dc86a11d9e3b347658d570b9a161478440af9d9e10ec698406580ca09940218003016201a466381a1037603840e882c50cb62dfc10b86250636141405740b181623b1c21d8d2e81630194058822d004a331c05d81ab01c603bc6db8ddf02121a3a077c0eb02e2040a075c1331d7a390409b8e1a81c734dc68d81091a1d02be10b84e10a9214ac5a14065808602bc06c8064811f023c67d40d980d206840cf80d901c3292416a833b051e08fa06cc1d103be031a057c04304c2097403280af018e0412066c2c5050e1ba2057c0b1048e036405780a9019a18c2054cd5d1c82377c0548ed881b3375c068cec5031e3b1a066c579031e3b4a063c2c5045d02c600182af0c61019603280af811218c2032c0af00ca18c40588ec703660e4c76240b187e615e436084511da502be032877d015e33fc6818d0519ea1c040298cfc815f0194697877d07921d9c69a80ff1a3502a6266852c811f37742178dde80cb019400182af1d9a0c947674065800634c2021c08f04ca010c0018065004a331c0d080070356072c0548147013e04c428886ff0cd61b5c0d3827316fe0adc05781331bb238ec6ab85f706063c22057cd531d6e375475f84551c6d02a60478cc7035609940d081190be602a41bf857500021e62054c08f04ca01940d0811917d6000c05480371d7a3afc17081951c6d02a60d0811917d600dc75b409f840e0092032c065011d024e1b580ee804700141168dd912263b3c28683ef090e09fc011866d0d8a06ac07089051a61023e0218003011e024c6f0809f1bb6377c23f813d06d601f46ea409f8aee377c0ca8db68127010c04780030126027c052c12d1d76063c75e409f8e060f541be837106220ecc1fa8f368127024c047409b99f602a46ef4099885e3af2049c63103ba063c277408f80063764766808f0e3a3ada047c04300063b34767808f0bea135c38183d50e760a141be831d05ee04c42dc89e6811f000c0218ecf1d9a34c408882230649021e09c848f0126140c0438404810b0db47cf83708087010c0018ec1010a375c22780fc80870214021808f02660092047c043010a000c768808f149a3b2c13e8e3a811f000c6ec8043010a355c1e0808f088e1b6c3ac8ed104ca) (ReplayFast.packedGroup 6 0xdfc3578082803f005400b8005007a1af2002c00d002a005c01e801f004200942a68ebd03163adc00286b509be36443328e3704ea0eea012c54d09e1008600a8017003e153450b8ebc803f005400b8003010100161ec8005080e0732002c3d9007a039c2508139080e123c26f84d909a603a423182e30bf605cc25c8269000a057c190833f00ba13ca00dc015002e00f410a4017800600840018dd3002e000c00d8eb1027e3aaa00dc01700063ac4000837f0e96037c05381ac802f000c00b8eb11d4e10a475540178006005c00a800d08623a9a00bc0030042007c020801b0006005c755812d1d4d006e00180f3002f00540128003001a006c00b83c30061009600184bf001a005400d801700620f2439f8d5110e23ab200bc0250fb211a401a814f006e176a00ac0290066005c0f18297002a377a00bc0151bae00546ed8015002e182c6ea4017802a376c00b80270af200540254027802a376200bc033005a005c013402d801a11a41b787d907c20ef42bc8057072a309425885db0bbe08ac316863f04ce130c01681cb0ce60e9a016c699033a17e40e380ad005900ce0208029802a007e0018dd2802b005400f83371d8d007e00a80031d51005601d8029003e0054019804303c6036c14b8ebd07fe3b3a021c0430c16283c765844f00c5010e15484c1056100ce00a803b001a00a400f804300660124029c63d0026078c090859b08c6168c0cb89d48093012413d8069053d012675e8ed50b9e3662021c00d0086283c24d82a8802b00a400f803b0092005c03282bb001a000c00a8054802f0034012806500061f6423482b50d320f841b78079071a0ab40b782ef0a6214cc509863f020a0cfc01280150b6e005c10b4049805200ec00f804900a501560c281a480a7019406781f880930194006834f0fb211a434c80bd077a0f841b7807906fa0e5461284b10bb6177c115863f0c3a099c261804907ea0fe42db80d502ea080c6bb805919d901263848376808718f463a80a103c6166c13385bf038d00ee001803b09363a9a01dc029000601941cd81530052003400f80030086005600580ab092e00ec02a87d908d20ad415c83e105de14d400a40438052000c032839b1a56048c158402d88d20dbc01685f8803f010c00f81a91b360c6475f4043803e00a401380650592014a013c0650592009a00fc00d0052007c021804903523b4420e8ebe8093000c02a800c808702ac01d80250092017c01987d908d2053c255828d0bf1007e0448043003e016c030849b011501861c381d90349016e69c8ced069234c200fc49b0052010c0448061007601d402d800f0a7a3bcc00f4075808600a403280748113010c014800d00ae02241ec808b00c20e040ec8375141d022e69684a51b21022602d8061035214fc70e406186d2283a02dcd2d1c22260434e810c80af1f6423482b507c2041c1b7404987b2025a021c003008500ce1ec80ab0016017c1f680490065009e000802680ab00ec0558f050016125c060805502ca0db202ac03b07c20f9c0bf8169002900a6001802100063aa40018021001a000c00d80551aa200a431e8013088e28c4123877f1c6900a6014800301a63542014c02900610156001802100063ab4014800313da032c75340298052000c0108ea8805300a4214800300423ac2014c003004200a2020c003004100a600080290006006c00680551d5500a600184b71d56009e3ab874b0932003200fc53d0cbe0e1c0d980271652023400f4025837a229a006c00d004a000c6e980211bba15346ea80291bb2015c09986a9013500a62a68dd51bba039c6ed803d005237842bb83fb0f3a01041fa845280830eec6db84c3057a16b2006c0250006010401080610a9a00a40448ebb1d9a04cc4ac842b00b638641c0800d1a69022602080610112009400180210052022c012854d00520dac01e808f02661aa41ab408f8d363b3a045c003004200f4045829909c610aa045cd311d9e084c13d82d8811300940018041004201842a6802906d63adc5708ebc805300f40144061804a000c020802101ce00f4044806109de1af2030c04101120094001802101ce018422c869b03b9022601280030042153475d84f1074a1b72040c54d1d4d010600180411d563abc079839f1d4d01060128003008200f4073854d1d4e0204014c32b09be00a2040c4bf0d7901060018025008200d41e18ea68083000c0208eaf004a020438e8ea68103000c1e781be808300940018eaf003634ac01e80e70a9a3ab4753821308b205443588eb307ea0edc1dd83bd0986137c7a78eaa8063000c75340298b5e0eea012c003004a3aa40188029094500c600180251d523b146eb8031017a0c247634031804a00a40408eb4804b00a4018836b004a37541ff8dd8804b00a4018836b000600940448c750142078c155826f05e6167c1de80410d260ffc7664041804a02240f1802900820a5c75e4089805200c41b5863100c70abc1ff82a8806301040148025085a018c6ea803103c60a5c6ef40318112376c1fd83bf082e1d4467d80311ace3c1c50a897080c700a4012800300c631d405081e3055609bc17382f30c62167c2cd83bd0116023c0bc831e811f11644d7408b82f20a6a031c063005218c4034c2a9063216c2031c025000601a463a80a103c62944155826f05e2018c45e40698082))) (q (q (ReplayFast.packedGroup 6 0x3a442bb8e8a802f121c1bd401580020054013800b07863a1200ac015065a3a1c00ac2c9000600bc262400d8702102c0858071008d002e001807a8013002c0048003005e003468f802f00060bfc00a802f0006009200ac003005e01ec26280011cde06341368e051cda09fc24384710d9900360058009005e000c03d80231ccd00260058003001200040068323002e12dc13b800306460a4c095400d800200240058003001a10640ee837f036201440ae84d4801b0004004802b0016000c0ae800d0afe00540038220802b0dfc0d887790bae1bdc34387970eca064458481a70ae215cc148881d05b60824183840f0071003600e8e6f1c0a123c24383b4801300040058003001a04ac00c80030646006c76480090029006e00183230a1a3c841698015803612da006c00b001a15dc00a8d331a5a007e2188110802b00546ea80031cca38dc2868f2105a63a9c00dc0bf058100562bb8003079e03e46ed8e6b1da6095c0d884c6801b002c0018e711a723afc1e780f91bc213bc12b801503ca03b476b400b9a4e006c742802900163634006813313723a2405f8e831c5e094c747400d8002006c2738e848017006c742800b007e123c09c8407077a007c74484df09b237247178e910aee3a2c0be8d4f025e00b405e800c805b0c8404a815a801b04e4717817d1a9e372409784d9001a130c24783bd0016122c08980fb0296049c34486d48053349c74380291d1209242bc8e8b00363a1400983fe80533a1c2bc8e8b0492349c00d8e8506fe00a46c686c70e863c4c3268c051a9e00b4244801c805b014c0508e8d035627f474740299d0e15e47458d2700363a140148f070696122472e40299d0e349c00d8e85081a353a00dc01b1d1200a474382490af23a2c142818d04be09b46e48e0b1d1a3a3c10684870bea00b418b8e2f0286353c09789e104aa303c1d0819713d100b62fe8d8c8053006c74483cf1d1615dc748802780ee07bc0c180348027111c22680131d19008e0178003001231cc015801d00d639bc13d8f2305ba19e41588ef303ea3bb2004c003001200bc1cc84c50036002401780031cd2008c012c49b1cc9008e017800309d1006e21680008013002400d8399000604d4191401b8af637d2004c57b000639c40ff8399049a04aa000c0250002002409a80250012009c011847f0036000c00e87950ec210dc26181391ccd009e01280031cdd006e01280230012000c737847f0f2a1d843738e2a80130094001802300120bfc7378003084e1334715400980120094011801b085200bc0334009804a00bc011801b0362031421486310512081c0ee40019bbe009401680270012008c6e981b108fe0002013c025004600a46ef81b1004d00a60148024805b00940118029005e37846ef812b008a375a014c0031b7d009e13d847f14e608cc37f86fd048e1d9c7908691159210dc79485ef0be2111c15b85f30b92185c08085df1be5009600d802308523a3a011ce89004a06c40f48eab00460a22012c0031cd1008605d82888037008400d8eb68043006c0108027004a00bc75f400180020a240038474804f0094010801b1d7a11fc0138c6b1c6d009e0d887610ebe3bcc3ca86ed034e29c4753819304e61e1c7084025804a006e010801b004e0dfc0d88ecf013a00a43b280d70ddd00a60d8824702621bfc1a18a7304e63aac4898240804f00840018e69003700a401080031cde008400d837f0276111c09886f50f2e009a014c1330042000c00d847f03d60dfc3b1877b0e861d1c22386ed0c9a3c8434880270052091c4f982ff04e2004c1aa40298006177c2f985ef04e609ec1208e62804f1d940d8876c804b00840018e6480433a2474284dd1d1d007e01f82308037006c00189b1003e00846e78dcd1ba221741d7873c8043006c00f800313620084752845b1d41008600d801f000626c40108ea30bea0dfc388807f0e721cf477c86690cfe029c2b785750f06172c70685810356091c1288e9f03363a540f081db010a01b407240218036007c00189b10006217439e8f3f15923a3a00fc00313623a6474d8dcb1d2e17d479c847f0ec21d7c2e38ef90f7619743c486cd0bda1e0c25d85cb1a5209cc1238e930c0e2fac11f8e9d0342067c16281c08037008400f8025004e00b4014801d003611641ff84ce805b009c22c80291cfe1a6c1bf82ff00fe0e640648a2c8053095c22c8332804f04b47664025804a37c46f6847f0caa01f2012c0251b8637bc0d885f506fe02d42ba83311b661e6412384390d0e05240724025889a0f4c22681b1004a0ccc30482a7048e093c6da827301ca379a012c1b106fe0cd2010cdd51d76007c0108e731dca0dac1b240218042063c73b402184ae00bc22881b106ca2c1c08f8ee70de61bb433f84210c1a174200fc9b1003e397c74c8e9b1b963a5c12b8140803f007c4d880211d4a04fc750402180423a8c73085f504ae174c388402186fe0514747401f9b9e37341ed8dd08037113401f8b04802f02fc05c401587ae00f40a6400d807e0564269817680130e6400182fe800b1a9c0f3800880070034002801f0006006c16f400d801a075c002400d800a007c001800d002a005c01e802109be01cc1dd84630b5e10fc315847b09660adc2ef8247046a045c3894021802a005c00f80e70099000e00a8017007a039c0018dd3097e) (ReplayFast.packedGroup 4 0x12da005c3710026002c00cc0070031004e0008461002a097c11d800b088e16f42cc859d0396004c00a826d1b92117c74640139c5e18b472e801504da078c0128d4f1b923a3474182510699002e005800f805e00360018009087639ba005c00100060054003800908ca11a423082f7001606bc00a800900220c7c2de81c30b1a0e5408e8276801700540048011003a0c2c23b4007802a0024008800b000e0f541b8873b06da0e5400a83d50aa21524176841f037210c427e4007801e001c004800d00063a146e48381027619b4223844f08f61104744400d801e00fc00e800d1d0a003c01f803d0012353c0da8d8c801b003c01f801d0026002428981af001a0f2c6b34013801e00f401f80090022073a007c00b002a00240088013001e05f424980868027005400980090022155401183dd0035004e00480110016008c00a80010aaa0bf424580bd076e100c009816d1d0a000c0e182cb003a06bc1dc84d307fa02dc059802703e2013c23182730f56091c441806f15d9009e16783a5072d006e0e78e848027000417e80bd0969002e00580150026001c00081550b42062422383f500121ac4742401386a2005407a800b002a3a2474280130035009606680850389008e112800880370584004401984923a1a00ac0150012006421d81dc8033)) (q (ReplayFast.packedGroup 3 0x400380091c16005c74740018006001c6d6800d005e000c6f08001000a374c16b8db6800b0024002800c8007002c00180590011000e00180071c09002e000800f00160024002c1af0009003e00481af005e001c3f487ad04f21bcc7908e1d05a637e2005c009005e001c005800f0af6388c1e88ee2801f001c0048e2107a23b82005c015001600240178011003d002e00481af000e0e1c0058e1f00a23b7a005c009035e002c0488eb08017383c003c00b000e0064743400b8936002c003829b001e3a12005c01500160f941ef8013000202f420d4019801e004e003812b001200640018007064606bc353824d0042) (ReplayFast.packedGroup 0 0xc62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27345 : (runProg 6 (evenMask 217) (s27345,get4 s27345 0) p27345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h52 h57 h66 h74 h77 h85 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s27345 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4081,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u119 Z1184 119),Z5211,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2013 119),(R Z6102 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3101 u123 123),(R (R Z7305 u77 77) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z333,Z4794,Z333,Z333⟩,⟨Z1381,Z5359,Z1381,Z1381⟩,⟨(R u35 Z2204 35),(R Z6408 u83 83),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3325,Z7551,Z3325,Z3325⟩⟩,⟨⟨Z563,Z4971,Z563,Z563⟩,⟨(R u32 Z1574 32),Z5653,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),(R Z6757 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5104,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u35 Z1822 35),Z5817,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2736,Z7065,Z2736,Z2736⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4301,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z5256,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R Z6162 u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3147,Z7345,Z3147,Z3147⟩⟩,⟨⟨Z374,Z4864,Z374,Z374⟩,⟨(R u32 Z1432 32),Z5381,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,(R Z7615 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z628,Z5029,Z628,Z628⟩,⟨(R u96 Z1606 96),Z5702,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6796,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3579⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5138,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1885,Z5857,Z1885,Z1885⟩,⟨(R Z2786 u114 114),Z7123,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4737,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5274,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6230 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3192,(R (R (R (R Z7432 u21 21) u77 77) u85 85) u123 123),Z3192,Z3192⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4905,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1489,Z5416,Z1489,Z1489⟩,⟨(R u112 Z2287 112),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3422,(R (R Z7660 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5058,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1646 96),Z5743,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3641⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5158,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1931,Z5934,Z1931,Z1931⟩,⟨(R Z2892 u116 116),(R Z7205 u74 74),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3856⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4768,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1338,Z5304,Z1338,Z1338⟩,⟨Z2164,(R Z6330 u77 77),Z2164,Z2164⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7494 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4924,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5548,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),(R Z6712 u123 123),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3455,(R Z7710 u123 123),Z3455,Z3455⟩⟩,⟨⟨Z746,Z5077,Z746,Z746⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5772,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6982,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3699⟩,⟨⟨Z1139,Z5180,Z1139,Z1139⟩,⟨Z1963,(R Z6036 u74 74),Z1963,Z1963⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4109,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u32 Z1203 32),Z5227,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2023 119),(R Z6112 u77 77),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3108,(R Z7318 u123 123),Z3108,Z3108⟩⟩,⟨⟨Z347,Z4805,Z347,Z347⟩,⟨(R Z1407 u83 83),Z5366,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2212,(R Z6424 u83 83),Z2212,Z2212⟩,⟨Z3331,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z568,Z4994,Z568,Z568⟩,⟨(R u32 Z1578 32),Z5660,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),(R Z6764 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5110,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u52 Z1834 52),Z5833,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2749,(R (R Z7083 u21 21) u85 85),Z2749,Z2749⟩,Z3767⟩⟩,⟨⟨⟨Z184,Z4501,Z184,Z184⟩,⟨(R u96 Z1245 96),Z5260,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R (R Z6182 u74 74) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7381 u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z379,Z4876,Z379,Z379⟩,⟨(R u96 Z1446 96),Z5393,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,(R (R Z7635 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5035,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),Z5708,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),(R Z6808 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3614⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5143,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5863,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 Z2821 119),(R Z7156 u123 123),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3829⟩⟩,⟨⟨⟨Z263,Z4745,Z263,Z263⟩,⟨Z1309,Z5284,Z1309,Z1309⟩,⟨Z2140,(R (R Z6248 u21 21) u85 85),Z2140,Z2140⟩,⟨Z3207,(R Z7441 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z478,Z4911,Z478,Z478⟩,⟨(R Z1514 u85 85),Z5464,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2308,(R Z6526 u123 123),Z2308,Z2308⟩,⟨Z3432,(R (R Z7666 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z723 u74 74),Z5062,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z5747,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6925,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3649⟩,⟨⟨(R Z1041 u116 116),Z5166,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1948,(R Z5977 u83 83),Z1948,Z1948⟩,⟨Z2962,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z2962,Z2962⟩,Z3861⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4775,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1351,Z5312,Z1351,Z1351⟩,⟨Z2170,(R Z6347 u77 77),Z2170,Z2170⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7505 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z542,Z4932,Z542,Z542⟩,⟨(R u96 Z1547 96),Z5564,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),Z6734,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3465⟩,⟨⟨Z768,Z5082,Z768,Z768⟩,⟨(R (R Z1759 u97 97) u114 114),Z5784,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u52 Z2646 52),(R Z7042 u74 74),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3706⟩,⟨⟨(R Z1143 u85 85),Z5184,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1969,(R (R Z6054 u21 21) u85 85),Z1969,Z1969⟩,⟨Z3009,(R (R Z7255 u74 74) u123 123),Z3009,Z3009⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨Z141,Z4165,Z141,Z141⟩,⟨(R u32 Z1216 32),Z5235,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3115,(R (R Z7333 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z351,Z4818,Z351,Z351⟩,⟨(R u32 Z1414 32),Z5372,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2237 u99 99),(R (R Z6444 u83 83) u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3339,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z591,Z5002,Z591,Z591⟩,⟨(R u32 Z1582 32),Z5671,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),Z6769,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3553⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5126,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5841,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2774,(R (R Z7108 u21 21) u85 85),Z2774,Z2774⟩,Z3774⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4661,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1275 u9 9),Z5265,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6188 u21 21) u74 74) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3176,(R (R (R Z7421 u77 77) u83 83) u123 123),Z3176,Z3176⟩⟩,⟨⟨Z395,Z4885,Z395,Z395⟩,⟨(R u96 Z1456 96),Z5401,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3395,(R (R (R Z7641 u21 21) u85 85) u123 123),Z3395,Z3395⟩⟩,⟨⟨Z677,Z5041,Z677,Z677⟩,⟨(R u32 Z1633 32),Z5720,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3618⟩,⟨⟨(R u52 Z993 52),Z5147,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1912,Z5869,Z1912,Z1912⟩,⟨(R u119 (R u115 Z2831 115) 119),(R Z7178 u74 74),(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩,Z3842⟩⟩,⟨⟨⟨Z276,Z4752,Z276,Z276⟩,⟨Z1317,Z5289,Z1317,Z1317⟩,⟨Z2146,(R Z6288 u123 123),Z2146,Z2146⟩,⟨(R Z3232 u55 55),(R (R Z7466 u77 77) u123 123),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4915,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5488,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2315,Z6566,Z2315,Z2315⟩,⟨Z3437,(R (R Z7672 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨Z737,Z5066,Z737,Z737⟩,⟨(R u96 Z1654 96),Z5756,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R (R Z6971 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3665⟩,⟨⟨Z1115,Z5171,Z1115,Z1115⟩,⟨Z1954,(R (R Z5984 u21 21) u85 85),Z1954,Z1954⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7225 u74 74) u83 83) u123 123),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3868⟩⟩,⟨⟨⟨Z310,Z4779,Z310,Z310⟩,⟨(R Z1359 u74 74),Z5336,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2184 u74 74),(R (R Z6354 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3317,(R (R Z7511 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z550,Z4940,Z550,Z550⟩,⟨(R u96 Z1557 96),Z5582,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R Z6746 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3491⟩,⟨⟨(R Z774 u77 77),Z5091,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5800,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R Z7050 u74 74),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3713⟩,⟨⟨Z1147,Z5189,Z1147,Z1147⟩,⟨Z1974,Z6074,Z1974,Z1974⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7290 u74 74) u123 123),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3973⟩⟩⟩,⟨⟨⟨⟨Z161,Z4229,Z161,Z161⟩,⟨(R u96 Z1229 96),Z5247,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6130,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3125,(R (R Z7340 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨Z356,Z4854,Z356,Z356⟩,⟨(R u32 Z1425 32),Z5377,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R Z6452 u21 21) u85 85),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3353,(R Z7594 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z616,Z5015,Z616,Z616⟩,⟨(R u96 Z1602 96),Z5687,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R (R Z6780 u77 77) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3561⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5131,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1871,Z5849,Z1871,Z1871⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7116 u21 21) u85 85) u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3800⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4725,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1281,Z5270,Z1281,Z1281⟩,⟨Z2110,(R Z6208 u74 74),Z2110,Z2110⟩,⟨Z3182,(R (R (R Z7426 u21 21) u77 77) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z405,Z4899,Z405,Z405⟩,⟨Z1478,Z5406,Z1478,Z1478⟩,⟨(R u112 Z2280 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3415,(R (R Z7647 u21 21) u85 85),Z3415,Z3415⟩⟩,⟨⟨Z690,Z5052,Z690,Z690⟩,⟨(R u32 Z1642 32),Z5738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3633⟩,⟨⟨(R u52 Z1009 52),Z5152,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5879,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2840,(R (R Z7191 u74 74) u77 77),Z2840,Z2840⟩,Z3849⟩⟩,⟨⟨⟨Z283,Z4760,Z283,Z283⟩,⟨Z1329,Z5294,Z1329,Z1329⟩,⟨Z2156,(R (R (R Z6303 u21 21) u77 77) u85 85),Z2156,Z2156⟩,⟨(R u119 Z3251 119),(R Z7487 u77 77),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z522,Z4920,Z522,Z522⟩,⟨(R u32 Z1523 32),Z5537,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R Z6646 u123 123),Z2332,Z2332⟩,⟨Z3446,(R (R (R Z7685 u21 21) u85 85) u123 123),Z3446,Z3446⟩⟩,⟨⟨Z741,Z5070,Z741,Z741⟩,⟨(R u96 Z1658 96),Z5761,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R (R Z6977 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3672⟩,⟨⟨Z1133,Z5175,Z1133,Z1133⟩,⟨Z1958,Z6004,Z1958,Z1958⟩,⟨Z2991,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2991,Z2991⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4789,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1374,Z5352,Z1374,Z1374⟩,⟨(R Z2188 u74 74),(R (R (R Z6401 u21 21) u83 83) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3321,Z7539,Z3321,Z3321⟩⟩,⟨⟨Z559,Z4946,Z559,Z559⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5096,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5810,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u49 Z2687 49),Z7057,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3758⟩,⟨⟨(R Z1169 u21 21),Z5202,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u35 Z1990 35),Z6090,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z3075,(R (R (R Z7295 u21 21) u77 77) u85 85),Z3075,Z3075⟩,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4089,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u119 Z1194 119),Z5217,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2017 119),Z6106,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7306 u77 77),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z340,Z4796,Z340,Z340⟩,⟨Z1385,Z5360,Z1385,Z1385⟩,⟨Z2205,(R Z6410 u83 83),Z2205,Z2205⟩,⟨Z3326,(R (R (R Z7567 u21 21) u83 83) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z564,Z4979,Z564,Z564⟩,⟨(R u32 Z1575 32),Z5657,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R Z6759 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5105,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u52 (R u35 Z1824 35) 52),Z5819,(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨Z2738,(R Z7066 u123 123),Z2738,Z2738⟩,Z3763⟩⟩,⟨⟨⟨Z173,Z4381,Z173,Z173⟩,⟨(R u96 Z1241 96),Z5257,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R Z6163 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7352,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z375,Z4865,Z375,Z375⟩,⟨(R u96 Z1440 96),Z5389,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,(R (R Z7616 u83 83) u123 123),Z3375,Z3375⟩⟩,⟨⟨Z634,Z5030,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z6799,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3589⟩,⟨⟨Z941,Z5139,Z941,Z941⟩,⟨(R (R Z1893 u5 5) u33 33),Z5858,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 (R u115 Z2818 115) 119),Z7125,(R u119 (R u115 Z2818 115) 119),(R u119 (R u115 Z2818 115) 119)⟩,Z3823⟩⟩,⟨⟨⟨Z247,Z4741,Z247,Z247⟩,⟨(R (R Z1305 u81 81) u121 121),Z5276,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6244 u83 83),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3193,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z471,Z4907,Z471,Z471⟩,⟨Z1499,Z5417,Z1499,Z1499⟩,⟨Z2295,(R (R Z6489 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3424,(R (R Z7662 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5059,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1647 96),Z5744,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R (R Z6920 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3642⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z5160,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1934,Z5956,Z1934,Z1934⟩,⟨Z2946,(R Z7208 u74 74),Z2946,Z2946⟩,Z3857⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4769,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1340,Z5305,Z1340,Z1340⟩,⟨Z2165,(R (R Z6342 u77 77) u123 123),Z2165,Z2165⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7501 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4926,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5551,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),Z6715,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3456,(R Z7732 u123 123),Z3456,Z3456⟩⟩,⟨⟨Z747,Z5078,Z747,Z747⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5775,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2501 49),Z6985,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3701⟩,⟨⟨Z1140,Z5181,Z1140,Z1140⟩,⟨Z1966,Z6040,Z1966,Z1966⟩,⟨(R Z2998 u114 114),(R Z7238 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4113,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1206 32),Z5228,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2025 u99 99),Z6114,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3109,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z348,Z4812,Z348,Z348⟩,⟨(R (R Z1408 u83 83) u123 123),Z5368,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2219,(R Z6438 u83 83),Z2219,Z2219⟩,⟨Z3333,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z579,Z4995,Z579,Z579⟩,⟨(R u32 Z1579 32),Z5666,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),Z6765,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5114,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1857,Z5834,Z1857,Z1857⟩,⟨Z2750,Z7085,Z2750,Z2750⟩,Z3769⟩⟩,⟨⟨⟨Z185,Z4577,Z185,Z185⟩,⟨(R u96 Z1247 96),Z5261,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R (R Z6184 u74 74) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7399 u21 21) u77 77) u85 85),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z380,Z4880,Z380,Z380⟩,⟨(R u96 Z1450 96),Z5395,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,(R (R Z7636 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5036,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),Z5712,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3615⟩,⟨⟨Z989,Z5144,Z989,Z989⟩,⟨Z1899,Z5865,Z1899,Z1899⟩,⟨(R u119 Z2822 119),(R Z7174 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3830⟩⟩,⟨⟨⟨Z267,Z4746,Z267,Z267⟩,⟨Z1312,Z5285,Z1312,Z1312⟩,⟨Z2143,Z6252,Z2143,Z2143⟩,⟨Z3208,(R (R Z7442 u77 77) u123 123),Z3208,Z3208⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4912,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1515 u77 77),Z5476,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2312,(R Z6528 u123 123),Z2312,Z2312⟩,⟨Z3433,(R (R Z7668 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5749,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3651⟩,⟨⟨Z1095,Z5167,Z1095,Z1095⟩,⟨Z1950,(R Z5978 u83 83),Z1950,Z1950⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7217 u74 74) u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3863⟩⟩,⟨⟨⟨Z300,Z4776,Z300,Z300⟩,⟨(R Z1354 u74 74),Z5328,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2176,(R Z6348 u77 77),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7507 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z544,Z4935,Z544,Z544⟩,⟨(R u96 Z1548 96),Z5566,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,(R Z6735 u83 83),Z2348,Z2348⟩,Z3467⟩,⟨⟨(R Z771 u77 77),Z5083,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5785,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u52 Z2647 52),(R Z7043 u74 74),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3707⟩,⟨⟨(R Z1144 u85 85),Z5185,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1970,(R (R Z6056 u21 21) u85 85),Z1970,Z1970⟩,⟨Z3018,(R Z7267 u74 74),Z3018,Z3018⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨Z158,Z4177,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5236,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3119,(R (R Z7335 u21 21) u85 85),Z3119,Z3119⟩⟩,⟨⟨Z352,Z4819,Z352,Z352⟩,⟨(R u32 Z1419 32),Z5374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2238 u123 123),(R (R Z6449 u21 21) u85 85),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3341,(R Z7578 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z600,Z5007,Z600,Z600⟩,⟨(R u96 Z1599 96),Z5679,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),Z6772,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3555⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5127,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5842,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2775,(R (R Z7110 u21 21) u85 85),Z2775,Z2775⟩,Z3793⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4673,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5266,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6190 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3179,(R (R Z7422 u77 77) u83 83),Z3179,Z3179⟩⟩,⟨⟨Z401,Z4887,Z401,Z401⟩,⟨(R u96 Z1457 96),Z5402,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3397,(R (R Z7642 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z678,Z5043,Z678,Z678⟩,⟨(R u32 Z1636 32),Z5724,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),(R (R Z6824 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3619⟩,⟨⟨(R u52 Z999 52),Z5149,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5870,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 (R u115 Z2832 115) 119),(R Z7181 u74 74),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩,Z3843⟩⟩,⟨⟨⟨Z277,Z4754,Z277,Z277⟩,⟨Z1324,Z5290,Z1324,Z1324⟩,⟨Z2151,(R (R Z6300 u77 77) u83 83),Z2151,Z2151⟩,⟨Z3234,(R (R Z7472 u77 77) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z512,Z4916,Z512,Z512⟩,⟨(R u32 Z1520 32),Z5497,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z6618,Z2326,Z2326⟩,⟨Z3439,(R (R Z7679 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z738,Z5067,Z738,Z738⟩,⟨(R u96 Z1655 96),Z5757,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3666⟩,⟨⟨(R Z1116 u21 21),Z5172,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨Z2984,(R (R (R Z7227 u21 21) u74 74) u85 85),Z2984,Z2984⟩,Z3869⟩⟩,⟨⟨⟨Z320,Z4784,Z320,Z320⟩,⟨Z1360,Z5337,Z1360,Z1360⟩,⟨(R Z2185 u74 74),(R (R Z6355 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3318,Z7524,Z3318,Z3318⟩⟩,⟨⟨Z551,Z4941,Z551,Z551⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),(R Z6748 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3493⟩,⟨⟨Z775,Z5093,Z775,Z775⟩,⟨(R u35 Z1770 35),Z5807,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R (R Z7051 u74 74) u123 123),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3715⟩,⟨⟨Z1148,Z5192,Z1148,Z1148⟩,⟨Z1976,Z6076,Z1976,Z1976⟩,⟨Z3052,(R Z7291 u74 74),Z3052,Z3052⟩,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4241,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z5248,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6138,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3130 u57 57),(R (R (R Z7341 u21 21) u85 85) u123 123),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z357,Z4860,Z357,Z357⟩,⟨(R u32 Z1426 32),Z5378,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,(R (R Z6453 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3355,(R (R Z7595 u83 83) u123 123),Z3355,Z3355⟩⟩,⟨⟨(R Z617 u74 74),Z5017,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1603 96),Z5692,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3564⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5132,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1873,Z5852,Z1873,Z1873⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7117 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,Z5271,Z1283,Z1283⟩,⟨Z2113,(R Z6214 u74 74),Z2113,Z2113⟩,⟨Z3184,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z446 65),Z4900,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,Z5407,Z1482,Z1482⟩,⟨(R u112 Z2281 112),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3417,(R (R Z7649 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z694,Z5053,Z694,Z694⟩,⟨(R u96 Z1643 96),Z5740,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),Z6885,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3635⟩,⟨⟨Z1027,Z5153,Z1027,Z1027⟩,⟨(R (R Z1923 u97 97) u117 117),Z5883,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2864 u55 55),(R (R (R Z7200 u74 74) u77 77) u123 123),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3852⟩⟩,⟨⟨⟨Z288,Z4761,Z288,Z288⟩,⟨Z1333,Z5296,Z1333,Z1333⟩,⟨Z2158,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2158,Z2158⟩,⟨(R u119 Z3252 119),(R (R Z7488 u77 77) u123 123),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z531,Z4921,Z531,Z531⟩,⟨(R u32 Z1530 32),Z5543,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R Z6648 u123 123),Z2333,Z2333⟩,⟨Z3451,(R (R Z7686 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z742,Z5071,Z742,Z742⟩,⟨Z1712,Z5764,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3675⟩,⟨⟨Z1134,Z5176,Z1134,Z1134⟩,⟨Z1959,Z6012,Z1959,Z1959⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R (R Z7233 u21 21) u74 74) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4791,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1375,Z5353,Z1375,Z1375⟩,⟨Z2189,(R (R (R Z6402 u21 21) u83 83) u85 85),Z2189,Z2189⟩,⟨Z3322,(R Z7544 u123 123),Z3322,Z3322⟩⟩,⟨⟨Z560,Z4948,Z560,Z560⟩,⟨Z1570,Z5624,Z1570,Z1570⟩,⟨(R u48 Z2362 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5097,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5813,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u49 Z2698 49),Z7058,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3759⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5203,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1992,Z6092,Z1992,Z1992⟩,⟨Z3094,(R Z7296 u77 77),Z3094,Z3094⟩,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5224,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2018,Z6108,Z2018,Z2018⟩,⟨Z3105,(R (R Z7308 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z342,Z4797,Z342,Z342⟩,⟨Z1389,Z5362,Z1389,Z1389⟩,⟨Z2208,(R Z6418 u83 83),Z2208,Z2208⟩,⟨Z3327,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z565,Z4985,Z565,Z565⟩,⟨(R u32 Z1576 32),Z5658,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R Z6761 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5107,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u52 (R u35 Z1826 35) 52),Z5821,(R u52 (R u35 Z1826 35) 52),(R u52 (R u35 Z1826 35) 52)⟩,⟨Z2742,(R (R (R Z7070 u21 21) u77 77) u85 85),Z2742,Z2742⟩,Z3764⟩⟩,⟨⟨⟨Z174,Z4409,Z174,Z174⟩,⟨(R u96 Z1242 96),Z5258,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z6168,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7360 u123 123),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z377,Z4868,Z377,Z377⟩,⟨(R u96 Z1444 96),Z5390,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R (R Z7630 u83 83) u123 123),Z3378,Z3378⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5032,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z5706,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z6804 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3591⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5140,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5859,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 (R u115 Z2819 115) 119),(R Z7126 u123 123),(R u119 (R u115 Z2819 115) 119),(R u119 (R u115 Z2819 115) 119)⟩,Z3826⟩⟩,⟨⟨⟨Z261,Z4743,Z261,Z261⟩,⟨(R (R Z1306 u81 81) u121 121),Z5277,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6245 u21 21) u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3205,(R Z7434 u77 77),Z3205,Z3205⟩⟩,⟨⟨Z472,Z4909,Z472,Z472⟩,⟨Z1505,Z5453,Z1505,Z1505⟩,⟨Z2302,(R (R Z6490 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3427,(R (R Z7664 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5060,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1648 96),Z5745,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6921,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3644⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5163,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1937,Z5958,Z1937,Z1937⟩,⟨Z2958,(R Z7212 u74 74),Z2958,Z2958⟩,Z3859⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4773,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1342,Z5306,Z1342,Z1342⟩,⟨Z2167,(R (R Z6344 u77 77) u123 123),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7502 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z539,Z4927,Z539,Z539⟩,⟨(R u32 Z1535 32),Z5559,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R (R Z6719 u21 21) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3460,(R Z7752 u123 123),Z3460,Z3460⟩⟩,⟨⟨Z748,Z5080,Z748,Z748⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5776,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7037 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3703⟩,⟨⟨Z1141,Z5182,Z1141,Z1141⟩,⟨Z1967,(R Z6044 u77 77),Z1967,Z1967⟩,⟨Z3005,(R Z7241 u74 74),Z3005,Z3005⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1209 32),Z5229,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R Z6118 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3113,(R Z7325 u83 83),Z3113,Z3113⟩⟩,⟨⟨Z349,Z4816,Z349,Z349⟩,⟨(R Z1409 u123 123),Z5369,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2228,(R Z6440 u83 83),Z2228,Z2228⟩,⟨Z3335,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z588,Z5000,Z588,Z588⟩,⟨(R u32 Z1580 32),Z5668,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z6766 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3540⟩,⟨⟨Z883,Z5116,Z883,Z883⟩,⟨Z1859,Z5839,Z1859,Z1859⟩,⟨Z2754,(R (R (R Z7095 u21 21) u83 83) u85 85),Z2754,Z2754⟩,Z3771⟩⟩,⟨⟨⟨Z186,Z4609,Z186,Z186⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨Z2083,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2083,Z2083⟩,⟨Z3158,(R Z7401 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z382,Z4881,Z382,Z382⟩,⟨(R u96 Z1451 96),Z5396,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3393,(R (R Z7638 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z671,Z5038,Z671,Z671⟩,⟨(R u32 Z1629 32),Z5713,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3616⟩,⟨⟨Z990,Z5145,Z990,Z990⟩,⟨Z1901,Z5866,Z1901,Z1901⟩,⟨(R u119 Z2823 119),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4749,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1315,Z5287,Z1315,Z1315⟩,⟨Z2144,Z6266,Z2144,Z2144⟩,⟨Z3210,(R Z7443 u77 77),Z3210,Z3210⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4913,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5480,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2313,Z6538,Z2313,Z2313⟩,⟨Z3434,(R (R Z7670 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u96 Z1652 96),Z5751,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3661⟩,⟨⟨Z1112,Z5168,Z1112,Z1112⟩,⟨Z1951,(R (R Z5981 u21 21) u85 85),Z1951,Z1951⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7220 u74 74) u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3864⟩⟩,⟨⟨⟨Z308,Z4777,Z308,Z308⟩,⟨Z1355,Z5330,Z1355,Z1355⟩,⟨Z2179,(R Z6350 u83 83),Z2179,Z2179⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7509 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z545,Z4936,Z545,Z545⟩,⟨(R u96 Z1549 96),Z5577,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3488⟩,⟨⟨(R Z772 u77 77),Z5086,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5787,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u52 Z2648 52),(R Z7045 u74 74),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3708⟩,⟨⟨(R Z1145 u85 85),Z5186,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7275 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨Z159,Z4205,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5241,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3120,(R (R Z7336 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z353,Z4842,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5375,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2239 u99 99) u123 123),(R (R Z6450 u21 21) u85 85),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3351,(R Z7581 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R Z612 u74 74),Z5013,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1600 96),Z5680,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R Z6777 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3559⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5128,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5843,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2776,(R (R Z7111 u21 21) u85 85),Z2776,Z2776⟩,Z3794⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4717,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5267,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6196 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3180,(R (R (R Z7423 u21 21) u77 77) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z403,Z4888,Z403,Z403⟩,⟨(R u96 Z1458 96),Z5404,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3399,(R (R Z7644 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨(R u32 Z1638 32),Z5727,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2434 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3620⟩,⟨⟨(R u52 Z1005 52),Z5150,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1919 u97 97),Z5871,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u119 Z2833 119),(R (R Z7186 u74 74) u123 123),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3847⟩⟩,⟨⟨⟨Z281,Z4757,Z281,Z281⟩,⟨Z1326,Z5292,Z1326,Z1326⟩,⟨Z2154,(R (R (R Z6301 u21 21) u77 77) u85 85),Z2154,Z2154⟩,⟨(R Z3235 u55 55),(R Z7482 u77 77),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z518,Z4917,Z518,Z518⟩,⟨(R u32 Z1521 32),Z5505,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R Z6622 u123 123),Z2327,Z2327⟩,⟨Z3441,(R (R (R Z7680 u21 21) u85 85) u123 123),Z3441,Z3441⟩⟩,⟨⟨Z739,Z5068,Z739,Z739⟩,⟨(R u96 Z1656 96),Z5759,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3668⟩,⟨⟨(R Z1119 u21 21),Z5173,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1956,Z5990,Z1956,Z1956⟩,⟨Z2985,(R (R (R Z7228 u21 21) u74 74) u85 85),Z2985,Z2985⟩,Z3872⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4785,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1362,Z5338,Z1362,Z1362⟩,⟨(R Z2186 u74 74),(R (R Z6356 u21 21) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3319,Z7528,Z3319,Z3319⟩⟩,⟨⟨Z557,Z4942,Z557,Z557⟩,⟨(R u96 Z1559 96),Z5592,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),(R (R Z6749 u74 74) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3495⟩,⟨⟨Z777,Z5094,Z777,Z777⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5808,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),(R Z7053 u77 77),(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3719⟩,⟨⟨Z1154,Z5196,Z1154,Z1154⟩,⟨Z1977,Z6082,Z1977,Z1977⟩,⟨(R u52 Z3054 52),(R (R Z7292 u74 74) u123 123),(R u52 Z3054 52),(R u52 Z3054 52)⟩,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4249,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z5250,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),Z6142,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3134,(R (R Z7342 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z359,Z4861,Z359,Z359⟩,⟨(R u32 Z1430 32),Z5379,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3357,(R Z7596 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R u96 Z1604 96),Z5694,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R Z6783 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3566⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5133,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1874,Z5855,Z1874,Z1874⟩,⟨(R (R Z2783 u114 114) u117 117),Z7118,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4734,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,Z5272,Z1286,Z1286⟩,⟨Z2116,(R Z6224 u74 74),Z2116,Z2116⟩,⟨Z3189,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z447 65),Z4903,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1485,Z5413,Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3418,(R (R (R Z7650 u21 21) u85 85) u123 123),Z3418,Z3418⟩⟩,⟨⟨Z695,Z5056,Z695,Z695⟩,⟨(R u96 Z1644 96),Z5741,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3637⟩,⟨⟨Z1029,Z5155,Z1029,Z1029⟩,⟨Z1924,(R Z5887 u74 74),Z1924,Z1924⟩,⟨(R u119 Z2869 119),(R (R Z7201 u74 74) u77 77),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3854⟩⟩,⟨⟨⟨Z289,Z4763,Z289,Z289⟩,⟨Z1335,Z5301,Z1335,Z1335⟩,⟨Z2159,(R Z6318 u77 77),Z2159,Z2159⟩,⟨(R Z3260 u123 123),(R (R (R Z7489 u21 21) u83 83) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4922,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5544,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R Z6682 u123 123),Z2335,Z2335⟩,⟨Z3452,(R (R (R Z7687 u21 21) u85 85) u123 123),Z3452,Z3452⟩⟩,⟨⟨Z743,Z5072,Z743,Z743⟩,⟨Z1723,Z5768,Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3677⟩,⟨⟨Z1137,Z5177,Z1137,Z1137⟩,⟨Z1960,Z6020,Z1960,Z1960⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3876⟩⟩,⟨⟨⟨Z331,Z4792,Z331,Z331⟩,⟨Z1376,Z5356,Z1376,Z1376⟩,⟨(R u35 Z2200 35),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3323,Z7549,Z3323,Z3323⟩⟩,⟨⟨Z561,Z4960,Z561,Z561⟩,⟨Z1572,Z5649,Z1572,Z1572⟩,⟨(R u48 Z2363 48),(R Z6754 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3503⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5100,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z5815,Z1818,Z1818⟩,⟨(R (R Z2705 u21 21) u55 55),Z7060,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,Z3760⟩,⟨⟨(R Z1173 u55 55),Z5205,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2006 119),(R Z6094 u123 123),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7297 u77 77),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4105,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1201,Z5225,Z1201,Z1201⟩,⟨(R u119 Z2019 119),(R Z6110 u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3107,Z7310,Z3107,Z3107⟩⟩,⟨⟨Z346,Z4799,Z346,Z346⟩,⟨Z1398,Z5363,Z1398,Z1398⟩,⟨(R u35 Z2209 35),(R Z6422 u83 83),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3328,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z567,Z4992,Z567,Z567⟩,⟨(R u32 Z1577 32),Z5659,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3533⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5109,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5822,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨Z2748,(R (R Z7080 u77 77) u123 123),Z2748,Z2748⟩,Z3765⟩⟩,⟨⟨⟨Z177,Z4489,Z177,Z177⟩,⟨(R u96 Z1244 96),Z5259,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R (R Z6176 u74 74) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3155 u117 117),(R Z7375 u123 123),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z378,Z4875,Z378,Z378⟩,⟨(R u96 Z1445 96),Z5391,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,(R (R Z7633 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5034,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1624,Z5707,Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3613⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5141,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5862,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R u115 Z2820 115) 119),(R Z7135 u123 123),(R u119 (R u115 Z2820 115) 119),(R u119 (R u115 Z2820 115) 119)⟩,Z3827⟩⟩,⟨⟨⟨Z262,Z4744,Z262,Z262⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨Z2136,(R (R Z6246 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3206,(R Z7437 u77 77),Z3206,Z3206⟩⟩,⟨⟨Z475,Z4910,Z475,Z475⟩,⟨(R (R Z1513 u77 77) u85 85),Z5459,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2305,(R (R Z6492 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3430,(R (R (R Z7665 u21 21) u85 85) u123 123),Z3430,Z3430⟩⟩,⟨⟨(R Z721 u77 77),Z5061,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1649 96),Z5746,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6922,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3647⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5164,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1943,(R Z5964 u74 74),Z1943,Z1943⟩,⟨Z2959,(R (R Z7213 u74 74) u123 123),Z2959,Z2959⟩,Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4774,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1348,Z5309,Z1348,Z1348⟩,⟨Z2168,(R Z6345 u77 77),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7504 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z541,Z4929,Z541,Z541⟩,⟨(R u96 Z1546 96),Z5562,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),Z6721,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3462,(R Z7768 u123 123),Z3462,Z3462⟩⟩,⟨⟨Z749,Z5081,Z749,Z749⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨(R u52 Z2645 52),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3704⟩,⟨⟨(R Z1142 u85 85),Z5183,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1968,(R (R Z6053 u21 21) u85 85),Z1968,Z1968⟩,⟨Z3006,(R (R Z7246 u74 74) u123 123),Z3006,Z3006⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1215 32),Z5230,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),(R Z6120 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3114,(R (R Z7332 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z350,Z4817,Z350,Z350⟩,⟨(R (R Z1411 u83 83) u123 123),Z5370,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z6442 u83 83) u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3337,(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z590,Z5001,Z590,Z590⟩,⟨(R u32 Z1581 32),Z5669,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3542⟩,⟨⟨Z894,Z5122,Z894,Z894⟩,⟨(R (R Z1865 u99 99) u116 116),Z5840,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R Z2759 u50 50),(R (R Z7107 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3773⟩⟩,⟨⟨⟨Z187,Z4637,Z187,Z187⟩,⟨Z1255,Z5264,Z1255,Z1255⟩,⟨Z2084,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2084,Z2084⟩,⟨Z3163,(R (R (R (R Z7411 u21 21) u77 77) u83 83) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z385,Z4883,Z385,Z385⟩,⟨(R u96 Z1452 96),Z5397,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3394,(R (R Z7640 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z676,Z5040,Z676,Z676⟩,⟨(R u32 Z1632 32),Z5714,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3617⟩,⟨⟨Z992,Z5146,Z992,Z992⟩,⟨Z1906,Z5868,Z1906,Z1906⟩,⟨(R u119 (R u115 Z2830 115) 119),(R Z7177 u74 74),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4751,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1316,Z5288,Z1316,Z1316⟩,⟨Z2145,Z6268,Z2145,Z2145⟩,⟨Z3211,(R Z7452 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4914,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5481,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2314,Z6560,Z2314,Z2314⟩,⟨Z3436,(R (R (R Z7671 u21 21) u85 85) u123 123),Z3436,Z3436⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u96 Z1653 96),Z5752,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3663⟩,⟨⟨Z1114,Z5170,Z1114,Z1114⟩,⟨Z1953,(R (R Z5982 u21 21) u85 85),Z1953,Z1953⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7224 u74 74) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3866⟩⟩,⟨⟨⟨Z309,Z4778,Z309,Z309⟩,⟨(R Z1356 u74 74),Z5333,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2183,(R (R Z6353 u21 21) u85 85),Z2183,Z2183⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7510 u21 21) u85 85) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z548,Z4938,Z548,Z548⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),Z6737,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3489⟩,⟨⟨(R Z773 u77 77),Z5087,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5788,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R Z7048 u74 74),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3710⟩,⟨⟨(R Z1146 u85 85),Z5188,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7276 u74 74) u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨Z160,Z4213,Z160,Z160⟩,⟨(R u32 Z1221 32),Z5242,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z6127,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,(R (R Z7338 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z354,Z4848,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5376,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2240 u99 99) u123 123),(R (R Z6451 u21 21) u85 85),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3352,(R Z7590 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R Z614 u74 74),Z5014,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1601 96),Z5685,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z6779 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3560⟩,⟨⟨Z920,Z5130,Z920,Z920⟩,⟨(R Z1870 u116 116),Z5848,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2780,(R (R Z7113 u21 21) u85 85),Z2780,Z2780⟩,Z3799⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4721,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5269,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6202 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3181,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z404,Z4892,Z404,Z404⟩,⟨Z1466,Z5405,Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3412,(R (R Z7645 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z680,Z5046,Z680,Z680⟩,⟨(R u32 Z1640 32),Z5733,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3632⟩,⟨⟨(R u52 Z1008 52),Z5151,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5872,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3848⟩⟩,⟨⟨⟨Z282,Z4758,Z282,Z282⟩,⟨Z1327,Z5293,Z1327,Z1327⟩,⟨Z2155,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2155,Z2155⟩,⟨(R Z3236 u55 55),(R (R Z7486 u77 77) u123 123),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z519,Z4919,Z519,Z519⟩,⟨(R u32 Z1522 32),Z5508,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2329,Z6644,Z2329,Z2329⟩,⟨Z3445,(R (R Z7681 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z740,Z5069,Z740,Z740⟩,⟨(R u96 Z1657 96),Z5760,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3670⟩,⟨⟨Z1121,Z5174,Z1121,Z1121⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨Z2988,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2988,Z2988⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4788,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1371,Z5339,Z1371,Z1371⟩,⟨(R Z2187 u74 74),(R Z6394 u123 123),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3320,(R Z7529 u123 123),Z3320,Z3320⟩⟩,⟨⟨Z558,Z4944,Z558,Z558⟩,⟨(R u96 Z1560 96),Z5597,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),(R Z6750 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5095,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5809,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u49 Z2686 49),(R (R Z7056 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3756⟩,⟨⟨Z1165,Z5198,Z1165,Z1165⟩,⟨(R u35 Z1988 35),Z6084,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u52 Z3061 52),(R (R Z7294 u77 77) u83 83),(R u52 Z3061 52),(R u52 Z3061 52)⟩,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4297,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5253,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z6150,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3141,Z7343,Z3141,Z3141⟩⟩,⟨⟨Z366,Z4862,Z366,Z366⟩,⟨(R u32 Z1431 32),Z5380,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3359,(R Z7613 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z622,Z5028,Z622,Z622⟩,⟨(R u96 Z1605 96),Z5695,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3572⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5137,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1879,Z5856,Z1879,Z1879⟩,⟨(R (R Z2785 u114 114) u117 117),Z7120,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5273,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6226 u74 74) u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3191,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z452 65),Z4904,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1488 u21 21),Z5414,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2286 112),(R (R (R Z6487 u21 21) u85 85) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3420,(R (R Z7651 u21 21) u85 85),Z3420,Z3420⟩⟩,⟨⟨Z697,Z5057,Z697,Z697⟩,⟨(R u96 Z1645 96),Z5742,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),(R Z6899 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3639⟩,⟨⟨(R Z1036 u83 83),Z5156,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1930,(R (R Z5907 u21 21) u85 85),Z1930,Z1930⟩,⟨(R u119 Z2870 119),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3855⟩⟩,⟨⟨⟨Z293,Z4767,Z293,Z293⟩,⟨Z1337,Z5303,Z1337,Z1337⟩,⟨Z2162,(R Z6320 u77 77),Z2162,Z2162⟩,⟨Z3264,(R Z7491 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4923,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5547,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,(R Z6702 u123 123),Z2338,Z2338⟩,⟨Z3454,(R Z7695 u123 123),Z3454,Z3454⟩⟩,⟨⟨Z745,Z5076,Z745,Z745⟩,⟨(R (R Z1734 u2 2) u33 33),Z5770,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2485 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3697⟩,⟨⟨Z1138,Z5179,Z1138,Z1138⟩,⟨Z1962,Z6032,Z1962,Z1962⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3877⟩⟩,⟨⟨⟨Z332,Z4793,Z332,Z332⟩,⟨Z1380,Z5357,Z1380,Z1380⟩,⟨(R u35 Z2203 35),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3324,(R Z7550 u123 123),Z3324,Z3324⟩⟩,⟨⟨Z562,Z4969,Z562,Z562⟩,⟨(R u32 Z1573 32),Z5652,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R Z6756 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5101,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u52 (R u35 Z1821 35) 52),Z5816,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨Z2734,Z7061,Z2734,Z2734⟩,Z3761⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z5206,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z2007,Z6098,Z2007,Z2007⟩,⟨(R (R Z3100 u116 116) u123 123),(R Z7300 u77 77),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩,Z4073⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27345 ok27345)
