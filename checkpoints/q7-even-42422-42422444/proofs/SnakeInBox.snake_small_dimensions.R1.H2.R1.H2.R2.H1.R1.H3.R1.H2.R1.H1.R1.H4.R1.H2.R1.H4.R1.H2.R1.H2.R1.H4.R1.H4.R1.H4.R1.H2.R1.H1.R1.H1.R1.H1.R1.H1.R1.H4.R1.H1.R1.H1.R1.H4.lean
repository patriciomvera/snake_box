import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s19823 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 8043618178033072422952) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 78070828662798) (lf 1433647) (lf 1433647)) (lf 999917878962077846) (lf 3227943)) (node (node (lf 7527046286980976582794) (lf 9372026971011221946454) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416524441) (lf 8559982887014198624278) (lf 12416524441) (lf 12416524441)) (lf 14967038159) (lf 3260771)) (node (node (lf 48929945329673) (lf 10805788698) (lf 48929945329673) (lf 48929945329673)) (node (lf 1459208065542299714) (lf 108862791794726) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 69826438094895) (lf 981870486714081308)) (node (node (lf 270367) (lf 639585921796259848) (lf 270367) (lf 270367)) (lf 100949364644900102929432590) (lf 1056881) (lf 8043537106642709839900))) (node (node (node (lf 40134926016521) (lf 9371765740242601426990) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664227982) (lf 108861181181966) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14564368585) (lf 3440961)) (node (node (lf 927837190414786698) (lf 725162012505718792) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107357) (lf 1044917583902031894) (lf 12685107357) (lf 12685107357)) (lf 1826977) (lf 3539313)) (node (node (lf 50031738707979) (lf 17248583748) (lf 50031738707979) (lf 50031738707979)) (node (lf 117661570236615) (lf 107760327475268) (lf 117661570236615) (lf 117661570236615)) (lf 13577380161131920359472) (lf 1117012562409111619)) (node (node (lf 94569275629700) (lf 91268592222216) (lf 94569275629700) (lf 94569275629700)) (lf 7583965261) (lf 3416479) (lf 8855274910680699322396))) (node (node (node (lf 900812294115631236) (lf 9372080995515052818484) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1499317) (lf 82468875190292) (lf 1499317) (lf 1499317)) (lf 122060556427418) (lf 3490121)) (node (node (lf 114908697043081) (lf 1157552656979132428) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819325111) (lf 130852219371546) (lf 12819325111) (lf 12819325111)) (lf 62129453998121) (lf 3219847)) (node (node (lf 51129237069837) (lf 1056850) (lf 51129237069837) (lf 51129237069837)) (node (lf 128106595147973) (lf 15570255976) (lf 128106595147973) (lf 128106595147973)) (lf 1684412239320891446) (lf 9372026932528314974224)) (node (node (lf 57727112224777) (lf 5682236762817187397644) (lf 57727112224777) (lf 57727112224777)) (lf 1522266157712302146) (lf 3457297) (lf 6862945487022662680606))) (node (node (node (lf 42333143965709) (lf 9298140900131284402234) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819292327) (lf 13153894420) (lf 12819292327) (lf 12819292327)) (lf 16980353237) (lf 3359067)) (node (node (lf 30238650343447) (lf 84664610144276) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564833) (lf 108862657576996) (lf 1564833) (lf 1564833)) (lf 1007723) (lf 684626312694005776)) (node (node (lf 52228882915343) (lf 17247944786) (lf 52228882915343) (lf 52228882915343)) (lf 1495239061920055308) (lf 13946306040904549089338) (lf 7896134288639582126104)) (node (node (lf 3154485259) (lf 107761535320076) (lf 3154485259) (lf 3154485259)) (lf 14497259716) (lf 3293467) (lf 8855274911780210950174)))) (node (node (node (node (lf 1204363) (lf 9371873823335123632168) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 7231799294908138962958) (lf 61026049777679) (lf 61026049777679)) (lf 8120901719) (lf 3522857)) (node (node (lf 25840603766799) (lf 9298276025712291807322) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254873627) (lf 738672810179985430) (lf 8254873627) (lf 8254873627)) (lf 14966972575) (lf 3211625)) (node (node (lf 119307280507017) (lf 1157533966891794468) (lf 119307280507017) (lf 119307280507017)) (node (lf 112713432342661) (lf 11141038118) (lf 112713432342661) (lf 112713432342661)) (lf 140203907735727) (lf 1144001175226966046)) (node (node (lf 1319071) (lf 1044909887320129544) (lf 1319071) (lf 1319071)) (lf 122609439662223) (lf 2105585) (lf 9297933718055750565916))) (node (node (node (lf 1188989886728896521) (lf 8855337970971087274030) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288670225) (lf 127552879132686) (lf 3288670225) (lf 3288670225)) (lf 14564270233) (lf 3547567)) (node (node (lf 9346855575561) (lf 17248092168) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 91269800181786) (lf 16980091061) (lf 16980091061)) (lf 1810593) (lf 3342709)) (node (node (lf 102814874558603) (lf 107762945048644) (lf 102814874558603) (lf 102814874558603)) (node (lf 1646665) (lf 13288505414) (lf 1646665) (lf 1646665)) (lf 16175145137) (lf 7895891089861657165840)) (node (node (lf 161631296618535) (lf 9127477256) (lf 161631296618535) (lf 161631296618535)) (lf 7583965201) (lf 3383707) (lf 7527172387765978988572))) (node (node (node (lf 1006739467) (lf 7896161326730020814902) (lf 1006739467) (lf 1006739467)) (node (lf 1532051) (lf 891797393312530452) (lf 1532051) (lf 1532051)) (lf 6241869909) (lf 3457357)) (node (node (lf 7674638256168252833928) (lf 141296773791758) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 1044919782925287450) (lf 12819292319) (lf 12819292319)) (lf 1621361843598065704) (lf 3375485)) (node (node (lf 103914386186381) (lf 15973228654) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147913) (lf 966772) (lf 128106595147913) (lf 128106595147913)) (lf 66528306077753) (lf 7895909108658213191704)) (node (node (lf 92919941079177) (lf 675616911396077580) (lf 92919941079177) (lf 92919941079177)) (lf 64327403610195) (lf 3277077) (lf 6862972508620426952734))) (node (node (node (lf 9887797121270329483274) (lf 9298276008120105762874) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825655833) (lf 15570108436) (lf 3825655833) (lf 3825655833)) (lf 16980353181) (lf 3539291)) (node (node (lf 1252047979033116695) (lf 1318932) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548449) (lf 11006804004) (lf 1548449) (lf 1548449)) (lf 16980222125) (lf 981863889644314640)) (node (node (lf 86441664234464075638292494) (lf 141302814425192) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 14027432077) (lf 16980353213) (lf 6862900449926877265948)) (node (node (lf 7181033483) (lf 9395912716) (lf 7181033483) (lf 7181033483)) (lf 48934106587207) (lf 3490077) (lf 8043681222930297585694)))) (node (node (node (node (lf 13221568645) (lf 9372080988917983051816) (lf 13221568645) (lf 13221568645)) (node (lf 131404458746023) (lf 693632413443768334) (lf 131404458746023) (lf 131404458746023)) (lf 8120901705) (lf 3260715)) (node (node (lf 9961593105863934074890) (lf 9372081028500401651824) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124077) (lf 882787998121885718) (lf 4094124077) (lf 4094124077)) (lf 761937) (lf 3211631)) (node (node (lf 972878685320454280) (lf 141298250973220) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 116561655931012) (lf 127556503011396) (lf 116561655931012) (lf 116561655931012)) (lf 139654084812974) (lf 963862685005930536)) (node (node (lf 1351717) (lf 675614716399370248) (lf 1351717) (lf 1351717)) (lf 1071971074416623758) (lf 3219847) (lf 8043591149838238384156))) (node (node (node (lf 92919001325701) (lf 9371900848231422787630) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702697) (lf 1044913185855520782) (lf 11879702697) (lf 11879702697)) (lf 67626341195859) (lf 3342661)) (node (node (lf 44531361898505) (lf 141296371925000) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 882790197145141274) (lf 4228341791) (lf 4228341791)) (lf 2105553) (lf 3309943)) (node (node (lf 8043492070650799079562) (lf 17248600134) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 40136939708425) (lf 15570108498) (lf 40136939708425) (lf 40136939708425)) (lf 66528305913909) (lf 8043483056850111528976)) (node (node (lf 100067236446375) (lf 9127772168) (lf 100067236446375) (lf 100067236446375)) (lf 14027448465) (lf 3293449) (lf 8043735265026314502172))) (node (node (node (lf 122891) (lf 9372062982216054931510) (lf 122891) (lf 122891)) (node (lf 12416622757) (lf 84670180179988) (lf 12416622757) (lf 12416622757)) (lf 8389369941) (lf 3162451)) (node (node (lf 29139004497941) (lf 10805690382) (lf 29139004497941) (lf 29139004497941)) (node (lf 516145) (lf 1044919783730774042) (lf 516145) (lf 516145)) (lf 136904835670185) (lf 3473789)) (node (node (lf 990895282853224602) (lf 2105462) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 128106595131529) (lf 127551268520018) (lf 128106595131529) (lf 128106595131529)) (lf 140754200363224) (lf 8043492068447412797464)) (node (node (lf 128105521160359) (lf 76973732954124) (lf 128105521160359) (lf 128105521160359)) (lf 64327135158293) (lf 3277079) (lf 6863008537417445982238))) (node (node (node (lf 112711552868493) (lf 9150539933640156676168) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639529) (lf 999444) (lf 8120639529) (lf 8120639529)) (lf 8523604059) (lf 3440993)) (node (node (lf 118209782161559) (lf 17247928340) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450145) (lf 1071946878650302500) (lf 1450145) (lf 1450145)) (lf 16913105068) (lf 702645109250031640)) (node (node (lf 105014032031895) (lf 630578720125583368) (lf 105014032031895) (lf 105014032031895)) (lf 990906280989720716) (lf 115457138711704186634616894) (lf 7822131141761518780444)) (node (node (lf 1342130966965370890) (lf 9396207628) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 65426781003799) (lf 3178789) (lf 8855419026968287068190)))) (node (node (node (node (lf 882795696314450053) (lf 9372026947921477763116) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1071961176731410598) (lf 882783597793673230) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14564384981) (lf 3506477)) (node (node (lf 113810124955787) (lf 10805583988) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094009373) (lf 130851950936086) (lf 4094009373) (lf 4094009373)) (lf 1827037) (lf 3408241)) (node (node (lf 50031738724379) (lf 1071947981584711718) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468216364308684866) (lf 13154336836) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1974385) (lf 1116994970222878778)) (node (node (lf 99517413531813) (lf 693629117190586376) (lf 99517413531813) (lf 99517413531813)) (lf 5436465229) (lf 3293443) (lf 7379535384781250838556))) (node (node (node (lf 110512261177481) (lf 9372080992216517935150) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 1071934784827932686) (lf 11879686289) (lf 11879686289)) (lf 12765696389844770185298) (lf 3260743)) (node (node (lf 82209907429036952849072136) (lf 738678858970333196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341879) (lf 891797396399898650) (lf 8523341879) (lf 8523341879)) (lf 23757406274) (lf 3473785)) (node (node (lf 8043618172539877081226) (lf 141300532674630) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99135754527527676485877768) (lf 999506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69827109511223) (lf 7600842263873569800208)) (node (node (lf 1384489) (lf 74774575988744) (lf 1384489) (lf 1384489)) (lf 16174948553) (lf 3162383) (lf 9298140883638609985564))) (node (node (node (lf 10403045515) (lf 8043708259921224646714) (lf 10403045515) (lf 10403045515)) (node (lf 65424633159703) (lf 90165456699412) (lf 65424633159703) (lf 65424633159703)) (lf 8389369885) (lf 3293523)) (node (node (lf 1243039678521868309) (lf 1071945231530573838) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 96718788214909369626001440) (lf 107763145932836) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136355079848104) (lf 3383707)) (node (node (lf 17044242358287) (lf 2105466) (lf 17044242358287) (lf 17044242358287)) (lf 8560262142083443753096) (lf 69827377979483) (lf 7896026202248525037592)) (node (node (lf 128104447385737) (lf 675616917838544908) (lf 128104447385737) (lf 128104447385737)) (lf 102762974726248130400632900) (lf 3473689) (lf 7600896314765679738910))) (node (node (node (lf 112711552966797) (lf 9372026966613175435342) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639129) (lf 8188231700) (lf 12416639129) (lf 12416639129)) (lf 6376054815) (lf 3539297)) (node (node (lf 963870386017198226) (lf 10805755926) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 565315) (lf 1044925281691566116) (lf 565315) (lf 565315)) (lf 69826572574799) (lf 1116976278525206552)) (node (node (lf 8191210140627843104918) (lf 78074452492296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 61028197523471) (lf 2105473) (lf 9150296715071022415900)) (node (node (lf 11879686309) (lf 76973733462028) (lf 11879686309) (lf 11879686309)) (lf 122060287959238) (lf 3309861) (lf 9372026940224896368670))))) (node (node (node (node (node (lf 17314627594) (lf 9297996775047603634216) (lf 17314627594) (lf 17314627594)) (node (lf 3154436111) (lf 1044913185855012878) (lf 3154436111) (lf 3154436111)) (lf 122060220711062) (lf 3260711)) (node (node (lf 7527046286980775231620) (lf 9372081014206750490710) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622825) (lf 693636813771980822) (lf 16711622825) (lf 16711622825)) (lf 17114587351) (lf 3309923)) (node (node (lf 84628054252200188107210772) (lf 1157552657918656538) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459212463588810818) (lf 11140743206) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 13503584177088541573166) (lf 1116978477548462108)) (node (node (lf 270365) (lf 639585922064695304) (lf 270365) (lf 270365)) (lf 131405666967751) (lf 2105599) (lf 6862963500321660567580))) (node (node (node (lf 40134926082057) (lf 8043618181331607306286) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 8560181040999756775438) (lf 3288719377) (lf 3288719377)) (lf 16711885013) (lf 3473729)) (node (node (lf 927837191354318991) (lf 891801246032773128) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091067) (lf 82471157383190) (lf 16980091067) (lf 16980091067)) (lf 1810649) (lf 3178869)) (node (node (lf 10404369013426366930954) (lf 141300398178372) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13826064583) (lf 13288226886) (lf 13826064583) (lf 13826064583)) (lf 16175194345) (lf 1135043453861691459)) (node (node (lf 98967322140804) (lf 107761266884616) (lf 98967322140804) (lf 98967322140804)) (lf 5436448785) (lf 3482023) (lf 9150422815860589019164))) (node (node (node (lf 900812294652502148) (lf 8043618185729653817398) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1532085) (lf 82471156891668) (lf 1532085) (lf 1532085)) (lf 14765744282) (lf 3539273)) (node (node (lf 7674566190327676371080) (lf 88520082227212) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325103) (lf 10335715354) (lf 12819325103) (lf 12819325103)) (lf 66527500509225) (lf 3244411)) (node (node (lf 85837127663781805736280084) (lf 2105426) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 110514274869385) (lf 15972860014) (lf 110514274869385) (lf 110514274869385)) (lf 1684415537855774774) (lf 9372080975723843518480)) (node (node (lf 89464347826477860678565896) (lf 78074720927756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1522266157846519874) (lf 3490065) (lf 8043537107742221467678))) (node (node (node (lf 42334217707533) (lf 9371927876426256826426) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282290327) (lf 13288128532) (lf 12282290327) (lf 12282290327)) (lf 14832803997) (lf 3391835)) (node (node (lf 47830836387863) (lf 84671052595220) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105535) (lf 11006525476) (lf 2105535) (lf 2105535)) (lf 16980517069) (lf 756683906732064784)) (node (node (lf 52231030431771) (lf 17247977554) (lf 52231030431771) (lf 52231030431771)) (lf 1495245659191222284) (lf 114852675792889672658288700) (lf 9372026936926361485336)) (node (node (lf 7181033517) (lf 882782498282045452) (lf 7181033517) (lf 7181033517)) (lf 14765695172) (lf 3375389) (lf 9150422816960100646942)))) (node (node (node (node (lf 9799024772) (lf 9298140890235679752232) (lf 9799024772) (lf 9799024772)) (node (lf 97318524477583) (lf 82472901722126) (lf 97318524477583) (lf 97318524477583)) (lf 5973401625) (lf 3162411)) (node (node (lf 43432789811215) (lf 9372063002007264231514) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107355) (lf 738672810448420886) (lf 12685107355) (lf 12685107355)) (lf 778333) (lf 3228009)) (node (node (lf 828750302635278472) (lf 11007172644) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 117111478853765) (lf 11141070886) (lf 117111478853765) (lf 117111478853765)) (lf 132507191861423) (lf 783718698635870248)) (node (node (lf 1319069) (lf 74774978134024) (lf 1319069) (lf 1319069)) (lf 131405532684431) (lf 3162371) (lf 6862972507520915324956))) (node (node (node (lf 1188989886728962057) (lf 9371846805035894243374) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703081) (lf 9530408974) (lf 7583703081) (lf 7583703081)) (lf 1794139) (lf 3178821)) (node (node (lf 26939175854093) (lf 141296371646472) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091053) (lf 747682206042079258) (lf 16980091053) (lf 16980091053)) (lf 1777873) (lf 3211639)) (node (node (lf 102815008776331) (lf 13288128545) (lf 102815008776331) (lf 102815008776331)) (node (lf 44535120453701) (lf 13288521798) (lf 44535120453701) (lf 44535120453701)) (lf 9445818464106941382832) (lf 5829873768000938803216)) (node (node (lf 161631833489447) (lf 127552476479496) (lf 161631833489447) (lf 161631833489447)) (lf 14027448525) (lf 3178761) (lf 8043681221830785957916))) (node (node (node (lf 1812045835) (lf 9371900852629469298742) (lf 1812045835) (lf 1812045835)) (node (lf 102266796671122) (lf 10334978068) (lf 102266796671122) (lf 102266796671122)) (lf 6241869901) (lf 3490125)) (node (node (lf 10403111059) (lf 747686058359308302) (lf 10403111059) (lf 10403111059)) (node (lf 17114325175) (lf 84670180638746) (lf 17114325175) (lf 17114325175)) (lf 136905372803273) (lf 3391869)) (node (node (lf 121506572230797) (lf 17248927854) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107132035269) (lf 999540) (lf 128107132035269) (lf 128107132035269)) (lf 113643749955258445950812216) (lf 8043483061248158040088)) (node (node (lf 128104447402149) (lf 693631310173995020) (lf 128104447402149) (lf 128104447402149)) (lf 51132995625029) (lf 3293461) (lf 7600842271570151194654))) (node (node (node (lf 112709673787531) (lf 9372062984415078187066) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639543) (lf 15972810772) (lf 8120639543) (lf 8120639543)) (lf 1826911) (lf 3318163)) (node (node (lf 87421443301523) (lf 2105364) (lf 87421443301523) (lf 87421443301523)) (node (lf 2105533) (lf 11006820388) (lf 2105533) (lf 2105533)) (lf 16913400012) (lf 1080943082922860560)) (node (node (lf 86441664369572614550798358) (lf 17247944820) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14832738501) (lf 140754468700348) (lf 7379409283991684235292)) (node (node (lf 1342130966965370924) (lf 127552744914956) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 52232641470535) (lf 3359007) (lf 8043699237328807100446)))) (node (node (node (node (lf 11074117765) (lf 9371765739143089799212) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 90169483231246) (lf 131403384938639) (lf 131403384938639)) (lf 5973286937) (lf 3309867)) (node (node (lf 96217938927759) (lf 9372081032898448162936) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124061) (lf 108861718052886) (lf 4094124061) (lf 4094124061)) (lf 729169) (lf 3244399)) (node (node (lf 1269787) (lf 1157532867514368038) (lf 1269787) (lf 1269787)) (node (lf 116561924366468) (lf 130855037943876) (lf 116561924366468) (lf 116561924366468)) (lf 131957436039342) (lf 981877083783847976)) (node (node (lf 160531650773029) (lf 84671522357256) (lf 160531650773029) (lf 160531650773029)) (lf 1071978771065200782) (lf 3227907) (lf 6863008536317934354460))) (node (node (node (lf 110512261111941) (lf 9371927869829187059758) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702673) (lf 1071934784022396942) (lf 11879702673) (lf 11879702673)) (lf 52232909905947) (lf 3162439)) (node (node (lf 26939175837705) (lf 725157614727577612) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341883) (lf 882790197279359002) (lf 8523341883) (lf 8523341883)) (lf 1712289) (lf 3342711)) (node (node (lf 8043618172539944263826) (lf 108862456348742) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 57729259986953) (lf 15972810834) (lf 57729259986953) (lf 57729259986953)) (lf 1675407239156768852) (lf 6862900443329807499280)) (node (node (lf 11678318759) (lf 9127804936) (lf 11678318759) (lf 11678318759)) (lf 14027432137) (lf 3326217) (lf 8043744272225569259548))) (node (node (node (lf 221195) (lf 9372080996614564446262) (lf 221195) (lf 221195)) (node (lf 12685058213) (lf 84670314397716) (lf 12685058213) (lf 12685058213)) (lf 6241820701) (lf 3195219)) (node (node (lf 46731190542357) (lf 9530515470) (lf 46731190542357) (lf 46731190542357)) (node (lf 499761) (lf 1044919783864991770) (lf 499761) (lf 499761)) (lf 136355549880520) (lf 3506557)) (node (node (lf 8117414157133615939724) (lf 999457) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8560262142083443769540) (lf 127551536955474) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140754200232120) (lf 7895981166252251250712)) (node (node (lf 128104447402121) (lf 76974001389580) (lf 128104447402121) (lf 128104447402121)) (lf 64327672045637) (lf 3293463) (lf 8043600158137004769310))) (node (node (node (lf 95118293049477) (lf 9372026963314640552008) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120639513) (lf 127550328815636) (lf 8120639513) (lf 8120639513)) (lf 6376087583) (lf 3473761)) (node (node (lf 118209782210711) (lf 17247944724) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105521) (lf 90167738777636) (lf 2105521) (lf 2105521)) (lf 138554572898476) (lf 783709902542848024)) (node (node (lf 122606218076311) (lf 630578722809937928) (lf 122606218076311) (lf 122606218076311)) (lf 1695823) (lf 115457138711704186097745982) (lf 7895918118056491204636)) (node (node (lf 1417261) (lf 9396240396) (lf 1417261) (lf 1417261)) (lf 65426780905495) (lf 3195173) (lf 9150566932148176764958)))) (node (node (node (node (lf 1122313) (lf 9372080991117006307372) (lf 1122313) (lf 1122313)) (node (lf 1071953480082833550) (lf 8560172033800502018062) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14564384969) (lf 3359031)) (node (node (lf 113811198697611) (lf 725156514947497992) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107757) (lf 10067279894) (lf 8389107757) (lf 8389107757)) (lf 1827033) (lf 3457393)) (node (node (lf 32437673615371) (lf 141298385190950) (lf 32437673615371) (lf 32437673615371)) (node (lf 1468220762355195970) (lf 1044942872669470788) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 13577380161132323209296) (lf 1117004865827602499)) (node (node (lf 95119098552453) (lf 693629117324804104) (lf 95119098552453) (lf 95119098552453)) (lf 7583965263) (lf 3318163) (lf 7527109337371195686940))) (node (node (node (lf 110512261243017) (lf 9371765743541136310324) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 693636807732150292) (lf 11879653521) (lf 11879653521)) (lf 12765570287955625000986) (lf 3293511)) (node (node (lf 82209907429036952849055752) (lf 1157515273583230988) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228243487) (lf 891797396534116378) (lf 4228243487) (lf 4228243487)) (lf 1908841) (lf 3506553)) (node (node (lf 1286173) (lf 108862456643654) (lf 1286173) (lf 1286173)) (node (lf 99135754527527676485861384) (lf 130857453863016) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528440148023) (lf 9371765723749927010320)) (node (node (lf 22542605918217) (lf 74774710206472) (lf 22542605918217) (lf 22542605918217)) (lf 14027399313) (lf 3211535) (lf 9371927859933582409756))) (node (node (node (lf 1155085) (lf 8043735281518988918842) (lf 1155085) (lf 1155085)) (node (lf 11437260579666835849238) (lf 90167872618516) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832853205) (lf 3342675)) (node (node (lf 1243039680132481045) (lf 1157555955648282638) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564861) (lf 882795692421578788) (lf 1564861) (lf 1564861)) (lf 1117024664621220008) (lf 3473791)) (node (node (lf 34636696870935) (lf 141302814277714) (lf 34636696870935) (lf 34636696870935)) (lf 1679437) (lf 69827377979451) (lf 9371765728147973521432)) (node (node (lf 6789194545579406164104) (lf 693631313932140556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 120960776315076) (lf 3490073) (lf 7822257243650597011486))) (node (node (node (lf 6346382602072256233604) (lf 9372081009808703979598) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622839) (lf 7231817313704694988822) (lf 16711622839) (lf 16711622839)) (lf 8523603999) (lf 3162467)) (node (node (lf 963870386419851410) (lf 17248206870) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 581699) (lf 1071946879455838244) (lf 581699) (lf 581699)) (lf 69826572574767) (lf 1143997876692082712)) (node (node (lf 8191210140627843104910) (lf 639585919380340744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 61029271330831) (lf 1056895) (lf 9297870667660967264284)) (node (node (lf 12684992677) (lf 693632409685622798) (lf 12684992677) (lf 12684992677)) (lf 999917878962077846) (lf 3326245) (lf 9372080983420424912926))))) (node (node (node (node (node (lf 1138821) (lf 9371783751342576058408) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 78073110364174) (lf 7449468967) (lf 7449468967)) (lf 5973401685) (lf 3309863)) (node (node (lf 7527046286980976582788) (lf 9298239996915272777818) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1531963) (lf 693636813906198550) (lf 1531963) (lf 1531963)) (lf 14967038111) (lf 3342691)) (node (node (lf 84628054252200188107210760) (lf 141297579884570) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459212463857246274) (lf 127554489745446) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 13503584176538449985582) (lf 1080950779504255006)) (node (node (lf 270361) (lf 693629111150739464) (lf 270361) (lf 270361)) (lf 114912858267791) (lf 2105597) (lf 7379472334386467536924))) (node (node (node (lf 1188972293469110281) (lf 9371783754641110941742) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3288702993) (lf 891790799464349710) (lf 3288702993) (lf 3288702993)) (lf 14564368537) (lf 3506497)) (node (node (lf 927837191354310794) (lf 10805641224) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058221) (lf 82471291600918) (lf 12685058221) (lf 12685058221)) (lf 1810641) (lf 3277173)) (node (node (lf 102814874558611) (lf 141300398456900) (lf 102814874558611) (lf 102814874558611)) (node (lf 14362935495) (lf 127556637229126) (lf 14362935495) (lf 14362935495)) (lf 16175194321) (lf 1144050653250650179)) (node (node (lf 98967590576260) (lf 882780299258789896) (lf 98967590576260) (lf 98967590576260)) (lf 7583965257) (lf 3514795) (lf 9297996768450533867548))) (node (node (node (lf 900812294652559497) (lf 9297996782744185028662) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1532087) (lf 82471559544852) (lf 1532087) (lf 1532087)) (lf 14899962010) (lf 3375437)) (node (node (lf 7674638256168252850316) (lf 141296640360460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325087) (lf 10335731738) (lf 12819325087) (lf 12819325087)) (lf 1621361844068098088) (lf 3277179)) (node (node (lf 85837127663781805736280076) (lf 15570575464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107132035271) (lf 15972876398) (lf 128107132035271) (lf 128107132035271)) (lf 2039929) (lf 5829873772398985314328)) (node (node (lf 97318121824421) (lf 639588118403596300) (lf 97318121824421) (lf 97318121824421)) (lf 1744981) (lf 3522833) (lf 6862963501421172195358))) (node (node (node (lf 42334217805837) (lf 9298239979323086733370) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 108859839004692) (lf 105015642742935) (lf 105015642742935)) (lf 16980353229) (lf 3440987)) (node (node (lf 1252047977422454807) (lf 141300398063636) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548473) (lf 127554355527716) (lf 1548473) (lf 1548473)) (lf 16980517037) (lf 954842291477438480)) (node (node (lf 52228882882575) (lf 141302814376040) (lf 52228882882575) (lf 52228882882575)) (lf 12249052440094493409292) (lf 14020102025499227422780) (lf 9372080980121890029592)) (node (node (lf 3959791627) (lf 882782500563746828) (lf 3959791627) (lf 3959791627)) (lf 120960776315076) (lf 3391773) (lf 9297996769550045495326)))) (node (node (node (node (lf 9463472261) (lf 9371927866530652176424) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 8559964868217642598414) (lf 131403519221927) (lf 131403519221927)) (lf 8120901717) (lf 3195179)) (node (node (lf 43433863553039) (lf 9372081016405773746266) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325083) (lf 107762206408726) (lf 12819325083) (lf 12819325083)) (lf 778329) (lf 3309929)) (node (node (lf 972878685320454294) (lf 17248321572) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 116561924391109) (lf 108864805060676) (lf 116561924391109) (lf 116561924391109)) (lf 140203773255855) (lf 918826688061136936)) (node (node (lf 1319065) (lf 5682272789415183171592) (lf 1319065) (lf 1319065)) (lf 1071978771065200838) (lf 3187075) (lf 8043564128240474112028))) (node (node (node (lf 84122371432581) (lf 9150539919346505515054) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703057) (lf 9530425358) (lf 7583703057) (lf 7583703057)) (lf 67626206978131) (lf 3195205)) (node (node (lf 44531361898509) (lf 1157552656710696968) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091037) (lf 107762474844186) (lf 16980091037) (lf 16980091037)) (lf 2105561) (lf 3252619)) (node (node (lf 120407194820747) (lf 13288874054) (lf 120407194820747) (lf 120407194820747)) (node (lf 48933166964805) (lf 13288554566) (lf 48933166964805) (lf 48933166964805)) (lf 68727597867093) (lf 6862891436130552741904)) (node (node (lf 161631833538599) (lf 130851011411976) (lf 161631833538599) (lf 161631833538599)) (lf 14027448521) (lf 3211529) (lf 8043699236229295472668))) (node (node (node (lf 106507) (lf 9298140897932261146678) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 84667898478612) (lf 1482805) (lf 1482805)) (lf 8389369947) (lf 3359055)) (node (node (lf 1237139) (lf 891801246435426318) (lf 1237139) (lf 1237139)) (node (lf 12819226783) (lf 84670314856474) (lf 12819226783) (lf 12819226783)) (lf 136905372803241) (lf 3416479)) (node (node (lf 121508719730843) (lf 2105460) (lf 121508719730843) (lf 121508719730843)) (node (lf 128107668906181) (lf 999542) (lf 128107668906181) (lf 128107668906181)) (lf 113643749955258445145505848) (lf 6862900447727854010392)) (node (node (lf 97318121824393) (lf 9395404812) (lf 97318121824393) (lf 97318121824393)) (lf 64327135158341) (lf 3162391) (lf 8043564129339985739806))) (node (node (node (lf 112711552835723) (lf 8855365006862502707272) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639541) (lf 950292) (lf 8120639541) (lf 8120639541)) (lf 6376087639) (lf 3375457)) (node (node (lf 100615985504407) (lf 17247649812) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515681) (lf 11006853156) (lf 1515681) (lf 1515681)) (lf 16913399980) (lf 1116971880478695440)) (node (node (lf 86441664369572614550765582) (lf 17247977588) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 13758931085) (lf 2089087) (lf 7526983236581629083676)) (node (node (lf 1342130966160048138) (lf 130851279847436) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 65426781003847) (lf 3408159) (lf 8043708244528061857822)))) (node (node (node (node (lf 13221601413) (lf 8043618180232095678508) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 91268994875406) (lf 131404458745999) (lf 131404458745999)) (lf 8120901657) (lf 3326251)) (node (node (lf 113811198713999) (lf 88520082333708) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 10067001366) (lf 8389107771) (lf 8389107771)) (lf 1056849) (lf 3285391)) (node (node (lf 32437673631771) (lf 11141390374) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 13154287684) (lf 1630279) (lf 1630279)) (lf 1144046262788145326) (lf 1080956277062393896)) (node (node (lf 160532187643941) (lf 693629114908885000) (lf 160532187643941) (lf 160532187643941)) (lf 8781650092566125265038) (lf 3252619) (lf 8043600157037493141532))) (node (node (node (lf 92919001391241) (lf 9372026949020989390894) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 78073110872078) (lf 16174686383) (lf 16174686383)) (lf 67626341195803) (lf 3211591)) (node (node (lf 44531361882121) (lf 141296639574028) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309039) (lf 108861986488346) (lf 4228309039) (lf 4228309039)) (lf 9445732885817342951584) (lf 3408249)) (node (node (lf 8043618172539944263818) (lf 1157552660871446598) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57729259970569) (lf 950354) (lf 57729259970569) (lf 57729259970569)) (lf 1675405039931916340) (lf 8043492064049366286352)) (node (node (lf 12215189671) (lf 1044909887320637448) (lf 12215189671) (lf 12215189671)) (lf 16174948557) (lf 3195149) (lf 8855419025868775440412))) (node (node (node (lf 9597722763) (lf 8043681238323460374586) (lf 9597722763) (lf 9597722763)) (node (lf 103366442524836) (lf 84670582833172) (lf 103366442524836) (lf 103366442524836)) (lf 8389369933) (lf 3227987)) (node (node (lf 46732801155093) (lf 17248141326) (lf 46732801155093) (lf 46732801155093)) (node (lf 466993) (lf 84670315135002) (lf 466993) (lf 466993)) (lf 136355549880488) (lf 3539325)) (node (node (lf 990895282853224588) (lf 1319034) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7969930299079227113608) (lf 130850071887954) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1153058409375531192) (lf 7600842268271616311320)) (node (node (lf 97318121808009) (lf 82472767504396) (lf 97318121808009) (lf 97318121808009)) (lf 51132995510293) (lf 3408153) (lf 7379535385880762466334))) (node (node (node (lf 112710479093893) (lf 9372081006510169096264) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639157) (lf 7785299988) (lf 12416639157) (lf 12416639157)) (lf 6376054863) (lf 3490145)) (node (node (lf 819742003801809042) (lf 17247977492) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2105505) (lf 90167872995364) (lf 2105505) (lf 2105505)) (lf 1957999) (lf 981868287690825752)) (node (node (lf 105014032031887) (lf 639585915219591176) (lf 105014032031887) (lf 105014032031887)) (lf 44535523106831) (lf 140754602934462) (lf 8043492070646436053020)) (node (node (lf 3020201997) (lf 1044912086343893004) (lf 3020201997) (lf 3020201997)) (lf 119311441649815) (lf 3227941) (lf 9298140884738121613342)))) (node (node (node (node (lf 22541666230281) (lf 7822230230848925761582) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176731410574) (lf 8781532962685419290638) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16711885015) (lf 3350935)) (node (node (lf 783713206245908618) (lf 1157502079175065608) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107741) (lf 10067296278) (lf 8389107741) (lf 8389107741)) (lf 1827025) (lf 3482023)) (node (node (lf 50029859659787) (lf 1157533969039278148) (lf 50029859659787) (lf 50029859659787)) (node (lf 1468220762757849154) (lf 1071964470836346948) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 13577380161132323012656) (lf 1117005965339246659)) (node (node (lf 99517145063557) (lf 90169080578056) (lf 99517145063557) (lf 99517145063557)) (lf 5436465169) (lf 3326211) (lf 7600896313666168111132))) (node (node (node (lf 756688309946753156) (lf 8043618184630142189620) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686377) (lf 882787994900283412) (lf 16174686377) (lf 16174686377)) (lf 12765696389844770185242) (lf 3342663)) (node (node (lf 79724190736521) (lf 10805673996) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341871) (lf 10335436826) (lf 8523341871) (lf 8523341871)) (lf 66528037642313) (lf 3539321)) (node (node (lf 15944730714125) (lf 671777) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912455614661) (lf 15570206824) (lf 114912455614661) (lf 114912455614661)) (lf 1684415537923154006) (lf 8043618164838932889616)) (node (node (lf 57727112241189) (lf 1044909888260341768) (lf 57727112241189) (lf 57727112241189)) (lf 50033618231379) (lf 3244303) (lf 9372026939125384740892))) (node (node (node (lf 15944059559947) (lf 8855419042361449857082) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416639143) (lf 90168141053972) (lf 12416639143) (lf 12416639143)) (lf 14832853197) (lf 3424597)) (node (node (lf 1243039680132513813) (lf 141296774578190) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564857) (lf 882795694837497892) (lf 1564857) (lf 1564857)) (lf 8255299691) (lf 3506559)) (node (node (lf 52228882915351) (lf 17247928402) (lf 52228882915351) (lf 52228882915351)) (lf 1495245659191222340) (lf 68727731871803) (lf 7822257240352062128152)) (node (node (lf 8560118009301034123400) (lf 90169349013516) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 120960776315076) (lf 3522841) (lf 7896044219945569435678))) (node (node (node (lf 7526974222789667537028) (lf 9372026969911710318676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622761) (lf 7305604289999667413014) (lf 12416622761) (lf 12416622761)) (lf 14967070935) (lf 3195235)) (node (node (lf 1253401) (lf 1157552657650221078) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 107763280150566) (lf 680003) (lf 680003)) (lf 62129856700463) (lf 711654507528044572)) (node (node (lf 8191210140627843072142) (lf 8559928836122088685576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12322920488879407095878) (lf 1056893) (lf 9371657643955939688476)) (node (node (lf 11611185293) (lf 882783596853755918) (lf 11611185293) (lf 11611185293)) (lf 122060287959190) (lf 3162407) (lf 9371729708147047514152))))) (node (node (node (node (node (lf 1204357) (lf 9371846801737359360040) (lf 1204357) (lf 1204357)) (node (lf 7449468943) (lf 78073244581902) (lf 7449468943) (lf 7449468943)) (lf 5973401673) (lf 3326247)) (node (node (lf 1171471) (lf 9372026973210245202010) (lf 1171471) (lf 1171471)) (node (lf 4228341787) (lf 90170020102166) (lf 4228341787) (lf 4228341787)) (lf 17114587343) (lf 3178857)) (node (node (lf 84628054252200188107194376) (lf 1157516374705487908) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747322053) (lf 11141021734) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735759) (lf 1116979577060089886)) (node (node (lf 270353) (lf 9126969352) (lf 270353) (lf 270353)) (lf 131406606491847) (lf 2105593) (lf 8043555121041219354652))) (node (node (node (lf 1188989885655154697) (lf 7600959373956556062766) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7583703085) (lf 9530130446) (lf 7583703085) (lf 7583703085)) (lf 16711885001) (lf 3522881)) (node (node (lf 1187857) (lf 9127862280) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 90170288537626) (lf 12685058205) (lf 12685058205)) (lf 2105565) (lf 3309941)) (node (node (lf 120407060603027) (lf 141300398473284) (lf 120407060603027) (lf 120407060603027)) (node (lf 14362984647) (lf 130855172161606) (lf 14362984647) (lf 14362984647)) (lf 16175194289) (lf 6346364587667236257808)) (node (node (lf 1368103) (lf 108860778528776) (lf 1368103) (lf 1368103)) (lf 5436416017) (lf 3547567) (lf 9371783744745506291740))) (node (node (node (lf 1138699) (lf 9371846809433940754486) (lf 1138699) (lf 1138699)) (node (lf 1499283) (lf 882790193923571732) (lf 1499283) (lf 1499283)) (lf 1810525) (lf 3391821)) (node (node (lf 7674638256168252850312) (lf 88520082276364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 10335764506) (lf 12819292335) (lf 12819292335)) (lf 1621357445551554600) (lf 3342715)) (node (node (lf 85837127663781805736230924) (lf 17248878696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128107668906183) (lf 15972909166) (lf 128107668906183) (lf 128107668906183)) (lf 66528440393833) (lf 6862891440528599253016)) (node (node (lf 101716168335525) (lf 8559928838321111941132) (lf 101716168335525) (lf 101716168335525)) (lf 48933972369477) (lf 3178773) (lf 8043555122140730982430))) (node (node (node (lf 9887797112474236461066) (lf 9372026955618059157562) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 855785096552431766) (lf 671764) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738461) (lf 3473755)) (node (node (lf 1252047979033067543) (lf 108862456250388) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548465) (lf 130852890460196) (lf 1548465) (lf 1548465)) (lf 16174915757) (lf 963849490866397200)) (node (node (lf 86440483642843358226989070) (lf 141302814392424) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 14027432133) (lf 14020102025498824769596) (lf 6346391615862070296604)) (node (node (lf 7181017099) (lf 108861046964236) (lf 7181017099) (lf 7181017099)) (lf 1761367) (lf 3473693) (lf 9371783745845017919518)))) (node (node (node (node (lf 11074084997) (lf 9372026945722454507560) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 84671925010446) (lf 105015105872015) (lf 105015105872015)) (lf 5973385241) (lf 3244331)) (node (node (lf 9961593097067841052682) (lf 9372063014101892137072) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 104466222637210) (lf 882787995840184342) (lf 104466222637210) (lf 104466222637210)) (lf 778321) (lf 3342697)) (node (node (lf 7969822190145161576584) (lf 1157552658589745188) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 112163609419908) (lf 13154009156) (lf 112163609419908) (lf 112163609419908)) (lf 139654084813006) (lf 927833887450095656)) (node (node (lf 1319057) (lf 82472499068936) (lf 1319057) (lf 1319057)) (lf 999913480378695822) (lf 3195139) (lf 6862999529118679597084))) (node (node (node (lf 110510650499205) (lf 9298113871936450363438) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702701) (lf 9530458126) (lf 11879702701) (lf 11879702701)) (lf 51133398278171) (lf 3293509)) (node (node (lf 26939175854089) (lf 88519813791752) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341815) (lf 882790194863439898) (lf 4228341815) (lf 4228341815)) (lf 1777825) (lf 3277175)) (node (node (lf 6862900449933387776138) (lf 13288611910) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 57729259987013) (lf 108859570667590) (lf 57729259987013) (lf 57729259987013)) (lf 68727597867061) (lf 7379400270195359711248)) (node (node (lf 100617059377319) (lf 9127755784) (lf 100617059377319) (lf 100617059377319)) (lf 16174948559) (lf 3227913) (lf 8043708243428550230044))) (node (node (node (lf 1812062219) (lf 9372026953419035902006) (lf 1812062219) (lf 1812062219)) (node (lf 64324987297813) (lf 1044919782924828692) (lf 64324987297813) (lf 64324987297813)) (lf 6241869853) (lf 3457359)) (node (node (lf 1269907) (lf 9529729038) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 8781695098869074690074) (lf 17114325167) (lf 17114325167)) (lf 132506789159081) (lf 3441021)) (node (node (lf 990879889489084556) (lf 1319030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119310502109321) (lf 1071984262045827154) (lf 119310502109321) (lf 119310502109321)) (lf 113643749955257345633878072) (lf 7895918115857467949080)) (node (node (lf 128104984289447) (lf 1044912086343385100) (lf 128104984289447) (lf 128104984289447)) (lf 46734814781461) (lf 3211543) (lf 8043591150937750011934))) (node (node (node (lf 112710479126669) (lf 9371873840927309676616) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825541145) (lf 966676) (lf 3825541145) (lf 3825541145)) (lf 6376087631) (lf 3408225)) (node (node (lf 118208171548823) (lf 141302814277652) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105529) (lf 1044925280483426340) (lf 2105529) (lf 2105529)) (lf 16107798700) (lf 1143993478645571600)) (node (node (lf 87421577519247) (lf 76974940848136) (lf 87421577519247) (lf 87421577519247)) (lf 14832738445) (lf 69827243729007) (lf 7600770212876601507868)) (node (node (lf 1342130966965354506) (lf 9396191244) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 47834326425623) (lf 3490079) (lf 8043735266125826129950)))) (node (node (node (node (lf 13221798021) (lf 7527172396562072010796) (lf 13221798021) (lf 13221798021)) (node (lf 855780697969049742) (lf 107761669537806) (lf 855780697969049742) (lf 855780697969049742)) (lf 103972048106303450790821912) (lf 3457325)) (node (node (lf 96217938911371) (lf 141302814277665) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107765) (lf 127553416003606) (lf 8389107765) (lf 8389107765)) (lf 106390194915959185433296928) (lf 3342703)) (node (node (lf 50029859676187) (lf 17248337958) (lf 50029859676187) (lf 50029859676187)) (node (lf 47834058006599) (lf 13154304068) (lf 47834058006599) (lf 47834058006599)) (lf 139654017433774) (lf 1116988373153112110)) (node (node (lf 160532187676709) (lf 8559982879317617229832) (lf 160532187676709) (lf 160532187676709)) (lf 1071978770998018190) (lf 3260675) (lf 9371765730346996776988))) (node (node (node (lf 110511187435657) (lf 9372062977818008420398) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 1044913186795225102) (lf 11879686313) (lf 11879686313)) (lf 67626072694811) (lf 3227975)) (node (node (lf 82209907429036952849072140) (lf 1157507577001721868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309023) (lf 891797394118197274) (lf 4228309023) (lf 4228309023)) (lf 876611) (lf 3449251)) (node (node (lf 8043618171440365453450) (lf 1071965573770756166) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874249) (lf 966738) (lf 57729796874249) (lf 57729796874249)) (lf 69827109511255) (lf 7379472327789397770256)) (node (node (lf 12215238823) (lf 1071931485487513608) (lf 12215238823) (lf 12215238823)) (lf 14027432081) (lf 3244301) (lf 9150566931048665137180))) (node (node (node (lf 10403029131) (lf 8043699252721969889338) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 11006148628) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3277139)) (node (node (lf 46732801187861) (lf 1157552657113350158) (lf 46732801187861) (lf 46732801187861)) (node (lf 1056817) (lf 91270471270436) (lf 1056817) (lf 1056817)) (lf 131957033337000) (lf 3359103)) (node (node (lf 1302559) (lf 1056890) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769480) (lf 1071984262851182696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1153058409375531192) (lf 7822230218754297856024)) (node (node (lf 101716168319113) (lf 675616915422625804) (lf 101716168319113) (lf 101716168319113)) (lf 64327135043605) (lf 3424537) (lf 7527109338470707314718))) (node (node (node (lf 112711552835717) (lf 9372081008709192351820) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639145) (lf 7919517716) (lf 12416639145) (lf 12416639145)) (lf 8523604055) (lf 3514795)) (node (node (lf 963857191877664914) (lf 1157515274254319638) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9445588753034933305504) (lf 1044925281423130660) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 62129856929839) (lf 1080947480969371672)) (node (node (lf 122606218076303) (lf 7231763262812585050120) (lf 122606218076303) (lf 122606218076303)) (lf 52232104501263) (lf 1153061708313116862) (lf 8855148809891132719132)) (node (node (lf 11068316686594672459788) (lf 1071933684510769164) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 122609976533143) (lf 3260709) (lf 9371927861033094037534)))) (node (node (node (node (lf 40133852274697) (lf 9371756733043346669614) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715618958) (lf 882783600209592334) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14564384921) (lf 3408193)) (node (node (lf 927828394321764490) (lf 141296371138568) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107381) (lf 10067329046) (lf 12685107381) (lf 12685107381)) (lf 2105567) (lf 3506545)) (node (node (lf 50031738740763) (lf 13154656324) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393167559) (lf 107760059039812) (lf 118211393167559) (lf 118211393167559)) (lf 111225898279995991730552880) (lf 1117009263874179139)) (node (node (lf 98967590600869) (lf 738665111182671880) (lf 98967590600869) (lf 98967590600869)) (lf 5436448841) (lf 3350935) (lf 8043618171436002656284))) (node (node (node (lf 900803498022609028) (lf 9372026952319524274228) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282405011) (lf 10066509844) (lf 12282405011) (lf 12282405011)) (lf 14899970267) (lf 3457353)) (node (node (lf 97316511015053) (lf 17248124940) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341855) (lf 127553684439066) (lf 8523341855) (lf 8523341855)) (lf 66528037642281) (lf 3187075)) (node (node (lf 51129237069845) (lf 1318994) (lf 51129237069845) (lf 51129237069845)) (node (lf 119310502125765) (lf 15570223208) (lf 119310502125765) (lf 119310502125765)) (lf 1684415537923153974) (lf 7527172381168909221904)) (node (node (lf 57727112241161) (lf 74774978920456) (lf 57727112241161) (lf 57727112241161)) (lf 1522263958689046594) (lf 3408145) (lf 9372080982320913285148))) (node (node (node (lf 24740957921293) (lf 9150566947541339553850) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 11140382740) (lf 101717107859607) (lf 101717107859607)) (lf 14832804045) (lf 3293529)) (node (node (lf 1237015) (lf 141297310679060) (lf 1237015) (lf 1237015)) (node (lf 1564849) (lf 882795695105933348) (lf 1564849) (lf 1564849)) (lf 909419) (lf 3539327)) (node (node (lf 34636696870927) (lf 10805493842) (lf 34636696870927) (lf 34636696870927)) (lf 12249052440094493409292) (lf 69827243499579) (lf 8043618169236979400728)) (node (node (lf 8560118009301034107016) (lf 91268860657676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14765719765) (lf 3277083) (lf 8043618172535514284062))) (node (node (node (lf 7527046280383705464964) (lf 9372081013107238862932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622837) (lf 84672461881366) (lf 16711622837) (lf 16711622837)) (lf 14967070927) (lf 3228003)) (node (node (lf 13745439023113) (lf 141297311449110) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 882796791933206566) (lf 1613893) (lf 1613893)) (lf 69826438324303) (lf 837755297094647836)) (node (node (lf 1318945) (lf 8781289765007005958152) (lf 1318945) (lf 1318945)) (lf 12322848423588720590862) (lf 1056889) (lf 6862945485923151052828)) (node (node (lf 846773498580074636) (lf 9529622542) (lf 846773498580074636) (lf 846773498580074636)) (lf 118761685827734) (lf 3211559) (lf 9371765736944066543656))))))
set_option maxRecDepth 524288 in
private def p19823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef422c80d1100e179408146218c420b6260ac8b101fe23c25fdc2f500aa2fea608c0e100f12e3e1f2825510fa2e3c41f4c0d8716143a2f1cc0b019a303460580df00b616242c184a7093e0bd4005805500ae2fbc09487bd0ff2304403c80f1110211e460985850b061624448829d08b2060c17582e3028a178c2d485eb02d60ac41478866982316142c1858911220a7422c8183094e127c15b8c15028a178c2d485eb02d611cc6084c158b061624253849f1825186e36c861a920b160c2c482f502521fe4253849f120a304e08b8c118882221a607c5830b1216144488587111e12b4253852d07be21f2606c4ad05ea0bbc006811097df129c17a82eb17dd302e17a82ef095a0432604c4b1180f129c1b84c058cee176a260c8b106622492010c4c10041201e14e81468c1f14bc30744c38b12160c40384bd0985201e2c48583100e21ca601c2f305de2f325f8c4bf17e1300624b86718bae1adc33845a38b4617025ffc1070bca051a355c6c10d552ff61c9832697f7015c09444c38986203a403c4bf100d008601088ac97f316242c384db0b06223c3b1880f10e6130c01188ac97ef16242c384b1095a0d542694b8f8a5e2e3a5fac81303292fce2c4858703a613522d3c5a70b892fc600e88ac96e32dc425c4bef80ae05425f6c5890b0e072c26a49118c560c12428c67b097117962f286cd0ba9213e2d1869a909716242c389651222076426d463f8a9e0cec35c869d0c7d211e006800a8fff12b417a82ef170204323cbc0cb001518ce5c186328eb712b417a82ef022101e62c1858710a216242c284ad094e13ac03c840d0822212c423830707b91cee11683a90a41183e14b856680f316242c284eb09da160c25382f505d6183c39d879700f2055239dc73b0b06161c4288589109e16144298579095a0bd41778459053a159c5f586cb05aa09c413985a10ffe1d6c34c81110a4200ec1d288468c1f160c2c388510b0a214c25684a70a5a183a5f5c29d08b2153c2b386b510771b3436548138bf218be335862e8e77160c2c4884f0b0e214425e88470b0a13b4275883b06da0c1c2c2858310a6161c428884b0a5a204c39d483b8b061624427858710a212fc3ff82ef05d620ec5f4c19904a925762d385dc9077160c2c388510b0a214c41d852f12ba12b425383db124a212c1e788f097cf23cc2a388ee97cb033c1474b8d82a2246e067800a8c5712e431588218d7e19ea39dc58305d6129c17a81550f2e2314478813d0e762412409c8c50b06208440987969043129c17a82eb02a9204e0678905027a23c239dc583094e0bd417588f102aa1e5c39d800b1026160c25682f505de2e34007884b0222034c3ad4813918a160c17982eb1236244239dc8c50b0612c417a82f305d6208402c80c517ca06d439d81c900be07fc409491b83fe07d440948219236160c17982e300b2237410b820310412f9646e858309620bd417988b1018e02a439d4be380b204e25f0c5890b0a13aa32bc3c30b2f000c32b86950b2d2f7e0b78130976312c42568015001a0d622c5c0030056162c2d5c6bf0b55181e3038bb106352f7602c800a8f13093c0cb42c58b06121c25a412b858a04ac0bd4557899a155a14dc29b052a0a443c4429b8f060a6c3d24bdb8afe1024236849697a30ecc5e8412985c6127c0bd4125825204940054bd980ae01fa5ebc18b02a12f560c582a105820bda5e8c30706a904d621083de826704d40048132979711fc5e88bca97a70c1c22f837097a3116c22e8312979f187c16c4b6789722d9c0f64bcb875a2f2c25a4bcd8332077a5e5c33f071d2f2602b807a8ceb169c33c45a58b4a19d424b48bb853611540fb83650c32192e33b864a8daf1b6436b45cf8d82173a268c4d10aad22e611b82a5033222ec45c82f6978f08dc152819903fd2f160c6810f095a0bda085c18d02152e9e5d385ce821f063408745bd8d5a16f25e1c6cd0bc92f0616c869b0d3a188a5dfc6550d5a1b0a326c6d90c992ef62ff81a88cfb19f425c4bbb8c06174634a85d0975310dc5d4463b8cd618ea5dccb890bf921c62c384ad094e0f941eb8870976f01545c8459f8b3e18525dac5990c252ece2cf86069763167c31e45bb8d8216ea5d7c2fb0b12161c26984d5065206e418c81a9175b18ec33586049757165c0014ba985fa0fb418e83c30c6b18d45d3c6c10ca52e96182858d8c5616345d1c58b0005183e1ef884a8b2b183c0c985950be92e8617e83cd173117ee2cf85fa973f137c5b643c185fa0f025cecb890c152d7626f8b5c97372e0c3284b7b80062dec0cb45c78d7e171a32cc66b0cb11a0634084b8973312e41e086818d022e5e34a8656972b0d042694b93840a07b22ffc4b90bfe1b0433e4209841206b25c8c01500152e3e06a88f0971b12b4253801707c9037609e80dc8b2316442ff81aa97171a0425c4b898d7e17c25c3c0bd170b015405045938b26000a5c1c6bf0c552dce5b985fe8b3712e434185998b3616640014b81819a002a5bfc19516fb000c5bdc5f10d7e162a5bcc05500152dde18e8b758c6a2dce2c8858f8b1e000a5b8c67d16df1b0431a4b6d89722d9c0f84b6b8d5a183a5b4c5950cff19fc25c4b5d96ba12e45b3c60f16cb1ab433f4b638c1a2d8636085fe96bf014c10284df03e12d76029820503e12d6e17d893096b30e9411584c10a3d) (ReplayFast.packedGroup 6 0x21d4208809b074a006c2c48579030a09cc08285db0bba19dc31486bb0c86153c19d82ff07a6136c0ec851b8b0a160c2c38893095a129c17782eb04aa0f9428ac8410a6221fa1e9c5850b06161c449857904e621d4208801b02d2037c0c281050bb619dc04d83a50bba18a432183390cf21a7c258849f11ae0f4c24b837710f60e5427a851a87a7026c2c2858310ea0e9400d85871126104406f818504e604142ee86290c860cec17f85790bb619dc35d854f095a129c1e982ae82d316142c182f5093e0b8c0be87fb18161d940b4851511f905a62c1858518161d9443a801b0b12161c26d81d90ac616142c18587112609cc04d8579095a129c17782eb04aa21042a5816911e20bfc06a82ae8ac7160c2c28c0b0eca127c17182f502fa1fec28a88f68a9716142c1849f05c60bd40be87fb049e237c28ac5850b0612b424f84c381c60d7a10fc395043e16142c1887b013620e427e85850b0621ec2c488390a2a023446d448d8d3e11e633b85c2881308b41d480b682cb05f40b287fa87bb19dc34f873a86bf100444142978b0e0a5a168c5830b0a1d9417a84ad094e0bac60d81510f7e0ad606982af87ba21fa14bc58909a509b6225835e84d72fc4408416b84e209cc408803b0ec905a61d284bd082218fa010c02110e9059e0088343061d050e33b85e8825b16242c384d4821f043c3dd87a7023e1df2087c10f0fce045c431412b9182240c09e88ee82532f04290412586860102089c09b0b0e160c43584bf1009043e08c81150fed03be14481ee813716242c184a705ea0bac092809b02aa1ef2076c343007d026e5f085830b0e162444782f305c60bac177809b01be03b45e2876309620bd409280c90e82161444880ef0a5a14bc43e883f17a621cc5fc801f113a017c5f4881881df160c2c482f305c60bac177809b01be03b45e28c150ec503b62c18589003603b4056887c81db026c06f85830b12129c24f82f505c603b4089817918261fe2076c5830b0e162444785851122026c06f829d08b212b417a82ef01da10340c1827301a6041c2f2814281db04343b140ab8b121614279409b8136168436585850b061624448829d08b2161c4478579015a02ac43e40eb80b21e5a056c4ad094e0f7a055c52d0acd026e2c18589030604942c3888f096212b425382f505e6175404d8763082a09cc08281030036034c064887d0e82007c43983e5060e2f8204dc4ad05ea0bbc08686b5024a160c2c38589111e15e425882f505e603bc440840901361d040648297006a00dc40784db04e22304477854d027a02b204dc5830b0e162444780ef110202ac41f8169013609c4075880e8137160c2c480ab107e03bc440861f030616142c1858911220a742bc816905b219bc25682f505de0bac08880eb0136003c12a409b85ea0bbc2568111014e01043ff85830b0e162444784090b0a224422c8183024a15e4258849f01da1fe423c82bb092e20d41ce8be110f2302404d8343071d03b62c48583093e0bd40768079055e0ad44338835012e04aa075c2f505de12b4088801b0b06161c2c4888f081219bc2df8585112211640c18579007600c443983a7092e2f6c05c8479110e021c3fc80eb025204b400540ef8b06162430f858511220a740c18587111e15e407780f10ff201e413582b705b2160c2c480ab107e17b40c181250b0e223c25884ad05ea0bcc1778111021e05a43a08035018a0a5c26d808711de230409e816682d304942c48583045208944078bc71031043e2c48583006e00ec3a08229101d02ae30f85ed0baa16142c1858911220a740c181250b0e223c2bc84b105ea0bcc136816b0ec605a42468409082222044398c0b01de03c43fc8079056e0b640b68087018a1d0426185890b0612b417782d1045202ac407816d00761fe4077810e8987160c2c48587111e05a420888730812220424685d502d61d8c136861f0bda1614448829d030604942bc88b701de03c43fc8079056e0b640b68229015e203c01d889c82d3160c2c48587111e1614448852f024a05a44624297806a00dc261416985ea0bbc2c185890b0e223c2ea816b0ec612b414b810d04da1614448852f0af21ad42a5861f0bda0a740c1812509620bcc09e80ad110203bc07887f900f20adc0b382d9010e02ac2b140ad8cde17b42c285830b12224422c8183024a161c447857909620bd4179853b00f203b43fc8479092e05a404380ad0ac703143a042978b06161c2c4888f0b0a224429788f082d709b40c1841501a2040a092c5850b0616244488587111e016c2f18763030a105413988ff107e241460b8905171e160c2c48bfb0ff2178c3b18185094e0bd417581510226015c09282970016219c3648127056216a444385eb08e605aa14bc5850b0616244488587111e23fc41f852f052e2e3c2bc8057024a002c4338127110e11342ae8562900f061422c80d1100d24162c485830bc61d8c5fd87f901c6220406f84ad093e0ff247fcb8f0b0616245fd87f90bc61d8c60789050016033411f8c1111fd24162c18589094e0bd4175805500ae054448287bc97cf2f9c4784bff830a2ffa60dc0cb1833015c00545d78d6e175a5c7c5830b122e3a5fdcbfb0b06162449c800b171f005400985e30ec616144488587111e12b425382ef05d62e3a49cc49f05ea0b8c06680cf02f113062608938982f)) (q (ReplayFast.packedGroup 6 0x129c17580730012033c3ff83df02d605443b2887f01a61efa039c34305de160c2c285871126026c04b84bf1022008406b801705ea12b425382eb176e002c02c81530f7e04440b5876501a6034443f80731081025e1a180d7002e16142c182f305de04d440881dd115a00842c2858305ea12b417788ef02221d9407f88fd019a098c00580f5012e06da09ac0d7002e16142c185871126026c17a84b1094e0bcc0dc81a10eb61d945f88743019201c409a831281af16142c185871126026c17982ef03be204425f80d682cb16242c38b94806f07fc1b884f28043008401b816504d60d241a0821f8b0a160c17a84ad094e0bbc17582550222146c1f288410eca087c478426b82ca008401b85850b06161c449809b095a129c17982ef05d6095406b8841097e20440ef8343007605ac1f28765043f035443f4165804216142c185871126026c43a84bd052e035e4b2890f0b0a160c17782eb074901ce1838c03015500860c880370b0a160c2c388930136162417a84b1095a129c17980210e86031c00780d710ea12f4425812709a601ca093c3df0621035e2c285830b0e224c04d8343069200e40398811097e2592010c0370b0a160c2c3889301360bd425684a705d60084007812702aa1efc0b2834306920f94039887f12ca23c446280d7097e017c42088110332206a0b2c5850b06008400d809b075200dc18a8587112615e443a84bd08220ce41ee8640824f006c04d83a9045a061c01b83150b0a160c2c3889300b602ec2e285c10c521a7433c86430bb2049c43a84bd08220ce2093c01b006e16142c185871126026c2bc82f5095a129c24f82e306860d241f2887f081a2f9c03988dd12ca249425f83d51022125c01d876505a209cc0b2810480e716142c18587112612b425383e510fe2f9c1e882af1245008601b85850b0612b4253802100b6004c0398875024e23c40b5834107ca239443f817b879a23b2093c5850b06016c039887505ea0bbc25681110eca029c01b85871126026c25381c30f7e034c43f83e50682087c13540738b06161417a82ef095a04443b285871126026c00f82b511620abc44f40218b06161417a82ef095a04443b281910136129c1758155024e1efc06980d110fe21041f2807300be018440d887703320c1c408812d004101ce17f85850b06161c449809b05de0b8c44e82b5003a21d44088307117202aa01bc5850b060bd425884ad094e0bcc17782eb006e031c3a18073022205543b287bf024e034c43f817b17a22f820bdc0730b06161425882f305ea00dc06387430b0e224c04d8875097a0a5c46b88ad01522302093c8b5113e02a44644073806e16142c182f5093e0b8c03987fb02fa05ec0938c1a80e716142c180730f7e016c25882f305ea00dc06387430b0e224c04d84ad093e0bbc0888765024e09c417f82b510ea0cec00e8811043e2324045835e867700dc2c1858509620bcc17a80c70e8601cc3df8271095a026c2c3889300b60bbc088876505fe0ad443a8357024e162444f821f09a90ad620a83a9045a061c25e801f01760cec2e286290c8509c62c1858505ea0bbc25681110eca12c4253835507ca21d443f801f01a6227a093c5850b0612c4256801500260d5428d84c110e901ce2c28583024e2fbc005807500e609c440d41278b0a160c15a887509620bcc17a8037018e1d0c00385850b060bd425684a7093e0bbc175811102a21d9460d8127003e0f7c1fd888d115621fc1de8882856b00dc25684b106aa00540e1c2f5094e0bac0a88057123500de2c285830b0e224c04d82f5095a127c171801b006e12f425f8875102208ac01d80390eca1d0c0c28273082a0ea40e180bb0b821a742ec810501be05f426187fa843f16142c182ef05d61efc06980d110fe21041838255033202120e1c5830b0a026c2c38893006e12f443a84bf102200e43a1803b0eca08ac00d82f5094e0bac02d81c30392087c27a82b502aa1efc02f80d11036066442042b581360ea42c285830b0e224c3b2841504e606142bc81070bb619dc34f851c8387016c04d85830b0a161c4498037097a21d425f881100761d9425d816902d716142c1858717ce224a0b4c5850b060bd425382ef05d6055412a87bf01a2210201bc5850b06161c449816902d605a411581c306a200dc2c18585072a1a6c34e86b90b0e224c2bc82b5102200ec0ec8765082a146c2a74395813615e429042b5837204b2138c5850b1207cc279406f81a6114c5ff4037803616142c185871126026c17a84b1095a129c179849309220ea41d0874310ee031401c803700e201bc02d88110eca206c3df827105320ad45ff41c382d208ac04d85850b0615e4258849f11ae24d41ca81c30a3e0e6c1afc38f10f5070e0b489650456006c2c285830b0e224c17782eb0d361a8434e86290c120d7c3b2803b102209c40e18191074b23bc12a824f10810d7e2ec86b9112e24d42c285830b0e224c2bc84ad093e09cc20a854d020a0fcc06f835e8457026c2c28583045608b440880390e8505a600d85850b06161c449809b0af221d41d2841102d21d9414b896511ae24d447782af0676190433b869f072a147c5ac822d102200d43a143958b0a160c258849f09ea0de41ca887a855f16142c184ad094e0bfc1eb82ae843f12c424f82f305c6087a0b4c16901be16142c185871126) (ReplayFast.packedGroup 6 0x2d9a34ec01106211a6e101869584b206b2349c5eb05b1183e30786b08d23080c0d6468986820c92343cb71030d1a1620e85528d070ca41e283108d0306ec5de461d840607b215cc5410a7a15ec15c861d063519ee05e80408cf30ccc0c346778372068233ac257037206d2339c5470a6919c630784b88cdf061c31ac635077d19b607f866b81ce17445d5466388d20ab40954661841a197e0e281b28cbb0cc40c3464f8382064a324c257036d191e1f3864386e60c9a320c6590bf118fe10981b28c6f16540f646298402189e28c85128b2702a42c985b700d118960c981ed037208040d9462380ae2e4230fc3cd077d18762d286dc8c2f005c189461585fa000a307c659077d182600b81a48c0f163c5b781868bff004c60d45f18ada14f22f7c51d0bdb213c2d0435f85fa0d7a039c18500e5103e2be8bea87f713d41fd406f881e01ba092c0110249049e2be81268ae715fc30745578b0e155a268c58709a10c1617c83048a9f15fc2a74145830605122b8c57b0ae10c6e2bd857286070be4181430185f20c020c3c2fb063502ee0c380ba816f061c05b45218b021482083c185020d040e0c28102820b061408245678afa159a2b2c57d0ac914762c0851c8bd719dc2f740038c3a000a2d9c61d0b65105e33584168bc319ac2f045d38cd6174a2e5c66b0b9516c633585b08bd31a7432745e58d3a19222f1c69d0c2d177e35b865c8bbb1b3433145db8d9a191a2ecc6d90cc1172634a86a48b8b1a542ef45c38d2a17222dbc6ad0b6d170636086888b5b1b042d645bf8d7e1a8a2d4c6bf0d0d12e634184b8892f19e424b45a18ce6125a2cec66f092d15e63368496882f197c20b42d98c4a0b622bbc62305b1000e2ce8002877f0bf41df43c385fa0f0a05cc18701710c7617d831c82db06040b641358b0a04d22bac017062110260c384088ad7160439d456388422f422b0c3b317a503260c780c88187063c06140c7831e031a062c18f0189053e0c5814e82fb06240be4179831205e2295c5890a5504460c68110821b063408645558b0e15522a9c5870aa515462c385508a9b160c2bb454b8b0615d229fc5850ad500ce0c680328a630b6424b86750c4d147e25c83a50cf5146e16c86290c4d14560b7809e8a070e2c1934397819605bc5f14391817a027a135c05904d50b7e25c8b650d2508861cb849d0721086e10d82df044113f65f98bf684e3137413843fb87f6235226dc2fb16e10e6e26e856f0735130e0068c1a8983151c2a044938a5a20c2230c6950d5d104634a86c487f70fec4a5440d96de18321fdc37912610c6617d831887bb065c25c88210be10f562c385830136222c25f880c8387129c24f843e80f3070c0bd858500f2070c2ad884c87a716242c2809b110a156c42e43bd877a18da0a8c5890b0605421dec6ad0d250e9635f85f103250e862b78560873715845b486c2856b10dc15a439587de0b421afc561177e0f0a19dc0cb02de03ea19cc3f305a10bd630a85610c3a1b1a168c2fb16ed0ad634083c2855f17fc0d542718ade1412135c16f014908ae3608690843f1a1425c41c38b0a01e44218559108905ee2af855d004105ae2c1802110661574412416980da13aa0aac50109fa026a0a9c08b011a1f320a8c82710de13ec43641478a0612fc29f413588c215aa095c18b02a9049e14e8564806703c413c803281af106c24083ad096902b60c3806108ae051a055c1830532017c0a3407384e6105424b8671020500ce20f810c804301cc2c285830066008402a80ad01561efa056c2eb094e0bd4019802100aa2e32019c033001a004c10f40ab806616142c184ad094e0f9443f80ab01a61ffc3b240ab8b0a160c2568033094e0f9443f88f102f62392039cbe10962301c019c021010e16142c1809b0b12161c2bc82f5096212b425382f305de0bac01984bb02ca02ac039805500b2054c3df818301ae03243a1822d07521cec34f86770b8602e4204806110ee02b40888765003e034c43a8bd110fd035e1a884d2815b0084055807300aa22d447885850b06129c02c82eb05ea054c3df803302ca161c44984b1095a0bcc17780c90222227c3a18765003a007c030805f102221d443b881b17a22f1c28a40ab8b0a160c2c3889305ea12c425684a705e60bbc1758011002a005c0aa80c904aa04443df874310821d9406888f1113e14c400f887f061621d2039c0730015025e30381aa80e7025c01985850b06161c44982f5095a0bbc03988f106a204443b280ad10fe14c4420823f019a24e442988df01c21fea04bc0330b0a160c17a84ad094e0bbc175807306a204443b280ad10fe034c3df81c302a901ce14b80338042021c2c285830b0e224c04d82f5096212b425382eb00e6025c056887f081a02ac25e84bf10ea20441ab8039006600ec00d822b00161d0c3b28187075202e413985c10d3a176408380d30f7e033c0a840ab91de160c2c280ad10fe25941e8895a812f01cc01080870b0a160c2c3889301360bd425884ad094e0bac02a805902a61efc0c18097097a12fc43a881106ae00e400d822b00761d0c3b283a904e6105405c85c10d3a176408380d301a205a443f8841060e066405540978b0a160c253802100aa0bac17a805902a604ac3df4073812e01cc25684a7024d025e008801701ad01ce2c185850686035c00b82f5095a))) (q (q (ReplayFast.packedGroup 6 0x1f12258c5c10d56132433a8540895b06fc0d444a7802e068224fc28903e1025e1f98259012d07be2cf81ee87ab2df435243d380b214521aac861022a1ee2182c5bb01210bce13180f485bf0b7c13842eb879a0c0a171c05101210a5e2b7835e83d70bec2cd416997060c120b2c5590fcd04b600781c9008501c6007816880db15bc29e40378b7e2142010c959025a13840b2894700da0ca401082010b12161433f821f16d617ec03884f30db607cc4198921006e07b4486833500a2064c45488d5037201de006867a80e313842c4858509da07cc0b2894700da0ca4010820105e60bac33f821f16d617ec41981ff121a01dc038864f0326165445441c3837a06a20b4c1c9034105960368329052d01e65da883080db0084179816900da059417182eb0b12161427684eb06da07fc5f6821900f20dcc1008917175e24c20bdc24f032901b6036894682d301b44a38021040216242c38585096212b417982e309aa134c0dc816909fa0d5410c81d900f22f84276837306b607cc0bd86cd120e2ebc484417b89fa24745d7891282d32f841ad83d517da16242c384d50372161427681f312421b344864113837a064c5dc81a880f316242c1850e80db256403c8113050a13840368b6b025a19fa036c021040216242c281f103d601340f9806d117d044e2708021040216242c38585129a25442a3811317c213b41b681f3117e20c45b5867f0e32156c391412d85fa250a089c4a7093e10fc40e40798f7a12ec01084b1095a0d4c1ea812d0386203408981af00f205a40bd83d3103d05ee2c3858502f6156443483d38a7225420b4c7bd025a070c406881d129a151c4a8411387a6044a096c4bb025a002c3fe85890b0a05a427643d5804216242c182f305c608646068216825b2ec40964113822605ec1ea43d38b12161c2c283d302f615644328869097e200a1e9c58507a6207c25f880b0ab6200240fc5870b0a22242ad885e903b161c2c1888b02f621aa406c2eb05c62f923fec5890b0a12c4253837109d51ef63de894d124225442a3887111d51ef62c4858509da1b6c1b684ad094e0bcc17581ff07be15d236dc5890b0a0bcc17584f310420c3c00a81fe8c571b6c28e46018c6a0c722cac1b9008116462a3853c8927137c418440d8c760c6217ac2f503e10f6e315830285df08140d4416b8b2a07ba096c5890b0a12c425684a706e200dc09684f2805f00bc064415190761672036c36d09e500862c4858505e60bac27584ed004206dc0d9825700da0db40ff80170392091c131800b008e22a44a1895111f623ac04dc2fd1019008648b8829040a161c2c1809b036e0544010883702d625320a8c8290c0216142c484eb00da054404d81b71052161c256849f0482098c41383fd064a0c1c20683d1103905ae2978241103d026e2c38583105a20dc04d859102a20bcc177816b124e0594249896682d720b42c8815107b605940b54493897e12f43fe87bd105505ae253849f087e25342c38583106e00842978547103e25a4121816a87b7161c2c18837004212b4253892507b6124a416c959105215bc4a845938092164a40ec82d105e14bc40e482792c215bc4b1460192da15bc4b5412d8336003c09683588b230bfc036c5890b0a13b42758151104e12c425684a7093e0dc4038807700da002c49c80cd013a0ff45fe440d91ea15bc47941db8b2217ca0aac67d0b8213220a8c8271296161c2c4815109aa06e426983290962209c24f838d05e60bac4988601107e07fc0ed8155040e23545c38b851152029c014831907f716cc31e41db85d6054430082f3107e07fc0f984df1262161c2c484d3065212c4413849f071a076c48b84fd108223541fd8051063210340f6484180aa2edc49c80a483b7161c2c484d505e60bbc0d38baf03b62e1c1fd483f8b121614276460189be161c2c484d50372134c5ad8585096212b45f681d9122e0d5410281a90c0a18045b5883309e60db445f804d0b3120ce0f981fd106222fa0a8cb5b0962209c24f838d0b12161417982eb1296137c41988bf009a13b40f981ff02a220d448b8839840a2d9a0a8c931128e12c425688a906ae0ccc0a84833906616242c2836d09d51b6e42786da906b07240d948338962209c24f838d095a0d4c4148151128e24c419789209053209c4a540378b12161425884a705e60bac01b41518b12160c0a88155105213e44154831809a07b228fc1f50a3d209e2c485830a211436286854c904b09ec2aa4821802e0c3a10dc21b043a08c40da403b80760a0408844c58a8e131240dc0a5013e206611980c890270804324481187da0c72407c329064920361f8866c900b03d420f81108fff20ec5e747fb84b206aa33bc1f30ced1fe6152822f05ed1efe2a384c88f7b0d0c0ee47bb884a04323d3c4610c051e5e1f681868efb0ebc1914765839606ca3b1c3f10d6d1d6e0098b788e870efc194874187ce0c9234ec3e7063902161a8869c8103021400280808e770e0c35746dd96fa064a36cc27b0aa50d161c1834506451b361808813032517d62fa8b6b03dd1b2e1a183248d93005418746c797121a92362caff04062862361c58d06011b0612f81b48d7f18ec0c346bb839e06ca35ccab107a2291a0a5c1310316052c25a46b787a20efa35ac01106860c42357c33d06451ab61a083228d4b06ec0c946a3840e) (ReplayFast.packedGroup 6 0x159c1d1847b02a1103e2bf840f0a9e218435e84e50a36089440a44cb8a5a064414e818f0e7a06343af84af05da05fc46a88990aaa12ec094885d0aae132c4008045003a22ba296c18d0ebe09cc3db826f10020b5425782ed05d212a42ab885d0a7e15ac1aa419185d212a442188590f6e14b442d852f107a06343af82730b0a063c39e85e7102a017c112829d026612bc17682e9095209541f28191060e07dc42a84130c3121660c7873d0bce2054112856b10ba15f414e818d0ebe04cc25782ed02fe155446a85570996200442a826f08260b622c2c18f0e7a179c40a82250ad6217402f818d0ebe12bc176818b10ae020442c87b70aaa155c2658585100121660c7873d0746179c40a805f044a12bc17682e9095214bc296883d10b609541f2819105fe22ea2f3c18f0e7a12bc17682e910be0d540568229045a200442e85570f6e14bc5f4883c815b217c1aa818f0e7a06243ef84a1096615ac42e84e710ae0e8c03080ad0b4602dc04380890116208c42c80d38a160e4a056c18f0e7a217c1aa856b10ba139c42b829d031a1d7c25784a90bce02b406983df10b515ae2be829d031e1cf40c6875f03121f7c09984af05da05fc03987b70aaa235425d856b0d42146c13488c90f25217e17484a90a7d0a7617484a9053a210e29f8860825308b41d481288fe3062c0c787310f3e04cc112822d0f0e13943da45ed875217b42b547d18b3a176c1b147b58312062c3da81150fe11ede09987b710bd0d56099818903160d523dbc18903161eda3c9c1330312062c42187d1022e1e4a258c5470961236e26f883891af19fc5b5861c9183148c28847f7845a14722f7c22d075217ba2aec56f0a8504ce0c4818b0266240228ac201013905960b2855d0ab61fda0b2c1650fbd10264ae85a71181058e0c4831f0faa12f44a2410388f61452039c22d082a09cc14e807302c605840ae82d908f230140814073853a11641d4822d082a09cc298849702be056c2d38409027a01ca46ac1890fbe0adc46488428827301423c8413118922fe25782ed0aa518861378229003a0b643108479117d232625786d8918b007c1d388c1820e22fe09e80ba8c4300741148621020d22e600d8356916f06240c5811f023215743bd47f3831e0624399822d0fc11e8e0c4818b0fc6045c3d145898312062c2c4474d831e062439983a9073a1f8428387d88e8f06240c5818d0e8e045c3a64103881204f408147b78f6e04543f948b5822a11643fa47518312062c0c68751022a1d2a349c0e104d21a4c0b647e58312062c2ac85898b121f92458c3ed0d6d22b6191832710cb0ca41f38864915707d40c94831913a20c230ec0510c391a1e17d832f0d0d09fe13f85549153013c001489f80a6000a44ec325075a0c9a44dc1fd10ea0db43c2c4ef0f0a13c244bc007000a2f7a449c4df0971224619f8310911f0f3c1e0488d8b8617da445c00d16f1222617c8910910f0bf45cc48858952128421f48838682135a14bc3f109ba0a5a440c1b909b121fe02888d090fb013445e46218bae188233ac2f90ce903565c18b89060603540ca4585831e06340dc801d008a226a068c0d301a21612416c3b1105909d613e8275036921ee15282a909e121e61eb886290ef0be42cc4863866a151c1818863099121d600981fd034921ce21b83c290e30a2c17b486f86920c8a201c2750345010e021803d08360eec25a43ff8806126c1ff486d84ee08c40d781dc90d710dc1e04421884210641924869893212941c9486783f607e417b4865877e2e6c18148638c5e1a3206bc31f01ae208422f85748efb0ee43be852a90a70c8c193884d88360d6211ac2350e6e0ee4191484b883a1542422c5ab0051099613281b690830fbc1df483f8776031a41bc1b5058e09d4010483384f206d2418c359064920be0e5827b036920b611980950189108e21384230ae917662ec843a890f121c415c2cb0a95035e06b84810aea106425a482988ce04aa413c5870ce5075e00781d703450c0619a830087730ee4295481f801e0724405481d842606da406c45f0969202e0d082a50345200e0e581b48ffb0eac1c947f98b6618c22dcc0290b5616e2286c4870a191f9e14080f48f8f03fc01547c58a8e16d4264403b885200ea164c32f060508860e981b282fb11741b840f385921224110839302fa0eb407983248f7b0f5c18147b9839613623d2c18f031a003c3d242f38312063417947a5839200f23b0c65b077d1b1e02880028bfb06ec0d486c70bf91d3e0c78189031a1d84394808b0e9d025e17d80968f0b005c15484e3026a0c4a3b3c4ed09de0aa4232853e8e6f0ebc28582350a5516d631d868c876b0ed429540fd800e2dbc2d68b61030e00ac0d583e701fa095c07c406980d200a42d685b489a30a0c268414588b220ec5e1856505120512397c0a30142121407982c900b205e2032c72f00c2019439b472f8f0a018c3974719883610a407c46c986da1b22167c5230db60b3c28746db8a46144a03ec08300fa08e4063436f86de1b3629184ee804300843fc414b8042052a06bc02101ad1a9e0108bca8cf700845ea44b5804212d217bc02105ed19d62c683028b2b005403f435586aa1fd22c4c1170f49161e32c86a68b0b2fd41814583839206d229cc2f90b35145615f831a89fb1eb43f5811510ad12fe3b387c70232)) (q (ReplayFast.packedGroup 6 0x1ccc3b4808d0f820074059810f028204fc1d183a90fae1f8427384bf0532017c463806f06da0f943ed40b3831202343e080ab00c204cc25082e101661d342a640b38e8e06240c78733003a08a40c58769089e09cc20a857f02fe0ba425484090daa125c21a80b2811b06240c787330266062c25982f1011a1fcc1128223097e1f2427387d70746050408185090a550236030818903161da4227818f0e6602ac099874704e610542bf817f011a043c23880d10faa049c09f814107460ea41ce87d70fc21f6427384e30e6e12fc2c487c90532159415e87fe828304cc03081890316043c09f84710ed2113c0558747082a15fc0bf82e90952169436980b2827f0ba4254853f0fc9049e0c4818f0e6605fc25d84cf024d034600f83a70812125a046c0610312062c3b4844f031e1ccc05581330e8e09cc20a857f02fe034404684bb0206049e2f687e0820712841708102811b06240c58769031e1ccc257817f09660bc409387e10a56045427a874d0a121f642bc84970f9219342d3895d081202341c088c500360c541ab87d4824f12840bf82e1023705142f740d1831204cc030874701561284170848f08de11b43ec87dd01a204543f0854d0312062c3b4818f0e6609cc20a84af096613d40b187f70d3e1a84209840911721f5208ac4b305e2141c29540d18312123c25082e10976034429087e10207148c2a640d1831210d40c58769089e0ba42548699107602ce09380ad8a7e1622055c13300c202ac08c8189022e22fc3f140ab80c204cc45f818903161e8c08f877880c304cc25782ed031e062c030879f0e6202ac114822d0f021ed405685570f6d02b603080ab0266062c3cf818f0e6208b43da80ad0fe20d54112878709ce1eb422a83a305aa0b5c0c48775031a1d2c0bf841501660414070815d0f2a1694369857304821e42059c06101561fc41aa818b031e1cc4112878702661e7c11687b509ce1eb422a82d30baa20ec08a8564815f05640b08c01020902b60c5818f0e6208a43c082230f1a08943c3818d0e960bb425982f10036007c05980af0f56133c0ef81dd0a5607f410988b28157217c055818b00c21e7c09981890eea046c0c7873106aa034422a845109fa1ec409f8103028202b405c4141831a062c3a5818f0e621c0400f87ab0d860c1c49440ad831601843cf8355052a15f40c48775056206343a584af05da05fc23c80ad05b1040e0c4818b00c21dd40c78731094212cc043808b0f5e0e4c030818b03121dd40c7873101161ebc044878d02660504087813f01561e7c27a850b020618ac3da4141831606240308775031e1cc417081410f5e050c044850d0f19050e030818b02821ebc1aa80d108a21ec40c4813308aa13f4245879f052a15f40558775056206343a5818f0e6205fc349879511921edc139857705b2168c2f580b902da006c00f80e30f561ecc18f85628283062c030835501a211443d881890266115427e848b0f3e0a542be80ab0eea0ac40c6874b031e1cc40bf808b0d261e5446487b704e615dc2d180b9016e007c02d85610f5504fe0c580610f3e0a2409940d186aa034408ac4a105c206240c5813306aa01843cf855b0a96043a068c18b00c21e7c14a857d03121dd4158818d0e9612bc176817f0aca1b5428d80ad84e6154c3db40ab831601843cf81890eea0ac40c6874b031e1cc409984af02fe125424883a307520e7427e87b50f5e139c2718355053602ac2b286d50a3609bc13482730f021e543db84cd104902ae09984a10312062c170855b00e7043c283854c80c304cc03980ad00c20a1c0554061831e06240998073022a1cd40c585810afa1ed43fa84e309ca1fac0408061112902b60c78189026601cc08a873509420b84111822d0f9a1ed40a8818f031204cc03981150e6a08b43da818b044a12fc27387eb00c2139445a83550ea20bb41748165024e231c36981fd0286201c12a87ce815704cc03987510156105445f87b6815706240998073022a1d44055826904e61f4c46487b68157063c0c4813300e6045439a82930ea212bc0bf818b096615dc28d8bcf05b2178c2f2884f0daa2f0c60284130fd2050431080ad015614c445a8457027e114c27e81070fde138c00d83070f6a0d6425d8128815704cc039811503121f0c3f4818f0e6a0a4c25982f10916064428e87b5099e14ac05583550aca0594283850902a61fb2055c18f031204cc03981150e6a0a4c3a8818b09ca138c25f87eb00be07dc05580d106c906460438189026601cc08a84a1096613d41bd83930fd902b60bf807305262f3c0a0851b0daa15dc42785a3031e062409981150e6a12840c582e1015a02dc245805f00c212fc27e84e909ce0d543da85650fee05940a2c4f50a9905060c78189026601cc08a87350526062c1d183a909fa1ed427184e706aa12fc02f8144815b15dc29885a3028202da039c18d0ebe132c3db857f031e1cf40c487df026605fc17484a9015a21740398842815b06243ef81330942062c17080ad057e0aec087882302a314242a640ad831a1d7c26587b7082a15fc2968191053a063c39e817f031612cc178840f097614ac0a8851b015a1b5440a805f11860204271835508b2159a0a8c18d0ebe132c3db84150afe064414e818f0e7a06243ef813302fe062c1128223102a208c42f84e70a120d5442b810f08b2) (q (ReplayFast.packedGroup 6 0x6421f0c3d110810d4e197835285930f3416443b185f601442cc41db83b606521d4c0510b350e9e0678a7a874708ec1c0439d819a290a083c49701ca03a44ae810684d30394074810784d2041a1c0c1b3036e09dc0ef4365849e0f441b2437b8c8205ea1b2c0db111a05ea1abc3310f790d562fd817a86a70f3c18142d386620f3c1694347879a0f3c536407f80fe00f218dc23305ed0bd61e781c101fe0cd405d87f900550bce19981c10f8d0b661f7831c85af163405d42cd859a05e216ac3cf065e0b4e181863305830fbc0c3410d84ba06da03fc10b021a10a4020407b80f601fc2338bd6857f1d0c18142bd89c228ba139c32f04e5020e15382a501060b9c15382a5018e01ea15bc5c701b50ace270885085630be41ed429d89be087a041c083076e01ea148c2c105210a6e252886910a50a5635486728527097c3f381b485230b0c0db4287870614942894273866225f2137c5c90a69070e10281c284db137c2708a3884b70a245af422d86620c0a0afc32902be0c92114c3ed024d08962fc817a84470d1c0fbc3f5064906462a2853482ff09640d587a70981050e0a181291469050e1e6814282db16cc3474165860618cc0c3415d85f212e4317815f02b9058e19780de82c30be45de821f0b3617ec0f0819282bf0f9c093415d901e0c0a0adc3490649054e0dd897882a30f8c25183e082970fbc34341458b0e14d20a1c3d7140105060298a10827f196c435413387de227c3b04129879a0f3c502412785fa19c2090c2c110e1047e27082f4823b015c0a540b3875602ca057c22d015d046e17d8002823309dc2014115873209b2087c3a90fed041606682f28207109c26840e1883a1b6206fc3cd01a31e5c1f6863481770cd418140b98762031205bc52309a902ce1d6830e815f0ea405b848d0fed02b62228499088502ae1e88886811b0fcc0c34073845e085a037c2a30a7d018e00981fd0341018611882c7035e085a00ec4a10312062c170813300c2007408c811f00c6043c039806f0916123c237876f10be1dec14a85650da2213c2a6818b031e062439584f50a0e1fdc3bb407385d212a429f88b680df04cc00e82870312062c0998063021e02ac030801d0232063408f8745082a063c395857f09420b8403986a1011a12fc148822500de1244226844b0ef61db42718777028a1472037c6d5031205fc0c584970aca01bc3bd408d8316063c0c4872b02fe023424b83a307521db42738776811b06240c580ac80e702ac0998061003a04640c4818d0316047c3a28273031e1cac2bf817f011a12fc03980ad889a112c3bd84e90ed901ce099818b0312018400e811f02fe02ac2bf8119031e1cac0c6874504e6023425f8063021e105425082e100e61dec272811b0eed023614882250a3501ce055813300c2007408c8189031a062c08f874504e610540c7872b0afe05fc14a85650a361b4c11682250b4a1ddc25f83a309ce1db2031c0ab0266018400e8119031206340c5811f0e8a09cc20a818f0e5615fc0bf855f08e20acc031877b089a0a542b286d30daa169428d83a3075208943b6877709ce12fa031c01d05660184238855f015604cc08c8189031a062c08f874504e6063c395857f095e05fc2598063089611243b6877109c613a43bb84bf045a0a44094851b097612f436f876b063615c418384f90a6e0d4c3b7831f0ee5018e0998061003a046408f806f056611c42af80ab031206340c58745082a04842bf817f00c61dac2bc86d7063615c429b87730312062c37e84af09420fe418f876f09fe166a037c18b031e062439583a307521db4271877680c70074159806108e2157c0558133023206240c6818b023e1d141398415031e1cac2bf84af094205fc00f83a70af2125c36b895d0ae2041429b80df07fa1dca00ec06102660ba4254801d089a02b200ec18f03160184099806f022e1cb400e87a1075208b437f8473023a02ac3a38273082a15fc0bf80b30bde17b42bc84970efe12ec30d85a700c60234039878b09ee166a046c0af017101ce030813301561d1c13982ed05e2006c0ee886d034e1e4c070825a80c702ac09980610e8e10540c7818b00de045c396801d0f420ea42bf847302fe125c2d385ed097609cc059877f045a057c15d82b701721e2c3c9801b10d900760c7818b00c204cc03781170e5a11cc055874704e610542bf84a1031205fc17080d1003a1dfc03984970b4216942d385e50da602ec3c1822500c61e6c271808d0b120a6c2ac8531021e0aec2a685090f1502ee068818b05da0ba427285890ae62fa43c74063831e062c39684af0966089403180bb06ca006c00f82ff0f32133c1ac408d81a2062c27384e3053615942c4407380c204cc0378117031600743bf818f0e5a02ac3a382730afe06241d1839d074e1e6c3ce879909ce133c3c18115044a043c15f813f011900760998061022e03440c7818b0e5a11cc055874704e610542bf84a1031205fc17080b307460e743cd879d09c6162400e855900e5007608b818b031e1cb40bf874708e6034405983a30f36138c2c484e705360074114808d0aca056c36785d7020903460c5844d08961624271879a8167007411480af092e169c05c408d831e062c396817f09220e8c3cd84e709c60a6c2c4851b0daa1592037c0ab026601843a38273095e063c0c4818b0952) (ReplayFast.packedGroup 6 0x63400f803f0652028c47c892d082624fa051c4af094206240c683f901ed007e00f80a305d200140ff80e383461284254843f04860072051c1ff05d200f425082ed09660bc40ee824500b20e3c10b401f85d200f40f9801f09be252200fc0470146002400f826d1229007e25084b3071a0bc41708219008e028c28a82490a96007c10182071231007e0238005031e06240c681ed0eaa1ce43e5860d16de0c6418e8329003e038c01f88a08a971a8c49b4515925a0de44a4426d8312063407a82570c3a2d8c34840a3831e062425084b3071a0bc4170821901460924465826d10722362174c2e9031e062428a803d049207fc2a586130b3218ce08e887c8a9707cc2a581fd10f90ba64688915040621fc0f982e90a9707b4220c4e112a90ba601e861310fe09242cc403d807a091625082e909520b84220403d819e00f431a8632807b033c0c4818d007a082607a8073894212a421f8245003900f6170808700e621fc0678209095e12840c7818d1292152c32f88c10a22146413f863307fa00141928831128a0ca401e81b90cad197e25082e10a9607fc25784a9002e144427383df0625195e26385990d1918d602c88d08c6712840c4818b095218ae21f813088830a3c220801c841307cc104804704fe236c48a420984120bc417084f50432063c0c4809d11a1082625084b309ea021c1c98209095e12841fe8326841306240c680cd01ea095c103808710fe07cc26f81ed0c1a2d84104891483ff0bc4174811d03fd108e101811284ff0bf449f424985f624b208ec4af0942062417484b309520b8421f801d0492047414741038846040c1a0827f0b19188622f83de8c37071c0da445587a211522f3c48107f916d619984c90b6a061a0eac01703aa179c02246198b8e122a307c82d008917be21386d8839b073410581b2819308ec064425585ba0b6c12a45ed855214fa2f5c3ab0bbb0dc423284ec89f32ad427c8b22887b16742ee843c86370b1c18d45e7847206822f1c46307bd175e026858e8bab0bf42cc45278a4e1d9a2e8c20b0cbd16ce10882648b4f098c0da45a5955a2c3c21b8b188b472a9c576843715c5163600b81a28787033414940e9878603a20bcc09d02f202822c4c5ab0376035606a802a8aa3109c2a842ab8a4604d627784eb055604d22bcc45b083211f425a452b86220c3c20c880c80eb01d441444fd85f61662269c2fd0cad03be27080ee893f138424f40ed802203b224bc42b02710b3605e80550a060e2c04f8b87090a0b32247c3cf14d111ee1e6846688f307641a484d888b30f3c52f440f90de056c1a481d30902136420e83fc87bb074c0da43c38b9e194c1e142cf83b208c600781a2842f148c36d82cf00e6085c3b38231033d0e7629184d28723046c1f6876085b3137c0fa83dc856b0ca4134c54509b1060e0c1818501b104ce1f683be81df014c07740ad88f6033c0998a5509c202b423c840f07de033c47188e100120be4093867d043e2e2c25c83cb078e2dbc2e78b9705b20b041e1837306620cac2188985092e11642cc895d009a09a41c889ca8267123c23d82f9073a0fbc09982b5079a29e215ac4e1056904ce1ce848f05f204ca24ac1d900c50e7623d84fd09c210dc1ce8886891f11ec0568a6500a6138429c447b8a5611ec1e780cf05f212541f788410cb6049c00184e1091d14ae23d80cf015a2ad223dc0cd0a560f3c17c8133153e138423d452b879e02b427c888709ff138459644f9886e2cb20bfc3f102fd13de57684dd15cd123e0298ac6815b123c056815f088b137c2708b46815b1114067824905fe054405684fe888b11140af84df09f1123e06782ff015a123c124815109ee13fe5368a71079a15e2247c2f9088a13fc247838b0a55161e3d3855c818f08ec06345858ade047a2c0c3bb06b115e621b828910b515de29184d68a0f080c51943a189ba0e8225fc4dd0a0d0e8e1d18523097d15ce1e688628ae3080436d456b81fe039a2b3c4e11615159627089b28ac701344e1455f89c2137c5aa455b89c22ce21edc3cd07b5155e2708a70857f0f3415f455587ae2cd2282c6970a09153e5cb886a8a6b138454f40bb8c5e02ea298c0cd154914be1e78450893f014c24f452d819e2aaa295c6c70a43033c507451d819e03345424513819e294a286c5d101d1141e5c584610ab913963d284e489ff0f3c45644fd819a291224ac0cd092913e60678ac089ef0be41e7889f07b513a60da823f0345139640f8835039201c40da81a3045e0b1c13a82f689a30e2c43744cd8eca072c0d188370341132e1d98852898309d401044bf8716084c28944bd879e02ec30a8630892b033c53f449185f2224a247c3cf07b512362e084c6891703fc06d4489866a1f1a1c2c389070a12d2233c2f908cd11ee21b888685bf137416f4479819e2922233c00307b5116636389fa88af0be45d243a38a060e2c109881d0c7e115c1d1872e88af140c1c58213103a18fc39780390645115630784c087b7196c31882be82bf0f3c17c815f07b511461f88126889f0f441e0444d837a1b721d3c0cd074d11160678a4a8887033c55e439182ae0e421edc3cf07b510d61e78126882b0f34093441385f62dd4160440f9496032c51f4409809a07d45bd4179891205e2201c3730d390f960fa8788873b0f3c1e6839c87c701340f541918b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5455e8131112e055c51380a9011d107617e82fb164508ce0c784690c25053e17e82fb1646027c20c841b061a0c440088007000a1b2420f849b09460bf41fa8a6713522a5407f8233087e055c17e86f509422af40a781170de108ce20e841f05fa027c20d84190622299c1fa8a95002226a407f86f90aea2b8c59b83e701ca17345c48b3505fa151c0bd88811661027e17c85e6805f03ac02c826b013e08cc017456d824e1a0c1c244ad87e2093c1e888270d6d0e962b58ba70d6d07865de885103c20e921afc43709c20a24439835f0caa15b45b585170402127a1fbc4ad0c520fda30ecb9d0c9d115e1e784568a87096434a87a70a85186e1eb8888828301440a043f7837e131a1d9c323064e0fdc1d94613838a071c076442783ea01342fd859f0c4909ee1a080c681c3038413d84270649181e1888621061d17d616086831081179e17e8b0e8bc3013c0f545c587e61a1a1d8c3b1075905161e681450c3d16d6240809e8b2f000c194863105d516261e883548afb011c2ea457989c227ca039c1bd00e5154e1e683f10951152e0e085b48923048c248453387da0eb432c88728a570fb428ac3d1095113ae09184b8881715f42bf8532876f07d41ea42c38586102a052c0590149030e1db80c284130144101820889cb01342cd410b8502042a24ec17b0c821ada140c2811065113e2708b1886f70dec22742799756170c24540f9801203e2059c0110d960d0c0598279064502ce05986ae80f3013403c40ef80a603ba08fc053023d017e24e805e85af0be416b44db8f0a18221a7c011069d09f613e84da85ef032c17b43bb801e1392063c38b064500e61dd8039018d08d611a81b289cf033413180f889530bf4254404396de010c0c340e7809a2732062c04d139d010e5b085cf01ce008c0d5403f807e062420f80c5018608ec02144dd83ea0bba26dc2371799124e22e847d031111de35f83ac869f0d3c2ba8425007d103611d809c824718bc32c82be81df03bc1448122863b0ccc20683ac82f3015405e817881c707641a880e285df0bbc5b1849284e30c7413842ed86820bb223ac47514862a441e78aa288eb11d452083d7151d11d61e883cd1479023626d808c854f11d423b880880eb0a9c03a44d7802e09121aac24f0ce606f41aa86a8899f0cbc3de440185fa21421d6c2fb097100de01b867286370eb41dd809e85db0c9419182ed04f10a8619285e7064504ae2008397054204aa147c38706350616147824a83030bf40c2818107de163c2e780e4899b16ac2e6401d836a068c00e81b2880702042788bd905590ef6135840306750c761de831c8983097430d445b864e227423f845b0842062225ac4dd097110a62148425096712ac251831106e10c560c28314884f109c2a944af85fa163a13cc48104f1117e008815b010a059c437841908be120417681888953165c1df44a1827204c4150882882ab151c0aa4493840a124a1d5c323064e0cfc1fb818881af0c8c19283ab01ad11a643d81a484bf097c076444184c606da173c233107d0b6e16d82e704390a0e5ca888305061a14344440b854603b21dcc23d099e0ee2200c89701d50ece1d9818887fb0a7c16180ec871f005c0d981b50b1a00760d082c700390e36291850e870b0bec5b88796870705bc07a43598662162218dc3830311085e0dd821680f307d403c41238c26178409143158816167217bc16f01ed0bc602689de823f0a2408f42ad88d20ab45eb42ed87560d2c187404186920102162cbad0639007600e84c084ff007418d4279803a14aa136c01d0af1091600e84cc83ff00741c24121803a04820c7c01d10cd010e00e804281af007406b4021803a00820c6c01d0d4d062e00e82c48313007425a40ed803a0bda071c0170342208427384d680bf01640bb881a807b003460c401f81ee09e4088401d848a00740c5818f04da09140c48059003e22f4319801d04fe063c0c688d100be24b407688a5007a02a437087270b1e07d42d6890b004a06e4071405f848a062402c863305f6000c31e84a109660c541c7801f000a09fc0ff84af031e06344a7840107e6023402f8329007e00f2136c01504d9062612284a10312062c25480cf0c55017e0c7818b031a1d2439487530e9e017c45942e98b8a048a08ec5f91155007625484b3003a04741b8401d803a247a032c3f109a5007600e818f03120ba40268245088201944688059013a08040f88613009a21da032c44105d2007417682010406007c25784b3122a06cc0dc82f112161e943b288a5128a0d6419a806485e301340fa85f511550bb602682f916d90ba60c7818b003e020445e401d850a0072170c3ef09a509fe0ff88f881c7005c071426d803e2f22124c0cf17b9090e1e28574842f0bec104cb73035107fe0c68189019a0822032c18f031601943d4873f00be205a082c2fb0c0d028e0dd8b7e803b221400e407384062ef200fc01f094206240c584a9048a10fc06780590261007e0ff801f0f4a07cc25784a1096612a408280a304fe0ff41938393110a007408e8073036e01bc28584eb06b6234445285931179028e00f810511f207fc00f8105095e128420084b3071e1e9405188a511d2085c07f874f11a1085e1f783f312bd028e45188cd1276239c49980ff07e21d3a01ec8a501fe23a200fc2e9008e0024002803d031e) (ReplayFast.packedGroup 6 0x2b0c1e68ac5059e0764126825102022ad41f68165056a0512080c15b0d0a11e204fcac3158a2a9c0808abd155a2a9c55f8aa9079a027a080caad15862b140878ab514962af406f832907da0402087caad158603ac0ad834907ce292c080cabd049e12740a280f3837209a2077c001055d03ae4c98ac5155a2af456180c9156a2ab456384e1000213ac55e40c98662037a061c2630b0502c60bd8a4a813f0d54525408f89c22b1a045c01705d902261ce838d0a8a17c2043c37307ed01a607681cf04cd019e0fa8422807700045de4039858a06aa015c4df0053166c000c06705f20bf417d8b230bce00ac034803b15c620841a1833d0002226c064400185fa0be42f382fb1646019c034803b15c620841a189a906522cc401580a70072000425b84a704da07cc01481ed16d616ba034c2f90bce0bf417d835d164500ee17e82f90bce0bec591806702ce0bf4598802b014e0be42f380391352070403481f513d200543648329005216bc59c8b6b093e2af402b8443001500ae17e82f90bce0bec59180670056022c365868913522cc401d8ae300d207cc0fa89e900aa1652034c039000212dc30e81ec80770bf401582fb1646022c2818b3300ce0be42f386cb135200e400084b71042226c19489e9007606e426d81f303f607b4177860d160616b4309820f04ca299c3e38a9480770bf401582fb1646022c28182f90bce226c4f4868916622ccc36589a9094e0e3c13681f305de2c0a015c2fd05f2179c17d8b23007604944d48a271282019c0458689166209b438687110dc604042dd80b101520c3c189836106520cf4322864b0bb6193434f8087064e116c03483930e261834235844b0b5a0c54015408780721c2c17d84f5021e1c5439b85090e1e0a9c1be403b85fa0be42f382fb164600e40338001096e06e404583df0d961a2419489a9166200ec28c808f098e04042dd868b16d607b40f9840280770bf417c85e705f62c8c04586cb13520f7c19481b9144e021c44d85bb0c8600ea043c2fd00ce0bec59182f90bce022c3448b310d9626a41ef83290372289c571832706e600ec08085bb00d2182c5c4864f03e613cc5ec82ad010101a617e803900ce000425b81f103da07cc5ec8b3905122af201dc0390b720b8a01cc41d007208040d980ea8073022c0758201036e0c9c03484f500720e2401d82cb0a9900ee17e809f01161b2c4d480eb064a080406180690076299c18880ff08822a5201cc0eb040206dc0458325064e227404f833f00720bf4513403980d213d404380f3007221a40c580ef09f61bbc044870881df030c37580890e09030e06180eb81d601a2061c08b040206cc03484f505fa0bec1dc839880d30be417e8b0f083a01a419f831e80d3022c100835d064a0ca417e8b330a06289c03482fd0d9626a419381b3021a0e1c0dc811114ce06dc12b82fd088220ac54a8b37104a03fc08a86f90a6e1bea048c1f501dd007e00f80fa80d3080c581406785fa0bec591806706ba027a033c08b05fa0bec591809f0d96027c1b682fd13522cc404582fb164607fc06185bb00d206e40338519101e023e263816d005101a617e837f013d019e0ff80c3011616ec373809f07be0c1c372840506120ca437582fd13d226a45988a27128224f417d8b2306b60be400081b9005201a42d785b1044e16dc2de868d00ce13242298299064e0dcc0c6808f01221ba423982bb022e10ec33486650a36177c2a483d887bf0bf404582fb07330c94591437f84da1b8a1aec08b0d1107fe17e82fb164607fc18fc08b064907fe17e831f05f62c8c17c85e7067e0dac0ff431f85fa0bec591808b064d03be09e80ee86231bdc37d84fb0de50c2e008800a84db07040df8ae3071e2c0a0a7ca9b135e03fc53641158ad613343e341038d62174c2b5410185f2179c00a80110b7503ae17e8205160503760038310816b08142a1408b813e10740a782fd05f603741b5836d06ce124c0c4846b0902120c2428b3713d22cd419183410686158459885511352151c38e87210e4a1c1c080871f01d6112438b84391032199c37685e9016a022c1bf410185fa1c8439285590ade1c8c59984e30a1d037620e80dd061a0d04194861702ce0bf44d48b3114ce2b8c0e08b3502f617cc2e084a10991037606e841d06160c3c19e826d06820c7c17e83e7166a040c42582fd06822cc40b389a9128224f402d8329078a0be4390871d0e36112c2378399022a176c2ce889b15c60704264868d082e04045334103883a0c2c187834105fa128459840dd883a0c2c187833d04da0d0418f8167029e0bf406e810307be0624223846314ce27a45988b3506ba12862a38b3686bb0be417e87210e3a1c6c381846f07320d7409e85d90c890f7e17c82fd05f611ac2418b3713d226a45988b350a8e1c84392871d0e36112c1cc80eb06ba1c5c32288190c9a1bb4054837e81bb1074185830f06820ca40b380dc81d70bf410085170a022cca06ec3c505fa27a457189a914ce2cc459a81c1049e05ec2f985f90b5a172c01487c701ba16ec54a80eb15790c2e18f841d06160c8a18fc41d063e0c3425084a5029e0f7a2ddc2fd13d226a40548a268943107418f830d078a2084364830f09020dcc0b3814f05fa09b40c4846313d22b8c4d48a67166a093c1f28007000a000417e85f30bf216ec2e5848b01ba)) (q (ReplayFast.packedGroup 6 0x39606783c0814f00ac052c051009a103c509402786e602940508157014e039418b8026860b02a418281c2889b013408b4447809a277221dc2bf13b910e61f98044884b13845764423837e045219fc65b067d034619783cf01a1012e02581aa883b0b7c18540878666021a1a9cadd14b60d4c57b4319886e02aa043c0870631105e1e782b0881f2edc4ee417f82fe2dac12d4409866604120b2c1f502c910161e2835b0619100e28180c7079e21921a4c5230bba1b32177c2ef0d9901062ad8028806700cc02042a1857e273201fc01106861b2c1918481054212ac20f84a3007d056e2708b4a81e30f3c52b403382b60d24437803307b901060ad834910de03cc20783dd03a6088407880410c1d0fee2278028839f26c454e81cf14dd0fd628681aa87bf0bc401443d98ba203b205aca71039e2a7a022c56f016900ce0e98221006601120f7c1ef03190f5622283c1871a00a21dcc4e116990c461eb8310863f01344f84095863e008a022c0950089078614481e0876f014408b43b389c200a2133c28904cd0ebe27080b887530af4014439d84ca19dc10442b781fe0ada05dc0bb02d909de1298612827704ec06c406984ee01a2069c3af01a50e6e50489fd039e25da141c52305050a9e08b82a6873302f41e9439386da1b241898329078a0342012c0ff00490dc6292837083cf12240e0c5ab038100be18d802e822706f400081e703d2044a121c04d04850e4600680bd00fd03f607e81c2871b014c01142bb80b20c2a10bc1bd0589078e10b81e2855b0134156402f82de00ba10bc1bb000207a40f385fc83c700a415d81e3042d0b6600a82ec85830b64160408981a204cc1f683290ca618043558373011101f6364836d00f90d2e100803a80fb0d2c03e438982ae125a1c3c39f08790e161e784a880c3018404c40c1945614ac4ff4041801a21bc0ad8041090203041c9437f87ce203c3df437d88c202221b0c4df057d0d7642281c086ab278c19e8b1c86a325c419e89b6869f01344e0403984b20fcc01c433d840a0cf219fc1330d061e5a19ec4df00f1090e0fa824285970b2c1e0432783ea0992033c9f700ce28ca0a3c4df028d0c8626f8205055d0c7e26f805300510c5629184ec8623093c13c430f87a200da0ffc4fd03fd0c1e10586ba85fb109c13642fb86e60ca404442f986620232037c06f04950bbe14783b285c709b414c85fb032b0a140ca824d04950b7e023802885bb17040b342d987f61f1a167c59f03190b2e5cb81aa853b000c31841e1840a0a72000c00103c100de0008036858b000428f42bf80021392039c00100e50aee00083d4856f00042c542b380020aca104c00104110ad60008b7e855f00043404279800209e2156c001076d0a9e00084b4853b00045cf41558002055203cc00100f10a660008b6c852b000416c426f8002175a136c001053909a600084be84cf00045ae42658002235a121c001089908de0008408844f000444f421f800222a20ffc001112507c600086c683b700041cd41d5800219aa0e7c0010cd9070e000858e838300045d141ab80022eaa0c6c001043d062e0008b8a830b0004428417f800219fa0b6c0010971059e000867c8007000400141658002164a0a3c1c316c62e4a0a2c3ed09a5028e00080a2824b1b6c24388c0822f00042cc40ef865201da047c1bb01dd008e0478022810b063c3b3860880472b140118085156902c61998384810b2af40588085002e043a011c001158a02140588023071e06e40e58abf1586055419480d781ae2082075c6190ca102c60008abd158a2a9c5618117157e087c2fd8547010a02c455a80eb1326004408740b18166264c0e080b0822f2a9c5618abd158a021408b8ab5075a19644588a4a822f008c5618abd0d120d041f38a4b093a06e40da80e109b1043e1f6856c8207040c2ae4085810a2ab207bc331056103ce0e983490aed038e00081b3036a080412b82df0c8e12fa05cc0010751027e1f6865c813315dc2f780b6810b000455e8ac515862e2c4288b971706292c45882bf1569010e0dc81b3036a080412b81468047010c0118ac5013e2aa455e808514fe0fc412c8a4b01c62afc22a8ac2810b027c021802300222af456280cd1702011c5618a4b07a201ac1c88ab480d700441a186b502ce181c1fa834f084a0c8403581d501ee026405c4043954e010c55f8ac515522af452585891585010e0118abd158a2aa404f8351010a117c1e28ab507da04cc329865b16c21aac0218a7f04b21fec07985408087027c0088b81008e046a011cac5021e2b0c4c98aa9157a008c55f81bf008605fc53f4043819a010a08ac3ed06661f1433c404393262b0c0118abf013e005c005804700861634304823703ba0b7417282770309010e0008abd049a292c1e880030529008e5548abd013e045455a83ed0046045c53f82590086025c329832904860efa08bc115156a027c00b8a4b157a14ac0238b808047045455a8abd07da027c0dc858d149609341e888b10cde194401182b6822b022c04f410f9552264c5628abd154e06ec5258ac307a2093c0bd849d03b617dc29d826e82030fc412c856b17761fea075c3ed0a95027e56280eb155a2af4561809f02022afc08781631569043e5568001157a02b4007800b008e2b0c2cb8abd015a003c0058047079a1d042544101957a) (ReplayFast.packedGroup 6 0xe8c22283a3012600b4059803311160234589852f1689023604682fd13e10236053852f095a2c52016c09300620234085802d0136025405a83f1014210d458940b581fe2c5c1e782f5167e0c1c0a88b490246093c1b285f9032e1d5c0dc81e504ea06d4090875c814303fc1f881030a5e095c0da81b906ca2c5204dc9b10a5e268a04ac09507e212a415383cf1625025658b8311169100b60498031011a2edc016802901fe013418f89ed07e2040c12b81b503720d944f7402d935a25bc01689ae812700c454c809313aa2edc0af8a8c812700c40168a9a811b2a7c5a683f10a5e2c645db82bb010327cc4d9804d00f2204c05a406980320e8c013c03f15cd006600c8027164500b61278294804f009c00c8ae114c62074131863f03722cac54983f1093a2ca2013c019004e00b401184f905122c9c0ed8b2a805b00640168a6309fe2cac549845107a22ca2013cb2d00330064013855b078100d60db81b5040206e4171402b83ea27a2013c019071a009c01a8213103a18fc011826304c206e4015817900d2138421b853314de02444f8406993e613f408e402b903a098c31f81b904ae00ac0e783ef153900ae015843705c206b201ac01907a900ae538852b1695009e00c838d0056168c40e826305c2051454440198032009c0e6821304420164185881d006a01a42ad8a95161e2cdc2e28b3080d3098412b809300d203a427082bf13c2273416a89ea804f006431f81b9012a0c5c013855b010202344d48b0f05f22cda046ca4113222a3c1d68331030a16c406a4081862e207412b8bb714ce26a454a8b3713d203fc1f9804d03a9009e00c8095004e207418b8213027e1384092808c804f0c5c40e8213021a18fc5db81b904ae06b41f78027009a25bc4e683a513dd009e12b8059039e026c1fa812102ae103200cc445003200b4013805906162ccc59c8a95161e2cdc1f982690d0e095c1ee8b30804f00b400c8445012a299c4d48a95166e009c4f48bb705f22c3a013c0ff00b201341378079004e0ce200cc019088a025402c802d01420c2c04983ef010200a402680a70296222c4f040a7962214bc53440a1888a029c046c0a107de0204068814b011a0ccc4d140d1962229a416989aa814f11145db80a707de0344026896f13d60ccc23b40d1895e16b40ff8a6b16760bcc4d640a795320d844ea4093952e28fc54e80d11519020659f8687162d00b602c831704c600b4124403582de0a4c0d98035036d01a65a08b4d163203445384019812a04241ff810900b20064185822103a60f74100825704ba0e44222806907de01e407889f280d304c454c4019888a01640848307014e04fc0348201041e028403c818704ae06d40e8800b01da00641458149049604dc09782a502ee024c04081e188ba10fa0c3c3ef021603c407481b50eb206e40a8814f109212741e68a6081d3097409080e901d903c64f8826913d9028654e8a3f131e2a341f680f080d306dc0d9810d04ae04841308069037202840d680e9829204dc097842b02ae03a2053c109060e01645db80a104ae06dc0da82010372061a050c0a703c2080405083ef00f2081c4f841e1836e06cc0868121037206b41f781e1063e0134103c9ed12de040c4e641e18136073a0d6ca9d147e2a6c1f6849c830f02841f78079139a12744f7413f93662a7c58c82d314e1029e4d989f3153e29c407f804d07de0752050c07913a90256571802b0c7e20741098263014e028404a84e10802062c5c18b9706a604cc52b83cf15b1028602c8bb70576111c1c0823b01420dcc1ca8a86814f20741098124812b297456f8af905aa2a2a01ac05902de029c04e8095006a0bda09cc4370512014c2c2413189be062c0c68b970262109c4e4413182620f8442082bf079e2792098c4750452109c4ec410984c60f7418b406d87da01b2074c3ef01d102a60c784ee814f04e433d8130803f126425183f9003d02962c381ac807f13d401f409b87e20fd41c480648093087c09f404584b2026a01fcae3007e13dc05c8a12807f011401f8aed15ae0e340f08022808b00fc576804915ae2bac1f8804480932bac5438109030e00fc576856f019e13dc15d8bb7014e0dcc56b80a5040a000c282404385120a5a018c249019e0c5c131816f006206d201fc235007e284c57680230b46013c10382890b0a2baa01fc235021213dc067821b14262bb452b8a8715d601442b783f1007e0e1456c403f94260144575862313ba00fc024826f133a0dcc35580a90085086e131844104360a4412a824a846b042411a8aed15d6008c2d182890ade047c14b820108822a1a11aca57030e033c57582bb176e0c5c4ee8a87009a0fc425483d115d108ae11a823d0ef90126509899d13ba081c024418795b21244574410980562b82021c1c304560c8c356832915ca010c1ae40f186620f3c33740a784d60f4c02f8819094a10fc095404980920c1204ac47d087e128c1fc402b95ce2b8c01580a715b22a1c26f83ef082a2ba2015cae301e2029c56c809514ae2bac1f683cf0c0200ac1b98379009a284c1cc89dc805b05bc07a80fb021200b42da83f8806300c407a40f1814e2b645718453133a0cc40c38639172e03c41df445387da2baa207c3cd0561009e2d685cf0402009a1e1c331082d029e0538ae6862f098c0b7833b07862012053c4df014e))) (q (q (ReplayFast.packedGroup 6 0x16c025816d0316221c20a88890562172c2e4844b08da0e7c20380bc808b013c0208045089e2c545308013015605b42d28249076e285a027c04f01ce0542027c04f01be01f403b4109886e008a03ec15b0a71013e0208077068e013c08489f3009a11ea03bc045023d013e020804f002601f41a3811d14c629b42ab816d0c5e0ac41648329066229a44c381d9073a01dc4ff411d8082013c03e8347028a13fc594892b125e2cb402d841517420474158815988da101c216839f0fa1051603e8041009e0d1c02d804b0217042c1148b48821704344ab89530235012e00981a7088a018c43a81fd0216149c0dc825304a203b40ee820900960af208dc539082a2e84158888900a60fac1f4844b070d0436270811d056610545d082b10b8e16fc1f583e9085a0e7c05ec18308161f4203ec0450082113c5868a61162a0f441148b168097015405e82150095013e027807d01ce155c29c407d80fa056c0a28b2880fb0104022804f068e04244f98b2d01e60f8c31884450f7a133c194807d021a2d02084c4e10c360acc44381270562171c2df8431085a0e7c2038183081616842f28029009a0d8a027c045089e046c0f58b0c80830104009804f00a20e341248a26809f01140278b0e813b033c01e406b84a2075a025c09d02ea01ea022c1090096005c02280cd02b22e0403584ff14c62ca4055839d09f20aec5104159808a04240ac8017019a002c0238151002e0334005804705da0ecc5a589b316822d341e88615037e12a4347837e808b05640598017020a04240b28a71153e26cc0228b4c82cb005c1d98105820a033c1c641599136012c0a4c4ff029104262ad80170212055e12483c0827b03a4014404b9136005c020815704920e34011815913de29b45a5813d009610dc14482e882b305441e881590a56012c2a78b4c82b315e418c89f282af055c4e6855707c5055e0408041002e055c0ad839d1455055e29583b903d505462ab802881d70f4407583e0808303a40204109802e04220a5c04d13cd05260b6844d13cd051606f81ea827f014c0e04131962e2c4c21c8b18824b01545c04123823607aa04dc051013504861998154823f046c1fd402f82de031c1c5802e823b0acc1eb8168823701344f0410f810200a2086c1d90aed042e0fe88750a461d9a084c39d144d041e1328a18820b011c0054103891a18b2079c04d023503c6102850681d301344f440df809a27ba06ac2dd098d034610083bc816b1cec03484211121029e0b3818b172e2dbc2fa409381960c5a040c0510ac5006600c804280cb029c50940438086284c05380438086289c02180d480bf14942858852809f156c29c4043809e28b402f804f00860af4094822880bf010c027805f1442282c13181b5037228ac091822513fd017e0278043057a28b429789fe809f013c0218051077214e2027c0b507da010c040805100ca017c270804f0d0e024c54b405f85fe2d2c06f832f00fa017c5a04065875e01441f6818103e20194359857b0afe14f2032c3ed05c20e54257841300ca12a4219842f06ea173c196833102b20f3c08340b5808602d402880d11526013c59640e386de088c17740d18086014423383b3079e29c205ac0510aa6056c0144079807e2d2a027c4e1009d01961f784a900ca041416883cb078e0cac1bb843c809f098c05680b48087010c50b8043075e2c62021c04301aa289a021c0790086013c15e80d0809f013c07185e10045013e008804f0771034606880e8809f013c067830b008e0252027c011009e0252074c02301c7033c20e40d1945a14cc51740c1821e28b2021c07901c6034402180c11459034651683ed01a228a42a38a2a81c701e41d8805109c2056c5a6852b14e1024e0b680930315010e1c680430ac50346514854b12f102d60da81b703720804068407980f2285c1d480530a420e34311856280f302d403c406180c2049205ac0b501ab014402040b5810202d41d780f3163226cc1a0868900a20b641f389f3095210140b240d188020a645c48194816b0ebc0408b4116322d3405a8a9f0882098c10681b50166077c0dc8b4b0502139c1f3849d14e102d6028895309ea0fc403284af09521aac1e284490d6a2d2c4d985470b2212c41e48471066e0ae2053c425017102865d483ed06e60d7a04ac0030129026e029834e809f013c0114099802a0db41558312812718ec2308092812b18f419f408180a20202049c3ed10220bec3cb408d853a0baa040c445005101f64d98331163101e627f80b880d30a3c1d5405f83a602641ee4043802a015c364836d00fa0d342f18312807f013c23d4033871a07aa00cc0190066091c40e4035807e2bc2019c3d5019e0062018c03f15f500b623f805e803300b45338019074600b45998019005a00fc59c8b3704da038c2fd81b902f62cd2016c019074600b4011803114de29ac538856f086e047c0218201088228fa018c019005a01a401183a3088a0e34018843705120244019803500ca27c40d58bb7172e223c58b4035953a076c54c4033851210dc2208263040206d424f81b90c220dec2088b4907422d0a018cb47169a00c454f852f07e22c645db80b3010100c61318034805b006403483a3005a11140188a6f14d629c451f83f10066298420a8a6c80672edc4e6804d022e01e435882010c921572016c01900d2) (ReplayFast.packedGroup 6 0x1984076803b001a032c097813702e600f40f080a8807b00340658445006a00b42d9818f0cc203b401d812f02e6004c09b80170a4a05f42788569087d00ee00980170cc60534276837109e100e65838b0515fa2c240b18b00801b01042b382630071000e00883330006003201cc039038a0014122805700b2011c01a80cb0022006c01d80f901ea0f9c0b98171031e184c0d282a909e213b41da8525036e034c013803d03120dac429840909fd00f638c8419096500ee01c8057000a00d4065801100360444214841f01f605c41194039800a007201ac02d038e1b02016c0410acd0046270802d008211144d984250ab6004458c80350af201340fa803909fe03cc12181170c7a009c2fc8193037215dc1948797169900e600183db169500d62708011163202b401a84ff111600f45178079004500d602d84e100222c642ab8041084a13844a98957088a0f3c01a8113004e02245a64035879e000c22b82cb0cb618c422583bf060611b41f4832b0fa100462708011005613fc01a857907262d3201ac04d012a2d32018c5b30c26198412f81b4805b159c2b283bb003100ae016802b00822bb40de8b40805b111401680c7041228ba016c0b300560ca422284f5168226cc0208aed0226090c104800306ba02bc006402b868200ac016845f13161b2415689d2805b2d2c0168341005606ec0bd83250bf60a0c1f3849d0abe0632016c3410056117c4df824f068200ac22f86c9046e25ca015c0410062031c032401f976e007a013c4e11681005601b868302a9003634784c68003009c000800d005602e4056816d005a00542be8846802b00544bc402d810214e2015c00d00520144513400d804e0004015800d002a02b444589b3015a222c02d898702da19642e583cf0306223c453888905620564093400d805a00ac0138001001a00544d4403380aa031c28180e306362132006c09d001a00ca015c02d000200ac0ae83cf054100ae0748539000100560dd8160800300b40138015000202741e04001805600a400081bb134500ae0598039005202e40a98000802b00b40138015057e00ac4f082bf0076117c01a8073138500ee008810504920d0c063845f007607d410b833d03de2b3c1448b56807706342cf802313da096c4f940358172271a015c02b03760634000861480570afc4b74015805a009c01a8015005602740598b21163a05fc557402b806a0d5401a845f005600ec04b8327146100ae008845f049203a4011802b166206f40a3816b05122d5200ac02d004e00d400a80f1055e028201dc1bd00ce13740274015805a009c01a8015163a0c844d24015805a009c01d808f002a0b6412480490045023e1a881bb06420b144fb403b804e00ec00a8249006700cc011403b837a00ec190821713ed00ee4b889b7009a08140524035806a02cc587400d801a027409282cc806b00d40d3808f012200ec4d286c5055d00ee05081bb0076080c04c8a30814302e44bd4091811e06f40c680730bf628040bd8a34811f00d41c5808f0072269458d81bb0ae200ea047c035018e140c20d838b097606f401c858106962e1201ac08f006a024404b81f50166041a04bc9e308be27d2048c1bd042e013a047c035011e06ec156804f8412271201ac0c7006a13441a189e3042e2c6a01ac035018e0ca41c581bb009e0b144f1827b13e9013e0c68185176616a41fb4035934a25c413d82171369009e01a8041004d00c60208030806b00d40208065005a031c194804f081e2ba2027c04100ca013c56c8039802a055a01ac041006a00b40208065018e0ca401c8adb02da18bc52c87bd15e500e6016804100ca031c194834106862bbc4cf81bf15de2bcc0aa8af4805b00b404b8039014205b43178539000202445948b23037206ec17580ef134d02960fa86368143052c29c4097808200e4570409180a22882047c97b064e25c2025c2bf138d01265a7826716a500e60168039015a05b43178049068e08b408b80510096016c1e7810a80930a840b6865900520f3c026813313e100e60168039031a012411384428093059c5b081851712063417f8a6706b2089c4d48023011e27a4261888b166e2a5434d8048811f0f9459a404b8096261a01cc041005a2b8c52b816d0cb20f3c0998aea805b00b401c8b0d0762285a01cc02d007201f605c8a20807300b40f580510102289c00a80c0805b039401640339666099c59c402d805a00cc01c8b0c80ef0b3c0f64039834e2c3c58c8b1707da048c01c8b1302622a3410280a5027209c412b802306e60e0c19d83d304d6107c05f83f9043211f414683968073048c4458b1716322c3c4d181bb01622c4401c80a1151a008c0dd8167011e00ec5b7807680730fcc3fd80970072180c194837306f900ce0208ad9005b00b45db807d057600cc27c8a6313ce008c0488b2c80fb0a8409e8029063e0e34026896f003e06ec08089d4803f05bc00f402d976e013a00fc01f025600b421f407784ae0342027c0410875012650b89ff1456233c4698a210286289c024811a8097222c4ff4049879e0432022c053009a276a020c041009e004c02280ad068e2de4025815b14da2d2c5158051040607c414c80490356196c14280230b86223c02b85ff0856211c09b814f0275012e022804f002601040568b790096155c1ce89fe809701140278041068e)) (q (ReplayFast.packedGroup 6 0x1f1a02bc019000e091426080cd065215d406b87bb025a033c02b801f1591015e0678057003e2ada02bc333003e2652018c0310009015600080190051005600080288007000c00a404f800602ea024c003056100de0018036807b000c0aa40398006049a014cb0300522b5c01e80388053000c0148b0114be2c1c1e88229161100a652f8049160e000c0148b0514be0f44027402980522bf452f83410d120f9c02a8b0707a2127435b81b90ca2064426c405594be01261278b068053015400180291602015c05680488087000c20b40418006057a01ecb03007a2c0458180410085012e00180a68083226c24a804115f900f60458afd015a012c01e40498092222c17840579606010602089a080ab000c22c815c80970bc4028801316f2285201cc04b160e2c0c0018afd079a057401c404f806e2c22025c89b008501260288a14808f000c228404380060f7a020c0030786297a018c0510019009e02380268047000c0ae401d898209fc0d940059456007402180050062008a002c04307760074002800302da18bc0c584610082285c513804305d60ca413983310f72260c2a2806d130101060018a3312fe28741e680f6804f000c29c401d8092001400d80270456010c1dd804b0536015400e804f10ea010202ac0430092006c1dd80050456012c14d80550366066c277405580860b6c29f84f303f2066c10e82610369013e2f6827d09e5012e02a87fd0902126c41840498086226c020c003021d00c644d8080804f010c0e588030eca038416380268037000c03e400580822884001801b008600140e581b9077600c451b898106660122018c003008628ac1dd803112ea0eb432c88b112f500c60018031145600140dc8121008621d400281cb009500c60218005039628ac0dc83bb04fa1d9c28c80311462000c16e84c48063000c1268a2b008600140e583bb006225f4187897480630fb40218005033a09340e58a2b03720eec08a8a0301d6145450680470062020c040404b8006012a024c31d06e6189c024401b808600140e3821100ae072c1dd8041035e07140dc8003031e182451581a5000e059c0c285c11706006c02784c50a3213b4161824a80af010c002821104ed013e511897d14360d5c501401b944a281c51b84cf143d0016021838f036a000c021804f00c606cc1068057000a001c02c82e503f6067c1fe876710f601d4292801b02fa04da02cc043098203b202bc80b023203b2027c2110365012600180d48083000c0218041071e06e451580d7065201245168155145101060218049009e21d40208241036d013e02781b700860eec02b832507ce020400182571456098c1cd8415144d015e001804300920eec02781b7050e214c19484870a2214640d981b901aa28a2027c04300920eec027805700be13ba02bc0550a1617aa02ac4cb0645013e10081f30102013600180768093072c26b83450eca02dc0318349042220bc0c7404180c607f443a83bb0422184c43d876706d21cdc429403f8006059a01dc003045100ce026800c805f000c16f402b800605b2000c0030001009e10e852909a9009619982c08047000c0f5401f80a6003200dc09b005100460e48230801b00a4001c01b0aae000c011801f0ca619442d685c7001a156c1e8815a801b004407f8445001a159c06c80db049a21d42bc808100ba18fc0dc8024804706ac5cb801f82b60ee43b1855a803700340194003800614d2006c557001a0104212400d802206ec2ad8445003613fc270802b005e113a001c445001a004401184e100a6000c00f8557007613fc58580270ab606ec017c403005d00f623d8b0680770044198803a80070044001800d0046014c00f8331007629b40468a66807719d4016c3cf0aa9000e001844f001a169c01680190022008c01d8a6313fe29b401f8a668077008c02981b9039600ec01e8a27025228ac5148863145900f60f88631007a2cc423d8b3c807b0cd416b87bd079e2cd201dcb23097a2c92016c44504c62072013c02d0849007e001844e8037078c00840038aae00440018041001a0e3421280a3049e056a001c5670032006c0068017048a11142d98031003a0b940dc80850a320e3427f8003004d006e00d836706d6007c222403581ae006200fc0b500d20c240fb401b8036185c00c800d06260c3419480110ace0e3421281bb003e03f427f401f8036185c00c803b0acd006e222801f003600ce00c85668037007c00b801b0acd007e1e28135003e01040068011084a11142ad815b0376148c2ea82cb03860ad401386050d1a04245b7824f010e00ac532401f801a0e3200dc03103f611a2006c00d084a006c00881bb003e07cc35285f316c206a42fc81e9022d006e008801b001a00d42b3402f84120af200fc445001a1094008801b001a00d406585670376007c017855b0772056c01980270ae6113c01dc4e1005500be006801f0022006c01a85670196156c01780338d9a0c54232852300c21d9c037402f89fe004401383b90846056a00fc02f003e156a017c05902de032c008801b005e2edc019401f8772004400d80cb09fe00ec00f844e80770044064815a806b024c021400d801a032c005802d088a16cc01a866101da063c0088017089e00ec14f82a3033e13b42788315037214641ad8027066a040c180403b888a00d401685b3031e) (q (ReplayFast.packedGroup 5 0x26a40028023079e261a001c00f1006001400189b500822622001c00f1006000c24780108007003c4018003006627d2004c01500aa004c0078803000600140048b31001600fc5b78017006619e400689f907ce0fcc022833b13ad005e01989708013004c02a8015000a000c00788030016005c1978043001200fc5b78033013e274200bc00b0056005c1e780c509f9005e024803b066226f2007c00f0982098412983d8801f130400781cb0eca067c107818e802301240118016801f000c002803312de27ac4f480111399001600780270009004e02a801b0026047a00dc1050019005e198800a80230f3c027400b80aa0524001801a80130004014800b0012269a005c00b001226c44d7803b07a2261a005c001135200a4004c019001e01ac0e480c3103e01fc004801d0361001e01780068013082c10780ec800f005c002400380061d6a002c00b0007033c0038021002a0064122801f009600141f88003149e2b441c685148007012c010800507e2001c00a80190006068c0dc8011003e02b40678009004a0f1406e8329007a266402b8a50804b008402580470009002635c8038800b001c00a80190006068c0dc80110096007c1228021015a033406783a715022634541803d022a0ca406b8a7c8007012c00f80150032001c1228021019a033c126800314762a040028a828007005400c824d0096007c00382450042033c1f8800315a2293c1e886b70ca2171c24583bb132d000e126804b003e008405680cf00062ac435c8036800b0f4401b4003802a0064260823f04a6014c0038003034206c40f98201041e0014028804c8007005400c84c1047e094c029824d0096007c01080cf000e00240dc81c90332000c4cc8a51004a2ae401a81b70652083c173805b056d012e00f8015003213040038021015a033c0048ab30a3a144c02c824d047e094c56a805307a2012c55d83bb071e00d40db899b0332083c173827900b701ec04d4059800e091456980ad156600440d1899b0372009455d80350652015e1c682b680a7001c30980ed034208bc0d840218002008400f852c8043033c0038019048a00845668b510a6229dc02984e9003206e40e489bb03ce070c58f85ad0f8e0ca419980d7165d008602b8019000e09140678059004206e4006805315962b245268aaf10f2265202cc019098203340678007002201c40e4881f00fe08fc0f98239036203b4100805a80af0064003824500ae00840dc81c900b1008600c84c1000e033c0d081a303e608fc0d882010042016e10781410099016602c89b5007a26e202cc0cd019e016c01e8a7315420164564405b94ea2a8c5658059827e) (ReplayFast.packedGroup 1 0x200a400c8007002a00c400a80550026002400183470045000e0028003009e00b45334005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19823 : (runProg 6 (evenMask 217) (s19823,get4 s19823 0) p19823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h85 h89 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u54 := (R u118 Z2734 118)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s19823 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5368,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1148,(R (R Z7046 u74 74) u105 105),Z1148,Z1148⟩,(R Z2240 u123 123),Z3501⟩,⟨⟨Z297,Z5859,Z297,Z297⟩,⟨(R u96 Z1456 96),Z7301,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2432 112),Z3771⟩,⟨⟨Z580,(R (R Z6318 u37 37) u101 101),Z580,Z580⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z7597 u37 37) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z2807,Z4171⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6746 u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2002,(R u48 (R u32 Z3284 32) 48),Z5083⟩⟩,⟨⟨⟨Z160,Z5531,Z160,Z160⟩,⟨(R Z1200 u85 85),(R (R Z7137 u37 37) u101 101),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u112 Z2279 112),Z3616⟩,⟨⟨(R Z349 u67 67),Z5966,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1548 96),(R Z7377 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2476 112),Z3832⟩,⟨⟨Z638,(R (R Z6540 u37 37) u101 101),Z638,Z638⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7753 u105 105) u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2866 u54 54),Z4699⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R Z6810 u37 37) u101 101),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u48 Z2044 48),Z3331,Z5144⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5652,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u121 (R u89 Z1284 89) 121),(R (R Z7181 u74 74) u105 105),(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,(R (R Z2345 u101 101) u125 125),Z3658⟩,⟨⟨Z392,Z6080,Z392,Z392⟩,⟨(R u96 Z1599 96),(R (R Z7464 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2647,Z3868⟩,⟨⟨Z680,(R (R (R Z6603 u37 37) u101 101) u105 105),Z680,Z680⟩,⟨Z1847,(R (R (R Z7807 u37 37) u101 101) u125 125),Z1847,Z1847⟩,(R (R Z3023 u51 51) u57 57),Z4900⟩,⟨⟨Z1005,Z6886,Z1005,Z1005⟩,(R (R Z2108 u9 9) u57 57),Z3395,Z5197⟩⟩,⟨⟨⟨Z262,Z5745,Z262,Z262⟩,⟨(R u89 Z1397 89),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2386 112),Z3733⟩,⟨⟨Z518,(R Z6173 u74 74),Z518,Z518⟩,⟨(R u96 Z1646 96),(R (R Z7531 u37 37) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3975⟩,⟨⟨Z739,(R (R Z6648 u105 105) u123 123),Z739,Z739⟩,(R (R Z1947 u37 37) u54 54),(R Z3131 u57 57),Z5030⟩,⟨⟨(R u21 Z1045 21),(R (R Z6993 u37 37) u101 101),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R (R (R Z2186 u74 74) u105 105) u122 122),Z3447,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5396,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z7058,Z1167,Z1167⟩,(R u48 Z2248 48),Z3515⟩,⟨⟨Z308,Z5866,Z308,Z308⟩,⟨(R u21 Z1486 21),(R Z7318 u123 123),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2436 112),Z3794⟩,⟨⟨Z600,Z6368,Z600,Z600⟩,⟨Z1751,(R (R (R Z7610 u37 37) u101 101) u123 123),Z1751,Z1751⟩,Z2822,Z4251⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6758 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2021,(R u112 (R u96 Z3310 96) 112),Z5100⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5547,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),(R (R Z7146 u37 37) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2286 112),Z3620⟩,⟨⟨Z354,(R (R Z6000 u37 37) u101 101),Z354,Z354⟩,⟨(R u96 Z1558 96),(R (R Z7415 u37 37) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2480 112),Z3849⟩,⟨⟨Z652,(R Z6566 u125 125),Z652,Z652⟩,⟨Z1818,(R (R (R Z7773 u37 37) u101 101) u122 122),Z1818,Z1818⟩,(R u118 Z2879 118),Z4745⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z6856 u37 37) u101 101) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2050 48),Z3341,Z5148⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5687,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u121 (R u89 Z1299 89) 121),(R Z7193 u74 74),(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,(R u48 Z2349 48),Z3675⟩,⟨⟨Z405,(R Z6104 u74 74),Z405,Z405⟩,⟨(R u96 Z1604 96),(R Z7468 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2652 u50 50) u51 51),Z3873⟩,⟨⟨Z705,(R (R Z6614 u37 37) u101 101),Z705,Z705⟩,⟨Z1854,(R (R (R (R Z7815 u37 37) u101 101) u122 122) u123 123),Z1854,Z1854⟩,Z3067,Z4915⟩,⟨⟨Z1018,(R Z6901 u74 74),Z1018,Z1018⟩,Z2139,Z3417,Z5224⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5750,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1419 32),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2390 112),Z3741⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z6202 u37 37) u74 74) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1650 96),(R (R (R Z7543 u37 37) u101 101) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 Z2780 118),Z4031⟩,⟨⟨Z746,(R Z6672 u125 125),Z746,Z746⟩,(R u118 Z1966 118),(R u118 Z3204 118),Z5062⟩,⟨⟨(R u21 Z1058 21),(R (R (R Z7009 u37 37) u101 101) u105 105),(R u21 Z1058 21),(R u21 Z1058 21)⟩,Z2191,Z3456,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1192,(R Z7075 u105 105),Z1192,Z1192⟩,(R u48 Z2259 48),Z3522⟩,⟨⟨(R Z323 u3 3),Z5871,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1521 32),(R Z7359 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2462 48),Z3820⟩,⟨⟨(R Z617 u74 74),(R Z6392 u122 122),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z7742 u37 37) u101 101),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R Z2835 u115 115) u117 117),Z4291⟩,⟨⟨Z883,(R Z6772 u105 105),Z883,Z883⟩,(R Z2026 u101 101),Z3320,Z5122⟩⟩,⟨⟨⟨Z181,Z5571,Z181,Z181⟩,⟨(R u96 Z1232 96),(R Z7152 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2307,Z3641⟩,⟨⟨Z360,(R Z6020 u122 122),Z360,Z360⟩,⟨(R u32 Z1575 32),(R Z7450 u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2484 112),Z3856⟩,⟨⟨Z666,(R (R Z6572 u37 37) u101 101),Z666,Z666⟩,⟨Z1822,(R (R (R Z7797 u37 37) u101 101) u105 105),Z1822,Z1822⟩,Z2962,Z4763⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R Z6861 u37 37) u101 101) u123 123),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2065 112),Z3357,Z5173⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5706,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u89 Z1335 89),(R (R Z7199 u74 74) u122 122),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u48 Z2360 48),Z3697⟩,⟨⟨Z471,(R (R Z6138 u37 37) u101 101),Z471,Z471⟩,⟨(R u32 Z1629 32),(R Z7476 u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2674,Z3877⟩,⟨⟨(R Z720 u74 74),(R (R (R Z6624 u37 37) u101 101) u123 123),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1860,(R (R Z7821 u105 105) u123 123),Z1860,Z1860⟩,(R (R Z3099 u122 122) u123 123),Z4932⟩,⟨⟨Z1024,(R (R Z6915 u74 74) u123 123),Z1024,Z1024⟩,Z2146,Z3427,Z5247⟩⟩,⟨⟨⟨Z289,Z5771,Z289,Z289⟩,⟨(R u32 Z1431 32),(R (R (R (R Z7271 u37 37) u74 74) u101 101) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2404 48),Z3760⟩,⟨⟨Z548,(R (R Z6224 u74 74) u122 122),Z548,Z548⟩,⟨(R u96 Z1655 96),(R Z7548 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4051⟩,⟨⟨Z762,(R Z6724 u105 105),Z762,Z762⟩,(R Z1972 u101 101),Z3234,Z5066⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R (R Z7014 u37 37) u101 101) u123 123),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,Z2205,Z3488,Z5303⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5505,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1196 u85 85),(R Z7130 u105 105),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u112 Z2269 112),Z3533⟩,⟨⟨Z341,(R Z5943 u122 122),Z341,Z341⟩,⟨(R u32 Z1533 32),(R (R Z7373 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2472 112),Z3827⟩,⟨⟨Z628,Z6434,Z628,Z628⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7747 u37 37) u101 101) u125 125),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2840,Z4543⟩,⟨⟨Z920,(R Z6790 u122 122),Z920,Z920⟩,(R u48 Z2032 48),Z3325,Z5138⟩⟩,⟨⟨⟨Z186,Z5586,Z186,Z186⟩,⟨(R u96 Z1241 96),(R Z7169 u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2316 u37 37),Z3647⟩,⟨⟨Z378,Z6046,Z378,Z378⟩,⟨(R u32 Z1579 32),(R Z7458 u122 122),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3862⟩,⟨⟨Z670,(R Z6592 u122 122),Z670,Z670⟩,⟨Z1843,(R (R (R (R Z7802 u37 37) u101 101) u105 105) u125 125),Z1843,Z1843⟩,Z3006,Z4818⟩,⟨⟨Z989,(R (R Z6866 u105 105) u122 122),Z989,Z989⟩,(R u112 Z2073 112),Z3382,Z5185⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5727,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1380,(R (R Z7208 u74 74) u105 105),Z1380,Z1380⟩,(R u48 Z2364 48),Z3704⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6154,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1642 32),(R (R Z7523 u37 37) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2678 u114 114) u115 115),Z3881⟩,⟨⟨Z735,(R (R (R Z6628 u37 37) u101 101) u125 125),Z735,Z735⟩,Z1870,Z3108,Z4996⟩,⟨⟨Z1031,(R Z6930 u123 123),Z1031,Z1031⟩,Z2157,Z3436,Z5260⟩⟩,⟨⟨⟨Z293,Z5834,Z293,Z293⟩,⟨(R u96 Z1445 96),(R (R (R Z7291 u74 74) u122 122) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2408 48),Z3764⟩,⟨⟨(R Z562 u67 67),(R (R Z6262 u37 37) u101 101),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7556 u125 125),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2795,Z4111⟩,⟨⟨Z773,(R (R Z6740 u37 37) u101 101),Z773,Z773⟩,Z1996,Z3264,Z5070⟩,⟨⟨(R u118 Z1134 118),(R (R Z7020 u105 105) u123 123),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R (R Z2236 u105 105) u123 123),Z3495,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5371,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1160 21),(R Z7047 u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R Z2241 u105 105) u123 123),Z3503⟩,⟨⟨Z298,Z5862,Z298,Z298⟩,⟨(R u96 Z1457 96),(R Z7304 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2433 112),Z3773⟩,⟨⟨Z588,Z6328,Z588,Z588⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z7605 u37 37) u101 101) u105 105),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z2809 u51 51),Z4179⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6747 u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2009,(R u112 (R u96 Z3300 96) 112),Z5091⟩⟩,⟨⟨⟨Z161,Z5537,Z161,Z161⟩,⟨(R u32 Z1209 32),Z7139,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2280 112),Z3617⟩,⟨⟨(R Z351 u67 67),Z5994,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1549 96),(R (R Z7380 u105 105) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2477 112),Z3842⟩,⟨⟨(R Z643 u9 9),(R Z6544 u105 105),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7769 u37 37) u101 101) u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u118 Z2867 118),Z4723⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z6840 u37 37) u101 101),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u48 Z2045 48),Z3335,Z5145⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5658,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u121 (R u89 Z1287 89) 121),(R (R Z7185 u74 74) u122 122),(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,(R (R (R Z2346 u101 101) u105 105) u125 125),Z3660⟩,⟨⟨Z401,(R Z6090 u122 122),Z401,Z401⟩,⟨(R u96 Z1600 96),(R (R (R Z7465 u37 37) u101 101) u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2648,Z3869⟩,⟨⟨Z694,(R (R (R Z6604 u37 37) u101 101) u105 105),Z694,Z694⟩,⟨Z1848,(R (R (R Z7812 u37 37) u101 101) u122 122),Z1848,Z1848⟩,(R (R Z3025 u51 51) u57 57),Z4903⟩,⟨⟨Z1015,(R (R Z6893 u37 37) u101 101),Z1015,Z1015⟩,(R (R Z2109 u9 9) u57 57),Z3397,Z5203⟩⟩,⟨⟨⟨Z263,Z5746,Z263,Z263⟩,⟨(R u89 Z1400 89),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2387 112),Z3735⟩,⟨⟨Z519,(R Z6175 u74 74),Z519,Z519⟩,⟨(R u96 Z1647 96),(R (R (R Z7539 u37 37) u101 101) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 Z2774 118),Z3987⟩,⟨⟨Z740,(R (R Z6652 u105 105) u125 125),Z740,Z740⟩,(R (R Z1948 u37 37) u54 54),Z3181,Z5053⟩,⟨⟨(R u21 Z1046 21),(R Z6994 u105 105),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R (R (R Z2187 u74 74) u105 105) u122 122),Z3451,Z5265⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5410,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1180,(R (R Z7060 u37 37) u101 101),Z1180,Z1180⟩,(R u48 Z2249 48),Z3517⟩,⟨⟨Z309,Z5867,Z309,Z309⟩,⟨(R u89 Z1498 89),(R Z7319 u125 125),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u48 Z2456 48),Z3795⟩,⟨⟨(R Z612 u74 74),(R (R Z6370 u37 37) u101 101),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1753,(R (R (R Z7611 u37 37) u101 101) u125 125),Z1753,Z1753⟩,Z2823,Z4259⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6763 u74 74) u125 125),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2022,Z3317,Z5104⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5550,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),(R (R (R Z7149 u37 37) u101 101) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2295,Z3632⟩,⟨⟨Z356,(R Z6004 u105 105),Z356,Z356⟩,⟨(R u96 Z1560 96),(R Z7416 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2481 112),Z3852⟩,⟨⟨Z658,(R (R Z6569 u37 37) u101 101),Z658,Z658⟩,⟨Z1819,(R (R (R Z7774 u37 37) u101 101) u123 123),Z1819,Z1819⟩,Z2891,Z4751⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6857 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2058 112),Z3351,Z5152⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5692,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R u48 Z2350 48),Z3677⟩,⟨⟨(R u65 Z443 65),Z6118,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1605 96),(R (R Z7471 u105 105) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2671,Z3874⟩,⟨⟨Z706,(R (R Z6616 u37 37) u101 101),Z706,Z706⟩,⟨Z1856,(R (R (R (R Z7816 u37 37) u101 101) u122 122) u125 125),Z1856,Z1856⟩,Z3075,Z4916⟩,⟨⟨Z1019,(R Z6902 u74 74),Z1019,Z1019⟩,Z2141,Z3418,Z5227⟩⟩,⟨⟨⟨Z277,Z5751,Z277,Z277⟩,⟨(R u32 Z1420 32),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2401,Z3756⟩,⟨⟨Z539,(R (R (R Z6204 u37 37) u74 74) u101 101),Z539,Z539⟩,⟨(R u96 Z1651 96),(R (R (R Z7544 u37 37) u101 101) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4035⟩,⟨⟨Z747,(R (R Z6704 u122 122) u123 123),Z747,Z747⟩,(R u118 Z1967 118),(R (R Z3207 u122 122) u125 125),Z5063⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R Z7010 u37 37) u101 101),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,Z2200,Z3460,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5453,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z7087 u37 37) u101 101),Z1193,Z1193⟩,(R u48 Z2260 48),Z3524⟩,⟨⟨Z334,Z5872,Z334,Z334⟩,⟨(R u32 Z1522 32),(R (R Z7362 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2465 48),Z3821⟩,⟨⟨Z618,Z6412,Z618,Z618⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7744 u37 37) u101 101),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z2836 u115 115) u117 117),Z4295⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6785 u37 37) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R Z2027 u101 101),Z3321,Z5127⟩⟩,⟨⟨⟨Z183,Z5580,Z183,Z183⟩,⟨(R u96 Z1235 96),(R Z7154 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2308,Z3642⟩,⟨⟨Z365,Z6030,Z365,Z365⟩,⟨(R u32 Z1576 32),(R Z7451 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2485 112),Z3857⟩,⟨⟨Z667,(R Z6574 u105 105),Z667,Z667⟩,⟨Z1828,(R (R (R Z7799 u37 37) u101 101) u105 105),Z1828,Z1828⟩,(R (R Z2967 u50 50) u57 57),Z4773⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z6862 u37 37) u101 101) u125 125),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2067 112),Z3359,Z5178⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5707,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u89 Z1338 89),(R (R Z7200 u74 74) u123 123),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2361 48),Z3699⟩,⟨⟨Z472,(R (R Z6139 u37 37) u101 101),Z472,Z472⟩,⟨(R u32 Z1633 32),(R Z7477 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2675 u114 114) u115 115),Z3878⟩,⟨⟨Z721,(R (R (R Z6625 u37 37) u101 101) u125 125),Z721,Z721⟩,⟨Z1865,(R (R Z7822 u105 105) u125 125),Z1865,Z1865⟩,(R (R Z3101 u122 122) u123 123),Z4960⟩,⟨⟨Z1025,(R (R Z6916 u74 74) u125 125),Z1025,Z1025⟩,Z2153,Z3428,Z5253⟩⟩,⟨⟨⟨Z290,Z5785,Z290,Z290⟩,⟨(R u32 Z1432 32),(R (R Z7272 u74 74) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2405 48),Z3761⟩,⟨⟨Z557,(R (R Z6228 u74 74) u123 123),Z557,Z557⟩,⟨(R u96 Z1656 96),(R (R Z7549 u105 105) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 (R Z2786 u114 114) 118),Z4067⟩,⟨⟨Z763,(R Z6730 u125 125),Z763,Z763⟩,Z1977,Z3235,Z5067⟩,⟨⟨Z1095,(R (R (R Z7015 u37 37) u101 101) u125 125),Z1095,Z1095⟩,Z2209,Z3489,Z5304⟩⟩⟩,⟨⟨⟨⟨Z141,Z5508,Z141,Z141⟩,⟨(R Z1197 u85 85),Z7131,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u112 Z2273 112),Z3572⟩,⟨⟨Z342,Z5954,Z342,Z342⟩,⟨(R u32 Z1534 32),(R (R (R Z7374 u37 37) u101 101) u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2473 112),Z3829⟩,⟨⟨Z632,(R Z6440 u122 122),Z632,Z632⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7748 u105 105),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R Z2861 u54 54),Z4611⟩,⟨⟨Z921,(R Z6791 u123 123),Z921,Z921⟩,(R u48 Z2038 48),Z3326,Z5139⟩⟩,⟨⟨⟨Z187,Z5597,Z187,Z187⟩,⟨(R u96 Z1244 96),(R Z7173 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2317 u37 37),Z3649⟩,⟨⟨Z379,Z6048,Z379,Z379⟩,⟨(R u32 Z1580 32),(R Z7459 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2628,Z3863⟩,⟨⟨Z671,(R Z6594 u123 123),Z671,Z671⟩,⟨Z1844,(R (R Z7804 u37 37) u101 101),Z1844,Z1844⟩,Z3009,Z4848⟩,⟨⟨Z992,(R (R Z6867 u105 105) u123 123),Z992,Z992⟩,(R u112 Z2074 112),Z3384,Z5186⟩⟩,⟨⟨⟨Z247,Z5733,Z247,Z247⟩,⟨(R Z1381 u25 25),(R (R Z7213 u74 74) u123 123),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 Z2375 112),Z3706⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6156,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),(R Z7524 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2679 u115 115),Z3884⟩,⟨⟨Z736,(R Z6632 u105 105),Z736,Z736⟩,Z1924,Z3109,Z5001⟩,⟨⟨Z1036,(R Z6939 u105 105),Z1036,Z1036⟩,(R (R Z2183 u105 105) u122 122),Z3437,Z5261⟩⟩,⟨⟨⟨Z294,Z5837,Z294,Z294⟩,⟨(R u96 Z1446 96),Z7297,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2411 48),Z3765⟩,⟨⟨(R Z564 u67 67),(R (R Z6264 u37 37) u101 101),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7563 u125 125),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2796,Z4119⟩,⟨⟨Z774,(R Z6741 u105 105),Z774,Z774⟩,Z1997,(R u48 (R u32 Z3274 32) 48),Z5071⟩,⟨⟨(R u118 Z1139 118),(R Z7038 u74 74),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z2237 u105 105),Z3496,Z5312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1161 21),(R (R Z7050 u74 74) u122 122),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2243 48),Z3505⟩,⟨⟨Z299,Z5864,Z299,Z299⟩,⟨Z1466,(R Z7305 u123 123),Z1466,Z1466⟩,(R u112 Z2434 112),Z3774⟩,⟨⟨Z590,(R Z6340 u122 122),Z590,Z590⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7606 u37 37) u101 101),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R Z2813 u51 51),Z4239⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6749 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2010,(R u112 (R u96 Z3306 96) 112),Z5092⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5541,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),(R Z7143 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2281 112),Z3618⟩,⟨⟨(R Z352 u67 67),(R (R Z5998 u37 37) u101 101),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z7381 u105 105) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2478 112),Z3847⟩,⟨⟨Z650,(R Z6560 u122 122),Z650,Z650⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7770 u37 37) u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u118 Z2869 118),Z4727⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6841 u105 105),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u48 Z2047 48),Z3337,Z5146⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5661,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u121 (R u89 Z1293 89) 121),(R (R Z7187 u74 74) u125 125),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,(R (R (R Z2347 u101 101) u105 105) u125 125),Z3671⟩,⟨⟨Z403,(R Z6092 u122 122),Z403,Z403⟩,⟨(R u96 Z1601 96),(R (R (R Z7466 u37 37) u101 101) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2650 u50 50) u51 51),Z3870⟩,⟨⟨Z695,(R (R Z6606 u37 37) u101 101),Z695,Z695⟩,⟨Z1850,(R (R (R Z7813 u37 37) u101 101) u123 123),Z1850,Z1850⟩,Z3052,Z4904⟩,⟨⟨Z1016,(R Z6894 u105 105),Z1016,Z1016⟩,Z2136,Z3399,Z5211⟩⟩,⟨⟨⟨Z267,Z5748,Z267,Z267⟩,⟨Z1403,(R (R Z7264 u74 74) u125 125),Z1403,Z1403⟩,(R u112 Z2388 112),Z3737⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6196 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1648 96),(R (R Z7540 u37 37) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z2775 118),Z4023⟩,⟨⟨Z742,(R Z6664 u122 122),Z742,Z742⟩,(R Z1950 u54 54),(R Z3182 u54 54),Z5056⟩,⟨⟨(R u21 Z1050 21),(R Z6998 u122 122),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R (R Z2188 u74 74) u122 122),Z3452,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5411,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,Z7062,Z1181,Z1181⟩,(R u48 Z2254 48),Z3519⟩,⟨⟨Z310,Z5868,Z310,Z310⟩,⟨(R u89 Z1504 89),(R (R Z7354 u37 37) u101 101),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u48 Z2457 48),Z3799⟩,⟨⟨(R Z614 u74 74),(R (R Z6372 u37 37) u101 101),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7733 u37 37) u101 101),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2833,Z4279⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6764,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z2024 u101 101),Z3318,Z5110⟩⟩,⟨⟨⟨Z178,Z5569,Z178,Z178⟩,⟨(R u32 Z1221 32),(R (R (R Z7150 u37 37) u101 101) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2301,Z3633⟩,⟨⟨Z357,Z6008,Z357,Z357⟩,⟨(R u96 Z1561 96),(R (R Z7445 u37 37) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2482 112),Z3854⟩,⟨⟨Z659,(R (R Z6570 u37 37) u101 101),Z659,Z659⟩,⟨Z1820,(R (R (R Z7775 u37 37) u101 101) u125 125),Z1820,Z1820⟩,Z2958,Z4757⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6859 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2061 112),Z3352,Z5160⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5700,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1307,(R (R Z7195 u74 74) u105 105),Z1307,Z1307⟩,(R u48 Z2351 48),Z3680⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z6134,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1606 96),(R (R Z7472 u105 105) u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2672,Z3875⟩,⟨⟨Z707,(R (R (R Z6620 u37 37) u101 101) u122 122),Z707,Z707⟩,⟨Z1858,(R (R (R (R Z7817 u37 37) u101 101) u123 123) u125 125),Z1858,Z1858⟩,Z3077,Z4926⟩,⟨⟨Z1021,(R (R (R Z6909 u37 37) u74 74) u101 101),Z1021,Z1021⟩,Z2144,Z3422,Z5230⟩⟩,⟨⟨⟨Z283,Z5764,Z283,Z283⟩,⟨(R u32 Z1426 32),(R (R (R (R Z7269 u37 37) u74 74) u101 101) u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2402 48),Z3758⟩,⟨⟨Z544,(R (R Z6208 u74 74) u105 105),Z544,Z544⟩,⟨(R u96 Z1653 96),(R (R (R Z7545 u37 37) u101 101) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4039⟩,⟨⟨Z749,(R (R Z6708 u122 122) u125 125),Z749,Z749⟩,(R u118 Z1969 118),Z3211,Z5064⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R Z7012 u37 37) u101 101),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2203,Z3462,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5459,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,(R (R Z7099 u37 37) u101 101),Z1194,Z1194⟩,(R u48 Z2261 48),Z3525⟩,⟨⟨Z336,Z5879,Z336,Z336⟩,⟨(R u32 Z1523 32),(R (R (R Z7370 u37 37) u101 101) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2468 48),Z3823⟩,⟨⟨Z621,(R (R Z6418 u37 37) u101 101),Z621,Z621⟩,⟨Z1765,(R (R (R Z7745 u37 37) u101 101) u122 122),Z1765,Z1765⟩,(R Z2838 u115 115),Z4299⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6786 u105 105),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2028,Z3322,Z5133⟩⟩,⟨⟨⟨Z184,Z5583,Z184,Z184⟩,⟨(R u96 Z1236 96),(R (R Z7155 u105 105) u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2311,Z3644⟩,⟨⟨Z366,(R Z6036 u74 74),Z366,Z366⟩,⟨(R u32 Z1577 32),(R (R Z7453 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2487 112),Z3859⟩,⟨⟨Z668,Z6580,Z668,Z668⟩,⟨Z1834,(R (R (R (R Z7800 u37 37) u101 101) u105 105) u122 122),Z1834,Z1834⟩,(R (R Z2970 u50 50) u57 57),Z4779⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6863 u105 105),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2070 112),Z3373,Z5183⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5712,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1359 u74 74) u122 122),(R (R Z7201 u74 74) u125 125),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,(R u48 Z2362 48),Z3701⟩,⟨⟨Z475,(R (R Z6140 u37 37) u101 101),Z475,Z475⟩,⟨(R u32 Z1636 32),(R (R Z7486 u122 122) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2676 u114 114) u115 115),Z3879⟩,⟨⟨(R Z723 u74 74),(R (R (R Z6626 u37 37) u101 101) u125 125),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1866,(R (R Z7829 u105 105) u125 125),Z1866,Z1866⟩,(R Z3103 u123 123),Z4971⟩,⟨⟨Z1027,(R (R Z6924 u37 37) u101 101),Z1027,Z1027⟩,Z2154,Z3433,Z5258⟩⟩,⟨⟨⟨Z291,Z5788,Z291,Z291⟩,⟨(R u96 Z1440 96),(R (R (R Z7275 u74 74) u105 105) u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2406 48),Z3762⟩,⟨⟨(R Z559 u67 67),(R (R Z6232 u74 74) u125 125),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1657 96),(R (R Z7550 u105 105) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2787,Z4103⟩,⟨⟨Z764,(R Z6731 u74 74),Z764,Z764⟩,Z1984,(R (R Z3260 u123 123) u125 125),Z5068⟩,⟨⟨(R u21 Z1101 21),(R Z7016 u105 105),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2224,Z3491,Z5305⟩⟩⟩,⟨⟨⟨⟨Z158,Z5514,Z158,Z158⟩,⟨(R Z1198 u85 85),Z7133,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 Z2274 112),Z3613⟩,⟨⟨(R Z347 u67 67),Z5956,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1535 32),(R (R (R Z7375 u37 37) u101 101) u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2474 112),Z3830⟩,⟨⟨Z633,Z6536,Z633,Z633⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7750 u105 105),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R Z2864 u54 54),Z4639⟩,⟨⟨Z923,(R (R Z6798 u37 37) u101 101),Z923,Z923⟩,(R u48 Z2039 48),Z3327,Z5140⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5603,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1245 96),(R Z7178 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2319 u37 37),Z3651⟩,⟨⟨Z380,(R (R Z6070 u37 37) u101 101),Z380,Z380⟩,⟨(R u32 Z1581 32),(R (R (R Z7461 u37 37) u101 101) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2645,Z3864⟩,⟨⟨Z676,(R (R (R Z6601 u37 37) u101 101) u105 105),Z676,Z676⟩,⟨Z1845,(R (R (R Z7805 u37 37) u101 101) u122 122),Z1845,Z1845⟩,(R (R Z3020 u51 51) u57 57),Z4854⟩,⟨⟨Z993,(R Z6872 u123 123),Z993,Z993⟩,Z2084,Z3385,Z5189⟩⟩,⟨⟨⟨Z249,Z5743,Z249,Z249⟩,⟨(R u89 Z1388 89),(R (R Z7214 u74 74) u125 125),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2376 112),Z3710⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6160 u122 122),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1644 96),(R Z7529 u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2692 49),Z3885⟩,⟨⟨Z737,(R (R Z6644 u105 105) u122 122),Z737,Z737⟩,(R (R Z1945 u37 37) u54 54),Z3115,Z5005⟩,⟨⟨Z1040,(R (R Z6951 u37 37) u101 101),Z1040,Z1040⟩,(R (R Z2184 u74 74) u105 105),Z3439,Z5262⟩⟩,⟨⟨⟨Z295,Z5849,Z295,Z295⟩,⟨(R u96 Z1450 96),Z7298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2428 112),Z3767⟩,⟨⟨Z565,Z6272,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7589 u37 37) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2797,Z4123⟩,⟨⟨Z775,Z6742,Z775,Z775⟩,(R Z1998 u37 37),(R u48 (R u32 Z3280 32) 48),Z5072⟩,⟨⟨(R u118 Z1140 118),(R Z7043 u74 74),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R (R Z2238 u105 105) u123 123),Z3498,Z5339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5381,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1164 21),(R (R Z7051 u74 74) u123 123),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2247 48),Z3506⟩,⟨⟨Z300,Z5865,Z300,Z300⟩,⟨(R u21 Z1480 21),(R (R Z7312 u37 37) u101 101),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2435 112),Z3793⟩,⟨⟨Z591,Z6352,Z591,Z591⟩,⟨Z1749,(R (R (R Z7609 u37 37) u101 101) u122 122),Z1749,Z1749⟩,Z2821,Z4243⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2020,(R u112 (R u96 Z3309 96) 112),Z5097⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5543,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),(R (R (R Z7145 u37 37) u101 101) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2285 112),Z3619⟩,⟨⟨Z353,(R (R Z5999 u37 37) u101 101),Z353,Z353⟩,⟨(R u96 Z1557 96),(R (R Z7403 u37 37) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2479 112),Z3848⟩,⟨⟨Z651,(R Z6564 u123 123),Z651,Z651⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7772 u37 37) u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u118 Z2870 118),Z4736⟩,⟨⟨Z936,(R (R Z6848 u37 37) u101 101),Z936,Z936⟩,(R u48 Z2048 48),Z3339,Z5147⟩⟩,⟨⟨⟨Z194,Z5671,Z194,Z194⟩,⟨(R u121 (R u89 Z1296 89) 121),(R Z7192 u74 74),(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,Z2348,Z3672⟩,⟨⟨Z404,(R Z6098 u125 125),Z404,Z404⟩,⟨(R u96 Z1603 96),(R (R (R Z7467 u37 37) u101 101) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2651 u50 50) u51 51),Z3872⟩,⟨⟨Z697,(R (R Z6608 u37 37) u101 101),Z697,Z697⟩,⟨Z1852,(R (R (R Z7814 u37 37) u101 101) u125 125),Z1852,Z1852⟩,Z3054,Z4910⟩,⟨⟨Z1017,Z6895,Z1017,Z1017⟩,Z2138,Z3412,Z5217⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5749,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1411 u123 123),(R (R (R (R Z7265 u37 37) u74 74) u101 101) u105 105),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u112 Z2389 112),Z3738⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6198 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z7542 u37 37) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 Z2776 118),Z4027⟩,⟨⟨Z745,(R Z6668 u123 123),Z745,Z745⟩,(R u118 Z1962 118),(R Z3184 u54 54),Z5058⟩,⟨⟨(R u21 Z1052 21),(R (R Z7001 u37 37) u101 101),(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z2189,Z3455,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5414,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,(R (R Z7074 u37 37) u101 101),Z1191,Z1191⟩,(R u48 Z2255 48),Z3521⟩,⟨⟨(R Z322 u3 3),Z5870,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1516 u85 85) u125 125),(R Z7355 u105 105),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u48 Z2458 48),Z3800⟩,⟨⟨Z616,Z6380,Z616,Z616⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R (R Z7741 u37 37) u101 101) u105 105),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R (R Z2834 u115 115) u117 117),Z4283⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6771 u37 37) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R Z2025 u101 101),Z3319,Z5116⟩⟩,⟨⟨⟨Z180,Z5570,Z180,Z180⟩,⟨(R u96 Z1229 96),(R (R (R Z7151 u37 37) u101 101) u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2302,Z3639⟩,⟨⟨Z359,(R Z6018 u122 122),Z359,Z359⟩,⟨(R u32 Z1573 32),(R Z7446 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2483 112),Z3855⟩,⟨⟨Z665,(R (R Z6571 u37 37) u101 101),Z665,Z665⟩,⟨Z1821,(R (R Z7780 u105 105) u123 123),Z1821,Z1821⟩,Z2959,Z4758⟩,⟨⟨Z967,(R (R (R Z6860 u37 37) u101 101) u122 122),Z967,Z967⟩,(R u112 Z2064 112),Z3353,Z5167⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5704,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1327,(R Z7196 u74 74),Z1327,Z1327⟩,(R u48 Z2352 48),Z3684⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R (R Z6137 u37 37) u101 101),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1607 96),Z7475,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2673,Z3876⟩,⟨⟨(R Z719 u74 74),(R (R (R Z6622 u37 37) u101 101) u123 123),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1859,(R Z7819 u105 105),Z1859,Z1859⟩,Z3078,Z4931⟩,⟨⟨Z1022,(R Z6911 u74 74),Z1022,Z1022⟩,Z2145,Z3424,Z5242⟩⟩,⟨⟨⟨Z288,Z5767,Z288,Z288⟩,⟨(R u32 Z1430 32),(R (R (R (R Z7270 u37 37) u74 74) u101 101) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2403 48),Z3759⟩,⟨⟨Z545,(R Z6212 u74 74),Z545,Z545⟩,⟨(R u96 Z1654 96),(R Z7546 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4047⟩,⟨⟨Z761,(R (R Z6723 u37 37) u101 101),Z761,Z761⟩,(R u118 Z1970 118),Z3222,Z5065⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R (R Z7013 u37 37) u101 101) u122 122),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,Z2204,Z3465,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u85 85),(R (R Z7129 u37 37) u101 101),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2266,Z3531⟩,⟨⟨Z340,Z5930,Z340,Z340⟩,⟨(R u32 Z1532 32),(R (R Z7371 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2471 48),Z3825⟩,⟨⟨Z622,(R (R Z6420 u37 37) u101 101),Z622,Z622⟩,⟨Z1770,(R (R (R Z7746 u37 37) u101 101) u123 123),Z1770,Z1770⟩,(R (R Z2839 u115 115) u117 117),Z4411⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6787,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R Z2029 u101 101),Z3323,Z5137⟩⟩,⟨⟨⟨Z185,Z5585,Z185,Z185⟩,⟨(R u96 Z1238 96),(R Z7161 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2314,Z3645⟩,⟨⟨Z377,Z6040,Z377,Z377⟩,⟨(R u32 Z1578 32),(R Z7454 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u49 Z2500 49),Z3861⟩,⟨⟨Z669,Z6586,Z669,Z669⟩,⟨Z1837,(R (R (R (R Z7801 u37 37) u101 101) u105 105) u123 123),Z1837,Z1837⟩,Z3005,Z4803⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6865 u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2071 112),Z3375,Z5184⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5720,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,(R (R (R Z7207 u37 37) u74 74) u101 101),Z1360,Z1360⟩,(R u48 Z2363 48),Z3703⟩,⟨⟨Z478,Z6148,Z478,Z478⟩,⟨(R u32 Z1640 32),(R (R Z7493 u37 37) u101 101),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R Z2677 u114 114) u115 115),Z3880⟩,⟨⟨Z724,(R (R (R Z6627 u37 37) u101 101) u125 125),Z724,Z724⟩,⟨Z1869,(R Z7839 u125 125),Z1869,Z1869⟩,(R Z3104 u122 122),Z4984⟩,⟨⟨Z1029,(R Z6925 u105 105),Z1029,Z1029⟩,Z2156,Z3434,Z5259⟩⟩,⟨⟨⟨Z292,Z5816,Z292,Z292⟩,⟨(R u96 Z1444 96),(R (R (R Z7276 u74 74) u105 105) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2407 48),Z3763⟩,⟨⟨(R Z560 u67 67),Z6240,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1658 96),(R Z7555 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2791,Z4107⟩,⟨⟨Z765,Z6738,Z765,Z765⟩,Z1995,(R Z3261 u125 125),Z5069⟩,⟨⟨(R Z1121 u54 54),(R Z7018 u105 105),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2233,Z3493,Z5306⟩⟩⟩,⟨⟨⟨⟨Z159,Z5520,Z159,Z159⟩,⟨Z1199,(R Z7135 u123 123),Z1199,Z1199⟩,(R u112 Z2275 112),Z3615⟩,⟨⟨(R Z348 u67 67),(R Z5964 u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1546 96),(R (R (R Z7376 u37 37) u101 101) u125 125),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2475 112),Z3831⟩,⟨⟨Z634,(R (R Z6538 u37 37) u101 101),Z634,Z634⟩,⟨Z1796,(R (R Z7752 u105 105) u123 123),Z1796,Z1796⟩,Z2865,Z4663⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6799 u105 105),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u48 Z2041 48),Z3328,Z5143⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5649,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u89 Z1283 89),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u89 Z1283 89),(R u89 Z1283 89)⟩,(R (R (R Z2342 u101 101) u105 105) u125 125),Z3656⟩,⟨⟨Z382,(R (R Z6072 u37 37) u101 101),Z382,Z382⟩,⟨(R u32 Z1582 32),(R (R Z7462 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2646,Z3866⟩,⟨⟨Z678,(R (R (R Z6602 u37 37) u101 101) u105 105),Z678,Z678⟩,⟨Z1846,(R (R (R Z7806 u37 37) u101 101) u123 123),Z1846,Z1846⟩,(R (R Z3021 u51 51) u57 57),Z4859⟩,⟨⟨Z999,(R (R Z6882 u122 122) u125 125),Z999,Z999⟩,(R (R Z2107 u9 9) u57 57),Z3393,Z5192⟩⟩,⟨⟨⟨Z261,Z5744,Z261,Z261⟩,⟨Z1394,(R (R (R Z7219 u37 37) u74 74) u101 101),Z1394,Z1394⟩,(R u112 Z2385 112),Z3730⟩,⟨⟨Z512,(R Z6172 u74 74),Z512,Z512⟩,⟨(R u96 Z1645 96),(R Z7530 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3886⟩,⟨⟨Z738,(R (R Z6646 u105 105) u123 123),Z738,Z738⟩,(R Z1946 u37 37),Z3121,Z5007⟩,⟨⟨Z1041,(R (R Z6963 u37 37) u101 101),Z1041,Z1041⟩,(R (R (R Z2185 u74 74) u105 105) u122 122),Z3446,Z5263⟩⟩,⟨⟨⟨Z296,Z5852,Z296,Z296⟩,⟨(R u96 Z1452 96),(R (R Z7299 u37 37) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2429 112),Z3769⟩,⟨⟨Z567,(R Z6284 u122 122),Z567,Z567⟩,⟨Z1712,(R Z7590 u105 105),Z1712,Z1712⟩,Z2801,Z4147⟩,⟨⟨Z777,Z6744,Z777,Z777⟩,(R Z1999 u37 37),(R u48 (R u32 Z3283 32) 48),Z5077⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7045 u37 37) u74 74) u101 101),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R (R Z2239 u105 105) u123 123),Z3500,Z5362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19823 ok19823)
