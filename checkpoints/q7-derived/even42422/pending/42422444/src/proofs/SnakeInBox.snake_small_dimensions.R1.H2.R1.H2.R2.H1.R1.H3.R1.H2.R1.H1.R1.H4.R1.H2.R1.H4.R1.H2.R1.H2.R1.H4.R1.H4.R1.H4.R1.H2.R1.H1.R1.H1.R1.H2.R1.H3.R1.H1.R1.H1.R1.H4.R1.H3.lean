import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6862972505321892069400) (lf 1107996572296069190) (lf 90117)) (node (lf 11879702673) (lf 8043735281518988918842) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 17249026130) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067049149) (lf 1107963581578231822) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 113260302041231) (lf 7600815248872875294748) (lf 113260302041231) (lf 113260302041231)) (node (lf 1531963) (lf 1157515273583230988) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 111059801620488) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 16509747222) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875817996) (lf 7379535385880762466334) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1548449) (lf 141303753916438) (lf 1548449) (lf 1548449)) (node (lf 16577781959) (lf 76971317084172) (lf 16577781959) (lf 16577781959)) (node (lf 3293523) (lf 7305658340891777351716) (lf 3293523) (lf 3293523))) (node (node (lf 22542605918217) (lf 9150485872852442087464) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 141300398063666) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104664461525) (lf 738668406630432782) (lf 139104664461525) (lf 139104664461525)) (node (lf 7600770206279531741200) (lf 1107976775717765158) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 40134926016521) (lf 7527091320773662916632) (lf 1099005865984163944) (lf 40134926016521)) (node (lf 64325524299827) (lf 9372081008709192351820) (lf 64325524299827) (lf 64325524299827)) (node (lf 65427317907479) (lf 137455463571574) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056881) (lf 135247849275414) (lf 1056881) (lf 1056881))) (node (node (lf 114908697043081) (lf 9371783744745506291740) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 88520215674894) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 111059801882632) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 882796790993436698) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614550765582) (lf 8043699237328807100446) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 127554154201114) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899561) (lf 7305658327697637818380) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309929) (lf 882795692421578788) (lf 3309929) (lf 3309929))) (node (node (lf 128104984289445) (lf 9372026947921477763116) (lf 128104984289445) (lf 128104984289445)) (node (lf 990906280989769924) (lf 17249026098) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1684412239320891446) (lf 9529671694) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 9372062961325334003728) (lf 13288128562) (lf 9372062961325334003728) (lf 9372062961325334003728)))) (node (node (node (lf 42332338626565) (lf 9150485864056349065240) (lf 137455328985170) (lf 42332338626565)) (node (lf 65424633258023) (lf 9372081028500401651824) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 639585919380340744) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 5503336470) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 7600815249972386922526) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 1157552657113350158) (lf 4228341807) (lf 4228341807)) (node (lf 1056857) (lf 9076897037348888281096) (lf 1056857) (lf 1056857)) (node (lf 3326259) (lf 16777625626) (lf 3326259) (lf 3326259))) (node (node (lf 1351717) (lf 6641611585233067819048) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 891802896977936420) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523751471) (lf 7305793435686459179020) (lf 8523751471) (lf 8523751471)) (node (lf 3408249) (lf 1098989370759610404) (lf 3408249) (lf 3408249))) (node (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 999913480378728646) (lf 141300801781830) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9150697582724241866934) (lf 1125991175837499406) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 6862900447727854010392) (lf 16375513138) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 25839664226315) (lf 6346391615862070296604) (lf 25839664226315) (lf 25839664226315)) (node (lf 8120639543) (lf 1157533965012746248) (lf 8120639543) (lf 8120639543)) (node (lf 1558297154291458074) (lf 1098953083653931016) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3326223) (lf 13288128534) (lf 3326223) (lf 3326223))) (node (node (lf 50029859676187) (lf 6715425577628246376478) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 17247387670) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 738667307118805004) (lf 1712289) (lf 1712289)) (node (lf 3260741) (lf 127550328815642) (lf 3260741) (lf 3260741))) (node (node (lf 1324087980348211239) (lf 7822239234749645635624) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 111061815795750) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577896691) (lf 1107996568403755020) (lf 16577896691) (lf 16577896691)) (node (lf 3506559) (lf 7305793449980110340134) (lf 3506559) (lf 3506559))) (node (node (lf 97318524477583) (lf 9150539923744552026166) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 1654913) (lf 14027448521) (lf 14027448521)) (node (lf 9445854496202495295672) (lf 1126007668512161806) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 7379454317788934766616) (lf 13154009156) (lf 7379454317788934766616) (lf 7379454317788934766616))))) (node (node (node (node (lf 4630585349) (lf 7822203197156533583896) (lf 127556637229126) (lf 4630585349)) (node (lf 16174686381) (lf 9371927876426256826426) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771141) (lf 1157559260223012968) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800671) (lf 134149948997646) (lf 8523800671) (lf 8523800671))) (node (node (lf 1187857) (lf 8043591149838238384156) (lf 1187857) (lf 1187857)) (node (lf 11584834534455804051482) (lf 1157532865769537548) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16980353243) (lf 7305793433487435923464) (lf 16980353243) (lf 16980353243)) (node (lf 3375389) (lf 137455463219222) (lf 3375389) (lf 3375389))) (node (node (lf 14832345229) (lf 8043618172535514284062) (lf 14832345229) (lf 14832345229)) (node (lf 2105529) (lf 90168610816026) (lf 2105529) (lf 2105529)) (node (lf 1908841) (lf 1107962482066145292) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 9076545771971115532324) (lf 3539285) (lf 3539285))) (node (node (lf 57727112224777) (lf 7822347321140702724136) (lf 57727112224777) (lf 57727112224777)) (node (lf 14631420107) (lf 13557047346) (lf 14631420107) (lf 14631420107)) (node (lf 9298276040563618513076) (lf 111060204044302) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 6715371526736136437776) (lf 16778575910) (lf 6715371526736136437776) (lf 6715371526736136437776)))) (node (node (node (lf 110512261177481) (lf 8043600154838469885976) (lf 16510435446) (lf 110512261177481)) (node (lf 12416622757) (lf 9150666037728258162766) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568621101254) (lf 6051162634893771505672) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105585) (lf 111061680554006) (lf 2105585) (lf 2105585))) (node (node (lf 1286297) (lf 8855419025868775440412) (lf 1286297) (lf 1286297)) (node (lf 12685107381) (lf 747686058359308302) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 1107996568135319560) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 11140382746) (lf 3309863) (lf 3309863))) (node (node (lf 122058542678175) (lf 9298113863140357341214) (lf 122058542678175) (lf 122058542678175)) (node (lf 1026937276964864197) (lf 1056794) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 132506789159081) (lf 9002758782482003574796) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342703) (lf 9076680879959936892964) (lf 3342703) (lf 3342703))) (node (node (lf 128105521160329) (lf 9150404811357684154414) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 111063829061700) (lf 1695823) (lf 1695823)) (node (lf 140204444672215) (lf 7231862345302922264590) (lf 140204444672215) (lf 140204444672215)) (node (lf 6715317487938654404632) (lf 127556905664562) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 42333143932933) (lf 7822347312344609701912) (lf 16779116648) (lf 42333143932933)) (node (lf 65424633159703) (lf 141303619682337) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 738665108095549448) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 135247849472022) (lf 3514795) (lf 3514795))) (node (node (lf 1252047977422454807) (lf 8855193846986918133790) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309023) (lf 17248141326) (lf 4228309023) (lf 4228309023)) (node (lf 1827033) (lf 6051171644292049518604) (lf 1827033) (lf 1827033)) (node (lf 3440955) (lf 1098986069003108378) (lf 3440955) (lf 3440955))) (node (node (lf 1315075283132653572) (lf 7895990182247599030312) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 126457663258823) (lf 1044925284308811812) (lf 126457663258823) (lf 126457663258823)) (node (lf 647215) (lf 107761535320076) (lf 647215) (lf 647215)) (node (lf 3539321) (lf 1107975676206137380) (lf 3539321) (lf 3539321))) (node (node (lf 11879686309) (lf 9372062981116543303732) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378695822) (lf 1157552660871446598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440393833) (lf 78070828908558) (lf 66528440393833) (lf 66528440393833)) (node (lf 7822131139562495524888) (lf 891820483862380612) (lf 7822131139562495524888) (lf 7822131139562495524888)))) (node (node (node (lf 43433863553039) (lf 7379409283991684235292) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 1157552656710696968) (lf 8120639529) (lf 8120639529)) (node (lf 137453853442267) (lf 7231862342004387381256) (lf 137453853442267) (lf 137453853442267)) (node (lf 3490065) (lf 134153975529494) (lf 3490065) (lf 3490065))) (node (node (lf 32437673615371) (lf 7896017198347805163550) (lf 32437673615371) (lf 32437673615371)) (node (lf 516153) (lf 13557309462) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 891789696731103244) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 15570108442) (lf 3211591) (lf 3211591))) (node (node (lf 161631833538599) (lf 9150404808059149271080) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125705) (lf 1044926383820439590) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007157) (lf 1098955282677645324) (lf 2007157) (lf 2007157)) (node (lf 6715299469142098378768) (lf 9002893904764476096550) (lf 6715299469142098378768) (lf 6715299469142098378768))) (node (node (lf 105015105872015) (lf 9371909859828724056118) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 141303754604662) (lf 16174948557) (lf 16174948557)) (node (lf 138005018534075) (lf 108861181181966) (lf 138005018534075) (lf 138005018534075)) (node (lf 7895963151853741735960) (lf 127556503011396) (lf 7895963151853741735960) (lf 7895963151853741735960))))) (node (node (node (node (lf 1122313) (lf 9297942723055982067736) (lf 16778838086) (lf 1122313)) (node (lf 1378133375436881971) (lf 9371909869724328706120) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832804037) (lf 16375881844) (lf 14832804037) (lf 14832804037)) (node (lf 140204578889919) (lf 1126035156303265806) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26939175854089) (lf 9150404801462079504412) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705696443) (lf 141296640081932) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832803997) (lf 107761266884616) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 891802890870751258) (lf 3490077) (lf 3490077))) (node (node (lf 34636696870935) (lf 9371783745845017919518) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 17247387674) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098120) (lf 7305649320498383061004) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375457) (lf 90165456814116) (lf 3375457) (lf 3375457))) (node (node (lf 101716168335525) (lf 8043744278822639026216) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493409292) (lf 127552006717490) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9298276040562678857908) (lf 1098956382188781582) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 7379517363785671557136) (lf 111063828299826) (lf 7379517363785671557136) (lf 7379517363785671557136)))) (node (node (node (lf 109962438246537) (lf 9371765728147973521432) (lf 137455463907446) (lf 109962438246537)) (node (lf 16443154597) (lf 9372081009808703979598) (lf 16443154597) (lf 16443154597)) (node (lf 1108007568621101254) (lf 630578720125583368) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3219847) (lf 1098968476816801814) (lf 3219847) (lf 3219847))) (node (node (lf 1745053) (lf 9372026939125384740892) (lf 1745053) (lf 1745053)) (node (lf 12685058221) (lf 1157532865903755278) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1098953083654389768) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 107756703334426) (lf 3391789) (lf 3391789))) (node (node (lf 270367) (lf 9371909846634584522782) (lf 270367) (lf 270367)) (node (lf 125358554316997) (lf 135250735710234) (lf 125358554316997) (lf 125358554316997)) (node (lf 8855486620552901755048) (lf 891789696731332620) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277173) (lf 8560181053094384680996) (lf 3277173) (lf 3277173))) (node (node (lf 8560118005452542083208) (lf 9150548926545760272430) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 1044942876494856260) (lf 6375989263) (lf 6375989263)) (node (lf 140204310421719) (lf 90169483231246) (lf 140204310421719) (lf 140204310421719)) (node (lf 7895909108658213191704) (lf 16778870834) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 112711552966797) (lf 9298086838244058185752) (lf 16779231350) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 88519813054472) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 74772293795848) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 1044942872669356054) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028833030774806) (lf 7379472335485979164702) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341855) (lf 1157560353694859278) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 909805199449767948) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 1044943972181000218) (lf 3408193) (lf 3408193))) (node (node (lf 125905692598437) (lf 7600869298665473605672) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 1107975679092113444) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161873) (lf 891789697536802828) (lf 7584161873) (lf 7584161873)) (node (lf 3391869) (lf 134151425392676) (lf 3391869) (lf 3391869))) (node (node (lf 12684992653) (lf 8855337975369133785142) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 1157559257941311558) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 1107963581577969678) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 9150296712871999160344) (lf 1126008771647684676) (lf 9150296712871999160344) (lf 9150296712871999160344)))) (node (node (node (lf 9961448981879765196810) (lf 8043492070646436053020) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416639129) (lf 1107974028146950152) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 90169080578056) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 671766) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845128286218) (lf 7379517371482252951582) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 96718788214909369626001440) (lf 141302814277654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15638241445) (lf 1098955282677153804) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 16375513114) (lf 3342663) (lf 3342663))) (node (node (lf 100067236446375) (lf 7822257249148155150376) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107668906181) (lf 17248337958) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727329169461) (lf 9076842996352382992396) (lf 68727329169461) (lf 68727329169461)) (node (lf 6862891436130552741904) (lf 111061815148582) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 3288703017) (lf 9298239977124063477814) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 141302814277714) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135045111048782010) (lf 1044946173754671118) (lf 1135045111048782010) (lf 1135045111048782010)) (node (lf 9297915701458217795608) (lf 135253084520516) (lf 9297915701458217795608) (lf 9297915701458217795608))))) (node (node (node (node (lf 22541666164741) (lf 7600869289869380583448) (lf 134153975529554) (lf 22541666164741)) (node (lf 1482805) (lf 9371900864724097204300) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 2048161) (lf 1761367) (lf 1761367)) (node (lf 2105473) (lf 5503139862) (lf 2105473) (lf 2105473))) (node (node (lf 82209907429036952849055752) (lf 8043618171436002656284) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 1098966829160628236) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 11006148634) (lf 3195173) (lf 3195173))) (node (node (lf 52231030431771) (lf 8043681222930297585694) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953868503918762827780) (lf 13557309466) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 132506789404873) (lf 9076536751577721241612) (lf 132506789404873) (lf 132506789404873)) (node (lf 3514795) (lf 1107975676205875236) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335497) (lf 9150404810258172526636) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713566560397) (lf 141303619682354) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528440148023) (lf 882783596853805070) (lf 66528440148023) (lf 66528440148023)) (node (lf 8043618164838932889616) (lf 1098986069003108402) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 1812045835) (lf 8043618169236979400728) (lf 16375513170) (lf 1812045835)) (node (lf 31339772698647) (lf 9298276023513268551766) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901719) (lf 6051171642093026263048) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 91264968343574) (lf 3285391) (lf 3285391))) (node (node (lf 14295670937) (lf 6715371534432717832222) (lf 14295670937) (lf 14295670937)) (node (lf 16980091053) (lf 141300801323022) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 1126027459319103496) (lf 17114587295) (lf 17114587295)) (node (lf 3162419) (lf 127550328553498) (lf 3162419) (lf 3162419))) (node (node (lf 1319071) (lf 9371927861033094037534) (lf 1319071) (lf 1319071)) (node (lf 179226167279687) (lf 747687708901818404) (lf 179226167279687) (lf 179226167279687)) (node (lf 1040497) (lf 9395650572) (lf 1040497) (lf 1040497)) (node (lf 3277175) (lf 1126008769500200996) (lf 3277175) (lf 3277175))) (node (node (lf 12483674284) (lf 9372026949020989390894) (lf 12483674284) (lf 12483674284)) (node (lf 122609439695047) (lf 1098986072023400516) (lf 122609439695047) (lf 122609439695047)) (node (lf 135805189939383) (lf 8560036925811680657422) (lf 135805189939383) (lf 135805189939383)) (node (lf 6346391613663047041048) (lf 135247849734194) (lf 6346391613663047041048) (lf 6346391613663047041048)))) (node (node (node (lf 112161730035853) (lf 9150548914451132366872) (lf 112161730035853) (lf 112161730035853)) (node (lf 135252682399910) (lf 141296371384328) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711884953) (lf 882780298318921736) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 137452107366422) (lf 3211535) (lf 3211535))) (node (node (lf 14563877001) (lf 6641611579735509680158) (lf 14563877001) (lf 14563877001)) (node (lf 17114325179) (lf 90170758299670) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 9002650696090946486284) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 13556662298) (lf 3522881) (lf 3522881))) (node (node (lf 125356406538405) (lf 8855247895680004816936) (lf 125356406538405) (lf 125356406538405)) (node (lf 57729259986953) (lf 141298384650278) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663492272) (lf 9076689873965052117004) (lf 140753663492272) (lf 140753663492272)) (node (lf 3506557) (lf 111061814886438) (lf 3506557) (lf 3506557))) (node (node (lf 1433647) (lf 7896134305132256542774) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 141304023007302) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554745) (lf 8560172033800502018062) (lf 136905775554745) (lf 136905775554745)) (node (lf 6420223625954293252120) (lf 1098989372907094084) (lf 6420223625954293252120) (lf 6420223625954293252120)))) (node (node (node (lf 96217938927759) (lf 9371657643955939688476) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622837) (lf 88520081489932) (lf 16711622837) (lf 16711622837)) (node (lf 6241820749) (lf 91268592222216) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 15570108438) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 8043600158137004769310) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 2105366) (lf 1564833) (lf 1564833)) (node (lf 1099005867796758692) (lf 747674506507796492) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162451) (lf 137455328985114) (lf 3162451) (lf 3162451))) (node (node (lf 126456052433063) (lf 7600959370658021179432) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560262142083443769540) (lf 1157560355305472038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104933028053) (lf 9076897039547911536652) (lf 139104933028053) (lf 139104933028053)) (node (lf 6715326490739862650896) (lf 1107996570148585510) (lf 6715326490739862650896) (lf 6715326490739862650896))) (node (node (lf 7583703081) (lf 9372080996614564446262) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 134151224066130) (lf 185823505596499) (lf 185823505596499)) (node (lf 14020102025498824769596) (lf 137452510625806) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 7600833261072361553944) (lf 111063962632262) (lf 7600833261072361553944) (lf 7600833261072361553944)))))) (node (node (node (node (node (lf 17314168836) (lf 7379481339386699038744) (lf 137452511084614) (lf 17314168836)) (node (lf 16174686383) (lf 8855419042361449857082) (lf 16174686383) (lf 16174686383)) (node (lf 12544200349672429731908) (lf 15570575464) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153060609606779068) (lf 137448483602446) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 113261375783055) (lf 8043537106642709839900) (lf 113261375783055) (lf 113261375783055)) (node (lf 33539064487963) (lf 747686058225090572) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369885) (lf 74772294025224) (lf 8389369885) (lf 8389369885)) (node (lf 3244315) (lf 2048022) (lf 3244315) (lf 3244315))) (node (node (lf 10478164998020239958042) (lf 7527109338470707314718) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105533) (lf 16778534934) (lf 2105533) (lf 2105533)) (node (lf 16577781927) (lf 1044912086343434252) (lf 16577781927) (lf 16577781927)) (node (lf 3342675) (lf 909818395200110628) (lf 3342675) (lf 3342675))) (node (node (lf 57727112241189) (lf 9298059825442386935848) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 108862456250418) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664461493) (lf 78068681195534) (lf 139104664461493) (lf 139104664461493)) (node (lf 7895918111459421437968) (lf 127554489745446) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 40134926082057) (lf 7600878297068635340824) (lf 1108013065238921320) (lf 40134926082057)) (node (lf 64324987412517) (lf 8855401038958056620110) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 141304023400566) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 16777429014) (lf 2105599) (lf 2105599))) (node (node (lf 7674638256168252850316) (lf 7896107269240841109532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 141296773808142) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 1044946173352017928) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 111061814788122) (lf 3211559) (lf 3211559))) (node (node (lf 122608365592719) (lf 9371864810638310735902) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840344261) (lf 141302814277658) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474212521) (lf 747674509460684812) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342697) (lf 8560172045895129923620) (lf 3342697) (lf 3342697))) (node (node (lf 101716168319113) (lf 9372062976718496792620) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117504253868195217548) (lf 891820489163980868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1684415537855774774) (lf 1098956382188814350) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 5829873772398985314328) (lf 1098987168514752562) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 24740957921293) (lf 9298059816646293913624) (lf 137455463219282) (lf 24740957921293)) (node (lf 65424633258007) (lf 9372081032898448162936) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 8559928836122088685576) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 127550328553494) (lf 3416479) (lf 3416479))) (node (node (lf 47832447000599) (lf 7822176178857304195102) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 9529729038) (lf 4228341791) (lf 4228341791)) (node (lf 729121) (lf 1126034056388968456) (lf 729121) (lf 729121)) (node (lf 3391797) (lf 891820483057057818) (lf 3391797) (lf 3391797))) (node (node (lf 29139809902597) (lf 6715398561528040243240) (lf 29139809902597) (lf 29139809902597)) (node (lf 127008023109831) (lf 111061681578020) (lf 127008023109831) (lf 127008023109831)) (node (lf 7583948847) (lf 909834886264160268) (lf 7583948847) (lf 7583948847)) (node (lf 3424633) (lf 1107996570014367780) (lf 3424633) (lf 3424633))) (node (node (lf 11068316686594672459788) (lf 8043618184630142189620) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8191291231262545068174) (lf 108862456348742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372063017957162926262) (lf 882783596854001678) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 7379409281792660979736) (lf 16509747250) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 43431850270731) (lf 6641539521041959993372) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825639449) (lf 111061480046600) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 1107960283042889736) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408145) (lf 13556662294) (lf 3408145) (lf 3408145))) (node (node (lf 32437539397643) (lf 6862999530218191224862) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325167) (lf 107762944606230) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 747674506507763724) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293509) (lf 671770) (lf 3293509) (lf 3293509))) (node (node (lf 1324087980348211239) (lf 7896026211044618059816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 141300801519654) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846332147) (lf 137452510609420) (lf 16846332147) (lf 16846332147)) (node (lf 3539327) (lf 909834888008990758) (lf 3539327) (lf 3539327))) (node (node (lf 12819226791) (lf 9371900852629469298742) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 2105546) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140443) (lf 909835985910022158) (lf 140204713140443) (lf 140204713140443)) (node (lf 7527028270378879615000) (lf 1098986069003223108) (lf 7527028270378879615000) (lf 7527028270378879615000))))) (node (node (node (node (lf 2483134469) (lf 7895990173451506008088) (lf 9003056051943247773766) (lf 2483134469)) (node (lf 11879653521) (lf 9371864833728054919240) (lf 11879653521) (lf 11879653521)) (node (lf 14564368581) (lf 1108013062487457896) (lf 14564368581) (lf 14564368581)) (node (lf 8523800639) (lf 135249460641806) (lf 8523800639) (lf 8523800639))) (node (node (lf 9346855575561) (lf 6863008536317934354460) (lf 9346855575561) (lf 9346855575561)) (node (lf 1414164371881811994) (lf 891801246301208588) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14832853149) (lf 909834885995724808) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 747687700647411738) (lf 3391773) (lf 3391773))) (node (node (lf 990895282853224588) (lf 8855274911780210950174) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1450145) (lf 141298250317850) (lf 1450145) (lf 1450145)) (node (lf 66528037642313) (lf 6125057699778824273932) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 1125991177313894436) (lf 3359067) (lf 3359067))) (node (node (lf 89462576903014139050622984) (lf 7896134297435675148328) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1679437) (lf 10805198898) (lf 1679437) (lf 1679437)) (node (lf 9298276040563618382004) (lf 78070828679182) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 7379454313390888255504) (lf 9076897053841562697766) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 110512261243017) (lf 8855256894083166552088) (lf 2048202) (lf 110512261243017)) (node (lf 134702591025317) (lf 9298239990318203011150) (lf 134702591025317) (lf 134702591025317)) (node (lf 122060287959238) (lf 630578717978099720) (lf 122060287959238) (lf 122060287959238)) (node (lf 3162371) (lf 90165456699414) (lf 3162371) (lf 3162371))) (node (node (lf 1482905) (lf 9150566931048665137180) (lf 1482905) (lf 1482905)) (node (lf 12685107373) (lf 88520215904270) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 137452510576648) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 1098969576328445978) (lf 3326247) (lf 3326247))) (node (node (lf 999903581619609742) (lf 8043744273325080887326) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 116561924391109) (lf 2105370) (lf 116561924391109) (lf 116561924391109)) (node (lf 136904835670185) (lf 9076545758776975998988) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408241) (lf 1126007669988556836) (lf 3408241) (lf 3408241))) (node (node (lf 6789194545579406164104) (lf 8043618181331607306286) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 111063828799556) (lf 5436465167) (lf 5436465167)) (node (lf 140204444672183) (lf 7305649321597894688782) (lf 140204444672183) (lf 140204444672183)) (node (lf 6862891440528599253016) (lf 1654834) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 81000834017446539126980612) (lf 7896134288639582126104) (lf 9076897090125446414440) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 725156514947497992) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 882780298318888968) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 891820483057057814) (lf 3547567) (lf 3547567))) (node (node (lf 1252047979033067543) (lf 9150341752166807830558) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 1098966829294845966) (lf 8523341879) (lf 8523341879)) (node (lf 1827025) (lf 639588116256112652) (lf 1827025) (lf 1827025)) (node (lf 3506491) (lf 1107993268392067098) (lf 3506491) (lf 3506491))) (node (node (lf 1315079681179164676) (lf 9150368779262130241576) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 126458200129735) (lf 11007172644) (lf 126458200129735) (lf 126458200129735)) (node (lf 8523472943) (lf 9076680866765797359628) (lf 8523472943) (lf 8523472943)) (node (lf 3187075) (lf 137449959997476) (lf 3187075) (lf 3187075))) (node (node (lf 11879686285) (lf 8043618185729653817398) (lf 11879686285) (lf 11879686285)) (node (lf 999912930287337614) (lf 13288874054) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440393817) (lf 1044913185855258638) (lf 66528440393817) (lf 66528440393817)) (node (lf 7895918115857467949080) (lf 8560181070686570725444) (lf 7895918115857467949080) (lf 7895918115857467949080)))) (node (node (node (lf 25840603750411) (lf 7526983236581629083676) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639513) (lf 10805641224) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051466) (lf 909817293809418248) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211543) (lf 135253487173654) (lf 3211543) (lf 3211543))) (node (node (lf 50029859659787) (lf 8043591150937750011934) (lf 50029859659787) (lf 50029859659787)) (node (lf 516145) (lf 10805198870) (lf 516145) (lf 516145)) (node (lf 16242229476) (lf 76971317051404) (lf 16242229476) (lf 16242229476)) (node (lf 3227975) (lf 1099005860212703258) (lf 3227975) (lf 3227975))) (node (node (lf 100617059377319) (lf 9371765736944066543656) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 1044926381672955942) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867093) (lf 1107962482066604044) (lf 68727597867093) (lf 68727597867093)) (node (lf 7895891089861657165840) (lf 8560181054193896308774) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 855780697969049742) (lf 9150566945342316298294) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 16778870945) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663513306) (lf 9002902898769591320590) (lf 1144052860663513306) (lf 1144052860663513306)) (node (lf 8043537104443686584344) (lf 9003056050843736145988) (lf 8043537104443686584344) (lf 8043537104443686584344))))) (node (node (node (node (lf 13745036271621) (lf 9371729699350954491928) (lf 9076897071433748742214) (lf 13745036271621)) (node (lf 168228903354419) (lf 9150666034429723279432) (lf 168228903354419) (lf 168228903354419)) (node (lf 16443482325) (lf 17248977012) (lf 16443482325) (lf 16443482325)) (node (lf 9445881521099733975230) (lf 90162369609750) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 44531361898505) (lf 9371765730346996776988) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 1044923633632083980) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9002893888271801679880) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 111061680554010) (lf 3359007) (lf 3359007))) (node (node (lf 52228882915351) (lf 7527172388865490616350) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 107762944606234) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098088) (lf 8560027917512914272268) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408225) (lf 1044925280483164196) (lf 3408225) (lf 3408225))) (node (node (lf 92919941079177) (lf 9150548923247225389096) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 1318962) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 137448483110926) (lf 2023543) (lf 2023543)) (node (lf 7896026197850478526480) (lf 107757643006002) (lf 7896026197850478526480) (lf 7896026197850478526480)))) (node (node (node (lf 109962438312073) (lf 7379535382582227583000) (lf 15570108498) (lf 109962438312073)) (node (lf 1098981675520925860) (lf 9372026969911710318676) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135254830145734) (lf 76974940848136) (lf 135254830145734) (lf 135254830145734)) (node (lf 3227907) (lf 1107975676205760534) (lf 3227907) (lf 3227907))) (node (node (lf 1745077) (lf 6346436652957855711262) (lf 1745077) (lf 1745077)) (node (lf 12685058205) (lf 891801246435426318) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 137448080949256) (lf 14967038111) (lf 14967038111)) (node (lf 3440941) (lf 108856349179930) (lf 3440941) (lf 3440941))) (node (node (lf 270365) (lf 8855419026968287068190) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 141303753916442) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 111060070055948) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309941) (lf 108862657576996) (lf 3309941) (lf 3309941))) (node (node (lf 8560118009301034123400) (lf 9371909855430677545006) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858300615) (lf 1157552660737228868) (lf 114912858300615) (lf 114912858300615)) (node (lf 135805995245751) (lf 9076536752677232869390) (lf 135805995245751) (lf 135805995245751)) (node (lf 8043483061248158040088) (lf 127550328815666) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 94568470151309) (lf 9371873814539030609944) (lf 94568470151309) (lf 94568470151309)) (node (lf 135252682408119) (lf 738678858701897736) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368537) (lf 9126985736) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 13153894422) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107210760) (lf 7895981169550786134046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 137449759162382) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 639588118403596300) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 13288128538) (lf 3440961) (lf 3440961))) (node (node (lf 125906229469349) (lf 7822230227550390878248) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964805) (lf 137449960644644) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161841) (lf 8560181039900245147660) (lf 7584161841) (lf 7584161841)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479))) (node (node (lf 97318390243469) (lf 9371846809433940754486) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 1107994370789785670) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 7305793436785970806798) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 9297870665461944008728) (lf 111063828414532) (lf 9297870665461944008728) (lf 9297870665461944008728)))) (node (node (node (lf 9961593097067841052682) (lf 8855148809891132719132) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622839) (lf 137449759113224) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 9076536749378697986056) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 134148203888662) (lf 3326231) (lf 3326231))) (node (node (lf 10404368998033204142090) (lf 7527091324072197799966) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564861) (lf 270358) (lf 1564861) (lf 1564861)) (node (lf 16443547845) (lf 1107962482066112524) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 16509747226) (lf 3391821) (lf 3391821))) (node (node (lf 1035927981531660455) (lf 7896044225443127574568) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502109321) (lf 1098969579348983846) (lf 119310502109321) (lf 119310502109321)) (node (lf 1675405039931916340) (lf 134149814779916) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 8043483056850111528976) (lf 1044946175365283878) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 3288702993) (lf 9372026953419035902006) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 1318994) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144052310303523002) (lf 13557153806) (lf 1144052310303523002) (lf 1144052310303523002)) (node (lf 9371702677753190219800) (lf 16778821700) (lf 9371702677753190219800) (lf 9371702677753190219800))))) (node (node (node (node (lf 40133852209157) (lf 7896017195049270280216) (lf 135253487173714) (lf 40133852209157)) (node (lf 31339638579237) (lf 9371909871923351961676) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 2105594) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 127550328356886) (lf 1056895) (lf 1056895))) (node (node (lf 79724190736521) (lf 8855274910680699322396) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 1157559254048997388) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 108860778528776) (lf 6376087639) (lf 6376087639)) (node (lf 3260709) (lf 1107975676205760538) (lf 3260709) (lf 3260709))) (node (node (lf 34636696838159) (lf 9150485867354883948574) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459208065542299652) (lf 10805198874) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 136904835915977) (lf 1125990076191637516) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539297) (lf 137449959735332) (lf 3539297) (lf 3539297))) (node (node (lf 128105521160359) (lf 9371765739143089799212) (lf 128105521160359) (lf 128105521160359)) (node (lf 121509793849485) (lf 135250735710258) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826975031351) (lf 891790796242763790) (lf 69826975031351) (lf 69826975031351)) (node (lf 9371864802941729341456) (lf 137452107366450) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 1812062219) (lf 7600959361861928157208) (lf 16509747282) (lf 1812062219)) (node (lf 65424767508503) (lf 9372062999808240975958) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401625) (lf 639585917232857096) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 11140382742) (lf 3293443) (lf 3293443))) (node (node (lf 14295670941) (lf 6862945487022662680606) (lf 14295670941) (lf 14295670941)) (node (lf 16980091037) (lf 88520216166414) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 134149546344456) (lf 778329) (lf 778329)) (node (lf 3195187) (lf 409626) (lf 3195187) (lf 3195187))) (node (node (lf 1319069) (lf 9372026940224896368670) (lf 1319069) (lf 1319069)) (node (lf 179226167328839) (lf 90170758414372) (lf 179226167328839) (lf 179226167328839)) (node (lf 925775) (lf 1098955282677383180) (lf 925775) (lf 925775)) (node (lf 3309943) (lf 111061680930852) (lf 3309943) (lf 3309943))) (node (node (lf 1425580) (lf 9372062977818008420398) (lf 1425580) (lf 1425580)) (node (lf 113813078204559) (lf 1107993271278157892) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372063017957968363734) (lf 91268994875406) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 6420178589958019465240) (lf 16777887794) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 918828892453732493) (lf 9371909843336049639448) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 882794046778015752) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 891787497707880456) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 111063962533910) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007049) (lf 6715398556030482104350) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 141298250317846) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 9076437672385918910476) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 127556905664538) (lf 3547567) (lf 3547567))) (node (node (lf 125356406571173) (lf 9150395800859894513704) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729796874309) (lf 882796797234806822) (lf 57729796874309) (lf 57729796874309)) (node (lf 140753663295664) (lf 111060070318092) (lf 140753663295664) (lf 140753663295664)) (node (lf 3539325) (lf 91264968441894) (lf 3539325) (lf 3539325))) (node (node (lf 3154436111) (lf 8855364996966898057270) (lf 3154436111) (lf 3154436111)) (node (lf 5436416017) (lf 127556906131560) (lf 5436416017) (lf 5436416017)) (node (lf 136905641107641) (lf 107761669537806) (lf 136905641107641) (lf 136905641107641)) (node (lf 6641584554839210524696) (lf 1107996572161851460) (lf 6641584554839210524696) (lf 6641584554839210524696)))) (node (node (node (lf 113811198713999) (lf 6420223628153316507676) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416524441) (lf 76974471200780) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 9076545756577952743432) (lf 8389369941) (lf 8389369941)) (node (lf 3473689) (lf 1099005860212703254) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025421) (lf 8855256897381701435422) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 134151224066070) (lf 2105535) (lf 2105535)) (node (lf 16577798375) (lf 76969169600524) (lf 16577798375) (lf 16577798375)) (node (lf 3195219) (lf 137455463219226) (lf 3195219) (lf 3195219))) (node (node (lf 1384489) (lf 7822320299542938452008) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 137450094862374) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104933028021) (lf 1126034056657403916) (lf 139104933028021) (lf 139104933028021)) (node (lf 6862900443329807499280) (lf 137452510822438) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 7583703057) (lf 8043681238323460374586) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 141303619682386) (lf 1744981) (lf 1744981)) (node (lf 1711438235534327868) (lf 1044913185855520782) (lf 1711438235534327868) (lf 1711438235534327868)) (node (lf 7895981166252251250712) (lf 1044946177512767558) (lf 7895981166252251250712) (lf 7895981166252251250712)))))) (node (node (node (node (node (lf 872488965) (lf 7527055291976643887128) (lf 13288226886) (lf 872488965)) (node (lf 11879686313) (lf 9150566947541339553850) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711230546) (lf 17248878696) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153060609204125884) (lf 127552879132686) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 927837191354318991) (lf 8043555121041219354652) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638576115739) (lf 88520081686540) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 1044909887320375304) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 1108019656671526934) (lf 3277083) (lf 3277083))) (node (node (lf 10478164998020239958028) (lf 7822257243650597011486) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 17249026070) (lf 1515697) (lf 1515697)) (node (lf 15503777959) (lf 9395453964) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 747687703600218148) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241161) (lf 9371846801737359360040) (lf 57727112241161) (lf 57727112241161)) (node (lf 13826097355) (lf 13556400161) (lf 13826097355) (lf 13826097355)) (node (lf 139104664330421) (lf 882783596853772302) (lf 139104664330421) (lf 139104664330421)) (node (lf 8043492064049366286352) (lf 134151559610406) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 9740205152083120300036) (lf 7822239225953552613400) (lf 137454524383336) (lf 9740205152083120300036)) (node (lf 11363464596172608782372) (lf 9150548944137946316878) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804250415303) (lf 5239505895649074839560) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105597) (lf 882795691481792534) (lf 2105597) (lf 2105597))) (node (node (lf 7674638256168252850312) (lf 8043699236229295472668) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 88520215707662) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 13557104648) (lf 8523603999) (lf 8523603999)) (node (lf 3227943) (lf 91264968343578) (lf 3227943) (lf 3227943))) (node (node (lf 104464343359630) (lf 7896134291938117009438) (lf 104464343359630) (lf 104464343359630)) (node (lf 125908377215173) (lf 270362) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803273) (lf 8560036924712169029644) (lf 136905372803273) (lf 136905372803273)) (node (lf 3285391) (lf 107763145932836) (lf 3285391) (lf 3285391))) (node (node (lf 128105521160357) (lf 7600878309163263246382) (lf 128105521160357) (lf 128105521160357)) (node (lf 990906280989769868) (lf 1157533969039278148) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204444672243) (lf 137448483143694) (lf 140204444672243) (lf 140204444672243)) (node (lf 6198808653873847435288) (lf 1107994367903711282) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 42333143965709) (lf 9371846792941266337816) (lf 134155988795496) (lf 42333143965709)) (node (lf 34638307581975) (lf 141302814277665) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973286937) (lf 78074452492296) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 409622) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 7895963155152276619294) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 10805690382) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 1126035155900612616) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424565) (lf 1044942872669356058) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338053) (lf 7379481348182792060968) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575865450695) (lf 90170758676516) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1040463) (lf 882782498282045452) (lf 1040463) (lf 1040463)) (node (lf 3449251) (lf 137452510806052) (lf 3449251) (lf 3449251))) (node (node (lf 1351112876781576204) (lf 9371864822732938641460) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 936862535504150670) (lf 141300532396102) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9372058511608756486326) (lf 891790796242960398) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 7526983234382605828120) (lf 2048050) (lf 7526983234382605828120) (lf 7526983234382605828120)))) (node (node (node (lf 25840603766799) (lf 6715326497336932417564) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 88519813513224) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356811) (lf 137448080490504) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440913) (lf 127556905664534) (lf 3440913) (lf 3440913))) (node (node (lf 50029725442059) (lf 7379508364282998194206) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325151) (lf 141300398063638) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 76969169567756) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 134148203888666) (lf 3342661) (lf 3342661))) (node (node (lf 161631296618535) (lf 8043600163634562908200) (lf 161631296618535) (lf 161631296618535)) (node (lf 110514274869385) (lf 91270270304294) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846348531) (lf 1044912086343893004) (lf 16846348531) (lf 16846348531)) (node (lf 5829855753602429288464) (lf 8560172046994641551398) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 11745419407) (lf 8855401025763917086774) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 134153975898228) (lf 14027448465) (lf 14027448465)) (node (lf 139105067032763) (lf 891790797048430606) (lf 139105067032763) (lf 139105067032763)) (node (lf 7600815246673852039192) (lf 1107993268392181828) (lf 7600815246673852039192) (lf 7600815246673852039192))))) (node (node (node (node (lf 4630618117) (lf 8043564126041450856472) (lf 134153707094086) (lf 4630618117)) (node (lf 16174686377) (lf 7896161336625625464904) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 1157560359734657128) (lf 16443449557) (lf 16443449557)) (node (lf 14093889002893308837950) (lf 16778379278) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 26939175854093) (lf 7896026204447548293148) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845873339) (lf 111061480079372) (lf 16845873339) (lf 16845873339)) (node (lf 14832804045) (lf 882780299258789896) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 90163309215770) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 9150422816960100646942) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 91270269943834) (lf 2105521) (lf 2105521)) (node (lf 66528037642281) (lf 738667308058443788) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391835) (lf 891802890870865956) (lf 3391835) (lf 3391835))) (node (node (lf 89464347826477860678565896) (lf 9150512894450206359592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 17247649842) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150688575524852891828) (lf 1044913185855029262) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 7895963147455695224848) (lf 1126035157913878566) (lf 7895963147455695224848) (lf 7895963147455695224848)))) (node (node (node (lf 92369178460297) (lf 9150404799263056248856) (lf 1108019662308687988) (lf 92369178460297)) (node (lf 16443187381) (lf 9372026966613175435342) (lf 16443187381) (lf 16443187381)) (node (lf 135254830153943) (lf 7231754255613330292744) (lf 135254830153943) (lf 135254830153943)) (node (lf 3187075) (lf 1044925280483049494) (lf 3187075) (lf 3187075))) (node (node (lf 1745049) (lf 9298140883638609985564) (lf 1745049) (lf 1745049)) (node (lf 12685107357) (lf 141296774037518) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 1044909887320637448) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 1107976775717404698) (lf 3424553) (lf 3424553))) (node (node (lf 999903581619609742) (lf 8855401012569777553438) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125358017413317) (lf 134151224066074) (lf 125358017413317) (lf 125358017413317)) (node (lf 9150666052579048063176) (lf 1125991175703281676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3441009) (lf 909835987386417188) (lf 3441009) (lf 3441009))) (node (node (lf 8560118009301034123428) (lf 7896134300734210031662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989319) (lf 107762944720964) (lf 6375989319) (lf 6375989319)) (node (lf 136905775440087) (lf 909817294212071438) (lf 136905775440087) (lf 136905775440087)) (node (lf 7379400274593406222360) (lf 134153975529522) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 95118293082253) (lf 8043708241229526974488) (lf 135256305746036) (lf 95118293082253)) (node (lf 135802505322663) (lf 725157614459142152) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 891787497707847688) (lf 16711885015) (lf 16711885015)) (node (lf 3383707) (lf 111063828299798) (lf 3383707) (lf 3383707))) (node (node (lf 1252047979033116695) (lf 9371702681051725103134) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 1157559254183215118) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 7231763265011608305676) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 137452107366426) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447600132) (lf 6715425583125804515368) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 126458200178887) (lf 17248321572) (lf 126458200178887) (lf 126458200178887)) (node (lf 1648386740366983214) (lf 1126007668377944076) (lf 1648386740366983214) (lf 1648386740366983214)) (node (lf 3219847) (lf 127554355527716) (lf 3219847) (lf 3219847))) (node (node (lf 12684992677) (lf 9371783759039157452854) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 17248600134) (lf 5436465229) (lf 5436465229)) (node (lf 66528440295481) (lf 9529868302) (lf 66528440295481) (lf 66528440295481)) (node (lf 8043492068447412797464) (lf 108864805060676) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 43433863536651) (lf 7822131141761518780444) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639157) (lf 17248092168) (lf 12416639157) (lf 12416639157)) (node (lf 137453719216330) (lf 738665111182671880) (lf 137453719216330) (lf 137453719216330)) (node (lf 3227927) (lf 16778870806) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 8855247890182446678046) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 17247649814) (lf 499761) (lf 499761)) (node (lf 16443580645) (lf 1044912086343401484) (lf 16443580645) (lf 16443580645)) (node (lf 3260743) (lf 1108013059601661978) (lf 3260743) (lf 3260743))) (node (node (lf 127005338443943) (lf 7379535391378320605224) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 1157552658723962918) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727597867061) (lf 127552744914956) (lf 68727597867061) (lf 68727597867061)) (node (lf 5829873768000938803216) (lf 108862791794726) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 3288719405) (lf 9371927874227233570870) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 17249026250) (lf 16174948553) (lf 16174948553)) (node (lf 1144052860663513274) (lf 1126008768023805966) (lf 1144052860663513274) (lf 1144052860663513274)) (node (lf 8855193843688383250456) (lf 9076843027138708570180) (lf 8855193843688383250456) (lf 8855193843688383250456))))) (node (node (node (node (lf 22541129293829) (lf 6715425574329711493144) (lf 127556905664594) (lf 22541129293829)) (node (lf 168229171789875) (lf 9372026963314640552008) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443416773) (lf 16510099574) (lf 16443416773) (lf 16443416773)) (node (lf 1153061709118423230) (lf 3355656214) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 82209907429036952849072140) (lf 7822257242551085383708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 10805673996) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 9076680864566774104072) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 90165456699418) (lf 3490079) (lf 3490079))) (node (node (lf 34636696870927) (lf 7822320294045380313118) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734143692805) (lf 141300398063642) (lf 46734143692805) (lf 46734143692805)) (node (lf 1621357445551554600) (lf 90169349013516) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440993) (lf 11006263332) (lf 3440993) (lf 3440993))) (node (node (lf 128104447402149) (lf 9371909852132142661672) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 2105394) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827109511255) (lf 738668406630465550) (lf 69827109511255) (lf 69827109511255)) (node (lf 9150404794865009737744) (lf 1044942872669356082) (lf 9150404794865009737744) (lf 9150404794865009737744)))) (node (node (node (lf 900812294652559497) (lf 7600896311467144855576) (lf 1099005860212703314) (lf 900812294652559497)) (node (lf 1499191) (lf 9150666042126304673878) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9076428662987640897544) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 137449959620630) (lf 3252619) (lf 3252619))) (node (node (lf 12147990681) (lf 6420223629252828135454) (lf 12147990681) (lf 12147990681)) (node (lf 16980091061) (lf 1157533965415399438) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 127552476479496) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 13556400154) (lf 3457325) (lf 3457325))) (node (node (lf 270361) (lf 9150566932148176764958) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 16778534938) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9150666052579047833768) (lf 76971317280780) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211639) (lf 9002902910864219226148) (lf 3211639) (lf 3211639))) (node (node (lf 8560118009301034107016) (lf 9150666020136072118318) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300559) (lf 13154656324) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204310323415) (lf 7231871352502177021966) (lf 140204310323415) (lf 140204310323415)) (node (lf 9371648634557661675544) (lf 671794) (lf 9371648634557661675544) (lf 9371648634557661675544)))) (node (node (node (lf 112160656195725) (lf 7896161310237346398232) (lf 112160656195725) (lf 112160656195725)) (node (lf 135252279746726) (lf 747686057956655112) (lf 135252279746726) (lf 135252279746726)) (node (lf 16711885001) (lf 1107960283042856968) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 1098986069003108374) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030774792) (lf 8043555122140730982430) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 141304022548494) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 8559928838321111941132) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 1098987168514752538) (lf 3473729) (lf 3473729))) (node (node (lf 98967590600869) (lf 7896017203845363302440) (lf 98967590600869) (lf 98967590600869)) (node (lf 57729259987013) (lf 141304022728740) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161131920359472) (lf 108861046964236) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3441021) (lf 16778559524) (lf 3441021) (lf 3441021))) (node (node (lf 103915460010125) (lf 9150503894947532996662) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965261) (lf 1157560357452955718) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554793) (lf 909834886398377998) (lf 136905775554793) (lf 136905775554793)) (node (lf 9371657641756916432920) (lf 1044946177378549828) (lf 9371657641756916432920) (lf 9371657641756916432920)))) (node (node (node (lf 9961593105863934074890) (lf 9150296715071022415900) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416622761) (lf 725157614727577612) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 7231871349203642138632) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 135247849734166) (lf 3375385) (lf 3375385))) (node (node (lf 10404369013426366930954) (lf 7600878300367170224158) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564857) (lf 1318934) (lf 1564857) (lf 1564857)) (node (lf 16443547813) (lf 137448348893196) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 2048026) (lf 3457357) (lf 3457357))) (node (node (lf 126455515512999) (lf 8043618178033072422952) (lf 126455515512999) (lf 126455515512999)) (node (lf 128106595131529) (lf 1157559255793827878) (lf 128106595131529) (lf 128106595131529)) (node (lf 1675407238955171892) (lf 135249326424076) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 6198817656675055681552) (lf 13557350438) (lf 6198817656675055681552) (lf 6198817656675055681552))) (node (node (lf 7583703085) (lf 9298276005921082507318) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 1056850) (lf 185823237144659) (lf 185823237144659)) (node (lf 2072701) (lf 1098989369283215374) (lf 2072701) (lf 2072701)) (node (lf 6420241640352802766872) (lf 1126034060415500356) (lf 6420241640352802766872) (lf 6420241640352802766872))))) (node (node (node (node (lf 22541666230281) (lf 6863008534118911098904) (lf 16778870866) (lf 22541666230281)) (node (lf 64325255864371) (lf 9372026965513663807564) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 1108019659557224564) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 213014) (lf 1056893) (lf 1056893))) (node (node (lf 97316511015049) (lf 9150422815860589019164) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074925) (lf 1107974028415385612) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 9002902895471056437256) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 137449959620634) (lf 3309861) (lf 3309861))) (node (node (lf 52228882882575) (lf 9298059819944828796958) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463588810756) (lf 8657715226) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136904835915945) (lf 747674507313201164) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178857) (lf 7305793448880598712356) (lf 3178857) (lf 3178857))) (node (node (lf 128104447402121) (lf 8043618180232095678508) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 141303753916466) (lf 114912724033677) (lf 114912724033677)) (node (lf 1684415537923154006) (lf 78070828711950) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 7896134284241535614992) (lf 111063962533938) (lf 7896134284241535614992) (lf 7896134284241535614992)))) (node (node (node (lf 1155085) (lf 7822320290746845429784) (lf 2048082) (lf 1155085)) (node (lf 34638307680279) (lf 9372026973210245202010) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 7231763262812585050120) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 107756703334422) (lf 3318163) (lf 3318163))) (node (node (lf 116560313417880) (lf 7379454321087469649950) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564735) (lf 141296774299662) (lf 1564735) (lf 1564735)) (node (lf 761945) (lf 135249057988616) (lf 761945) (lf 761945)) (node (lf 3277107) (lf 134148203626522) (lf 3277107) (lf 3277107))) (node (node (lf 1319065) (lf 7379472340983537303592) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 882795697723179044) (lf 118211393167559) (lf 118211393167559)) (node (lf 925743) (lf 1107962482066341900) (lf 925743) (lf 925743)) (node (lf 3342711) (lf 1044946175231066148) (lf 3342711) (lf 3342711))) (node (node (lf 1523884) (lf 9372080992216517935150) (lf 1523884) (lf 1523884)) (node (lf 122609439694991) (lf 137452108128324) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372063017957968363702) (lf 9002758783581515202574) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 6641539518842936737816) (lf 15570108466) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 1171471) (lf 9372026936926361485336) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1157532865501102088) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278171) (lf 74772293828616) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260687) (lf 108857154650134) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320454280) (lf 7379481342685233922078) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 91270269943830) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 1125977981563551756) (lf 1777825) (lf 1777825)) (node (lf 3178821) (lf 1654810) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 7379517376979811090472) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 891803996489564198) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153054011328954544) (lf 1044946173620453388) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3359103) (lf 1044926379994791974) (lf 3359103) (lf 3359103))) (node (node (lf 11879702695) (lf 9150512902146787754038) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 1654817) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812229816) (lf 9002893891570336563214) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 6715371531134182948888) (lf 137452511068228) (lf 6715371531134182948888) (lf 6715371531134182948888)))) (node (node (node (lf 113811198828687) (lf 6862945485923151052828) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 141296639623180) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 882780298319118344) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 1108013059601661974) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069837) (lf 9150404802561591132190) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 141303619682326) (lf 1548473) (lf 1548473)) (node (lf 15638257863) (lf 882782497342177292) (lf 15638257863) (lf 15638257863)) (node (lf 3227987) (lf 747687701452734500) (lf 3227987) (lf 3227987))) (node (node (lf 26940786663461) (lf 7896107275837910876200) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 141304022745126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905641205941) (lf 1126035156169048076) (lf 136905641205941) (lf 136905641205941)) (node (lf 7379409277394614468624) (lf 11140743206) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 11879702701) (lf 8043699252721969889338) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369477) (lf 135250735710290) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025498824769596) (lf 9530130446) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 6641611576436974796824) (lf 13557612614) (lf 6641611576436974796824) (lf 6641611576436974796824)))))) (node (node (node (node (node (lf 2483101701) (lf 7600842268271616311320) (lf 137452241698886) (lf 2483101701)) (node (lf 11879686289) (lf 9298140900131284402234) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230532) (lf 1099005863232700520) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2089087) (lf 9076842997451894620174) (lf 2089087) (lf 2089087))) (node (node (lf 113261375897743) (lf 6862972507520915324956) (lf 113261375897743) (lf 113261375897743)) (node (lf 1414164371881812018) (lf 882794047046451212) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 14832853197) (lf 9127215112) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 137455328985110) (lf 3293467) (lf 3293467))) (node (node (lf 12684861581) (lf 7896044219945569435678) (lf 12684861581) (lf 12684861581)) (node (lf 1515681) (lf 90170758299674) (lf 1515681) (lf 1515681)) (node (lf 1108013067185733798) (lf 1098955282677186572) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3424597) (lf 91270471270436) (lf 3424597) (lf 3424597))) (node (node (lf 57727649128485) (lf 9371864816135868874792) (lf 57727649128485) (lf 57727649128485)) (node (lf 14631403723) (lf 13557309490) (lf 14631403723) (lf 14631403723)) (node (lf 9298276040563618513108) (lf 891790796242731022) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 6641584550441164013584) (lf 135251071254566) (lf 6641584550441164013584) (lf 6641584550441164013584)))) (node (node (node (lf 110511187435657) (lf 7896026202248525037592) (lf 16376217716) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 9371909873022863589454) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804653068487) (lf 630578716367486984) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105593) (lf 891802890870751254) (lf 2105593) (lf 2105593))) (node (node (lf 7674638256168252833928) (lf 9371864809538799108124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 738678859104550926) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 1098989368880562184) (lf 14967070935) (lf 14967070935)) (node (lf 3260711) (lf 1044926379994693658) (lf 3260711) (lf 3260711))) (node (node (lf 122056529404046) (lf 8043735266125826129950) (lf 122056529404046) (lf 122056529404046)) (node (lf 125908377247941) (lf 1318938) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803241) (lf 91268860657676) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309935) (lf 9002893903664964468772) (lf 3309935) (lf 3309935))) (node (node (lf 128104447385737) (lf 7896026214343152943150) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989720716) (lf 111063828299809) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140204444672231) (lf 738668407570071566) (lf 140204444672231) (lf 140204444672231)) (node (lf 6420169582758764707864) (lf 13556662322) (lf 6420169582758764707864) (lf 6420169582758764707864)))) (node (node (node (lf 42334217707533) (lf 9371864807339775852568) (lf 135255500439656) (lf 42334217707533)) (node (lf 65425170161687) (lf 2105377) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901657) (lf 9002650693891923230728) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 134148203626518) (lf 3482023) (lf 3482023))) (node (node (lf 1252030385236410391) (lf 8043537107742221467678) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 9530515470) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 639588114377064460) (lf 1827037) (lf 1827037)) (node (lf 3359035) (lf 13153894426) (lf 3359035) (lf 3359035))) (node (node (lf 1315079681447624741) (lf 7600842277067709333544) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661570236615) (lf 141298250694692) (lf 117661570236615) (lf 117661570236615)) (node (lf 1040431) (lf 8560172032700990390284) (lf 1040431) (lf 1040431)) (node (lf 3506553) (lf 11006525476) (lf 3506553) (lf 3506553))) (node (node (lf 11068316686594672459788) (lf 9372026952319524274228) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378728590) (lf 1044943976006484038) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2039929) (lf 111060204273678) (lf 2039929) (lf 2039929)) (node (lf 7600770210677578252312) (lf 909835989533900868) (lf 7600770210677578252312) (lf 7600770210677578252312)))) (node (node (node (lf 43432789811215) (lf 6862900449926877265948) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 1044923633363648520) (lf 3825541145) (lf 3825541145)) (node (lf 122060556427466) (lf 738665109035188232) (lf 122060556427466) (lf 122060556427466)) (node (lf 3457297) (lf 1654806) (lf 3457297) (lf 3457297))) (node (node (lf 50031738724379) (lf 7600869293167915466782) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371806279240076607646) (lf 108862456250390) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990885) (lf 882782497342144524) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 135247849734170) (lf 3162439) (lf 3162439))) (node (node (lf 161631833489447) (lf 8855256902879259574312) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906183) (lf 141298384912422) (lf 128107668906183) (lf 128107668906183)) (node (lf 137455464251635) (lf 9395912716) (lf 137455464251635) (lf 137455464251635)) (node (lf 6198790635077291409424) (lf 107763280150566) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 12819226767) (lf 9150548930943806783542) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 135253487526006) (lf 14027432137) (lf 14027432137)) (node (lf 140204578660539) (lf 8560181040999756775438) (lf 140204578660539) (lf 140204578660539)) (node (lf 7822176175558769311768) (lf 137452107481156) (lf 7822176175558769311768) (lf 7822176175558769311768))))) (node (node (node (node (lf 4630814725) (lf 9150368770466037219352) (lf 135253218738246) (lf 4630814725)) (node (lf 32439284441139) (lf 8855401035659521736776) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206597) (lf 141304023285864) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204578889951) (lf 9076897040647423164430) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 44531361898509) (lf 8043600157037493141532) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845889723) (lf 88520081948684) (lf 16845889723) (lf 16845889723)) (node (lf 16980353237) (lf 8560172030501967134728) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 882795691481792538) (lf 3473693) (lf 3473693))) (node (node (lf 17044242358287) (lf 9297996769550045495326) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 10804936730) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 7231862344203410636812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 111061680668708) (lf 3318163) (lf 3318163))) (node (node (lf 97318121824421) (lf 7896161319033439420456) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495245659191222284) (lf 127554154201138) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9298262528114529304756) (lf 9529638926) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 6715398548333900709904) (lf 891820483057057842) (lf 6715398548333900709904) (lf 6715398548333900709904)))) (node (node (node (lf 109961364504713) (lf 9297978751853001097240) (lf 137455329689716) (lf 109961364504713)) (node (lf 12685058213) (lf 9372062995410194464846) (lf 12685058213) (lf 12685058213)) (node (lf 135254427492550) (lf 7305541231908302716936) (lf 135254427492550) (lf 135254427492550)) (node (lf 3195139) (lf 11006148630) (lf 3195139) (lf 3195139))) (node (node (lf 1482909) (lf 9371927859933582409756) (lf 1482909) (lf 1482909)) (node (lf 16980091067) (lf 882794047180668942) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 9127477256) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 137450093854746) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 9150548917749667250206) (lf 1318945) (lf 1318945)) (node (lf 125358554284229) (lf 141303619682330) (lf 125358554284229) (lf 125358554284229)) (node (lf 9150666052579048063144) (lf 882782497342373900) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3482023) (lf 891802891676336164) (lf 3482023) (lf 3482023))) (node (node (lf 8560081976655523119240) (lf 8855401021365870575662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302181903) (lf 141300398178372) (lf 5302181903) (lf 5302181903)) (node (lf 136905775308983) (lf 738668409717555214) (lf 136905775308983) (lf 136905775308983)) (node (lf 7600761203478323494936) (lf 135253487173682) (lf 7600761203478323494936) (lf 7600761203478323494936)))) (node (node (node (lf 112711552868493) (lf 9150512885654113337368) (lf 16779214964) (lf 112711552868493)) (node (lf 104465954168998) (lf 88519813021704) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384921) (lf 111059801391112) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 107757643005974) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 6862963501421172195358) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 1107974028549603342) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 7305550241306580729868) (lf 1826977) (lf 1826977)) (node (lf 3375425) (lf 108857154650138) (lf 3375425) (lf 3375425))) (node (node (lf 99517413531813) (lf 7379508369780556333096) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1098968479837356068) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 909835985775804428) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 9076843009546522525732) (lf 3375485) (lf 3375485))) (node (node (lf 11611185293) (lf 7896107283534492270646) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 1098987171535028294) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 1098956382189010958) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 8855148807692109463576) (lf 9002902928456405270596) (lf 8855148807692109463576) (lf 8855148807692109463576)))) (node (node (node (lf 43433863667727) (lf 7895918118056491204636) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 1098966828892192776) (lf 12416639145) (lf 12416639145)) (node (lf 137453853434058) (lf 8560027915313891016712) (lf 137453853434058) (lf 137453853434058)) (node (lf 3277079) (lf 127550328815638) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707979) (lf 6863008537417445982238) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056829) (lf 127554154201110) (lf 1056829) (lf 1056829)) (node (lf 15638241477) (lf 9395421196) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 137454523580442) (lf 3293511) (lf 3293511))) (node (node (lf 127005875364007) (lf 7600896320263237877800) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 11141390374) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528305913909) (lf 9003056020057410568204) (lf 66528305913909) (lf 66528305913909)) (node (lf 6715317483540607893520) (lf 9002902911963730853926) (lf 6715317483540607893520) (lf 6715317483540607893520))) (node (node (lf 3288719377) (lf 9150666024534118629430) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 127554154201170) (lf 14027399313) (lf 14027399313)) (node (lf 1144052860663316666) (lf 111060204535822) (lf 1144052860663316666) (lf 1144052860663316666)) (node (lf 9150341748868272947224) (lf 134153572876356) (lf 9150341748868272947224) (lf 9150341748868272947224))))) (node (node (node (node (lf 40133315338245) (lf 7379508360984463310872) (lf 1654866) (lf 40133315338245)) (node (lf 168229171806259) (lf 9372062992111659581512) (lf 168229171806259) (lf 168229171806259)) (node (lf 1098999269854716100) (lf 17248993398) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1153061708849987774) (lf 107756703137814) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 82209907429036952849072136) (lf 7896044218846057807900) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 17248124940) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 909835985507368968) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 1044925280483049498) (lf 3178789) (lf 3178789))) (node (node (lf 52228882915343) (lf 7896107270340352737310) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 108862456250394) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361843598065704) (lf 9002749775282748817420) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490145) (lf 1098968476816916516) (lf 3490145) (lf 3490145))) (node (node (lf 97318121824393) (lf 9372026945722454507560) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793849541) (lf 134151224066098) (lf 121509793849541) (lf 121509793849541)) (node (lf 69827109511223) (lf 78068681228302) (lf 69827109511223) (lf 69827109511223)) (node (lf 9371765723749927010320) (lf 13153894450) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 1006739467) (lf 7896044216647034552344) (lf 1108013059601662034) (lf 1006739467)) (node (lf 31339772796951) (lf 9372026971011221946454) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401685) (lf 639585915353808904) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 111061814788118) (lf 3260675) (lf 3260675))) (node (node (lf 14295474329) (lf 6641584558137745408030) (lf 14295474329) (lf 14295474329)) (node (lf 12684992669) (lf 111061480095758) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 9076842994153359736840) (lf 14966972575) (lf 14966972575)) (node (lf 3506477) (lf 5503336474) (lf 3506477) (lf 3506477))) (node (node (lf 270353) (lf 9298140884738121613342) (lf 270353) (lf 270353)) (node (lf 179225630408775) (lf 17249026074) (lf 179225630408775) (lf 179225630408775)) (node (lf 9150666052578913616040) (lf 1044912086343630860) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3252619) (lf 9076689887159191650340) (lf 3252619) (lf 3252619))) (node (node (lf 12550791341) (lf 9298239972726016966702) (lf 12550791341) (lf 12550791341)) (node (lf 114912858267791) (lf 17248583748) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310323383) (lf 747675608972312590) (lf 140204310323383) (lf 140204310323383)) (node (lf 6198817661073102192664) (lf 134148203888690) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 112161729937549) (lf 8855401009271242670104) (lf 112161729937549) (lf 112161729937549)) (node (lf 1107989974287311014) (lf 88519813251080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 74770146344968) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 1107993268392067094) (lf 3293453) (lf 3293453))) (node (node (lf 12416393353) (lf 8855211861385427648542) (lf 12416393353) (lf 12416393353)) (node (lf 12819325087) (lf 10804740118) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 78074720927756) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 1107994367903711258) (lf 3506497) (lf 3506497))) (node (node (lf 125355869667493) (lf 8043591156435308150824) (lf 125355869667493) (lf 125355869667493)) (node (lf 40136939708425) (lf 91270270042150) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753663492304) (lf 9002902897670079692812) (lf 140753663492304) (lf 140753663492304)) (node (lf 3473789) (lf 9076897052742051069988) (lf 3473789) (lf 3473789))) (node (node (lf 846773498580074636) (lf 9371864823832450269238) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448785) (lf 137452242346054) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554777) (lf 882783597793673230) (lf 136905775554777) (lf 136905775554777)) (node (lf 6346436649659320827928) (lf 13557596228) (lf 6346436649659320827928) (lf 6346436649659320827928)))) (node (node (node (lf 9961593105864873598986) (lf 9297870667660967264284) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622745) (lf 88520081457164) (lf 12416622745) (lf 12416622745)) (node (lf 6241869853) (lf 8560036922513145774088) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 16777887766) (lf 3408153) (lf 3408153))) (node (node (lf 10404369013426501148682) (lf 7896026205547059920926) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564849) (lf 1056790) (lf 1564849) (lf 1564849)) (node (lf 15369543845) (lf 738667307118837772) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 1108019656671526938) (lf 3490125) (lf 3490125))) (node (node (lf 126456052383911) (lf 7527172394363048755240) (lf 126456052383911) (lf 126456052383911)) (node (lf 128107668906121) (lf 1107976778603741222) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104664576213) (lf 16778362892) (lf 139104664576213) (lf 139104664576213)) (node (lf 6641539514444890226704) (lf 1098989370893828134) (lf 6641539514444890226704) (lf 6641539514444890226704))) (node (node (lf 3288670225) (lf 9372062982216054931510) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 2105426) (lf 185823505580115) (lf 185823505580115)) (node (lf 1711438235534524476) (lf 1107996568537972750) (lf 1711438235534524476) (lf 1711438235534524476)) (node (lf 7379472332187444281368) (lf 1126035159927144516) (lf 7379472332187444281368) (lf 7379472332187444281368))))) (node (node (node (node (lf 40133852274697) (lf 7379517368183718068248) (lf 15570911336) (lf 40133852274697)) (node (lf 33538661834789) (lf 9372062994310682837068) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 1157560360539963508) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056889) (lf 134148203429910) (lf 1056889) (lf 1056889))) (node (node (lf 114908697059465) (lf 9297996768450533867548) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094074909) (lf 137449759145996) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 9076689871766028861448) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 91262820859930) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614550798350) (lf 7896125284738862252062) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857246212) (lf 17247649818) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 128108608430249) (lf 7231871351402665394188) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211625) (lf 909834887874773028) (lf 3211625) (lf 3211625))) (node (node (lf 97318121808009) (lf 9371864818334892130348) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 16778534962) (lf 121509793800333) (lf 121509793800333)) (node (lf 1684415537923153974) (lf 1044913185855062030) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 9372026932528314974224) (lf 1044943972181000242) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 15944059559941) (lf 7896107267041817853976) (lf 1108019656671526994) (lf 15944059559941)) (node (lf 30239992635415) (lf 9372063014101892137072) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 909805199181332488) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 13556400150) (lf 3326211) (lf 3326211))) (node (node (lf 30238650343447) (lf 7527028273677414498334) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 1044923633766301710) (lf 4228341815) (lf 4228341815)) (node (lf 1056861) (lf 16778330120) (lf 1056861) (lf 1056861)) (node (lf 3309875) (lf 135247849472026) (lf 3309875) (lf 3309875))) (node (node (lf 1319057) (lf 7600833269868454576168) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 1157532867380150308) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523751503) (lf 137448349122572) (lf 8523751503) (lf 8523751503)) (node (lf 3375481) (lf 13557334052) (lf 3375481) (lf 3375481))) (node (node (lf 1523886) (lf 7896026217641687826484) (lf 1523886) (lf 1523886)) (node (lf 122609439662223) (lf 111063963279430) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372063017957968232630) (lf 9076545759876487626766) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 6715326495137909162008) (lf 1108013059601662002) (lf 6715326495137909162008) (lf 6715326495137909162008)))) (node (node (node (lf 17043571204107) (lf 6198817663272125448220) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825655833) (lf 891801246032773128) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905947) (lf 1044909887320178696) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 1044943972181000214) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 8043564129339985739806) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 10804936726) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 76967558955020) (lf 2105553) (lf 2105553)) (node (lf 3195205) (lf 16778870810) (lf 3195205) (lf 3195205))) (node (node (lf 30239724216359) (lf 7600878305864728363048) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 1157533967026012198) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153054011328954544) (lf 13557137420) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3383707) (lf 11140481062) (lf 3383707) (lf 3383707))) (node (node (lf 11879702671) (lf 9371873831031705026614) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 1654945) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302006923448) (lf 9076680867865308987406) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 6862945483724127797272) (lf 1044942872669470788) (lf 6862945483724127797272) (lf 6862945483724127797272)))) (node (node (node (lf 95668115996815) (lf 7379454319987958022172) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622809) (lf 738678858970333196) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 891787497708077064) (lf 8389369933) (lf 8389369933)) (node (lf 3522841) (lf 16375513110) (lf 3522841) (lf 3522841))) (node (node (lf 10478020867438799962124) (lf 9371765731446508404766) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548465) (lf 135250735710230) (lf 1548465) (lf 1548465)) (node (lf 15638257831) (lf 891789696731136012) (lf 15638257831) (lf 15638257831)) (node (lf 3277139) (lf 7231871364596804927524) (lf 3277139) (lf 3277139))) (node (node (lf 31338833174565) (lf 8043681228427855724584) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 107762944606258) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905641074869) (lf 78067070582798) (lf 136905641074869) (lf 136905641074869)) (node (lf 7526983229984559317008) (lf 1098969576328806438) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 11879702697) (lf 9371864826031473524794) (lf 11879702697) (lf 11879702697)) (node (lf 51132995625029) (lf 141303753916498) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067245789) (lf 1098956382189273102) (lf 139105067245789) (lf 139105067245789)) (node (lf 6715398552731947221016) (lf 1098989373041311814) (lf 6715398552731947221016) (lf 6715398552731947221016)))))))
set_option maxRecDepth 524288 in
private def p31584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c85084bf0fa6089c2b48982a17b0a7c85e50cf84b609dc13d827104fe42fc45d88cb117222dc0db829f116a0b1c05684bf118615bc1134b53811203e402a8053026e01744268b5305ee42b43db81cf035606d40f184ff02f2432e16981bea15b19bc86580ab08ae0a7c4724b5381f2072c0e881cf215a06ac0da84ff219a1f0c2918b5309d6158c86080bd08a212345aac321082d2d4e5a98b550621433609e866f09b60c42865c66f015602b422b845911ca245448d826508fa15bc864c105044e1a34863c7450d8943162b284eaa187158c275484d80ba04e409290b501ce2132860c14f056208ca85fc29904b609dc13d8271116e22e485ec20f057e12fc11250bb89fe13aa85cc2b1040a0c42426c2f900ba049c17084c9095a12dc337880d00d2213285bc139024942d617c805d024e0b5c17084c9096e19bc859c83500d22002858c8bb04f61f02857c69105e2192436b4983892618123f8c7f101ba260a856d0ab024a0c443db84db0cdd42ae09c813d0f6d42a6114819102b1237646e80dd0f75428e2828178936b26d43355099831e0c4206ec13d08ae0372337c13d01b918e684c80150026043c31c8017000a428c3378009000a001c0008d3d1a1a34bc27b84eb0a0234c41d7833703b6429e03b90a5a13a1baa851c10f0c7219bc69e85651a7d42861539096a13f01dc352c6a5213b1cdc32d509b8ebe1b1a31cc2490c71426607c80890012001c84c42878c9a1b1c143509980a601540e78f2507323cfa84bc61d09060bc408286d1212b1d4c345466f847e18e6063866f0c721a9c0b3509386c60d12848c1cf00a5422627a84eaa10f08c40ad50858a02170225fc6c30d8a190c32286d10d1a0bc425f8104a0ff0584063906d8d4e4166392866e983f137c187830d009e028a5e2c9ed066d1bbe38786ee8c6718cc00146418d560fe43208702975f41bc3504b47a0ce1a0a576c0030c7718f431d4a438c821aaa518c6ab067628be32086f0945718c4374833a9453043c07b80770d0219663a6865893e3421c0b449ef848241fc83949ed8dde1c3c35449eb8836278619d89db87f226f637489b58e9a1bea023c6250c46011c2f785eb0ac615944de89b51729274618f89c98dba18b4315c62b000526d626a84db082e0bec0ae830904a20a045fb8c13182e189c311907304821afc31e8701136a2eda4decbf7050226f4380863d0d7e305c8398b94937b26f483a8b9d04922b824dec28105f605741848251182e26f41fa8c13172a18a431282170d7618c439a85a30b4215ac29c89f0937b0c0c0ae84d5061e2f8c1c383890732042c4e489bd16552726313862313d616544f649bd8c52189c18682fb137a16544f788910a8203844d488fd00fa07aa4dec623099a0c3c17d889301c226ee09488fe936b10041fa89e10b2a278a34fc6410d3d268e1cc83308d7b417437c4047808e2e522a5c00320b20532023c4d5099a119c22d86250c461af427485ed0502011c4d18bfb15da139427486250c4e162410c858702ba18a426d84cd06120bec10886b90d7618b431886dd0d461ba439a89bb04a22ffc4da8bc5083210a45f885a30b420d0c1a0854b02c6143428789d08a97152c2a089da9377139427486250c4e162427d8bf102ce060c1188b46936b422c55e83fb02ba0c2417d8251178a141c1dd8385068e0e2c1a78321062e2eba4d1c4e909ca057431386250c460c2417d89a307f20fdc20c83fb0b0e26d410b86bb0c621a8c8458acd210a0574314862306120bec1288c1f08362f441dd90910b2a27cc29d89de936b189c3118235048216fc60f49a389d2139431386250e0218f435f8217042a08fc10c858915f91e863878700808f1354266846706060bec5fb856909ca116c0ae86290c4e1894311830d061226d435f863d0e020fdc2008a29137a28fc521853b0a7a15c451789bb13920e0c0db81eb00f608cc50f906d13461e840238a96937b28a41fd86290c4a188c2b58a410a7626f45184a2987f618a431285390a8a28a42b589bd145528a61fd86290c4e28a44dec38306622eda4dac281042a41ac4da49b78e4a1bfa4dac2190c4e188c4da89b70a7a26f484489ba937b086431286230ada42244de49b78c52189c3128623147e15b452049b5843218a431285390a8e26d42b69089136d26d610c86290c4e26d4844c1b702b62d32576c23f15d92f1627286290c4e188c27e8bc502ce05a40bd8537069e0cdc2a1854b13e51af684485630aca17a435e8bf6a12318a4313862313ee27bc29f89dc8d7b304c83a815d05f60c24128845b0d7a18e435381bf13eb07640b446bd8c4e189435e86ff042627d41fb50898c4a188c2f682812111423e1fc8217211b1c0438786bea117076c0b4508982ba189c311830905f6093c2de9075042e1aec31886a30c52188c0b485470a7a27ca83ac24120e927d62b7857113e9421e35186310d76085a842c24f0b7d420e27286290c4e137c26d84fd06f614da840c21120ff05a483ed0530d7541ee10990798d7641de31886a302cd41d611f8b00a0e7090410b50718d7241be3a58696a0db073c0ad80af00b141ae1118214a0d31c9435e50678e6e18ca832c09b0105418e2cd89baa0c31664517505f8c621a8c0b2505d8e961b7282dc00320b31a5c3a5862aa0af1d343745055885616ea829c74d0d45) (ReplayFast.packedGroup 6 0x2dc461856f087e071c14e8295116603c41738681117e18c423c866b084203220e3c61f044e1b0c32186d10e820bc412385ce824b043c0098011000e001400481370126024400a801702e621a409287a3015e071a35bc4b507910bbe29f87ce85cf04ec24a80510215071e0088007000a002409b8093012200540098017021e05cc43481250f86071c3de8b5311ba01a43e383e105f60bdc17987a302761edc04482e70f720a7486a87cf217e42b40858491092a1f2435b87c485cf071c179810f002600440038005001204dc0498091002a005c0b98869024a1e8c09d8d170f920b9c0858471092a125c3e287d305de18742b885f921ae1d5a173c10f002604940088007000a002409b80930122005400b817310d2345c3e487c3038e2d4c46e80690f8e0f8417d87a30276000408480510f8a11e417790db050243743ea82e70c3608d4063866b0c621a04079849d08061f2c22584af09c5100e21b83f1098a100c86fc7130e0b1d4c38250dd87c20bec15e82df096a1efc271891508aa187c3e850db857a00043e080f105a60b6434087bf0faa18c412e861b0cd60bc406486d7086e128438bc6490e2e13125a9c2d516a61f02177c479038e0af40928011000e001400481370126024400a8013002e043c0b9886900020bbc14a87c101e20b4c16c86810f7e1f54318866b019210dc250859b0e23131438890d98c9a1d743064d17821e004c0088007000a002409b80930122005400b817310d2049405887a296a70af416d82e30f7e1f54359c61b12291a3e79b841d1e91071e08780130022001c0028009026e024c0488015002e05cc43481250f46345c3e187b701761f2434787b9038e1aca35bc4790d6d1ace0088013002e00543db87a3056604ec18881ff000e001400487c301761a3c0dd41c78c4a189c3e987d108f60a942b5843f080e071c38387450d651a3e159820516a6053c028868f036a426629183309a2f043c0098011000e001400481370126024400a801702e621a409287bd0f861edc3d1909905260bfc15b82bb020e1ee43e986f70f8a0f9c86990d906420c8c3e4815b0ae206d468b852b0b21436668783810a46056a869c4350896115422887cb0fa21f24132856f08f6108237bc47f0d6f071c1c886b70e321bda84cc1370122004c08781730022001c00280090126005400b8869024a1ef484c87a302761f0c3db80890622081410681ff0f721f3c46e829d0c4201a43e390bf215a042c2388491092e1f243e98571038e17f435a872f0ead42b609d8109215942fe25a85410fa942d6367875f0eb942b61f087bd09c610d4225845508a21f2c3e887c904ca15bc210805708e61f341c18466a133001c00086190c46189431387d50fa61f44150856d04ca089c36186430da20bc416282cb01e2031c3408d4d8e9a19aa167c6190c46189431387d50fa61f44167891d854209940dcc56d215904960088007000a002409b8093012200540098017021e05cc434805d0272049409382d705ba0b8417290b5057a12dc46888e50c3624543d7891b03721f6403487e49237200c034883a83730bdc00881b9035606d428f81788373053c0dc4915852a097410782f121320892489c7530d852396409806910a523463ff806910451ebe3fe806910311e9e3d380690f5d21a602e813d0cde10d426484d109b6114c22b8459089e049c45e8917122a246c434861f016a23942b782651a9a108423c847b1226247415d831102160af402888d1053a42b611382f121331b0c3a986d08843187c20387050c861c4c3a084c50842173a6a6c20511a20a7411386c50c8a1acc0e14d1b836e1ee259fc1b711652a2622a85de909b1bf4341c7370d051a3e59f8b3d062118e6190805489a713441c044bf89de0cba1bec14f00a505ce31c80f9021e005c00980150122024c09b805d0012001400384bf06fa0bd485b81730f6e1f0c13a87bd053e1a3c0c884d31a1d1a3e3de829f01f2347c269c68f017905ce13b827b04e242fc45d88b902e605546858d0d109a05da0b9c4d31a1606dc6868173109b090c2818d1889a7056427284f71a3e06dc0b9437d897e18e407c810f002e004c00a8091012604dc0048005000e00444268a89215a1edc3e1837d0f72426415180b30f9211f4869437d86fa053c68d84d31a150df608790ad06fa1f0a269c28f03c606fa1bec7bd053e03e405e84510d1e353468f8d0f032a05441be83810a0a134c2758563082d1a3e19087c50902041434790d78c8e1bd41c850d58a52157a54dc41504652a2607c810f215a1edc3e18a890f720a8c54d9099056a1f4c24190d3820a1a3c32386b50385426668a815b09ee13c427a80bd08a20e04269841695370a8c3e181c30d6a191c347810508fa120424187c90f8a1f4c19086251a1e2a1c84c8d1e951342b43e180f916a61ef414f8a8915360ae43e9861d0906041434886490eb217e42b485710ada1f243e8845121a314ac2f04a9b96a62a243de82050622135c26e8a8314fe2a1c0ca80bd082a181454c85e10fa615b43e84a898f7a18943138a890fa61f4405e856d082a2a6a867c4f702b52d4e10282b1029e2a065408a7f062112fe07c810f002e004c00a8091026e022402e8005000e0044029805516a6096c17a82fd061242dc86787b704ea09bc3de87bf053e42f485881b70f76)) (q (ReplayFast.packedGroup 6 0xc1430f86210fde1fb4163c5250ab903fe12d81370112017422b827704e209fc16380ff0236019c422839f19ee33f4358c4f702b10e7e18483070d6201541f0839f1d1e0e0442fc4f102b10e7e1f0832306420e7c0ac855f09c62c2425a84af1d2a16fc4ab89531d36245420f89628d6306dc358484592a2263431c888081ff217c45b88cb11720a7c30f80ff0d161a3432186450da21b14178823d04490b1e09b82c700ca046c4a0887b0c72252a163c85f116e232c45c88b5053e187c16384028f77046c31cc29f0c3e100a229c06900ce1eea0b0c10104f609bc13a830505ea049c0928013011201740048005000e004405e816100aa33dc67d8639032207aa0b0c45107ce0c8474781a5070104060938125002e004c00a8093026e0014008816102021f8445e887f0cde047421a845308b225ec4c0847d0c3e22ca080c161024e04940098015026e022402e8009000a001c00880dd0f6e019408d811d00ce1f6408087e4900f0b54188410181ba1e943db880714f229f467b8cfd14f613dc0ac81570abe08bc0fe87eb062233ec23b82e305b604043f987dd0d12090c86c480781ba201c1f082f905f60b6c3ee80c50fd2112c257833d09c60dfc1bd83c309de10444d1480787c20374403805300aa07f448d82b107321e9c1e34807817a1ac402a81fd0642246a3dac4a909c50a2614482bc8abf0f84254821d21b6138c1c1845106610fb631483ed0abd1e9e26684cf062119ae25483e10c630e0c1e344998c52157a144c06900ce237210ec485090e0cc20b0d0af024e049400b8013012204dc0448009000a001c00881610f86019408d880303fe0874059828912e10876358837d102e1eb410e80bc86fb0b8c16a82db1089087614f80ff0d16190c36881ff123625cc2088415103e097485082f11086186415c860482c3087410c837d05ee42bc093812500260054044805d001200140038011093219ac67e8cfb1a02058431c82e30c62078c0d946319a0214ac1b883630c6212bc21546398c721ffa335c3e105ee014c02a814f036a3a3c1b183990789126610e821906fa42bc0928013002a00240028007093233ec68081610f4e076433547a791a218e611f824319f234242818178893302240298055029e3a3c1cc8e92857b1f1c032880684431b44178421d86fa0bec17c82bd215e04940098015012204dc0048005017a114431c8cfd14f633ec6808411082a341c86887a707c2138c24c84b5095e18c40b0821d04420bc436786d10c9a190c3ae868b01fe1ec43da841f0c191e9e09280050c7242bc05e8cfb14f611441be8013002a024400887a703b20b6c335c66b03c633e231cd0af017a001c0048089024a18e21bed0af024e04940098089000a001c58a837d216a014c67b8a7919f608bc86b831086fb2c2c1be8a7c962b001c0028009024a02243588205123642bc05e832100aa29e453e8cf7039a0c4248dcb151d1e33f458990b28d47107419a466b847e41fc03388228c6316fc48d8d0882c308d410986bb0c6219ac35180cb018e107c0328d0902c2093467c46398c72424474747af818a208a3d3c2fb05ee0af409b87a70f5e0a7c07f868b0c861b44178825d04ca234485e852b0bbe09340d950db87c2436c27150d783fe063c67c824f047e1ffe3df80650ffd42d60a78b07217142ce0ea8310a15f04940048005000e0044337845308ae42bc17b897101120a243588151065e424467e50af802204940048005000e0224857428986fa0a22857c66f08ae114c05586b1040a43344b881d502a20cbc67e4971836a12fc74748e5835606d4363c4ff02f11ac60298cf7219e33f2144ccf719fa054c197412780ba25c40934261852a183485a82f0824f04e402e812704c2435c17282e105ba0b5c3588013012204dc00388d111ca42cc30d88bf015e1eba130d0d705ca0b7416b82bd0d6204940098015012204dc00282610f4a1fcc3ef82890fb9098686b86b10272049400b8013012201740028011215e0984093c4b7024d098617282e105ba0b5c17d82f7057a0982144c61b053203fc344868b0c9a190c36386d105e208dc144491b883e090c4134261826e234448d88e521661e9c30d829901fe1a2c32186d105e2098485e852b036a115411890d0a17b213c034880ea15f435c17082dd05ae1ac4009809100ba001400390bd096e4372422d0af1089437609c8126a1b70d841e150bd826e234485987a70f5e097485e50d780ba42da2dfc5bf09d2170a86ac5010b8942fe325871aa15f186c419497382d6093a419c81f102e22fc41946b180ba0044358897185ea42da4abc97312ea05cc4b8495392ae254c0b989549a2f19143a148b3820221a6262868b0ea61c4a358c1390cde1324093417388e605ca201d0af01fd070e17881c30da21d4c35841738936100a092c1370126024400a8013021e05cc092805d05ea42dc43487b704fa1f44000800704ea1ef413787bf0c3e22fc07886810c6219ac06484390f460c2417e825b1166071c2b4856f0ada1f243e984910c0922fe15f8914916704dc0498091002a004c0878173024a017417a90b710d21edc13e87d104ea1ef43d182fd04b60024000829d052a1ee407882e70d021f14318866b019210e405887c90ade11e4210486985fa096c0048007000209dc13d827104fe217c45c88b71196) (ReplayFast.packedGroup 6 0xa2441e843f0ade071c14e82a10fee210c173849704c10a26257830902761244224826107be138a130c2fd02760a24085425d84fa09bc13a830904b602c412e82bd058e0984413881b10b210fc2b781c7053a1fec14a81b7106d0b1e2258634857b09f4137827504b62064411884f1092187c21f856f117e071c41a829d036e1fe212ec13b083203141308823102a20b421f856f08420f8430f847108f2097441084a90ab90ab613e826f04ea096c09b87bd0f7e1f4430f88bf216202c43e4843f0ade071c14e8d1a851306dc02b410184de037402e84530ffe0af40808065018a200c177880a8203037422982bd04de1ffc13e827506120bf412d81370f861ef43e8861f01621f2421f856f038e0a743dc810108961f2c31c842082030f8420181610f9605cc3e640dd8612096c09b827704f609c413f80dd020204740338289129e25744c0861f117e25b405b897b087e15bc0e3829d036e24f2144c27f04e209ec13b830904b6115c05b828907c2058416382ad12aa264c4c789910c3e10fc2b782cf88e606e2163c0c512ca25344b0896908e610fc2b784208513096c4c6895112be262430f843f0ade22fc0e3896f053a06dc49f410184fe09c413d827704b622dc45c88cb0c3e22fc05b90b1118610fc2b781c7053a2cfa06ec0dd117a01944a240dd81ba04dc22b80b7020201944a180c5055a2522080c3e102c2232c46188c7055a187c0b988c481bb03740328067128d037645a8069118102d607f8127024a005c00980150122024c09b805d001200140038011020202d43db80650236019c3ec87e5015e1f6c06e86190c4a189c3f8891d0fdd03763ed87e107c204ec14480dd0fce0aec21a84c909a2112c22a87e90fde05cc132856f0fd6108423c855d0fc50aee3f383e102c20ab43f581730fd103763f0845101b90a2630f82890fdd0ab61f0813b095e0cf4271837f06f61254149c4ef06610a261f086210fda080c16340dd8fb61f841f0813b0922138c25a84af0fe61fa430d80c50fba0b6c06e831103fa05543eb829d05121fbc13281c285133a3c20a8e950bc210741b18e9081bb1f8414982b7057605543eb87f10dee1f8c1908e8e816b04dc02e866f01ba02d405b84350992136422c844f117a253c4bd898112fa019c2b7861f04ca05cc4bc842112fe11e43188976820303fc09380170026024409b8007015204043e180650236200c05781ff0276205c1be8289062218643128627108624744204289855a0adc0de410181fe02bc0804261904a031442a425d818a20940b988288373131486f840682c304ec35941018022001c0028009012602440098017024e03fc0548125026e0174080811b023a019c0b081b9086a136c225845508a21d74130874f03fe04ec144882710b2215412e861f0ade22fc0e388370526201a144c0c5105a209430f82650ade05cc210882908f219ac410426190961d3c3d741b983fe1e940dc82890c6a1d3c09d8261104e216430f88bf106e0ab416a83110c4616fc42d859716650986062882d059e098431188310b7e1654599426182760c4417182d5106220742ca82608d67122c3da42cf84ca187c14982bb05e220bc368856d0c861b0c11341b983fe04ec3a7882304ba1acc167884f0c3e22fc41a82ad062218940dc88508d670b8c16a88530d6620d23d2c8190c6a1d7640d80c5102a1d3e16d874e8c6b12bc19e842a85130f840ff86270a56434416784030bbe0dfc2b082e305b643520b0c065027604dc02e82890ffa0f840b084350992134426d844b08aa1144405880f1012187c132856f02e610844068479100a15761c190db074105861f08065023a046c09b805d02c2203c30f826505de202c06287ff0c6a1574312881103730a840dc455d82761574271463589161244406817310111576132861f096a204c2ca82611002157410287f5053a070a130c2650c3e0982177c3e1095e0cf41e4416187c2019408e811b027604dc02e86270a56434420185df070215a4405859309e603142af87ff101a16ac409861b02e620242bc81611021040600880070012024c0488013002e049c07f80a9024a04dc02e87bd020207640ff8b530e9e1efc17787d108aa0b3a177c0ff0276049c0098091026e001c000861f04ca22fc17787c100ee0ab432d83110c6a189433687d301920a842b68439038d1d3e0ff816b03d50bbe30f813b117e1f0415683110c4618a417787d4859f04ec313852b21a20c440da84f5056e056a080c13701120174144810111b9058615084750c1a17e43ae875f0e9d04063de82cf027604043e8826502c210d426484d10896114486987cb0f921f4c2b782bb02161084856863988f20b9c3e241618f7a0b3c20181608abb04ec15682d30621100e1f0813b095e0cf4271837f06f6124424a909882c31ef409d82cf02021f4430f826507c21f2c21c80b10f9215bc210817308e21ed43e6410187c2115429590d107020dfc2798415067a157c3e487cb0f9a0fc458e817281ff049c0928017002600540488137000a040412d80ff02c21f8445e887f04ee09fc08d894f0c7226020b0c25b04ea09ec13e88170f861eb43dd884081ff040412d8127024a004c00a8091012604dc0048005000e00440b080ff0f6e1e94032811b00ce1f643f2839f08060a6415187df036e1f5a1cfc3e10612))) (q (q (ReplayFast.packedGroup 6 0x14344c3850b1416089c36186430cee18c4008802b108e111c06a46318a12137c26d8381066217f620a8c128b230f542c5cc130a6f13d484343d58c46189c50f8629143a11e42858a0b0a1a261c29a879b0c4a28842b6856b138a28640a7899f00b60f5229ac4df061e0c3401480a688f3189c3118a1f0c4a288423c89c50a6e162c29a88a7182602ec2b58a188b17301424884f10c4e18a429784fb0adf0c2417d825100f215565ca907516e114de31184790462271229ac62308f2271460284df061e0c340a781a7133e029c02d879a892313c4314862709fe06542974479980a13c43138623143e1894510862906120bec10c856d182616245ca84e90ac214bc60b819516e20944120807888a715b44e243d58176229a1e8c6270c46287c3128a210ada15ac4e28a19017602e445388470266120c1538105088e09ac06a839f8d161d4c33b405b81f20704021805b152d0e4629b84e50a690bb65308a5d06aa29a20fac59109ce162a03cc6230722189c4fb862513f218c460983910c4618a44f9862713ee01e44e9850b07b218944fc86190ad20bb4276852d09d216241cf899b03ea0a942aa872b0c861d442fe84830176224a1cfc2ed09da189c312862900f214b4274858909fe14dc2b483910c460c341848303016a053c00881d7073e00f4311862913e6189c4fb807913a6142c22183d90c3209ac2e987430c8a0f4409a8665112601343cb81fb01310f46311862913e6189c4fb807913a6142c221862513f2186422943918c4a188c4fc862713ee278c2b5807905da096c60942ed8c4618a44f9807913a6189c4fb850b1809096e31486270c4a13b42c384e90a5901e6311862713ee18a431289f909be136c12d801108f201e44f1856b18260ab41c0837b176e13f4276852f001216440bd8219172a084c35c82310c5a2d3434b814a855b13cc198407989be096c00884db00f20dfc284856f0626188c31489f308f2275c1ea862513f211fc31389f70c32124401e83910de61bd432186470e561d5c2aa82ed0c6217f203cc56f0626188c31489f30c4a27e423c89d7148e0f5423f825b0022189c4fb8619061a0c241b18c050a1a25ac0da81b30a0a05e4248803d07220f4437986430e26131403c81cf00ad01e631184df061e0c34052807b00f20ab2248c62308f2275c12d801109be0c3c18680a709221e5a2b7c25b0022136c26f83810a1215ba318c0b30ada270223cc25b002218a431384df09b6135423c863106420e04841852f09da105a318c6250c4627e431389f713c615ac31489f308f225ac286838b180a304c276863088f3096c00886270c4a137c26d830d061211e460986350a120e040da8321064608c42c8463588f2304c1c58c050a4615bc318c25b069e188c313862509b613342c885870432158460b8bf7172a084c35c862d0dba18c45db8363179a10a420d89e88c63002418d456f88f2188c31389f70c4a27e430c83d1016602c44e0889304ca114a23cc6230c4e27dc31289f90ad615b44f180b313810f46311862713ee111c056883084b729b4311862913e6189c4fb83d10a1a25ac31289f908f200ac01488310f2e04d41ee825b13ae11fc248803d0132198c1c7c6430de60e3a248c623152e0114318425b8c4618a44f9862713ee0f44286896b00521e5c0158831092211e426f84d50ade0e9c1908323152e096c4cd80430c630a24449425b8c4618a44f9862713ee14344b58625061a0c0c0eb825b029e16422b7c6230c5227cc1ee862713ee111c09a803d08e3026421cc6650c8a19e406a43d18c46189c4fb862913e618944fc861914da30141b5837508f20f4439686450e86124421c89e30ad610fc2e944398c46189c4fb8a6d092230141b583750c5227cc23c83d10e5a19143568bb7179a0d3c1fd84710872111c418802b12d6063400783390abb0c7424bd05d0dcd1246134826b12d600ac418447194da30141b583750c4618a44f9847907a21cb432287430cf2291c31389f70c4a27e430c85d30ba215b423889c101a60e7a1e8c6230c5227cc30c84df09aa13342aa83d507a20f744eb89df0f2e0e9c04d83c888f307e40fd896b00521e5a238c5930c46136c2668c0506d62f34218842313d1114e15384830ba617f4210c74108071d4c3a8439f817220c21bec4050e0a1d02177c69d058f1c3c371425b8c4a188c4fc862713ee278c2b5825a857b192c33f42bb84621622156c9df094623fa130c4830209096e130825a8513135418783030215098631184d5061e0c0c130810b1125098631184cd061e0bec13089cd165e037c4dd42618c46133418782fb165e071c57e812916ea23fc282810f02f20794566425d8d2219243ac85fc84b72bf45fd862309b613345e8842b083a27a20e3c30305f6011c148417387f2049e00186ff0e4a18da092c74b0c9d04063558a2f067103fe11f89f081bb188c25a84e2816b08140a781aa812721a4082409185f613340954051802e004c00a8091012604dc02e8009000e0044092812701fe04ec05a825b0612037408087b70fc2019c3f2839f07c202c43f382bb086a1324268844b08aa1fa43f780c502e61f743f5826d0fb615bc21084790fc60e0c86d83a300a20554747410181ba0bf412d81370112017413a826f04fa0404156806704ba207c41d88171082031430f883f1066) (ReplayFast.packedGroup 6 0xc2417d84f307b2161c2b0825300f202fc0f6c6230c4e18a451f84db099a2c0421685fc83871894311862914820a94371893b0dba189c51f825d10ba09ac09a803d0c3205ac4dc82cd03da070a33cc7450cf11bd6276852e8de722c42418439073e0342369c6d305e11b8e266830f05f604a236ec6230c52097442e8af90c52188c266830f06120bec094824f12761b4605f807888ff11fc2624471826a11c2332c6790e8a199205dc6230c4e18a451f825d10ba09ac2238135007a18945208afd01a215ac2b686771466271c32180bb0d1610e445846c58c4a188c3148a410c4e28fc2b5856d146602e44e3425d807a189431186291482189c51f8619015a02ac0548a33138e07d4458847b0ad60a84524825d08711b0e26f84d50d1610e401e83a68d6709ac2e780d50e8e1ab638c867c88730a9c08242ed88720bb45d2835917651aae32481350cfa0352349c6790e8a1c52333c6470ccd18f63af8692888703541cf81048577110c27384e50576189431381f50432188c5fb8b9508f216ec2de8419046a084c35f863d0e020fe422d85eb183519fe35d86378e9a1cd2221c2bb0c4a189c2c3856108f10aee15d8637088519be0c9864a8c6f14141fd8bf7172a18dc23c86270c4a188c2b085bb0b7a162420c8235043219ae1fa908d042518de5fb8b9507f6189c312862309ce11e42dd85bd083208d41fa87010c7a1afc10b8631850217b460d456f8c6e000a23ccaf9172a0c2417d8253182e090c03c444388f20aec221856f0c4e188c28085bc88870c2417d824e857704b415d86290c4e189431184df09b6110c1bc84ed021618c42b084fb0b7a16242978235043205ec5b8907b172918c6276812d0576042c2b744798ac215ba221c12d0166189c31184db099a110c27284e709da2edc5e68c0506aa41543314443825a15a431386250b1215843318bb7179a0d5423c42bb88860aec5db843909b6137c1bd82bb0c4e189418683090c6206d411884f50b121584331443985da0d7421c4663899a136c2148623142218e65e68bf70836305a15dc4db09be0dec31486270c4a13b41c8852d04b613a415d44438c7213b431386250886193e2c480b30b0d18e6186830906060bec86686388c63137c26d83810c52189c3118631180a28fc50a850f132d192e27a81588c73137c26d83810c4e1894266830d061218e40da81b3046213d4282858906961584216463989be136c1c082ad0c63137c26d83810c4e188c6028bb714da0d7450b850d130917f62cc8a368b23189c31285890176161a229c4c50ba6345c38a443986ae2f22156c6290c4e0e443118a3f10ba265c50a850f004629a2130c6270c4a02c405781f484b718a431384df09b60c3418481ab06f613fc296412d882a0ab2014c12d0c4e188c50f862514420c2418180290466114c609402984b605ec01486290c4e188c26d84cd09da14bc27e84fb179a10a460b8bf70836286a12dc12d169a00a43118627143e18945108439143215ac60981f5055a096c10c8bb7069e003c130831a887304b45a680290c46189c50f862514420fec21c8bb7001e0f4410c856d182613b42c484438ac6306a21cc12d0c4e188c50f862514420f644e2856d0bf90f66184830315350f561ba832c87a30c7c130c2ef0295042e314862709fe0674297405b825a188c26a830f061a0c0c0eb899f04c21e6c02d810b114d0986311830d0052137c266830f05f6029c0518289114e2cac094892301be27fc0e38b7103f313fc0ce809383ca05d2026d09b0e7d00a63138623143e18a450e8029130e143452281f904d20c0c186812d07aa075c01e86251442133418782fb16462bc4094892302224284453804d01521e6c0168847003a29a2014c6270c46287c3148a1d07aa04b41868309036a00a4505850b148a0f64221830303ae00f43128a210c32133418782fb04c202ac05980af005e28644538af10252026c23e82a70126248c08e8ac084c304b4181830d07aa075c01e8309036a00441e886270c46287c3148a1d0052282c2858c09148a110c3128a210c3227140fa82a104ca174c3a080b10c86229c345826080530c0c186812d03ae188c01e80110c4e287c3148a1d005200ac3cd8847026e07ec1ee8099088e09ac21c43d5825a188c3138a1f0c5228741868309133e3014285850d1416261c0da80290f36016c4538057051104b63118627143e18a450e812d130e14341ea815709e230121eac1cf07a911e631486270c4a3014609852d09d21622096c3d50c46189c50f8625144204b42b6856b138a28640a780bb00b104b61ea803d0282189c3118a1f0c4a2884096879b08f2229c02c8483054e053c4e282650b1704cc864447987aa01342c5412d825a08c4609412d8c52188c50e83dd03f604dc1ea803d0282189c50f8625144218644e282a104ca04b442382270d861b1432186450cc61b44346809505e211e413088a688f3017431386250c460c3c05b809103ea248c08a8b2e825b189c3118a1f088e09943128a21054218a450e83dd03f604dc1ea803d02821864266830f05f6089c36186430cc619dc368809501a20bc402e811b025a248a1eac1410c4e188c50f8629143a11e4285850d1416261c29a879b07aa04dc2c8814f02a218c44e24635844e244c33b46318c4e188c50f82650c4a28841508629143a)) (q (ReplayFast.packedGroup 6 0x1b0e27486250c4617ac22d81c716be1b0c5bc46f5875e2d7a379c6290c4626b44d7853f13651b8e2868c0e8dbb2d7c20d8b668d8727ac5b34663875e2f022ccc41b18010bb636e862309d218942f682ed155a1b0c2818ad10a0a2ad42f5845b05022af420d908f04862a8a176c6c30a060c2417d82530d86140c60b86c303ca05c428285030c4613a431286dd0bd606ec26684d508ce136c21484ff09ca18a4313830f09be0c342cc86e30326073c1bf80a701060e0c19682ed0cc6150433e859514251b8e36184cd09fe0c3c186830905f606d409486c303ca06ec186830300fe026c0eb46dd95aa1b0c368c30305f61b160f28291037d1b0e60d804716e11abe2a0853f0c851a5e5e281688d270ea41c443cd8c4e188c26d84cd07991a460b4863b800618ec35445b98c52188c2dc89ac8d1b07644f843cd879a10ac2df468b8c4e188c0148a3b0a162842344c9d90b2e289233ec6290c4e28d42cb89e48cd3189c3118029147614344ca465b8676193600186e90e9a18ba324cc2317423004120841b0c8205a2323cc2313de2e82322cbd909b613342188b050846090c4ec45998c4e188c2cc45b9944e150451145998b7216642cb8595134d166631186270b7201e42cc89b28c8728c40b4462d89ca0cb230cc10f00ee000c833865a8bfb04cc13380d48aef15dc2c084ea8bf7081c05145b99352418c4d845b387ce121c271459187de028a2b6c62504f215ec2ee456b854e17ea1eac4ef07a914d626384cb0749120622584af07c2138a082c137008a1204082447f80062d1c078447b84d6111c262869301a104060808166888707940df4269959a2b042e48ad0831b09a40c6443f8732015221cc7190cd102560fd83dd012910862b084ed09f613aa202c51f09d50f661b2832c87a71d641cfc7190d210a2627e838084c313cc275405b80b622bc45080ed10f1016e02d891101c22822081c3bb071102ee19083a680b7039c06f8938805318a431180bb00520a2445840298176188c31484df061e0c3408180a70f3e016c0148045152d016e26f80bb00b613541d241038c4a188c3148a41054e120c3138a3f00220e7c130885d088e040a130c39f0c4a188c3148a41054e120c0998260873f016c314862309aa133418782fb025224ec07084671479040e099826b01aa0e7c08143cd86120bec127850304a5016e314862300b628f4311862905f6133418781291276127c070862514820a9c241813302061a241c6c64d0e16118202dc6250c4618a452082a7090604cc02d838d10ba09863628103165e1a44324875904c10e36311862905f6133457c830f025224ec31284db09aa030405f8a3700f20e34234842d0b6617b21c6caf90c4618a417d84cd061e04a449d80bf0182189c51f844700b6116c3128a41054e120c0998281071a28cc2b581030d1a2c44322908f0e0e10121c6c6230c520bec2668af9061e04a449d86251482189c51f861909b61354223826b018202fc51b8079085a164c2dc85b309d60e342b4856d082e271c27b83d8871b0a9c24185f90842173a02dc6230c520bec2668af9061e04a449d81130c4a290415384830c4e28fc30c84db00b628cc05980ad138e21742b68265088e03042fc8a370ea210b432185930e82173a02dc6250c4618a452082a7090604cc05d8627147e186426f830f061a15ac21f85f90ea21d543ac86430c8a192433b87130e0e1a44262840708720e3402d8383145a0f4c1e7879f142a029c29a80270022265c42e826901a9098615384830c3215a42fc425d89ee0cba0f8c2a70906070e09981048177189431186291482189c51f803d04ba217409a844704d6070c37981c30c4a188c3148a410c4e28fc05d89c70ada098457e41c38c4a188c3148a410c4e28fc05d89c70ada1b8c49d825d10ba09ac223803d0c320c2417d80bf00f2094c2c985cf0e82190c34581f1038622c20f8c135090610e20e1c6230c4e18a451f825d10ba09ac22386190c4a290405d89c70ada1b8c49d80bf00f20c2417d82530b26173c3a086430ea20a840588a3308f617e205dc6dd0c52189c18483030176070c24884ff0dea08ca0e1c0bb06120c0c0f881c3046607b627b82ba83871b7431486230176137c0e184db03da0dfc282817703e21b8c49d8627147e097442e826b088e04d43128a410c320c2417d856909e6094c2c985610b76173c2c3833d0e860c8451686450052128c1e6871508fd0a9639786ae83db07c400881ed054a13cc05d82bb839e055a0f8c0bb03861b7426f84db07020de4008850502ee07b42b481f0855b04d422141f18c46189c3148a3f04ba217422381350c320c2417d86b30b26094a0f6c6230c5202ec4cb86dd02ba189c51f825d10ba09ac223813506120c0c119814101aa19ec0e7864713421abc0f8818a8387097401982ac8177188c314830903da43044d0830304660504371893b04ba21743128a41016628cc23d80bb03861b420f6c17b0432188c31486e31276189c51f825d10ba09ac22381350c4a290430c830d06120bec2b4823105760a940f680bf00f2094c2c985610b9e1acc3a080110c8606d427685911162120c36141ed8c46189c3148a3f04d6111c09a861901a22b8456d8ae50cfa003c324814b0e8e1a5c2e7862d0b261ae40f68212854b188c31486e31276097442e86270c4a) (ReplayFast.packedGroup 6 0xfd238ac45909a91c4e0048aec8e1f2bb435f82128e1b0fec1fa470b84de094a383c22b0322192a380c3eb01491bfe117815a8097022c02546f786ae0ce2371cc490012389236ec41b083e389a36dc1890db3001c0a446d7846a05e236ac4190da30ea41a646cf857215c2366c1d902f11b162b185ff0be1185604580050c66185402546c184461ad61099071029909862b182608d6713dc19846af8f420fd234ac56321111a1e1b2802e8d0b168c1fc860708b617ca23dc13508f5162e14f858a8cfb187c35946738266425a2fec4410bf900a633e80288ad718742b5467184ea42e2334c26f12e5198e31390d08ba7187c2e945d18c3e1742306c61b0c19173e30f85ce8bef18742fb4099826e026206ac13501a9034609a80d081a704d406945f98c3a17e232bc7190d29000e36680028cab1b3436046538d9a19ca328c70f0d0d191638786708c7f1c3c32b46398e1e194a317c72f0d6918a63a9870c8c331c9439846178e4a1a1230ac7370ca9184e3a6871e8c0b1d3432846038e961c72262c71b098917ee38a84c48bc31c4c26242f18dae0bc22efc6d505e1000e31f80028bbb18bc001411f8262047a04bc137012d048609881208b87189c54445b9827e17ea2c8c13f0b21025609b8094816b09d405a45978c4a260a053c13f014d029609f80a4814704fc0514129827204a22adc6290ab5156631485588aaf18a42ab45718c4a1812297c6270bc1137e311861689ab189c2ef44918c4e1772095c139025510a631186148797188c30942e78c4a180a15bc2b705cd0f162fa85f087830bc426290bf0db10c3636782f086070bc436d86d884b7026c02b41c78796132c1e2410b8076186203cc0910c4e188c26d84cd021615c45e686690782042c26684df04b60f241c4845b038e01e426d842906060c345fb8639046a024431486270c4a188c84785b9050205ac2f684e70a5d0c365ce89eb17190c0e12d84cd0782137c1e4838908b6136c21485970db9096e1e0810b038e01e426d84cd0852024426a81e50c92110c0ba81bb046a0a040ce825b08b617a427584ef09da148c60b841717ee106c8478a5917322e0420083571419096e0ce84910c4a188c18683030bd60e1c273825b0b330e640eb4555866e094682b869880f30bec184825109b6133421486290c72155403c853913c9042e5ec84df099a16642e186d1079219141c281c70922024431486270c46136c266830d06120c0c17d842b0b7616fc273852f0216096c4b9839903ae06ea322c4cd09be16642e186d10792071c04886290c4e188c26d830905f610ac2dd85bf09ce14bc4b98c01160a198c20e85b88b87170c2ccc4df099a0c2417d85990792094c5d08c2315aa0ebc32245998dee136c26684290c520c2417d825116fa2e846118599048201e435789e48d170a040e081bc8cd3151429d8028838f071c5e6426983ca021a0e3c2690122189c31184db099a071c2b8c56520a9071e26d84cd085609a40e384cd09be15c41e486690712116c6008b0515aa1a2620e86fe8cd3188c31385bf099a137c1e4866318022c1420e86890b71071e0e38b7c8ae30c0c17d86c50b8609a61e087070712116c3458269181a2fc456083af13d509a61e08707070a1a2c2b886e309b6133421480910c52189c38583af157a2b4420d87010a7e28d4134866921851c2e1e087070712116c26684db08521c2c36ecbff0c7227822b8c1c70ae22df2345c1c70e561bdc2b8c3c10e0e0e1426d84cd0852071c04886290c4e188c5b68b790dba15c433484eb0ac62dd42e48a350a7228ea334c6690a8a1a2a395c6f716f91c1e26684df07920ea437b8571838e2db42b88b588dc72b541d786e28783071c26f84db099a0f045b186f70cc61c1a385c30905f6094c2cb470788520c2417d82530b2e2fa2371c4db099a10a431486271846303c2cc8597144a16e4511850d02d6262a344c16b0dc5165e2cb86270c461a22331c66315711c063118a27075e2b2237fc3af13c11bde048830905f6094c324c1e502f1191e0f581ba838f05742e181c702ba0bec184825109b6133421484d50606011c2348bd9037e07640de8ba117da2cdc61186470b3219241c3824101ce0b9c44646e9a0ae1aea2e1c0910c4e188c26d84cd06120bec12785c28ae32de45af86250c46136c266842916ce1b7419d86e90e9a1aec37d83f907ea116c2b88215050217bc5be457187f6189c312821903ea2dd42e4857114711bd684f81688de7088c0a345c38856170a330c6cd0cc1197e387865e8d87108c19d466989be136c19183788b3723dc03387928b2f189c311859720c201e22cbc5950b3627721e6c8fd00ce1e52187c5c90b410bb60e783a682df1c9439c409181220bb402e830d0a0a0bec0f581bf038e2dc2048c4db099a0f34281842905da017427486250c460c3c26a8c1b0bd6119c0488639099a137c176805d07920e1428184ff0d8605bc0b685970de619a41d7853f0cfa2f52379c3af17911b0e176805d03761bcc60f86c3124a01943ce46e38c52189c5118a250dc6262a344c689144d165e3138623144e28944ec8597182d1b0e034806f0f050f361e682ed0d86166437b46c385da017417d830d03d606fc36181c70de91bde02e82fb061a07ac26684df0792136c2148bd9075e16e22cccbd90b32308a36ec6dd16f1)))) (q (q (q (ReplayFast.packedGroup 6 0x274a4fec625055e0b9a4f9c9f3070927e625380910896112412e49f7861212bc12e8449012127ce27b86b3070e0cb422884a9090a0f8404849df870a0e241a4834d132f129c4cb49d789b607aa4e2c1cf057627144eb815a9087210c2fc49d3837a06ec0ab815b13a60aa44ef49ef8ac213524ebc2a913ad278e0de81bb13bf0b544ebc1ff00f1274e0ad827502ad273611489c9834605624e3c35d063527160e782bb04ea056a4ddc1931375270624680909377055c1588158855f0abc0de49b989ca05da4d9c3df078d26c61ab831a935f12d426f49ad833205c24b4c5c912d2145a4d4c4ff0f3526860df82ab037508260ee82090375267e25a84289337043c0668077213a19b24cbc44b0621265614681bc93270e5c1b08090931f14144c7499183760b4c1378988931f05d413781bf131b0b4c4c5c1bf0376262610282ab00f1261e0ca84ff0a6526168658170930707240dd4981827e04f40c9802c92ff04fc09c897a92fb25cc18f497b83ca01fa4bcc537082d25ce35e83f692e310744f0479d8dce4174468459b827e1e7409c8783109602fc2cd896f860e0be4129484b827e04e409e884b0ed6019c3e543e387c6080c24c496d86aa145419b89698dde1c824b2c5050691258600285dc92af033419d86530de12556257809092a70b5c2568128929f1b7c82b9053066e15240b2483b847e20ea4a5c0a7117f08040dd485d8b5e09ca406c44d09a91b56224842c898712f426084c3058a2032331c27d0cc519c60df81bb0556081c0eb462585720b9a311c1850a2e21740b344058a46101228cc49905ce14643cd85708b671164297455f86e214ca271c0d906e600ba26dc1bb05aa06f2266c05900aa081c05244898cb2353403b86d5019912060cd824b02ed00a60148488862300a42d943098052120217dc0290abd05860148160825700a433840918052138a03cc0290621011e20d833480532fdc60d8091005213ac2b28c17172a306c03c8281008e133417d8b71088604ac5648b2b1836024401484eb0aca0c2417d84db04a62be420f862480f32f8c60d8091005213ac31185e900f20e241dd82fb099a04ac2b2830909b6094c4a58ac9117e2caa4a5c41f15f122fe57c8625821e090c47b4623983601e4048862309b60d32311cbe30c4a306c31185ef00f20eec1d4845b037e07645648b2b117e2be24a4c45b0d25251e1c5894587520e124a1c281037d2506070889e924300dc57648d587320f52467c17b02b11c4625282d10e21136e014809109b61334457c8af09d51ec643780bf0f611ea643280c10f512296452892101be27f2430c86111aa039c467493f813600ba49ec17b0a2d1c9630986370a2e1c942d0493b830a059249cc1d901fd248e21182490201247645c896301821f7248dc23f0425245650380df1159213e01d884e9223196403a48dd8a1e0c6a468c00f0635230e83482128c6302a402a462783b206ea23cc10d03b2021a014caf909ce2fdc46180910c4e189431180290b7a08d423c8c1b0bd6116c8478b9488f3139c31286230c6100a65fb84db099a10b427388c3182e0c2417d847904a614e401448c38122189c3118419083e16ec60b48bf807628a245ac399070922ce00f8470916300b4291802e915f159421648a7832600ca450c2410c85224e007831e9103060c0b2487b8326055a12cc00f04b121e64db83f690d31af41fa485d94861c8a3f8c17b0fe121660e0814890ab0e2c18d48538e6e0e22428c5c90b39213e08780769093076c0b2484780762bb2422c7a1058e100442287d10639211620083f29087100c2f0482b9056030447d404b806e012a420c00f0291185601b8614907b41dc34c483b8c76059a41bc19302e91aae35582f0906b125c19b48338406156a417caaf1562138a414c64d066d20962e485128a630d3c2984821810e020440ec201014d20662e385a08daf076436b4817883e0fe2409c41b067520460ca87db02ee056413682db04a5203e5788aef062120362fc84030441202e20f83f4901308d40bb48078a561632402c24102cd200e12481669003090c10b47ff8252021a244c2b103fa0c42177c5f30bda122417747fd95222a3c18847fb963e2c6c18847f98482058a3fbc4010ae91fd612082128fe708242ad47f1843205623f7c2410fdb059c3f2c17b0fc91fae0ac858d02f6171c0b385a10fcf05bc35347e58f4a05623edc4ff0fb51f8e1ab8c5e8ebb107c3ae47df88360ce23edc19502e91f66115864a8faf116c1fb47d587d616e23e9c3f50fa30d3c20c834a8f9323940b847c586ea12fa3dfd0690add1eee2f985eb055e15c2177c2b50ae109ce139849084b30c6c177814884ab096417a82548f730a0483947b7830a059a3dac5f10ae20bcc26f47af845a16323d6c9c906351e9610c82128f3f0f8c2ad479b8ac613b42754797889e10b23afc2430e611d7612480cc8eaf0d94197475586be0d2236cc1810db11d0e27e87428ea7001c5764751849205a23a7c6fb0e9b3534066474b82de1a123a2c6af0e75195e32b86ca8e870d8c1a547418f420fd4576831506711ce622684908e6f116c1fc473589de13aa398c22304251cbe1a783fb065d1c361a7870d065d1cb604d80308e570d6419c4725846a05ec0bb471f86ba316a38ec19302a91c6e1968331069e0fec19c8719937a) (ReplayFast.packedGroup 6 0x352082c0d5020a101c00987ac8a530a5c06f81390f9a15ac49b451f89c20c2c29484988a33007c06a43cb8272188430f89330a4e24d218cc139052e037c09f87850f660c0427084d70616007c48c83190c4218744998519126d0c6614b813901be1ecc09f878501c6004c00186e5003e2464008821905321374097813b09c2135c178839f020a22941e5892706320c845de83810a3e1e6c20b43cb827604f445e429782760c0426b813d079622b42b882970af615e405e42c3803a07dc355429789ae0c0409d83cb115a0b9c2b88563027221c416187b309c20c2c45585f5093222a44ff8749052e0a5414188851112160c2758773110614345c74773860e0c2c0a781ad02da06fa3a4c13b027e1dcc0fd844704d6187c2b484cf025e0be41818749161527fe09d83cb115a135c180888f93fe0b9a2fbc5630be517d626b830105ce15c42b185f30ba3133c17c842109bd0f2e09c813b10e20b0c09f87730f66138414d83cb115630642fb8509111e17d42f7844704d61874267812f05f20c0c3a485d08bef17d41358447183217bc30e813b027e1dcc267812f09c20c2c17c8499115207ec18187490bee174658485d08bef1d6c2fa85f70b92305458ac5650be12c4608980d0961728d4584c59309bd2506270830b0ab5223e0f981fb110a1fcc45443cb8bea0f2c2d2c5ef18310f2e2fa84dd099e0c1c17c85a5079612442b185f08b4b17d409c813b10e21ecc2d285ab111e02fc2f88b02921b04fc09c877b03f6242a44ec13902762434070889c8f8304e409d89408f5704e409d813d0f5603843e047cd81be120c49b47b3827204ec09e87cd01be1eca293c4e10616149c24c46678cce177a4a0c941121d2c1609f813b06020c2c02a81d696030e6445a8387145e0bec19641d583aa024257ec3170dbe1b8482b89b7066e25241fb4af985c607ac28184de95e307f40eb4aef86920d341a784190d792b9674c810f1b6128a65608a2895c304d4098841d01912b6e34180f2896712cc0944ad584f215fc2974ad1840e029a566c03b00052b26204840f01212b061a583e106992af608780c695730e1c1ef8388956b0d941a549b1801226c2558c1e703be01e2144c4c909960d341448346955b0534551c68b04292a6e14081bc95330d841974a9789520e1a547c4fb0e6929f60f3809b00f228ae06b802c8caf0bcc1478a0d140d047e161828b0cae047a031c06309ae133c2334879866e21e437649e994561bea4b7c6fb0e06414c2cdc6551285018e2cd806307062fcc22d896f075204fc09d89e1083a015453b496f8b36018c01c83a917e6116c4b88ad68b37166c0318383145e29041a2459b80c60e0c5208a8b00722c5a031ca7b00c6300c2cd8ac4928705a4496c217105f07644a1459b905e04fc09d843f0b3520be1a2838507161374267813f0276138426b813d212224b44178aa7126225bc12c817b031200b4526496f89ae138426784dd105e0d3c1ae87c7149924c609f813b0382014a496c03b164d1f1e09f813d005d018e5f984dd099e0be422d8a7d0f8e10b44b7806309fe13f426f8af5083e0fe437d905710b624b436189d904922d72496c4e10616156c20f853f10af04e409e89e5125a02fc42b485b827204f44f48931017e216a031c063099e135c3cd84689427107c84747c794f62b3c01d8b308f0304e409e87c7018624921a2c3450b3700dc01d8a78868b29d401c8aa480c72fcc53e8a8f070a0e2c26e84cf08b610b403184fd14c20d1454b83631532284c543406394fa2a3c09f8139010213742678bf3085a116c3c08a9113c22a5c53b8a7500c6166a54bc039006e2a92320c64102c92a4620d841d15fd2a3e1c2838b027e04ec21f8a7b152129f61c2838b084213ec547873514fa2914548ca91159600ec5964a9189ae2fcc26e84cf09c2116c509882f00762c4a547c4d7099e15942344a89846602f2509c00114251e065458037156501b614080fe80d7107411f908e80c304fc09c806b00da01843c04a7d89c2135c39a83a694f704fc09c808094db29941ac8bee94d304fc09e802c94c304fc09c8a5d8776020252ccbaf029129265e1835703020962522c13f027204ec5228054948f04fc09d8052948b0e0c0404a41827e04ec02a4a3f847e2a8251ec23f16b928ee06886790da528e615385f892bb1efc10b48bd87f602f23f0c139027a22f405f87e08f2304fc09e895d103e00743c84a1787ca285a37fc27504da05da332c1cd0dfd10ce1b5834881a71e0c05f876a812f09ac22380d30cca025a217c433099210ba032c065059a048251bc26f03fe05ac0d94a3584d6173a3a0c6ef0e8128ce18a83f48c5b0e6431641d588a211241a541d383a6075403c46bd87ea1af418e4a2f87760e121f6c33d13ee0cb4246825c87c7080c1f183ed12c926e628190c4845f08bc03c4591883a0fd213bc17705b609b401442718b2209dc13889b902b1229e0e781bc8b2300b42c888a6945b42a403c4a2987020d2a513c3af1f39134e1f384d3074d28961148154944713dc8544a21837a06fc0e681c9143f078c03c4a1d9a3a27160e789c4943713c450cc4fb218927160dd81bd09b627124fec49313f9285e100807b014528561aa831a942710044be4a0d85c60b640df4a0b85b6432a504c2e3135d281e2f789ff8be6158c2b849d389ee)) (q (ReplayFast.packedGroup 6 0x10ec223886d10de21d42bf827310c6016c13184c281770c0426b82e70ac602ec2c184ea817704ec09e85770179025e05a806501da04ec09c80e7027a133c18084d705f2126c24e886f00b6137c21485b10b6a13ac2f885710b02160c05e4065827e04e4270830b00ca1dec04b83dd0ab6242a04bc0b50f56025c44e844704d6038409c813b00ca219c23b813f0ef604bc05d805b093a131415e80d10a32038c480801d0a3e22ea068c1390276019405d805b0a72242a05dc0b50f56025c44e844704d6038409c813b00ca219c23b84cf025e0c0426b82f901761c5c3a3875909be164c06885ce81c70af406a40bb816a025c44e81390276019443384770f56126c22f8907088e04e4267830109ae0be426f84290b2616d42d885f109d615c42b48581146a0df4482409781c204e403280b50276038c05d809709361274483827300b5038609c806502760c0427084d70616188430d861d1216016c48784990ba215c205dc13900ca04ec43380b50f5613741838441087611144828907120209cc02d80e1121a02ec07284d50a5e2b542d7857911c623bc3e082a104c60b2c33940e5827209cc09f877b0602135c09e852b11760074503802d14e502ee09c813f0ef604ec43384e109ae00f402280bb12050386270830b01c1038e09c813f0ef6138418583dd07b6242c48080e18a4a126204bc0b5027204ec032886708ee04bc38b85e1098a1d6484a8705057a02d409c813b00ca219c07284770f560c0426b809701a315a42b8856b0f81025e09c813f0ef604ec433830109ae28e448785710af215ec48288e304c60a7c28c810480cb019426b8301111e1694032c13b016a0384270830b00ca156c44d4065816a038409d8097110e04fc3b8849f0f56133c18084d705f2137c21480e30b26159444e844701f611d444f85710ad2034451a85b50b6e1cfc44b888b0c7a03140324097812e02d424f80e10f56133c09d830109ae0c2c17c84df0852164c2b280e3113a111c07d8475113e15c42b480d1146a16d457c85b70e7e225c02e888b0c7a031409040fb816a1eac223826b027e04ec070877107ba188424f812f0602135c38b87470b9e15a42b885f081c704ec07087ab0582222c05f8af481a304ec18084d708ea11cc44f88950aee15c204bc13f027602d407087710f5604e417582d1022a044416682c900b6221c44589410582226c44e83dd012e00742c2887c816b038c270830b03ee04f40718839031a2814223826b044204ec44c813f0f3204e44848307025e0c0426b830b03f60f74133891505ce15c42b180fd01a20a7c15180fb138626742388583002200744ba814f016a42ec0da40fd827a20e409f87990272242409d82d1022a044416682c900b6025c4d589cb0ba2004400e8a3712e9034608c83dd03f60f0417880fd08721ab404a810f01a104660fd811884cf07ec223826b054e099c08cc119022628ea133c2a709060f740fd844704d60f04088847a831b0884071813d107204ec44c813f0f3204e448484dd060e04bc18084d7057e0634133825f04c625d44e589c30a4e0b04501805b07ba129414b85710922198c48a859313f6120c2228710852f04f441c813b113204e4484812f0ad215fc2bd8a01122a11f422088428443038c270830b0c4207de2ad8a02831b038c16182bf031a04f441c813b113204fc3cc8139121204bc18084d705e208843568403052e25d400e85fd140207dc2b8891505d3120c2b5429781c60b0c15f818d027e1e64293829707ba280a161c139121204ec16882c900b60b044e542bf8276038c44c813912120c0426b829f054e270c2b68914852f04f441c813b113204fc3cc81391212137409782f104421ab4201829713f6198c0fb8a0108fa110458883c0852f1ab4222851883ef15a42bc8915090617e20c6c13f0f3207dc0fd89750a4e280a071c13f027204bc09d87b3052e037c14c878501c612ec26084bd088210ec2228447124e24ac48c8935031a09cc02d82bf05860c0c0fb81fb118e147c49942c389ba04e41338263118e23ac2bf8662857f137418381390ec61d6c3068593092215a42bc831884e7133c17c85a909bd063609c813b057e0b1447c82c100b5038e09c829701be04fc3c282990f6604bc09d80e3118e00740fb826704e6016c4a089330c420f7416182bf11f20b0449a850d08e2099c0fb801d027204ec180830b007a010c43080d503ae19ec0a082a503190b0e13382c284e71ecc133813f0272037c3c28299025e186c16282c281c704e414b80df027e1e143d9812f02760c0426b83cb01c60ba412f826b04c623e449a88eb0a4e24cc1ee82c100b609cc2c985af1256128430687610e2e1f342b6c57b0ae109ce09c813b01be0b0402d813f0f0a0f7414c84dd025e15b413987cd126e17bc2b48c210bf21d6430487168583133c17c85ab09bd038e14b80df027204ec07182c1057e0b1446f88f900b616162c28529899e0be4294458582d6133c183830109ae0c2c17c82e70ae217440d684df0b6e1a52294c4df162a10a2071c29701be04fc09c878509c20c2c07181fb0ab624ca18cc5f9126d038e14b80df02720c6447587b3027e1e1409783cb05321b4c33c82f10a320e7c18187090eb6038c18084d70a5215c42b48585124e11f40824319825e0a5c06f83cb05321b4c33c87b30632) (ReplayFast.packedGroup 6 0x20242e88dff103637246d78c41044613bc45a80071bf60ea4392c18906b21c922e8c5d1101220cc41a88390732376a41cc387070a116c1d4883912e236446c68c370446210e0c48359000e1c92369c32b069e1b4a41cc4ef107120d66e187631b0520ce4298da8902b13b4702463188c60242050c0a10c622182404c815013620cc04d87a3106a22c41c4813d01b22022419c387070a01541da80a902c222c427184f8902b20cc55985d11ba622d41cc881510c60e1c43084a90122118c6f6483390660e642e88dda90670e1c1c2845b09520ea44218833102a218c430885d0122118c7014863815202b421f802706552056205881490c302841f0802e90bb0e141c3845b0752210c3b18d8e90a71d8c6c048439036174441cc9711b0920d61c187bc90672c14523481b814a375a40ac373065520261de846c8eb70d5c200875a8f9b0d5c19b47c186aa20d408c47bd81361ece3b984ad01011eae20e833a8f4f070404480568f470e6427c456d883a15b23cfc8b509f11e6620e89e90b211e1623780788ef710041f6476192fe1d82292c3a90a491dce04d906501020b8617081288ee30e241c2845b071625f23b1c41d116a0e641d4856d070d1d860f28480824f049c2c841f7875207dc3d6475b863a1d6624b8749883a0ce22afc6990d3a415c2af43d193c20cec22d86e7070e41741c58118856701e43d3826b89ba10aa052c3d10ba202941594203853606740ba817704d6080a052c31309f213943a480ab014a0674158470189ca1cfc3a442b38ba20acc1e84647815e13321c8c46d01220ecc1c242b39be616146d8800f062613e410c82b305ea0c1413a827907221b9434f814d0382191a159c2b3014a08ca159c31309f2139415984ba8723003c449831d07160d3c1c883848d570e241c284a7090e11a22fcc3b908d9014e029870100b10ace272873f04660c14183827504f217e44ef42b186d600ca052c2b305621aac17f82b30562029402947498dfe08ca39fc2b1055206f2388c23f0e2117462c285d08e4b15540a5471184261ad435d81c120a627d40dd4709a11a0fd21e8c58507a11c1608480588dc31bc419c41d1820e074402946d586ae1eb2369c387070a116c1d483f9137a0cd235bcdeb08023792355c05907d6014a33ec2d300f111b61ca846c8ce706740bb466985e60bfc17e8253036a05da331c3891572255231ec079049606640bb4625937e238406088148c3b12b486e460d8c1a23a405f881a8c1b031406187bc84070cf410185f88bfb080405245f9867a0e463cf83908b4b052c461869a8af70b8c214420384060e42240c4e5037e06ec0ba81790336282c4c443d187a217446fe8e091b620c4c24084f88ae71a7c32a85b0890337cc00784810df241742d2857289030c4c1fb83f508b610641c382970af60e6c1b38417090115ce00784e511260c741c5834f070e0e1422d83b3108a1a74399814b0ae605ec2e3817510660e422e8cdfd1b6237cc2e88de88beb25cc18e45d1801e0fb46c745cf88060fda2dbc69d0d7e16c62d8814a8b6726d406545b182f62024109440787122ae435b84068b5f12ec1b5829b033a0ecc0ba8177106609ac1c845a9833a00ca1e8c3d10b0b37f42008e0887a337cc1e88d8e8b07118c1c343d19b7636c42c18dfd1c12003c18984e509f216141fa83f70832116c25d8387188a0e2c0c083d10b4b088c6e645858e0619542508dcc8b07363c6f4800f07da37f22c0c485091a0e1a2bdc4e509762bbc1a58ac107720d9c048839b070e058426645798492059c3f3830e8aef088c3fa451f88b60e1a1f9c51f07e515b622d89e08ad71bbc2afc7a10a530cec293c3a910a5149641a831c8a3f1be482e88928a33224c36f86e120ae26dc19d894907e5130e0c086d902ca13060e08626897b41bc35c906a89770dac1a544b39a9a032a250c2231235127611f8942891f20bc0b44481827a04ec05e447b837a11de26d8290880f139c203838688eb003c1f6446f83a22652236c39b012110ee0de81d100f21e9c26b843988d2016a219c9970711101e1cd87ba8807116c1c583868797003c20083ca87db10741e5c3f50df61be482b905d063e251c19d40e3826e038a072c44101c90e3e098871084e3064c138437d89ee0fb218cc35f13250c0e09a867c8097001402542eb806e2582168c1e313090b36568894a8597263c85142c989de157a161c1dd130506c62798415065d06be0d88305035d0b0625386d4857f13ec24042a789e2261a151c2db0cd10a8616e84b2853f14141a6429b89fa10ca14bc505069509ce13f85b284d7113442e426789261892110c4f7065907de1c58384831f00241ae831c831b05dc0bc8191031e287a097c4d9074d048615c848f05cd04661aa88d0820b11bc263846c81fb108c19c40fb89ca0e4c19680e787c20e12072c0d5080e1c1433b40e387ae01141c785e081c3172439240d186f200ba05dc50309d502d62f885ef0aca26ba04bc1a702ad016e02d8b2680cb106c450405b827204ec05a806501da039c09e87a3099e0be402d809709be16d42db886f10ca030c57a40978602135c5038c1880b70c0426b805b0ae2169426b83010ae214a202dc097027602d403280ed027e04e4073876d128221cc1ee81fb0c4204f43d1812f0ad202ec43b8475053617e43ac87170882))) (q (q (ReplayFast.packedGroup 6 0x15ae2b586a88da7060c439456d82f209bc0ba455f883a149e37787a10a4e1eaa0c5c06d0ada062c0368333102a04241cc86d30ad220243d18e531f2e10742af885d1922088c003814b03021d847b346d383160ccc084839900da1b367f484ed1fdd062e036818b0adb13c428cc4f71fd1062e0c5806d0a3213bc729806d09de15a4203c05d06663fcc1d7856d080d19de11f86768cf71d3435d453da0da1d72037c7ab019a01bc0b44519831615a43cf87a307520e1c22d89711cf1062e036818b09e213d427b8fea831701b4272818b07f61464112841d0ec616447938feb1f323b2437d881b021e353400380cd0a7a324a0c5c06d09ca1464112841d0ec6062c7938f991d92206c0878007192614f433bc0cd0cc341646a686ed0df614a229ec235047e19cc7b4451980da13b42798fe886a71b3403b42259caa13bc73d418b9fd61e8c369415f813600b2036c06d02be062c1c2838b06aa08941a9848389ea39fa1a9c40115f9062e0af835500da08941d483370dce1bb482e89b709ea062c73f42ad834628920c5c4010b9e0c5a0afc22509e239e4036c18b06aa1d2437689b702be107411284f506661a241fa845b08020ab47e08c11039e1ecc0dd81bd1f0a076403642ad89ea101c70642a586aa09663a486ed136e1b9c82e841d063607be1c58737070d062e0af822509ea13c40c5800903de0e2470287bd196907be1d483530f31062e11284f109ea0d4c1f6415f855a0024000841d044a050401e82590cc2194c24183550e921a24376845b136e0e241fa83a908020ff428c810f12ae032403b807304be07bc06a84710cf60f74152896d02be062a28cc4f51de1120e11284f509e20d4c1d7879886a7100482242ad844a13d427883af07da100420e87ab0cb625c4373803b08b64174775838706aa215212cc41d0de21c0c51986d6844b08941568e2e844b0ab41a9800f044a0e1c22d833304b2387401d80030e06218c1fb4353855a13b40078225070a0ea4199825906a600ec2ee9057066e0d5473c43539c3a0ab61128385075215b41c342258a7a0ccc12c85191c5e107419982590a7a14641c5803d10ea00ec0878f5108021d041f6879907ea2bf4399800907521bec37e835307123534341845b0192033407b80f304be0a6406a82ad0cee120c48987f7041e089243ac33304b214f428c8e9890e708fc0b345198a32003c1c58e1d0076000c372886311251466007838b083a1464200841d10363bc23acc75911a121a6434889290e3092c0bc45f58cb235342fa48618192033412f80d4903700ec3cec0030ee31bc438185288daf149c19a45f580ee1b5c0664557846a033229ec4ed0666096429e85f509da0ccc12c853d072a155c02e83131c5e1074344845b07120f2426484af096a0de4507853914211a2620e89db0e9114f61c5853d06aa003c34483a91cf2107432d803b1dd11a261c4845b0d1239e229ec8d10dbe415c1d7833684b3042440a853d0ee213b43ce838904b21ef4438425989da0e2c46886df20ae1d2473c886111a21b7c82981831102130412c479d89da0e2c1d4881b0f3a21c61ab886786aa32d240dc3a90716206c3ce48619c76210e4bf87b290370ef41a7893f0f8e036423647b389ca079432480931322110a3b8c53d001e04241c588090ee215543d988d10dbe415c3a48e7e8f670d5c65d477187160ea43b883570f3b1e7419b4771801e321c65d84010446224c372869f8d3e1954556455588021dc229ec109071620542aa84ed0a7a1ecc638800906361b7c82b87491c5d1ece1ab835518dd14f604d853d0f660e2229ec4ed0bea0e0c1de83a901360e6c19b86f114863d545a58f4d08da0364016865702f604a44b6897b0a7a059478345f586aa3d322aac10907162024638835700120c6c36f90570e920cdc42983a90ee1042640a8047021213cc7f084ed1e8e003c2aa85f48e4b05d40bc826f036917d60078385075232bc1ab83370dce049483790330312206a2aac3850752026c12d8055038202a449f802d069e05ec2aa81488213011c40a8809021232bc7a3830920720e141d48fb50446210c819430989de3f82084c31309f20e141d48f47001e32bc1ab83370dce1bb4092906f20d21e9c08488670ec23dfa084c7611eb5011e1c283a9070e116c2fa84f310e217d440a838509da0ea41c380470212003c1c283a9070e116c4b8830906ae0cdc373812520de39e43d386db1c7607040f281ba861325c4629410988b62182023c385076a0ea41c384a9148a116c27384e50136096c02a81c1015e02a408480b102c224fc0168469069e0c2422a817b03ea17942f18443037e16ec0ec886110821a6482b9053008e05947c345f590120e1c22d8385075221844b88c530bea13bc73f8007070a0ea41c3845b12e2391473c82230e4917d62fa838708b60e141d4887192e2394a433c223155921864b88e2e90bb3c942778f4c8f4f060436c87a7004917d61c3845b070a0ea442e800f12e221842fa8863880239fa430c38708b60e141d4897106ae314a42ec97110a60fdc37d9057066e0d5c6384853880238c241cc02f005a0d3c0bd8258903700943d386da902b37a42e8cdfd0ba213cc6ed85d11b62206c1c5881506aa046436f90570e92363a41ac6fb211e3534419c0e90199206e1c3838508b60ea44b88d8e8ba3) (ReplayFast.packedGroup 6 0x13bc81a474d89da13cc7ef47419dd213b477847118e220f2c7da471980723ada388c7110e82003c1e58761001e2bb401c80371b3a210c3a647118e321d0400783cb008e1d8468088470796011c66988430e22348a3a0c00f07961e8c3a088150916000c01c80371b3a101c43a48799b3a21d64218ea48e830f2c3a0903890a72bb42ba474187961d023d1c3cb008e359a1e8cce109ee339a1e5c3cb07a239123bdc4f71d8d1cde3d18f1487971cdc1e583d10ef61e8e27b8f968ef70f4478a47378e6e002c44783d11d751cde1e88719808e34e2330c18314b222021e5c3d11c8a0f441e5800d0cc213b43bd8fc08cc300347de83550e921bc400180391d750f2e20e804719f6198469b84f109da34341e58d3a8cc3011c1aa87490dda1bbc4db86611a1a13d469d86fd88021642330c047001e101c39b8d1d1086332a292c749137a16421e8c7a307a213c427786610a4a0034792466187a213bc27887a31112198470980391c4a13b427888530fad198643e889910e9155e20e84010e321d221e8c6fd09ee13d41e88557113219840238ce719da33c41aa840115fa0e2c1c3838508b60ea443c45578dfa13dc1e880470aae33bc330c00d1ca5155e27b84e5083a226c00680051ece3b1c64888430cc2064c6ed8177021e155a44dc4f709ea011c6a48d731a4e10044218799075e335a37ec3d10f46226c44e87a31d3238bc002841d1eaa19845a58f0718e2210c6d88ae50aae000427384e502f205dc0ec81dd03c6066403c899505720a342f8845b07f21bec37e86590d0601c401f80f291371e8c292c0471a290f46292889b09ee227c1e888a19132394a1e8c8a100720f42450c87d1ca5227e0238cfd19ce107444c881b1a3e210c666489b8f46222444d889d913238ba44dc87510fa38ba43ac039006e21d2444c04719ee338420e88991036222244cc55f112f08fc44ac6a90d7e250a43ace8b10863652292c7a310ea22541aa8259112e13d42928e7e912f0d5470981f7807207dc4144895912a13d444b840107da39e244bce7b111e3baa44ace2d1d2e223e01c887c911700e4001488780721f5a43ac7a310ea0d5412c8886911333244218d0a910f0d540238ce109ea33c4292c5550802149242ac855070d21d602388751ade10041f68cec910b100c0b945198a3221723ebc9d100060e2c38187d7070d21d627a84ed1a251e8e3d1800f0016011c43a84ef1a9121d63d1800f0016011c43a88850abe33ba442c0470d7e1aa434e84e519de35b46b986d3044641ac693888384260a0411a81bd02ee070443bc17b0de521d602384f31a911e8e3d1804710ee0c4c27988830d521afc3b08875080e250c11f822490eb1d8443a4877808e21dc441c55f15da00e467748778d521afc3b08877080e220c4a1823f1cfd220e2768883007221f473c488389da011c6b6487790ee21d643a803910fa39fa43ac04710ea33c420e881a90ef13b443b803910fa39e471d803910fa210c6c787371ca521f620e879c90ef011c43b887d19ce347c20e88431036333243ec04706a61cdc663884319c521de2768d6c90eb34a44218cd88f6700e457647a38f4613cc3d947a38f4613b43d9ce1d0abe1d8477847a39c3a011c20e855f0f3a3ba4203835319fa0f465898ea1006e1ecc6cc4353883a0d541e889490d110426250907d0da5011e02384ef116a0e641c384a909e613dc084805d06660d4c1e4465181ee194435f410986661e8c08448738f7a0e2240ac3550dde0b1c404c337128e2852399c4230486255a38ec39501420e1236fc3890ba307641d4810a855b08fc840422f8ba200ec08783a90c66152c1c486830382116c0de828101ed07461d7811983b6042a07fc4230199011e0238fe1008e04640e788a70376136c14081d9015e210c7da8e7101fe3df20aac1cf148e0ab404d810783a22ac2057c0af00a607aa057c1cf040207fc84880af02a9014e0e78a47058608bc02980af020e05540c88078845f0ab4117871c8903180c28b41198e66003c0a08119008e0ccc27c84810dbe20544218fb51ce21c447be46df801e011c4394481801e050402383331f6e39cc240881502122024421838b19623dfc4d88181047e41dc36f448197f23b9473983af021607640ed84811efd21ce77188471f6a1d8611185748e9b3adc70c8ea50e23088c388411989ea0464399c0471e8d174601d87608233011c7f084f50666174402e81090716210c3a68119058e003c02384071ef917463a684f5008e0ccc2e88fe1008e003c1aa87331dc5218e27384e50bae16ea3fbc23f0f3f060441e814a8ec3152c260810a8e9b011c3a0c4ed20651cde1aa873380762b343d686f10716251419b45758d3a1afc556448b86aa1bc4372839b866e251c08c435387320d4a02cc39b070e122c02c43c588b60f142ba46d795da101e0c1869d0d520524260888080db13942db404780da011c27b84071ca601b42af86bf09ee073c4538a470502376c7cb87b3042e08fc7b34407808e13dc0368e5309ee13d40368406831708fc10b40478666062c45a8399070e011c254805d07920d4e1f083e5065602c421f418b831601b4729806d0666157c1a988151f2e1aa45da8f250da61ecc7b3435380da3e5c0368f2500da3b1c01d841d021e157c35484e50da60ebc3d589571ece1bac11a909d06a5)) (q (ReplayFast.packedGroup 6 0x178c70541118226044422d80ed070e20041c5831b06b60e3c1e085530a99047648a8da08237033c0644071827a0c0409d8307151101b603680711156100449689191d2501c6038806d125a023648c8edc80e301b4496840107fa0ffc4048edd00762bb42038633213a177408784e51f562f745ef8be11eea15d4165821b043e0764085807109120ec41d5823d041e17841e0847f212a02340e1406d925a01b42728e991696277c78a83a90f0a042c08d8f0680db24b40368309124e23bc4818003006e047420383130a1213e47548b27164a2ca468280271de6107c1864309924e23bc08e87610e81046e0ec82ca80db24b408d850900da04762728b9313be3aec1d4810b03b2076c1658f5e82371004184874080db0ffc1fe892d0626139427c89330c8e104c5938ea9164a2ca44ef82cb075207642308ef3004e341401b863315da4274036807700ea086c10f811d0236023c04683c088c30ffc1fe841f04860c3432282c70f4203341fc811d08b60e1c1c5831b06b617843148460861b090c34e86bf0e7601b440085a30436087c140860b037a0a2c0e0909b0292061c186493388020c24774492d808e24cc4968ffd126e011c49a8fa0928323bc2034935808e3ccc4568934926f011c7d08401126b011c6f48f33201a210c2768f6d0c8e4022496c047125a3ff2499c047001e3cca496c0471e663e842098ed2915b23bc3b04309915a104c184463d83c618f2495c6a902cd249e01d810f0ade274430b838b070e0e1422d83a901ee246e417810a92332b3448146d188321b4403b491589ca2402050c3df014117e604d8054872317e423284630721244e01d86d68407080c25d490f80761eb2486c03b1b89242630b80f682ab055425b490783b21222482c3a900ed1a360dd82810d191d1620f82430e8a0c3a481c4e50fa517e61c485f9070d10962128369069502ae055802c8b9f0b1c3d084db8b9e0c7a057c1cf09b602bc0dd4901877629844ef45d18ba20b2a029c1cf09b6014a3e9c7030dca1f4c18e455989ca12ec14d841907520fd437d86591a9a01cc06480890ab123e601d87d691df0b1c3d088938b9e224a475c23f211523a61c4838307091dee32287a10ef5218e07583f88fa306640194785847e1394318c03b021e10ee57685dd0d7e24b42444027859607740f184e513be13b42738027070e17e421285d710c617044cf824b0f09104e007803b01e6043c11787d70bba18cc07c821907f6353434180bd019e032406383f1041e03da02cc4e50fa1009e1c1838507660ee40ea88e90596078c0ee8059004d075627281d480b30e141dc83b308b6106421283f901220584381841308c60164266869f036e086421d80d70179178e2f186308c8f060c11f86d30d421a9c837906910821a2c10b42df8b820b7c4cf4383870625944cb829e8afb10941a541d58b020752013c4e506960e141dc83b3070e139c32383911452058423180550852009c2dd857d0179191e272834b06d2191c2f147d18f5a1f440b945e389a2175c43184690bc607d2474ca2f07762594219829e902b237c7634047902a011c7d544b78136419403f81bf096e238e16b812891c334cc640872d1b8d227e14781be84b70e2c12d485d90ba3f5a40ac89f008e205442ec4f71e7d205640a80471fad146642e84f10a31227e44f80471ccd237e2798ef08d9b1b3427984ef2089227e023901711be011c44f8f75094208fc35d905720a61eac2a48168913f237c20e80471dba1394441865f0c8a227c01d810f019a08d40bc81d9075e01da46fc0471dba011c404841d118e205402388df1eee13cc7b148df808e229420e84e50076043c46f81bf02f20a0411a867b042d237e0ec83af214e1eaa441c22309ca1a7435f888320d5156606788b0841308242ac48c7847e1b4c2cd88950d4e1c0c322906911870fe445ec0cd01da085a455cf3f09ea409a44ec3550e91205644e800f102a22aa241c4831c5d205602388151e7d22ee77884f51d3122b645684f109ea4112456cf5109da3d3244ec89d1157011c80b48a99cf213b473f489d913a0d540238edd1cce1e8c326803b114b3dd444fc8431be519363268748913b205402388090802399c2c887a10ec23cfa40ac04709e213d480f902706aa10042928e669013407c27690268f47107411f859b112a1c0c3228aed0ef70fe407580cc8e331dec74c46df9ae600e4778459b9486166a1e5cf2509e63d42023c6df0796011c38c87a28dbf0f2c023889d09ee20247c940f3821e15bc23f8617050203cc0df845b0dbd011e1e58047113a13dc7f040ff821e03fa023c7a3101200dc023800d102a1afc35483cb1112250c11f8e70808f1e8c40480390796227c02383cb1d2920263d1800d114a000c40448a58796227444fc4f12065227602383cb1e8d226e01d8d00911f40e427a8f4690130d5437886e510110c267de84ed1f81011e1e583091c82226c447804700160c241e58e19007239cc27980030916393a447c88f1137011c005830907961d843d98e18911f0f2c1848e7309da39ba023c3090796011c675430987960c247da48899efa210c6fe4879896e04a2388caed0ec10c26444830902121e8c0058223079615d45768039006e21e2184c71107960c24277903286130c247ef488987961c4443ad03909e63f823a6c74d1fc6) (q (ReplayFast.packedGroup 6 0x30647aa89c51aed1a1601d8e0c8ca3140400187d30802413a31ec0270a0213ac2b28ef48ae7088c2b9462f95ea2714677443985f2135c1808291087118a641e81488bc713040a445bb847e090c7c0422f8a0a003c01d810f0c661774315822f0d0641bc0bd8841038206ec0de81d9050216ea2f0c8630eb9126e01d810f093615ba287c00f145e0eec1c5838908b60fe484786fb0df20a0431b906f20ba06f42d088d10382143c0a445df920205546c845d59cd2158c73645d1910a1eb22ddc10b129203da2d7c03b021e24242b742df85be16ea0aac03b02a916265bb89c51a5516166998b87138915d637d870320a619540b387f10fe9156600687b28a9b13a411887ea893b25bc1fa41879736061a24dd0590199125623381b700b5120e20f8709100110d64c0843488ff15842ea858c886729841dd8433145d07166cb81c51d7d11f60e7853688c305ec82f4437883e1aba090c58d0242162221ac9bb106e064c43d817702b207f416d86ff00f109de3ed819502b209dc0ab4427919e059a209c6ff00510fc600683b085b30b6426f43d7938a073c52343c192fe0794165435b885a0d1a184c58f0b0e09e440641c583b61d420c3c9c51a79045e40c858c822b08fc34840598a024312013c047004e398402c80271c8903a60c180e280b3009c70e805907e2009c08a80e91c5d04561f880590802045448a80271b1e00ec0578cef001a1f5a08ac0271ccd023e09e84d7060204ec18384dd082e2a2202cc0270906399c48a800f1b1e00ec42980270906003c4548e67122a363c4898e3b15ea0b2c0ec84e513be0ecc1dc83a907e20c4c0a0850909f22bcc57b811505020a14741830908b6118c0488435004e120c10d821f0076399c00788a907e218cc3eb808f00b242741ff818700ee01d4178811707ae1c5a08ac0270906003c73389151b1e00ec1ad80270906003c4548e67122a363c4898e3b15ea0b2c0ec84e513be0ea41f88af315ee05dc0bd808f8436087c01d800f0c5618cc3eb906f213a0ffc1fe884100ee01d408a811703e6177c1e0862f011e07121f8c0271ce10f4e83786da831f0a0410b40e9801e03a2013c027031d0ec601c83ab95da225a0aacaed1129023611f870e80a7073c34688a6804f02340138f470756009c771805302aa01743c2800d015e359a1d5c0271f690e3e1ae87ac86b708d44ae405380a6009c44482e980763b8a029c18f011a009c1ad838f001a00240298f051ee2348c48a80ae80a715a4046802706260ba442183ab00a6334a1d5c05d004e014c6b342e989ca3cec1748c6c871f009c7be818f004e22241c786330d06177401384e51dc6043c1178151037a06ec14081d901ee042c22d83a90712405a1c7c08d004e13945a28f3b13be0b2c1d481d902163a521adc027011a223a174c5af09f1096e35f84a0845f05dc0ba8235120d0236013808d1f69038e31d8848811b038c04641f1877e0edc04840f3884e0efc1a640e3831e009c5fa901702aa003c01d8633213a15bc30b9059021e1394117892701e608641fd80f908fa02f4067813d0192031c4ef8419086e083c1d4834b01ee01cc1a7849b01c6243a0c7c047004e40120aad017122a37f2046c0271dc501b63288216804f009c036808d001a00246af8ca5031e05546f9418f80ba3eac0e788a700a606ec14089391ee90236013806d1dba3eac0a080471ffa22ac20084e5011a240c32a88a5112e08fc001884501de085a046c027028201b44558401008e02347fe406d80da00340c7891503e202bc66b41f180da0034004818f04b6100448a84f109ca02bc6828d391ada2a54619810f0e8a277c6ba83b30772109486e81d5012235dc2318387092a124c436892903e20f4c174425b922a13d40578d72831f01b4004800d008e355464d818f02aa37a20c7c05d008e3e840e788a700a606ec14089391ed901b60c7825b00da24546d080af110e335a12dc06d031e240c48a8919000600dc0578d04831f01b448a84f509ca10042c28c111f823bc401d8aed0d5223ac4ef85d11f0901b602384f5201a01b46f484f120123b4c7d0840110863db411f87d7112a00e41638d55031e0c7c0e7825b193501b602384f5201a100447c8ed2804f24b4013800f00da3cfa08ec1dd0c7901b648a800f1b620c4c000800f00120034036856908023a6427c8c71021e1562036c8bb021e13945a58f151a2a31c44ef83a900da044678388eb03b6427a036c2cb03ba078c7aa839108de0da406c87d100f1009e496806d004e04446d688ab0802240c32a8a431e1e210c24e8f02822324b403680271f562294323880901d3100448182230d3d009e01389151b61009e088890311de24546e689150ec238242768e050c8e36ec08e8ac50626000c01c80e919ae009c705430d833228aa088c91502223732184c387059613944ef83b309ce17cc3628a09004e0e9a089c6070a99044648a858509da38143238dbb023a2b1418981110072335c0138e0b083e090c3bd80e98486107c27386bf0e762004706828101d21d3c3424111922a2b142c284ed1c0a191c6dd82cb03b2047427289df07720ecc1d48ac3158e0ffc1fe83fb00062bb42ee86e50e521afc2ba8d4d1c1a086410d821f02260fc408880cd0192083c067847f01f202f2089c915158a16141fd805902e60e2c20c841f070e) (ReplayFast.packedGroup 6 0x35f40f2844304862684140829105a60b5c84780eb11ed110620e88690f3214941c583a906ae1102362c41d004e196c093880d02e60ea4200845b071240bc05d90308c7b18c401386c50c7a00343cb87d10ec2225c7858b7b0e9d1d865cf87611e351f4637787a10e920c542c8463d8c7a18c23cbce351606271467a4761938a34fa3a7c9c51a591b16318800f0c7b18f4741468d8dca1c0c449463d9f8a1e8c7c44631823240422facd3b1e2e2e5c4e24441870a11022c4c5891e11178e006888a820f026c08384b68bc334c44e28f0c8bbf13fc40840bb8ac202ea298c6490126282c385448f8486284a244c243083e126a220c3f50e062b340018039195637e46b181e520c9046605781190a0a1104244850109fa123c75d449f801a221a247ce451e2a3ef47e18f5f001e060c12481670d5210ee21d8aec891314142808ebb1c8a009c7e18b931ebe092420f89c51a72003401c87d707f610042a68fc0888302bc7d54119815e122405784411f86391475d8b93083e3eac48089df1b9a0ea4087803b023217742fa8f5e8913003c00680271a723c545c989c4888302bc01390c51f890d6e4da83f4845f07040bfc68d037905560bd8530815f02bc0bf815509fa08bc1ad864720650d6e0aa80af0a0a3df2117c0af02fe05542828ee30c7a16ec0138f7d112a15642444155891e0d6c007817f045e08fc05781550881123e1ad822f0c7a02bc0bf8ee70c8e1754770817b0302317414d84bb056212bc3cb435b804e02bc1ad800d09132fcc7a389c51acd0d6e0578ee3045e05fc11f8f4706b600ec220d017120237f2117c63d015e05fc2208489001e08bc2dd8f71120218c46db422f891205fc22080af078237f41179016891302bc7be80af0fa23d1a220c0af1dc50e3610c817b20f50d6e013874f0add05fe0578e7081c3123c83940af81c202bc007835b09fa122412085d5030205fc2ef841f112e19143d08aed0eba032c1fc83f50876127c22080d507fe0e3433a45df8baa060c73c45d5801e17548398281037a06fc0e081d910822ebc3fc45d58d761ae4829906f0bc61fe2244c63d01c202bc1ad84fd0ec2191c823434386861d4221dc41f0ba90b9617284de86b702bc00780e106b610ec20f8489101a225c2eac6450f421782244cef5004e0d6c05780e10876143c3f2443b8482003c21d848902aa009c27585d51202177c8618d928877009c2448e1f2186388a1adc0af001e038431e8027087608fc362848902aa0d6c48087f08d8b18f4057802709121f6a21dc02709123a148618e88815f0384057863d1c5e08fc44b86450f423d4c20f875d07f23a64076907313e21aec31b83438a8e168a070c0e1015e18f4362834309fa3c1c7c3841f0486003c754849b0875143e20f84010e121d7a21dcdbb083e090c7c1850f1ee90d0e36280e1015e18f40138f07001e1fac121841f068610ec40490c31032126c6e04819804e0384362863d015e3c1c00787eb0486107c1a1843b1012430c75748099d56126c6de443b92023dec480802708751fae01384891f16430c7c646c581c238ea244c00f0802088c34f87d281c314143628489001e03843f583c11012090c20f849b1c1a090c20f849b0782009c28284eb0ac63822406c41f048615bc0b9905920d20334076880090131414070863d0782141401387f1045e0d6e1ad90308fe3383c8618e108fd73bd4282848901c2009c3f2c4eb0ac63bc23edcef721863bea244c0af1eaa18f40578e990a0a009c18984eb0ac60f0404782cb03b23d4c121841f1b623d44572803b0802122437d83f48d8b3a0c28286c501c2009c28284eb0ac639fa3b0c63d1d011b160578e2e8ae7090c20f866a8877430c7bb435ba18640b21a1c00f08021b143af40e1801e10042b987d2815f18f407080af08760d6c44b87a10c8a08fc2828255004e1d8420f85750eba0fe422d8389067e0d0c1dd89cf0fd60c540758aec8ec3009c60a89c51de615646ba435b804e0384057850516de2714693800d087618f47c3841f04860c4c754849b1f120d6c6dd443b81c202bc2828e3b0c7a3a04120802706262bd43b08e83138a0d6e1dd8a2f0712121c23283a709b20f9c1ad43f18c76422a057c0e1120218f43ed87e5047e1fac05783f1021e00ec21d800d1aea1d74322889687e30fc466b47eb847e009c6d088eb03b61a9c4f890690502084c453821902b205ec682800d006e20ea3f2c7db0c7a038448087d11f0e36ec75480af0486107c693800d09351f6e31e80e10fb6240474082410ec338746c780af0ec11f6e71d87d18c7a009c1898435058620443d682cb03c61ece3328a2c8f5b133c26e842d14511e16120908a81c318f40138e6701c214147ba823f2052107c2ba83fb0802153481340e19cce18f4013902917be107c4e28d5f001a03847ba889715da00e476e40e1804e2f7c4e28d5f205210d41e08811205632946f9901f0d2a0d7417580e1204d1dee08784888ec333bc00681548e9f41a43f2883a8aeb107c1fa823f0ae91ca60bd8717819e0ac231ec0270a0213ac2b2863d2079194611186508d0b00e401d8cd281ef043c07b46518ea6152c35f8aa28c7b140431e87171202009c28084eb0ac215943428651001a003c3484717804e1404275856520551bfe22383028d8b19543e946af9ea230444e28d728d23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe246338d0d090e0e5423285a901b2024208dc1170b221bec82b889d063a003401382770a4e26e423a811b0c16178208dc1170b221be482e86fb20ae0c7401382770a4e26e423a85df023603f43518317128e3d0a08dc0270bbe164437d9057113a3534004841d069e182c63981f90b52043c08d431d822e157429384750b221be4381905d063a0d5c241852508ea009c2f185848907045c2c88703004e09dc4dc8acd024e178c24181f90bbe42a46058d71196e041c70341f99e9e31cc0fc8db28b0b161478745e19e9e302c4e28d708a9315242fa455d86aa157444e45499a6e11f4789452788ea045c2f085270a9a003408b85910df6414c0138799030e152477e8b57143915262a48750830f061c78c454d8b221bec82b889d04ee009c50c8fbc8a4f178429281170b221be482e831d06ae0d3c37d90530e06178c566854d0a4d18d679e87091ee5178623a81170b221c0c2f186fb20ae22743d080270bc2182c318c8970b11182e3cc85910df618dc20e82430f2d178613b80271432225c7c1452587da045a23ac525022e003c2c886fb0df21c0c82b905d159a178c44e831d069e0d5c23a83ed1f5213fc5c98dc711c23204699864904de041a23ac117001e164437c905d063a0d5c38180030bc62b3401382770a4a26e423a85e10907164437d8d4d083a120a2f0cdf71ac20c7c65445cf801e227437784068a4b149408b800f0b221bec37c870320a6417456685e3063a0d3c1ab852707da15367ac824902ce05ec47045278a4e0fb47d745278b221bec82b889d04ee009c50c83ed1f5114960078117083a0fd409386fb1a9a1494241c483048620ca292c525022e003c3d183ed1ef1149608b841d07ea1bec82b889d001e09dc0138a1907da143e3d18f72822f046408b8fa0863f079425b41d38b1e161c10c85c7042605b633f85a0822f0c7c13b8119004e045c006800f02da26e42a681d30802149c08c85ce83a7090c20f848307ea0a0437d8703037e110c6a6865503c60334109810f04322acc6d581d3199d05b67808b5d138a348208bc31f022e143c13b8119004e17841fd84011eda153420f824309361494861856309fe3ccc85482310a6e05642c6816d09aa06fc26e828f1311149679a8bcf0d6e0b0c29284428bc33db42a6841f0486120c24d8281037e110c0ee81e315661ecc6d5454d97a63cdc85482c31442149614787b28a1f09dc08c8027218a140c7b641178c160fec2a685250a12046401382770a1e430c28385630bc2107c121849b1bd2079422181bb0502070440086b50d76086431b81168c17153429285090232009c13b850f2186141c305841f0486120c24d8281088637a2305c54d0bc30464807450f8a9a149418f81190a1e10047b79013083e090c24d8fff0d6e079422181bb05020704400848f0d761afc35c845b0c6e0b1c83783870b4221041c588dc8a9b009c13b90c50a06046418f8f6c8a4b0c7c13b8119004e14942f0850f08024032287c31f0232143c2a645e1804e046413b90c30bc213fc80445e182323db2287c1190a1e088c34f868d200115367b79013083e090c241849b0502110c6f54525943243142818f6a863f0c7c007800d0232009c6aa83d71e65109e124854c863f04647d0802702320c7c20084270a4a00e432385270b9f355423e8f328a4f3cd45e789c51aad14961d58fa0888310ec44b4427804e046413b8441084e3e9421d860a8883149444b843b201d109e50c8f9e863f110401c8119004e0c7c2138bbf1a9e271479684070c8e1b12213c0270b9e0c7c22080390232250444b8b830bc10c7e293831f0232182a18fc119058e1e8418f838b084d182e44b873b0d523e9420f85d584920d0a293c2770232009c292ca1920111106001870313a20e2c08c83f708b60e1c7fe442787ea0fdc20f845b070e400213bc44104ee388a0f4c1e907ea1bec38190530caa109c3fa427788823b0422085271d3a18c420e80270baa00243e886a90d7e1cec3848eaf04ee0d5444e85570a4a1bb477c83fd20b202ec77d82430b42200406582130b9a0a5431a80d484ef3bbc27f82768bab11042938e9d0c621754757860b06aa227434486e708b6417442a8ede8c1711040138eef09fe177c13b84210eb63be22eac4410c62107411f88950dde1e843d583f90752116c1c48ede8a4f11042ea8eaf0c62009c3a7840107fa3be405d852706aa1d64344838b08b60e1c76f45279df6107476f852704861afc39d88010426168c2d082950436182c2e9804d809a0a2a2eac631083a110411f87611dde175427d8efb112a166c377873d0f561e5e2a285a28ec30d540c181008bab110401384eb0e9e100477c85611df618c411f841d004e22542cd85d50dde1cf40bd87490b420d3c2e385328e9f003c318844107da3b7a13bc43514e609da384c23f0fd9109e10c820f084d07a620d870920e5074e0ac815b0322074a09ac24d03d205e2098c131026a031a362c11911de3e722adcead1dda177c74d42d185a201e2106c533041a156a348c401115909de13b8435197118f620d83f4893b106c120849c88833a0c220800f001a009c34844418c6218f47e28441004e1b1401c86908883050420e8119004e1b1422084010076413c05d842f0e9e38340f28443134206ec25b829105a6072c17a88e505a11d3e01c803b19ba) (ReplayFast.packedGroup 6 0xd5444e856302b21634373817b0b8e1202083c187020e02a4075811b08020fec08b8277004e067427f879b0bbe3c5a0cec41d1e1e3ebc7ac8fad084e1a520c3c107015203ac08d840104ee04640138187001a00240ce81f90bea3c54118866f190d07e622985f4833b0034013827708020fec0ce85f4830f02a4075811b0802045c20e8027030e0a943ce80390a91061e05480eb02360fec08b841d04ee009c3ce8039030e06763cd856303f23c520c3c401030d041e08380a91f55041e13b811b080202a407583fb022e041c18a87d10e42062e0c5800d004e159450c85491e2a08c42c681590b8e24f20c5c00d030f009c2fa4107804e09dc50c80a901d6046c2008117083a1e7401d8039020e116c1c3838907160ea43d586e720ba28542a44107804e09dc50c8474815303ac08d8117033a041c05481870316100c13b418b823603ac08380a9030e009c13b8117080206741fd818b001a002418a868908b60e1c11d84e90d5e3d4c854853704620adc2c68715017908ee27585631eae10d4660418b823603ac08380a9030e045c0ce841d0f3a00ec01c825906aa0c7a0c3c027022e10040ce818703161f4435486bf1e861c247bc418b830e045c20e80270a1e3d0c7bc902d06aa08c40ac823f02f604020c3c027022e061c00687d10c61061e20e879d00721e8c2c440a9820e045c08d819d01d60ff4200841d04ee009c2b289b909d602a40c38009062a1f4434487490d7e1bb482c823b0315061e08b81870a1e0d5444e864d0dda03bc834818b842e08fc7ba4187883a009c1fc86890df61c0c1aa90530caa18d2054c02704ee159427589b9020e045c08d819d01d60ff41ff840107f6107408c8313030e116c55c838907521eac37586ed0de21a0c82c90690bc6062c0008009062a08ec10b80a9047e3e1211dc45b0aca0a0407685f3019216d430786110b4e0c0c094892e815308dc10a82190b16163407885ad0bae02fc1bc883f0152228a0c5c02704ee045c08d8107030e116c1c483a90f561bb483486e720ba0e1c1c589b9083a1e7450a80ef03163e0a0c3c02704ee26e408b841d07f21a2437d89b706aa0d5c18a9057030e15ba083c11702360674075840104ee009c50c810709fe177c3cd8f56820f009c13b8a19022e046c0ce80eb08020fec0838f43205a158c34a81f98462056428e858c833b10740ce41078236045c20e8107033b090c18e83150fa21a243a486bf0dda200482c80ed0199041e13b8117004e2864075810708b60e241d487ab0de21bbc2f18630820f09dc08b811b004e28643448357062a041a075c11b0802045c20e8277004e003c0ce831706a207e47d48355113a193434486e70dda00ec075906f20b2371c06681e5046a05c40dd817b10b107e60138277022e100420e800f06a20d4c15e8117083a003c3ce803900760ff41ff840103f2116c22f80eb070e0e241c583a90eb21eac3e0823a86a7009c13b89b91f850c7e1ab831e86a326e427f879b1f5a1e7401d85311b9d0c5e08b819d023610741a98351062e3d647d48faf04921d8218bc117001e10743ce803b00720c5c23ac68906ae07e218bc117083a003c3ce840108b603ac1c3838907160ea43e08957062e09247ae431784ee0464013831708a7158c1cac50709d507e6344835503f10d4608b819d06a6003c20e83511eb23ebc21d82490d521cec2d1854702d10d4608b82bd022e1074007819d02360d4c3ce850907fa0ffc2008fc3072a116c22f80eb070e0e241c583a90eb21eac11dc95706a21bb411d905902de2b8443086ad0cf21d1c2fd85d30c3616721cac11b033a0d4c08b8fc30a120ff41ff8401083a27ac1fc86890df60d446a6863715c20eb42a285a30b3a08ec30f845286a7045c0ce811b04ee009c50c83531eb2173c7d44353822e0af408b8353022e1074007802704ee1e7401c803b14320ff41ff81f908b6117c075838707120e2c1d487590f560d44376905915c2218433c8b910bf507e64b883a9071232146e587bd1a6d067613b81f9022e003c18e819d08060af41ca4403804e26e48144395804e09dc4dc8117001e0c7420e879d007600e41a9831f996e381c18f8d70862f412c1a9902c833b009c13b89b9022e003c18e841d0236100427f879b205a307418b819d033633041ab85d10076383c0f28443131a192218bc177012608d424d8e0e83f3046c0fc8117001e0c7420082770232009c18b856309d60e540838506872b046c0fc8117001e0c741ab864d0eb21a243a480390716116c3738387024a41bc7bc87a71ac10c7620e8243101a0c7407780eb0cf6200218ec41d106a0fe2083c1070f463de2083c41d0f3a00ec01c87a318f62ddc6df8d2b020e12dc2378305035229f218bc7a31f1507e60fc811706aa22743ac86890de20e2c22d8a43070e1b4c7ba41f9804e09dc50c8117001e143c0fc82bd86ae1d64201868883f3009c13b8a19001e0ff41ff8117083a1e740c386ed20b241a44db8ae107f2116c22f80ef01d60e1c10b8861071608fc15e875916d60d442624187807200ec20e87ab07520e2422d83f90df635340c3823f106601aa0c3cc771b721ef4692411b822e164437d9057113a0c74004800d004e09dc29389b908ea0c4c08d81870d8603f41d4834f03f234dc7898b8f138907e64dc84ff0f3616142ef808f070a)) (q (ReplayFast.packedGroup 6 0x2bb20e9c055002a1aa43d0806b88b62b9c40b8bc2802b018c573813f027225ec5ae8b83047e0c1c17c824f0f6e2f1c0358bd303a6059c35f801515d901ae573823f143601ac0f48b4080d72b9c50d8421168212845e74055949e04fc09c897b14aa299402a805b0502295c11f82170caa298c5308a5f083a1dc202ac45b14ca04fc09c897b14aa293c26783070602135c18582f908ce298452f82b300aa0a040358a5680ab293c5308a5f083a04fc09c897b14aa018c0df81bd03b201542e3c3a901010156527813f027204ec09e86430cb6034c3d8803f00aa292a2dac183028d015609f813b00aa10fc2408a5a8b5b0094092862a8b532a2c0058b408b4f18ec0b244978b4e125c5b445a7830206145a44507827e04e4283459d95662d74267813f0272138418582f903d60f240ed85068b3713fc39a459980ea1a940b2458ba0b6052a2c4d0c5087105ce0b98aed08b61afc0c7805a8b0b13c4277808e8abf098421c455d86c612fa21cc4cf0871156e00186e08aaf04e409e8557103e1f0c062883e8aaf155c4e780c111e1155e06180bf122d153620e842317f9152626784e1078604e4292884b13b202fc4924547905a209c2ca88308a632e0c4918b9a8a4f08fc1248b9a803304fc09e80150f12004c3ee4015827e04f400c80150ed114961d78bbe8a1f08fc5cd4507934a1e3c03388da89b7043c262c1390f0223d2260c30706161f2225dc30106161662240c38b09c2135c18982ed0382120426084bb009a29940268b65171602bc52444c1897604fc09c897b009a2e2c0268abb001e013458d80af14ca2f0c1ab890e897701345a24481809a12045a244b79552185454144b3883a05ca1d0c4e109ae0e8224fcaa915ba2c345ab8b6509122dda24bc189030a2ce20c5c31309ba04fc270813d0462062c017804d06f202bc5c54485809a2fca241c45b0502016a240c13f027a20e223ec40b0822024223ac27d08d308140d9445f86ca0d8c0d94453895e10b2225c17703fe05e2105c20b014d025e2788096886b13dc0ab4427931605d2212c1e5049d067e0e4819f02ad100e490892a87ff291c048846d0e090ff6136867c87db13f4275439b8c1a189207bc03b01ed0d4636e841d1e6d04161a8810483df107c0f780cc871b08742344353885e10b4225834886a311a42438384863f01fc43c808284f3158c2c7858708aa09e426a431d86b220a218dc4850892129c04840dd957203741c44317865e0cb422489c0862b0e641964303806e0fc2169d0530f6d0556200815485a308c432542c58a023d3a08ec503023909c61828270857b140421242bb89fa12ea145c15b071a055a049c6490126110c09a82d30e1509de11f817e826b140c0f2897f10e204d2132c1830c51080e4a3831a83f313fc10141f789fe19ca0cec4ff033907be6a686fb07f107a60c086bb0d72414c837816309821b620e9c751105e2002095c4010255062e0d38158826b024c0f281351315055638186e509b504ae00788ac8153069c42f404d809a3874054804d1c8902a6054804d1ccd046e37686f120d2290c3f74119883607a2075d05720a60cdc0aa816481530134054811b01aa38ec0758e2f083609dc013811921861c1c27f8e79020e314c00486f70dce1bb482e89b703de285208dc0eb0152013413b80271c5e3a0450c8e7906aa18bc00681f6823303ac02680271c5e39fc200849f0c5d045e07783f881d7003c054804d04ee0464013818b0b26046c86181f904b2141c6c78277009a25fc0f2844303760a3c73c82770ac6106c007802706aa045c1fd80eb0bca0e1c1c4838b0752285424b833481d7163c0e9812b01d5096620d881a83f3009c13b811b218602a40c580d5009a13fc71d419d92fe0794221809303760a3c0cd8988831701340c58e81004e09dc026819c831702a4007804d04b2062c0fc8e7c8317009c13b804d03150966054802704ee013450c823b9cf2089e00781f986aa060c203894f0dde0e6a0cec9b91c75062e50c8e808237003c348804d1cfd045e00786bc81d708d40b840d5883609042cd87708153013408c8e60809b013408c80a901aa3acc08b8ebf0fa21aa40078e8d001a009c08d8e9f0bbe3ae41aa855701d5046e124816702f60aec67d40eb81d63af208bc04d023202a406a8eb3004e09dc50c8eb9113a1b9c3018355001e15342ab83fb0315041e4dd8981032621ec0e482d081ab041c06a8355009a155c007800d0152009c3578d0508fa3a6206ac107009a009c054800f022e1f4439d86bf083a002444b855b048620042d185a104260b1414a826505161b2c36486ad218e089c37e85cb0df603542594117820e09dc02680a9004e26e43e888971d51013602680a91d6a0134083841d015209dc013855f07da0a94354873b08023ae450c8ebf0baa3a7c27f879b1d7901360548edd0236045c083841d015209dc1f682a50abe10041fe86bf0e76067412188010b46168410982c504ca174c14a804c833b3bb477b89a91d59046e054811b1db9061e11f896f0b21046e44c8106822f009c13b89b91432041c05481171d4e0a947514117804e09dc50c8107015208fc08b8edb113a166c3784117820e009c13b8a1901520a9477441078152046476940eb88fa34e2054c117023610040838187015203ac1fd8277004e3c3c7d48fad0462) (ReplayFast.packedGroup 6 0x146028830b05f2141400a81eb037e0a040dd84cf0a02137c00e8341067e13a418084d700aa15c42f54055899e135c22d8467070a0e2c02f81c106160be40f58307049e04fc09d813d00e202f4848814f043200b457a806100aa2aac567848f1575018625b8a5480ab015456b8b0f03b60ab202fc4dd09ae2d52028c50109ba13f418384d509d21394327830b05f2141400a81eb037e0a040dd801d067e140427e84e909ca17940284055827e04e429384db021e141c034877880a30e24183830b00a208c432581b308be062c5d440518712137418384d506160be40f5824f027e0c0409e81d7035a290401683a1082a163410c805100aa2d8402f85270b95017e0ed850680ab0c1c17c824f155229345558a3f003101460e0849f00a22bb45c98ae90a4e0ab410880610d72293455f83d3154d014657a86bf0d52149c0b38211092e295a00ec01d09fa0d2c00e84fd0f361614035401d803a259400a84cf09c20f1c00e829700be08d4282806b002a04fc09d87c7004e01445268aab155e13dc130843f154e2b2c1a287531105014614b8419004e03444b283a90a0a04fc09d805109362c4c21f80b3068a05cc58d405186160004028805514b6076427b872480a3001c028801b021e2c4c27b8b06803704fc09c813d0efa006c3b240d1827e04ec5278aa115be2b5c5758ae3007610fc0b9800514ed02ce56f8aab09362c3a02fc01d052e14140358307027e0c2c09e817700be00bc0da405f8a0a260427b805e80d7137426788ae80bf0c1c18581b509ba04ec26b813d00be05440a989790179017e86287ac80ab29344cd8a50803b0054183813f02720be409e801d006a0154127806b14ae293c52a8a4d14ce294c11f8183021222e43c48a6f00be06c441d800f14b501ae18382f900aa0074180830b016601ac56e880f15b2001c2038aed00762b5a035c01d092e0c1c17c824f00d61f845c9830705f2093c24b84dd0602138418580d116d22ce41218b7706ba14045ad82610a5e2dcc119849904462564285895a80d704fc09e806a81a304fc09c823f04d622e43c4806712bd02ce24b8015060e04fc17c813d15522a841278aab047e01ae3c88789003e1f7202ac01d002a015412e80b30d61015609f813b212204f400e803500aa03446018ac514d62dbc0c2801d00d5034609f813b21222a52035c13f027204f4002808b0eea1d9c05f840280ab04fc09e8035060e0c0418582f9149e2b744078a77154201540c2808b0f150156183830106160be4527880f06ba2b8a00ec307027e0c2c09e802f0365005609f813d002a29ec00e8055067e00ba02ac13f0272005403f81d914f60ea44bd8a6902f62fcc5b78bcb15ea1eac4f68164803b04fc00a813d01a200743438a61015e2ea2010c0af16b50076068813f027225ec02a8b6f002a04fc09e813912f600bc1a7807f03b229ec1d48021003a225c11f81b70f421a5c02d806b17a5034600a813f027225ec09e80d104ae29a40bd802f069e2b7c2988b5684af005409f813d0d0e12145bf40d1802a04fc09e80550d0e43140138b7e80ab015400a813f027225ec26e830709c20c2c09e8a69035a431427b80d080ab00540f4805509d2095a00ec01d0041095e09f813d005e101401641e9827e04f41ba802e80ab1e6c00a84dd027e135c09e841700e2069c016402195ce172c0f48642803b149c0bf4015827e04e44bd8055002a298403f81d9003a2ba45b08b87047e13f43cd813b027a2f944f8816905021aa4353805b20d2018c25082130e262d0c10c8ba9143602f41608742803b04fc09c801514c225ec5b0813f027225ec02a801514c201fc040801d092e0c1c18581b303b2008412b8b8704d70c1c09f813905f204f411f824f0fba22e43c480c1003e258c19e879084af0c1c180830b05f2203c56c800712621982010cae917b62a340ec8005168619840e08277170d0076270830b060e06cc09f813b09ae42441d28b61003a0d3c1108c0306ba2ed200ec1d917b606140b286a90c7204fc09d909109ba138426b801d07020e8c43f8977152a00140228024803b04fc09d909109c2135c35883a501661aca00acaf5003a159400a8055027e04e44bd83070616095c1ab8021151e2d6c50d81ab167a06041ab8565151e0c1c180830b05f20acc5d6841d0aad008602a801504ae04fc09c897b09ba133c183830b03660084215826b0aaf04fc09e878d003e1fa2010c4dd099e0084011842b027e04f43b5826b883a29b212bc01d0aca095c2e38557099e09aa2e3c13f027225ec14ac30705f2093a12bc4dd09c20dfc547837a803b015400a813f027225ec26e84cf0862171c35486bf0e76173c00e852716ae037e1218b76803b173c09f813912f60c1c17c825700ba04ec00e8281037e07640b48b5716ee108c2d1821311ee2234304829501be047a00ec30705f2095c00e82171735007609f813d084620043c9882716ae00740b345cf827e04e44bd8aff15ba173c0b481d9037e1ee456f45cf827e04e44bd85ca8b8f04fc09c86ef03d2171c19d450f8a1e2dda2e5caff15ba090456f41e99522153457541d395ae108c5984015827e04e44bd8b5d15ce2e0c11f801500b60a044f881d900fd0056573813f027225ec5ae8055170608fc18382f9049e0c2c03180150d521c4c5d181d317a6159454781b30032))) (q (q (ReplayFast.packedGroup 6 0x1c201fc0190036004c031813b027e10fc26784d7148e00fc24a84c0807f04fc00c81390026018c09d843f12f600fc183830106160be409e8687056601a629284cf09c20f1c57a813d098a152406280c11045006600c806914d5006614a801b060e0c2c00881ab0032053c57a823f0165053e00d8b39000e2952059c01b1676001c52b40698036018c183813f061604f401681e903590106280842c807f004c031813b027e10fc55b401b827604fc8488012802f018c09d813d00d1004e0098063002e006c005800503d2294a00dc01700c629fc00381e91495005e03184ef060e0c0418582f9002e2a143fe801b036200fc031825d07f613bc57a84dd060e2a742488575054e2a0a00dc063002e2bd41b1815314f210e4087801514e9005e00b8041000a299452b8af509ba133c18382f904a610b4538841f0486006a020c06309de00fe27d8588802f018c09f813d06ea069c01a401383f6004c54a8af509ba133c183813f027204ec17c813d007e094c2168016807f018c27b8af509ba133c183813f027204ec17c813d0b12140c280824f0856005e00b801b01821ea401f8768803704fc09d888d007e1e4a00bcaf5027e04e409d813d018a1ec401f80d2802707ec020801300c609741fd84f715ea005c3e38a67082a299452b8a6f0e8a29c400d814f14bd006e57a84dd099e0ccc20e842b0165005e031813f027a292c3438152802704e409e801b0026005c3e1415385f20c1c180830b0ffa2bd426e84cf08562a2c20e8232808307ec12b804100c613dc57a830706020c2c17c87fd083a107c5458a9d029f14042c4404180c61374270800500820c8412f826b06fe260409d813d017a29a40a7806309ee2bd4145841d16ca054c5c5428b80c613dc57a8b5d02a62e0a135c41900c62bd426e8307027e04ec09e8687017a2994118841f087214bc53885652109097e03184f7060e0be412782530093140c2c44041827e04e409d80490eda01044354049827e04e4024803f0efd095e0fd825f04ae02ca12fc1fb0466095e03184f709ba133c183830106160be4159842d06821622119caf5060e04fc09c82f9027a1e0c3e5801314962604542824f150608fc47b41fb80c62bd426e84cf060e04fc09c830106160be409e82330016001c5498a4b0d0e1f1c3fe842b0b520d3c20e87490dce1bb4301905904ae1e0c06687cb04be07ec0bd802c83f7145428b83dd03f6111c2384257827e08cc005800714960c1c185813914d206b44bd8af514ea043c53c423380c62bd426e84cf060e04fc180830b05f204f4540800514a61a1c5a2842b0b5210740598307061629a4119897f035908ce57a8aa7021e2c1a059c13f027204ec3c1803f10dd018e0598063176a120426e84cf09c2135c1ff83a682a708fc14540b38742018e03180b314822a1a059c1530a3e2bd40318b1304662abc087830702720be45bf82570016001459e8a5b13022d6c127823f016623ca12bc06304662abc0a98b1315ea0e141d481728467018c0a98af514c20e141c38ba30752116c4b88bac82a7018c5d440d195ea15bc30b815280c7018c006830706020c2c17c8a4101a1018e0318bdf070e0e1400a845b075208cc0268aba84672bd40b982f906020c1c185804d0ff5062e20e865a82e7246c2d74153821e03c4241810f15b618ca068c04d0ff902ce09f813b009201043b74063977a0be41808291099e135c02d846b037e07641c283a900c62bd409f8139027a02cc58780d1001a042c555897b14c22d5c5c188290b4e0d3c1ab817b006a295a068ca41150902ce17c83010522133c26b805b08d606fc0ec806315ea0e141d4813f02722cd45208a9f001a042c569897b022a2dea047c70d0fbd01a611884150179019e00580370382152a02fc34f04b9008626e83070a5e00741a7813f02760c0427084d706160be409e824f00be4244010806900ce203c57d8a7715fe172c2e488910f2a188c0218045149e26644ea868705d901a617c8051003a005426e813f09c20c2c09e90c509ee07ac1c081bb02a200b2033c02100be014400e84dd027e138409e8067083201ac27b8381005a05ec0138bb1177215e45dd40678042149c18382f9049e13742978139027a019c5c78b971736172403088fc80cf0084293805f060e0be412784dd0a5e133c09c806711ee23f4034859509be23fa034c13b0272219409f877921222a7401b803f0755019e09e84dd060e14bc17c824f0042149c030810f16622c842e48c1080c320b406089e68043017c18382f9049e1374297801d027e04e409e8add16d22dcc5ab802116ee090c2e483cd105a23f44ee80c1067a279a010cb5700a2431427b802080bf0c1c17c824f003a005409f813906020c2c09e823300be2b745b98b3916ae088c1cd833d161a043c473877700d207ac46c405f860e0c2c0d6830104660be412784dd0a5e014400e813f027201844078adf15f62b640c18223116e1e1c4a680670b96254419e805e80c30be4059805100d60074185801503d606ec030808e81670c1c18581ad060208cc17c824f09ba14bc0288139027a0e6c02f852709ba0c1c297813901a2054c1118b8f01662c3a0a9c13916a22c1c5a485c9021e23f2068c139180e2d3c59680b38306043c45c406186462c1202fc5650b8101565548aa1157e2aac5658109154d) (ReplayFast.packedGroup 6 0x138c06c80a3032e00ca1e1cc691e46061477f43a380aa119429a43a189961364215439b872601221c8c46503a50d0645a831513460f841a040438766010a1c1c2310a6e0b4423a858c87030e5c1c983b900d214042be804886fb1394274858c86f70f841f7808086f30ed41c2435b89de0d2c1a481fb09de075219ac34b08a60d2218dc41f06b61d72171cab5066a0d22165c243021e0c3c06686530e7909ce00c8a8f04e507be12181ee85530f9450b831b04020b8c16541ab855206aa1aec1c9141a01120ffc1ff060a0bdc05941d5895e07521a2c4ef05761f141ec829b0892123425781fb00910d0606f832108ca0e1a19fc5630bb610343d7405f87f6017a19ac4af060d0c9e36186e910010c9628d85c2863701ec2fe43198cca05640ad820500890c5e358803301720972188c50502ed0c2e13d81b2860f0cb419783df03a502fe4b2829707be02fa180c30106aa1f8a180c71f1da10bee019802d07de0de217cc1c104c9080e37782c704060cda176c53b0a290b2e21484df03d60476237811c84c70f6c13142b384fa0112155c2ab055f0a3c02242ad86e212fa153c2b9055d0a261bd83bf05110a7e24683e70091007e1f5801e84ff116413f849084c7111413188b285330aa416a8044802714140ba81770d6210d416d8012852b0e14028838685170e6402d42878492108c065407d80fa06fc4d0829084d7074c197425f89520a2212bc751021e427a127c04709d5091e11f823382d241b4066408f8836011c35d86bf20ae1e840474199832e066402241fb87be0db419641f186d600c20f4ca3102c9004e009841283ab004c18b41d3802611f206ec01301b906d600986628357004c1fe418d8026109a0b9c0130f65054e0098382829f004c474411d8026047209fc01303e104f600981d48277004c1c84139802611b206fc0131591034e009818c81a3004c58040c580262882061c013156103060098996817f004c1be40b38026262a048c01313c501e600989f880e3004c4fb406b8026274a034c0130631018e00989de80c3004c165405b802627ca014c01300510156009831080a3004c17d404980260242022c01300f100fe282873b0e42172401f8539104a14440bd834f02ee0a5c11a8419061d00fe2e485050e761c84428859f083208d41a58177069e24f200ac013008600fc00a404387260e12020c013068e00fe18d838880431d7423c8750803f013c568401d814616e445f401b80820d2200cc4f30175005e00186f10669005627e90928027004c00a8bea8027005c00980151841004e00e801517ae2bd400d80130846006432d83a9002a133c08283888033005401c801880372cd400ac021002e005400e8b1703a6018c09d813f087e006c009879d1635005600a801709ba133c00e84310042018c09d813f087e006c01f8043003e2bd40098bc3101a2e0a00fcaf5021e004c21180d10bba196c2ad849b1a9a0ea412382430712116c2d78299027204fc3c1813d0f96007c2228af510c20a1c33a404395ea00fc0878063027604fc010843f0036005c26e84cf003a10c4009813917a62a74068854d09361e0c022808b0086247c53888d309762604287403f95ea018c09d813f004210fc00d8017003a004c5598acf0846000c3b88aba8043005455b801717ce004c00e8b19007617746a68acd0de2133c27083c3002e13742188bbf15ea04fc09c813d01fe108c07e80d310960d3c00f802f14c50076031830105f201c402d829100420d8c00e402186020be4038805b0522005409e8063027e1a1c1408017060e094c09d830b00aa13dc8488345004206cc85181b702b6086401f8215172500fe00987be8043018c27b801505f20c1c12984e10616055c0db849921460144130806b004200fc55580610091015617c8017060e094c09e8063027e1a1c26e84cf061606d4034850500a901a609e8063027e1a1c183830b036a0be400b825309ba133c0bb805580d210b402a4071899e135c038846680c32bd429380de80ab015403040718872014421c80710bd2133c26e8017085a298417c830b037e07ac14f83a9158a116c0098af502e62c9a038c439099e137400b842d0696018c13084eb09ee0c94038405580aa2bd2034c49714ce294c0c18a5480c32bd409c813d1239015602a80c5018642aa02acaf5027204f43f480bf1189012617c84cf09be2bd4024885b0a82269a024c2f9099e137c09c804911b6150447f404989ba0c1c26a8af5027a030403085470fba1434605403f95ea04e409e803f1056215a01fcaf5027204f442b80c501861f3a00dc01506890066031813f027610fc54f40178032005c03184ef09ee139409f813d003605dc0168235009200fc5c9404980c613cc608403f9696004c11185a514d60624601401b808e018c27784f7060e04fc185813d036a1a1c5e5401980c6005c27784dd060e13cc29784f709ce139426782f9049e16f42148015008e0154010830705f2093c57a8b83147a167200bc01908721594031813b027e10fc18382f90092093c26e84cf0602138418584eb002a2a3c28083c903d610ac1c481bf0376075c2f385bf002e14ba00cc30705f20124127801315ea13742678439002a4314280842b00d22aa45528ab315761e8c555401380320be4183803f04a6140c00d801300c629042c4855f064e)) (q (ReplayFast.packedGroup 6 0x36ec1c0810f02663e1a0b5c22302d616d40e08a9b042a1aec8298627110105ae03380470212398427286990d3a1a6c82987a120d241ac1408e83037e076449d816b08b60fe420c8ab518a505ae03384f309ce17c41538597070e399a0a8c4e7078a0fda09bc06709de3e0c73c806709de011c80484e5094208fc35d86bf1a9a3ba40a28753196a2ad420c80cd021e04da0a2c06709de0512069c06709de3df40699032828b00ec09bc137203d034e06981091ce104fe2728aed0b6d042e03384f309de13dc023900d1da639846f482230076043c10487010296326c7fe831103b2078c85b88ed0216002c6aa871d073222d454b83c8821714ec085413780ce13bc0239009122a3812077c24101dd04ce20f82430199034e01388748133009c1d480c110b9019e09f8067004e3b1a033c34d08620afc10380270076026412584f109da07e40fb80671c4a08940a58c4a8133009c04c82dd08620a8c06083a90a120afc103803b069a009c272856909f2394c087806103ba076403b865f007e3fcc7f880d302a102660138e5303ee0efc15f8207069a10c4272809902f605dc11a832107b6050c35d8212813313941a683bf057e081c0878509007610c407886bb0bba0264003823502d61cc40ba81f305b642dc464853b0a72230403b88cd0cba282482c85930b56031c37f88ca81e3043c01d84e50cb2184c03b83a906920d3c17640998a120d3421884e502f20f8c15f8207021e00ec35d85dd000e002c04c8237047a0afc103803b0bba002c3408509069a10c41f1810f03c642dc09b821f028a083c07b80f108ba04cc0e1839f0506235c0db890a850718842a982f0826f1aec34c82150d16051a04cc21704260a0c142821b03c642dc47d86210aa6154429c853b11fe23d41548779026e199c04c416b82d601821dfc34d08620764030434d83ee009c1a68f670862009c72982bf040e076c013806711d60424354885d0e32197c060835b8076043c482434d88620afc103802709ca0d340ed8e53102a08fc44b803b021e08cc32f86d0869b009c7b3431189ca05d40bc856d141602ca16ec3cb09ea3fba15fc431122a0a8e0138fd6840f009c6ed41f7804e3e5a0cdc4270ea61a720b1c241030603be83c873080f7090416e4067804e146403d823f046a092c013806703ee3d9a033c13f00f6090c11f82350496009c02386cd1f9a088c01384e709ca03bc63a8c9506221b1c2258093057e14840f18c3d0b7a100c022857b08de26540338c2c81df088c01380ef1d42052c01d84288297001c32840ef800e1a7c381802709ce139418886c7089605ec29085230336078c0a589650696011434e869b08321d4c83483f9042a116c0778281037a0ae42f88ecb133e16f209fc0271fc101ee0138fe1069a092c215843109da009c03d813f03b206ec0df81c10502085c35d86b91a9a41bc0b1820708320aec6484207819a081c0878c3c840f032c06680cf021e0ac443b8ddc82c73b2462c86f3057605ec20c8717019504fe2768027027e07e415d8419040e3b2475087310d7635348298162840f0aec20c84ed03f2009c27282071a9a414c1ed8db502c7058c39480ca840f13b401384e70d761bec10b873107f20a047fa845b1fb206f42f8835b070d04fe01384e51926316461e824d0e6101ee2188027040e32440f384e709ca0a6c1b582bb00f6106445881f1019e036406b8521054604fc19a80c30b7a267c14686010be2116c2d983f8840f13c401381bb037e2684648829b04720efc0eb88e3040e01fa11cc09b047210e616b807e8863009c0238fcc88570d3412584ed004e011c003842b1d863f3c11186c10e1e16940e0803b030206ec6e981e51ec110ae1a68007004e1b3476382230d821c3c0e0803b0376376c0f28007004e1c3c2d2803b030210a66da89151ec50c8601d8320869b009c28c432187b61772126c3db0d75092e0138fe881a70a3412680d282a306f4062815104960c42060c4e5069213941a6838901820e12182c2b7017909a61c4826912a6110a106c20d0a590bf618282fd03ae11ea16ec0070f3d04a616e8128853f06fc23780c285130a7c1908288884f0624003814a8513132c14440a389b2028a12bc03b04ad109600486d486bb07341ae40418776010220bc2db08490b8e1b282e2855312d415441fb89de07ea209c4ed08fd0a7e228829e85cb12e417240f38a0203ca0b9c2c302e5100e2e084b10b7907ce1f181f285c313f4170437b809a3b1a19cc08701020dec201881c8047415c0118338881b0e24256861d12a604a40f381be880b0b5c148437b86f62082011d0531a9a032c0118166840308044eb440387d60cb21ffce750482390216cc4b105b10ff62f884ab0bd90fbe232838887c337540268dee87bf121c253804887bb0f0c647818318e902e625484630766012203cc3750f8a02a40d380b880e3016c1c9839700f201c41c4424d849a092c022425783b6095a0eac1d506950f6e01d877a853b0fa43f9424586620cb41f081d2817302e401a423981360c7a105c01f04160fbc19641f38a0a05d2092c5ff07490256003818506b210743a481010dce091411c812520de180c01286db029614540f98095053a199a183c3b90766074c18383d380d20cc21e6c1bd0bde0d6e24986ce85c30d8c1ad419781020b8404140a386e6) (ReplayFast.packedGroup 6 0xe041a9836f12260e6c15083bb02c206bc02180a6835f0d246a2416182ba06bc0b042a192260d2466941618626060c6fe84d3077608f41a383a709b20fa40b082e505420e7c120903a873f259c4af853f12d50e6e1b78913070202bc1cd804300d21d5c0208dfc8737351401c83ab1c9d07760ee80c3113d0e061dc83ee86df359481b83678072095a1a9cfb3069634d2068c4e501a20b640578fe085b30b647c9434d80760fc212bcaed026d07de1a68027200a431448082e106ce04ec26884c903ee3ed41a980af0752393c6eb82571fc90d9e1b380af1bae35147f2800b04820c0a1b3cdc91a6a3ee40058303049239021a6d0051202009c2758563069a37ec6e4835f9bfe04246c5434da18a13ac2b1803b03b60d3444086a906be03445768363801e3f821afc03b15da1d4c007800b18620b8c6a2434da06e3ecc81a82410f0a41f4398434b80160d2601c86d68683001c0c080e2867b09243a886a709d226dc3a54335895e0f1a0cdc19b0db50ca60e0861482bf05ec0af432781be161a016c1a900590a4e20a829286470d3c0d842bf8dce0afc37841198232433a05fc0bf044100ae1188537036200ac08c432189ee1584118841508260e0a18dc3750361046e1fd843680bf13dc08d805e8623106c1ac89690e55046620a83050d65017e27b811900be1f7a0f4c3af03b607a2117c241045e18a2178c44d04190bb600387f684ff09fc29942e789da0fb2141c37305050b7e6f883af1ff50b7611f8a3102cd0b6e1ac8bc512750b6602680af1f69008620f90571a9a414c19d83a900410afe8378a4309850ae6279840913450ad617f81ea81830ed406042b3804e0cb2154c29506590a9e27b83d68547040c256833884cf099c17382b5219d0586081816114b90a663dd82d90f690a5e0218103077624042198041094e22d42728757014d0a1627e836309de08320dac043089a012425381b485070dbc0244273804e0cba132caf1037d09462798340814f065c053881d05ee1ffa126c4fd0f35092e1cb839a81730e1405c838681cf039c194423d945e121c0814237860a056a0fbc4fd158207dc1a5422586ca06c2103c3dd0786081c0c48f64842b00340048c24841f092440187e70b450826104800b000a31a2104cd0f000e30b2103c181078507e60c2851483ef0d9c02441f3840a0aca05ec27504f602f20f3c7490e5e16420f1c04d202d077e2c08451009100a60ef81e700520a640de41dd808a030c04ec09d063d070e213819b84a21caa0bcc22f04c905d620d877082db076c47586a5109d05ae34e86a9098505861f583de80371364265801b0741054e02787d482970ae45784147916a0ed407040f7837e0e24140845b01ed051628282e2827b009c06841378482225208ec00508810446087831a81c3009c4d18315116a034e2c0845101830ef402440998482038203bc26908860ea4140832680cf19143d086551185009e060806709ee009c0238f331c5e1cdc38c80d31b6200ec08780990222019c27b80c1004e0f2c0238f330a321c6479f80d31b620264717810f007613cc030870103b205ac03b8f530cbe00fa069c0c100ce13dc0238f33122a3cfa060c0c1008e034c7d040f1800e002c61540c181e2030408e80d3026e3eac48a89131b9904de0698007027a04dc643413d922a3eaa060c0c101a63d7a08ec0d300ce13bc7de410b86c215f2060c0d300ce042c191835f06c23eac421813700c2078c0ee806709ee13cc38084ef09ca03040b583870cd202e40b08045099a0bf2085c843026e01840f181dd00ce13dc279870109de139c2728297069212bc085804302d604f4334833514120cac02284d10732054c3dd82fc8217034c7d540f19d76034e03384f3023a3bc40858145023a034c03384f31086018409b81d91cfe382465d803b000e062407885dc828b047401386cc823b047403384ef1dd2051c0a5811d0289051e0698843021604dc08e806709de32d209bc13700ce13941b28ab5069212bc4d983c706560f9409fc0ad0d0d047608580d300ce13cc27b811d1c3a3b8c38081511de605ac76e411d8216034c08e88431cce363c09b803b0296314a08ec10b01a604744218dfd0076052c6578137202d0476069810b028e019c27b84f30446210c380816b00c237cc01d813f029640ac0058ca5023a357a0b5c06709ce139402180c107720e0409e838706560d8419e80b902c20b7c13980bc828f034c42181510216051c705803b026e052c65e41518b92107c121816d0ebd051e08580d309ca40a46f9806104861d7c0ec824c8217034c421810a826f019c02180c1077204f448a836506560e641cb801d09c60122069c06709e613bc02384e501a604dc7c29045201a05440a38cbb156a10644638e7e828f019c2798147204d054646f8066828f001c03384f3008e40342779045122a3824074803b1de104de0698067008e1394111813702d63db47548e3b02ea1d7c8358f8705023e240de81c1028e1a7434d87a10c3205441fd817918f2066c01d8f75122a36ea0bcc36506560d241c08f74828f019c0238f6d09ca109c0a6814718f2002c0bd8365156a0af46938349095e04ec39680a1078d05d6069813702d6019c71d8ea9008e3db411184e50d761afc35c8d4d0f4241bc2138c7906ca2ad41a4841907f2116c7ba8915070e)))) (q (q (q (ReplayFast.packedGroup 6 0x23602681a881130d3c3264075806a0224046807505260a5c16080071aca33ac6698183021e08fc36981090d521a84322860301fe031c6b486ff03620d3c28b42c199a6244c6b24297852e335466382a1883a15ac369429783f633ba149c08d00ea34dc665818319ca34d40f4c41d03d1023601c800b00ea1b5c0468dfb01e30744737408d80ea023401c800b0f461b5c73c408d8072002c00186d70ee21074721407580ea13bc50c808d1996336c11e8cd2811b01d42778a19011a34d46b58241112a191407f8cea811b00ec03a84ef143202340788007047a30d41ea87c507260fec0e98cf30f321194349423d826e083637787a1025d03c62778a1904ae1c441008d78811b34f40ba8acd01e21f141fd811119c901d603a8039001613bc50c808d0072002c001807509de28640ba820d1ba101d601c800b09de28640d6807504ae1c44100903e80eb002c01c85dd1a9a13bc50c8074835b00e4005800302ea06b4106c7a30e22081e00584ef14323a14100c415052606c4156834f07461a4c41441ad8072002c001817509de28647e140898112376c0448035035a08046978d4719ce043c11f86d30d521914066841d1a8908060058921080e3e547ef84070f4639420d6c089035a351404481ad1a5e00d467381fb883a043c33b41ad8016022401a81ad1f2606bc7f281f18aca13ec12741ad8076002c00181a90f46394a0d4c771083a38f2097c63d0e5e1f7a07cc3fb0f89036e0078357040605aa044c00f006a022411380db15da1aa40268dfb1f6623ac73740e383a2390a06dc03900763352044c035011203460138a1881130134342804d001e0224046ce0104ae3722044c00f0bba353403a81af075639d203acfb91c82092407f403582ba034401a80db027601d448083bb02060b9404684fd08b601341038f97192214040b587a107f20fdc7f8841907f601ec077834704323fbc22a837c80eb00d406d813b00ea02dc0d68ddb00760d0405b8c9080eb036c01a813b01a2057401382bd06d204f4071802f02ba04bc0278385075202240268ddb007603e40ed859900ea060c0a1865d1f2a3fb483487f4825f08040dd40e386d2136427e82f10575036e01a80d102ba036c0718901145e0eec081806909fa116c097820703520f9c1f583470106076420c8640835301a411e83a7145d04be01a80e30206116c517838b120213f428084e909ca01a411e83bb01b60e04068800f0aaa04bc02483a307d60d1c041841907e60fec0f883090dbe06a20f8c14b0bca06f2071c1f1006a0e0405c824b01b606b41048c910302038c6ed41f1835a00d406d81f10016001c61941f183e207ec10682858a02096e01390c4841b083401c8c251996336c117c181045d083636b8dcb04ae381a0fdc03b12260d0465a41f1836a07c46668dc3076236120dac4d909a206d414241f1807613f4268834101c605ec0f882c9036b06d43a141f198960eac63e41ad809a03420d4c00f0dae2bb4007850102d632dc12b8c8481b700d41c080db145e0eec11e80f5009205861f5819681eb01a411e812f145d036e01a838101a2036c05c824b009a03d40b08ccd069637620b0c0f90016352207cc9131fd103d614d83b3003a0a6c1d9836b057613f43cd81f1004e06a486287390419036e01a815d09b20da400e80f5005f00bc01880db03fe06b207ac3690576113c01740e38076038a05bc39906c2102c195408d877613243b9401589de1574183801480d3040c2328057877628bc14b8069068d00d60688161011a003c005800704b600d46448c7f04c20e6445a8c9d070e119412284ef19320424626403581a20584046800f0016001c12d81fb01a20584046800f0016001c12d800102ba3f341cc838708ca160c141832b07f6116c46a88b507920f9402b843f039603e405b8035035a0bd40f581bf05020fdc42680f484b735046178d3104c2355c67481090942354c35f84ef0f8a1e8486283fb10163562046c0d104b60b0404640d3873222d44d1831506f2034a046c08d06a60d2212dc08d02c203441b882a104b600ec6f38dc50212361a1b8c261009a0e6a14ac399052a0c5212dc6d715da397c12d8f9e854337ac489900a829b12f40a6408d82c20344150808d06e20dbc7e6812b1f410dbe1cc84ef06dd0dc63cd900c811b0dc419683bf1ba63e3c01d8223011a392a1dfc12b121a0e821b8c79b1bd600ec1b88565151e01347e7432d873222d41c384ef00a20cb21d0c00302a90dc680982571f450a860b0879b01a20a842b28a8f1f9a3e84095900c85430d4c150416182c20dc41cfc00b1aa90e6e6e989131f950dbe1bc836e86e305841a9834909f60a821b7c3870b060cb4232837100910d4e01c8d5486931b5c80442a195da3e8409b900e82c3058406841f785ca07da0b0c161001e0a847e682e589ca18b44d188b501f6034a0b0c161058301340fdc1471f9905860b09009122637a20b0c161001e0a847e684e50c5a268c45a81fb01a50a867e681f789ca07da0d7c03b04ad058627d81af0542160c1c280c102c20dc431642a1873205820d7c1af1bd200ec1a08c7f04ae327a0fbc62d07320a520d7c8d502c301347e640d183ee401427e850109ca03440d78161145e0b04150836e85833ecc4898dc8835f003c00580071a8a30c43ab8365060e0d1c160838882c3) (ReplayFast.packedGroup 6 0x13ec4238727007617741d781db069a196c07582350832153c08985c480db37d40848d8880a31404171402f81d23ea43c29022804b0d3c0124023847e126a00ac00501160d640c285ac8003000400a8f46800300540008ee2802b0054017839900460de4070402380460054017806d116a0e641c3804700a20c52036c0b71da5005600a80231d31019e20e823f0ee222543298a430dde01ba00ac023002a00bc033806d01721f141ea848d081603041f7824a80db00bc033802300da159454780b99dd23aec1508e1c80db01b40b5808d1de501ce0c0862880db315c06a8c6280cf0054017806900463b4a017c02306f500560338015004600bc67d80d51a1215945478d030542337a033c067002a008c0368073006e3682039c00b0dae0eac70d800b0e220eac06a820680db002c0368037009a3662036c0d50dae0eac3888e1b1de61d0450c406780160054011806d1b2e00dc00186d71d7213bc50c806680db002c00a80231d62365c11380371d72000c0aa8ebd0842019e0ba8ebe802b008c017806700da01cc005800719be309c00a82251a060424683407380da02e466f823f00e605fc17c8d02817301b405c8d7f00e608fc0bc8d9e817301b401b86d700e60eac70d4073836a00d2036ccff1b36002c01b82570e221b5c76b8ed508423b42033c02f00ce008c70a8cfb0016365c01b89210d520d040e28035057a315a033c0231d6500be0178023009a366467e8e17001608fc181402f804601347584023800200bc0368067007a02e403980c701a21b8c026823f083a31a43b880230ca6195437d88c281a321cc1d4804d1c4a036420e815f05b9031e03a80af1e4902e60178067007a13640704073805e01b4000807300ea1e8c717407381e202bc79484411c49019e0008073018e1594033806d049e03ec71788970dde02e2063c06d00e6000406a8067066638cc3478027112e1c6c37783930171019e063807300da000403380d0818f01b403987a301b501ce017800100e601a47994073800200bc039806d00ea02bc063820880e700bc036800100e601a468883b11c4d01ce017806d000201d40788073018f040c23280f1077628bc02a834701ea10b203ac04d1e3901ce00080f7120228bc039838b022a3ca468c8c7300ea031a08aca2f071601cc000811504ae00e46898c29026e0b1c4e3411586ce343a07bcd1106ce3cda078c501120101561b48054805f00bc03680f1000222646c040f1805e01b400081fb1c5d0346712800d19c1033e4a38828805f01b4068802f00023ccc05bc0b7027500be067800102ba03dc11f80f103b2076c3388dab199200d4002802f187103de000815d0626389c0218381003a00d401781d315320f440028c48805f0d841a2802e806b0e0401a40f182ba27c40bf828104ca06fc17982b4819f000406783ab01b7000471740d180da00040268da91e3a38940ed810f02da091c1d4841f00c6140479440cf807200ec66440c7858a3cc205cc7ab0e920ea41a78389072209ca046c7a10dde106c294407580720e3a039c4fd120101b60008f14806b092c05c4001819e01d4000803d011a00d40368073018e03447f08399116a102c1d4832b069e045a068cc8d195a314415c81091961031e237803d09b2009c0ee80e11c9e0cfc7ef81091fc501ce1b78fe080db089c81980db007a32bc1bb80d9127d00f601e83850712119409c403d877a030409c85828003033c0468075006a00f400780730002031c6fd4001807a0004738823f021e0d8c1cc88b5070e0ea422d86f503b206fc140806c80e700f4007832d1fc100f601e80731bf6089c063cdd703ee09841af4073922603c201ecdfd007a00ec0d78aed0e22177431986bf0cb2353434180d1047e043c41d8115018e05f40ec81bf01ee0a041d482111052098c03940d19ce6108473a40cf9f6a023603a8035011a0344067804d028e394a08bc2bf066d038e0268e5281a3034407181170ec6038c7cb4117828e38f2071c313044e0a4a068c36f014b01347cb408d80ea00d405280cf011a394c1cc88b5070e11940238244811b0234067823a811b003c04680cf01a23a02052c075006a02940718117073222d41c383a908b625c472241179b863e5471e818303d1038e1968f96814b00d40078227014a038c6e540a5806a003c0b38117006a01d400781670352286421080a503a2373a0d4c1d11ba1059e0ba8acd1b99045e6c18e49159a10840aa8e46819f1e8c11f841d0ee2290c32a81670286084a052c155159a029203ac0751ace01d401a8d39019e045c6b682a119dd045e277823d143235d2067c03500ea34e4067800f19ce019e11f841d112e019c3b840cf9a721e8c04681a901a233b41138ce6811b095c0ba841b048204dc32a82170f42045a03ac0350072023403a800b06261b5c7da871104ae1d3406783ab1cdd033e1008a19207d01d60468075006a00e400583330dae033c38881ad1fbe40d406d8cad004e39bc41d811502f607644d081dd067e035c17d41ad8072002c067825703e240ea067c5dd1a9a2bb435480030de21b5c7d98f9301b6320c0138e4114323ee4143880301fa033c0bd834f0065023601c800b006a1b5c04681ad052e3ef2046c03900161b5c0468293052f1e8c73c4293809a3e52046c0390016000c0ba808d0f4603440d4c04d1cad)) (q (ReplayFast.packedGroup 6 0x4041a280f1013e0d9408581b101ea036a085cf3d005a3d12078c101021640ac814901702020d94086802705c60cbc08983d9091a13a407883d7044a14d44d9846705320d1a078c3fb02ba36b408880f082270084815410d8202009c0a28f748217009c02841079eb200847d841019f5603f60578fd681431004050409f89ee0d9412e8221091a0f5c1d28535076e027a07dc5bb07fe38e207cc41f059502fe00480be814f0584053409f813e065a07bc1bb037a0b5415a847681eb00848128fb1021240ba078ce29004238da077cdd5001e36b2076cdb3001e377a074cda7001e370a073c02707ad035e05f800519f9034610a8ccd000a30f2065cc85000a34da05fcc59001a309a05cc0b9192a003461a40b9800a00246a540b782b211a40ad40258452217a009c013017e05ec0124015806e005204dc0270671026601381d4812b00ac19040818726039a03dc49304cd01ce228828880df129c12f4065804e041a015c02b05a10176280810a80430504010405989ea0e0a016c02100023cec02c802d1e8638a4120804d0002107c76e889701ea19143d0873d0196202c1fc830f0b4211cc45e85cd0d760b4c072402d8042000401682851e5900b600080211e76016471480010042013478f88970dde1e843a4802d0b21016600080211e1d013e1db8754805f009c09f8756804300040109016804717642c64021809a0084000802f1cce08fc011841d112a1bbc32287a10f561d2409880cd019616441fc84a3069e11141e783fb08e609cc7ea8bab021206e2011c02f0002008c733823f00ba01640c181090da605e444b817f0d421a9c00387a1038241bc83485b5042e087c140804f00ca01bc1428ffc80df400465482252059019620f820f00ca0fe425280ed023d013e0df81d9009a009c0278fd9083e0cf48614059800200840178e67009a009c7ea8ffb050a3b74811841f088202e41fa800707f61d5c651404f9f8e0a147ed402f804600040178183009e002c00381131c7e0164699846f0136077417a80d7063e24fc0ec834f110227b43a44059809a3e4471f802700b23ebc4018f9d0d52046c3ab404f805e0134011805d0002013c36b84070dde3b747c88b85171200e46998e3f0e9202541a78c8104e602b449f404f805e000402784071dba3e74142843b1f5d013e0008e3e805f00840008fa8805b0d3c05b4021804e008c000802d143201bc010901b0042090401782e11ff222540bf86ef0c8a399c21186c301fa03341d4834f021a0acc139808107d6123402783a4805f03e4010c02714320134010902d1fb6088c17080f700e608fc176841d005e32a2039c04d01323f6a010c027048200841708073041a2252039cfff044601ec64b87c507f615cc72d4021809a3f64111857701de01ec35d817b191601cc7e380211c9901ce01384fd05620dac13f406f8002008c7d3802714323ebc03782e11f3a009c20d8e3f0492008437d812f0dda1bc40b78a43068501be0268f90805b009c000806f1432406c0008027143201bc016831b1942001c074402d81a20004120817f038201bc0168fd31942003c039402d81a2090444a800100de008c7e9800f15da3b6401c802c80df0344013800101e21e6c50c80fb205201bc24e821907f60df428d827281f701342b48bab174e3f6c20d8241112a1bbc3d087df067618f41fc83cf087a0eb416740d1800203447d340f983c63f4a068c001020203ec07c802714323204013816b0dde1e840684113800e3202080c31b01f701340008f9081f3000407c82e11f3903e6000804d049a3f1a078c56305ce3ff2075c7a10c7903a67d3901b045e3282016c02d1ab50366111814c8143000c3e9402d88de026c0ee80d7005901b623782af053d008e00080231db900be07c866a8047008c000802f00da37bc1f08df11b8e060c6c4823f083a03aa036c0a1075e05b406c8e62805f00bc007800701d203c46f183e11be230fc112806c81e3003c00380f1202a3fe47e98ca1044a398c084901881e3076c0038e67047e043c475816d04661aa435086a7083e19143019069157a128410986ff028614ec289901e81d3371c7d48fa71c7e060c08780591f5e019629e880280b3009c7ce8f9100a23202017cdf3004e00ec57686a9005e016407440238002019401140b787f609ca032c06507c237bc05b80071b8e30fc3e28d8907f6061a037c08f0fe901960378007001e01947d38fd319420dd43e28e63036202b411f9019006612840bd907880cb019405040999cd239ac047857680cb009c1d781db02da019450c8e6a80df00ec57686bf0d52009c0788fa70132406c2b2806e81e300ec0018027143203c402687030de2009c7c880d1825e3eba050cfa71c7e0ebc06840238002078c0118dd505c2378a011c03b0682078c0138023001602841708ff9192e396c3e283fb022203de50c90008143078c6458fc71a860a6c15d80a10669008e01d8aed0d7e008c1708c971f3a0dd472d81b109423ffa011cc8b1f8e3e4415d84190046393207aca430caa0262078c03b0bba414c0e887851cd503a60748ffa81d7042408083231be90386087873281b739940b18e6881b3399c087841d047e091c06681d91a9a06fc35d818e81a3076c42790a50f55031e44f804481731c0c32a86fb20a620140a187f4816f371c3d18d8880df) (ReplayFast.packedGroup 6 0xebc3e64099807615bc82c810f0966049c20e845d01ca032200bc357084a251c00b4089811202640038ca48133001c0078c91000e002c0478c32811300fc04c8edd0112368406c8ec7009a3b8a06cc037011e3412044c0d90112369206cc0d901d60ebc3888829063a0d5c7668ec513523b22075c3af0666319462c8c5d0256318441489a90601036638880cf875e20a41a781b11dca062c70f40998132033c01d8df2819f026401c803b013a376c066c04d1bf902760478cd6813302740668df9019a027401f83e1066603642b181b104c210542798019019e166c198839d06fe0cfc08a82190132162a06ccc3f1bea1d4c111869d0d7e16c421384ff1be1033604e80cc819f158c0d8841509e600642cd8279020a0cc2066c03f0e2204041a780cd1fae0d5c65240cd8362011c1978e6920320fec093409d807e0274706808981121c446ed8003091601f462189a9188d02ce6eb81751bbd022602389b900061c440598d8f011237f204ec03f013a2b34080834f075e1c4406680270de2033c3e68cb3198605d405d8cc4819f3fd47f380bb02ea3fda066c08f036235ec743811320810276388809d0a0613fc56683af02020d3c05986f1019a033c3e68cad02ea32da067cfed02ea3f7a066c48b063a03340ba8c94816706c4059409d8e222b341d78101013a047a066c31d0916323204ec09d1352009c86280b3a07205d4826409d813a02cc03e886681673fa418e8c90813b098473f841d2071026661f81891be101de1d7811a807f01dc01f90108127115c1bf4077807e01dc7e2407f8312018601b806080ef01dc01f80af1fe501de03f803f2055018604585ac807f01847d08061007e029416c403f80fe01846e3806100fe3c3c17080610a0a009c861828500fe00fc76e407587ea3eb42008f90807f00ec01f40639c8e0e8471e403f80a23ea47d68faf19021d4c01f4061804e01dc0308dab13723cdc7488e271e5e01d41a8810f048603340f78d4d0c8a116c35d873b1e5a20042d182a90502059a030c0270a0a02bc04981031b5226e40308f2903b23894747810f02663c7c3368063213a0d6a049c07f1b5a009c28290c3137201fc79d82e11dba3d0c7a08f3d01f238a2047c027052901fe28280270086053c1dc809903be0f4a03bc07f00ee3f34026900480ff01fc03b8ffc80ff01dc01389b905520e641cf8de91da6401480784891cc101de05780771fae01dc0578fe10a0a018c1d480271372018403b81d9015e3b1c7298ddb021e213c32e905902663fc203bc50500ee405c01389b905c21414861807700fe37dc6f88df502a2362203fc50500ee009c0a282e1218626e476e807f000e00ec38885dd1cd240b46a68083821e04ca03fcca9194e328c0a88c4e80ef010c031803506c20262039c037113501b60948f2c807b0f040478fb5011e01cc0f28077088606ec4d0828f0126020c06781c10502405c03f803d039601b404e80b2819f003c06740b381b240e204ec843067d020e0478083202d024e11c809d03ad023e0478135205204d402680831fe1023e026808f1ffa020c7e6408f809a01dc0f28443051e0a044d08129025e024c0cc8171046a3f5c0478faa8127067420d804d03ca06ec0e08093024a066c6454093883607940dd81c10126066c6524093833a3ea404980071945024e0f2809309d206ec0e08443051e0a04421819d01b2023c11a817101664082047c08f042d02ce0dd81c1134205ec059827503e605242c6869d07f603aa097c12900ee110c0f2819d00fe020c11c841b009a07940dd81c1024a066c6484125809a3fa204ec1e1013904161f38124819f001c646407d86ae033c2124077878201f480e807d1f7604d4803904300ee39da081cf11015e3c8203ec3c1020601f40268fdc8207040c03e9002820701f47d8807d1cda04d422190310502023c400407d80fa01347cd8fd1026a3fdc03b8e5880fb051c03e407382523cba020c027008101be1dd8901020628bc35584e5020a0d1c039806f13460a8a020c3650eae010c02040f782be03da094c129009a3cec094804d004e04bc0988f4a825f01347a5804d1e22000409f41299e2a04a478f8f2b004e04bc0008f291dfe389403b8da902763a3a094c1291e7d059e30381618bee0f32094c02702523d5400089b91e0d04a67aa8001025204fe09f8e2a82533d540b080831c5e10743b886531ea636c474c80ff848603fa041c14700ff07940dd8671134201fc04181d7077a07fc094817081ef03dc57881d7037e058e17b829080fb0794221867100fe020c16b807c82c30004783415f85e60bfc0f589a0829b076c08dc0370235050e27985610bae0c9a09fcf491e0a3a5403b8daf02770ebc0704139876a0b32098c00113723c12097c00113723bfa08fc3af0cb5046e002808b1222177206fc409081e037c08bc0c107dd0456279832f064a0df2089c3af006e062a088c3af102504360c2831082171c0c097410786ae00241014101875e00ec41440f18072001407840f5875e076c16d40f1830a0d6400188290b4e1c8c2a181f880a3014476e40db818606fa028c0db020203d47878051013e371a028c0db020203d478784f7202e01447d7836504ba0fec0788f59022238fa07ac0db020e03c608080270289036e0808345021a03c404f802700a2042c0109031021a))) (q (q (ReplayFast.packedGroup 6 0x1e4017802100e613dc00a8057939a02ac26384650cca067c32b8044802b025403c80151c1603546fe4015805e0084039804f00f2025404f8057005e0084039805f0029027e03581c100b60e2c04f86151aca017c6b8409f996e03546564095805e01e4010807302ba159404a80a5013d02ae27b80aa815b159426384650c1e1eea052c4f7139a19940cf805b00d6165c04b82ab07f9027e017802100e605740278079013702542b284f700b601ac0388393056e01f435880b704fa09bc05e85bf0c1e074a03ec22900f9023e0868dd080ef3ecc7df80cb00ed01e603c802f00420104039407980f200bc0108073010b13dc4e6802b005e19940cf80810089005665e80151ae901e60278079009e0ccc0428ca5002a357a042cca31aba0b7c0a64081851e13dc2b286110be617b410e857080fb01f40ab81ff036501f60e4835d05560bba03ccdf11dba30fc0788cd080af40cc07a8cae809f00bc0108073006200840398a1b0083405c7d5805f205100c627b8665004a016c1cb806b017607241ae84650556281a017c15d006201f4018802f008240ac27b805b00d6034c1cb8393009e08a4358827b060a102c04781d2809f01ac0e4805b003e13dc33280c3008a10e40df4041808200c4017815d2056027c27b8665139a067c022805b00e2282c5068097099202b2020c031005e13dc33280250066011481584f70cca0094061805700b601ac052801f077a048c042402f805e40aa019c1c90342055a017c15d0062010402d839900d6054c01781c1071600ca017c05b00d6072403884f70cca2734017809706ba01142648a0b01590106018806b0382016c1cc838b00f200ce65f8d770c2a3832018d03d205600cc2798415036204b44d1808113fa013c020803101360dfc22a81f50e7e08b401481bf0376058c0eb409b882a06c409684f3134600c44fe839706e6030417e840d010e00a40fa89ef0b1d00c61cb8375055a00c4047c0c10135013e279841513460322019d02b011e051c815808f1eaa00cc0598fc51d06013c82440b389de02cc01883bd01370e24256809a806740ac047804102ba009c05982fd012e13241de83890d56103422d84ab010e076420b8033015b14bc2df8567072900ce1ba87c507f602b41fb803308c21bea047d02b011e03260ae80f6817f00e46cd40bb89de00c415440b3870e0e141de838c80bb00a40dd404f8212413a024c0f30a02017402780488163009c1cc85f90162268a052c03104421acc1b681d280fb00ac052808c80af069c1ba83168083010409e8057004e01f2046c53705a20234102830a8157025c110833108220a0a04bc39707260a0c135407987aa025c0a98078814b10540d882d1025a08c4295807b03e9027e020809e80c3001403040a38992050a04ec0d7062602fa04cc147011d02361188118803309c400c40178282005a012c1a5004900f601e801880fb0ef415140738032018c783402d805a3cf2031cf5500023cfa023c38b065100fe0948f3880630e4c1cb81d3055a012200ec0391b31006601f8129002f007400b801901d2002c665808f1b8d007600b8019007e00c4077800f1bc2003c6eb8d85083a366400e80ed0166023412186530caa1cec45e85a30a8a25c2018c017003200c40058cd10016027200ec50304b5005e00c800f002e3e5c00b8019001634e40478faa802f007400b902a803b006400b801d001e3f5a00ec017007e009c4dc8edd004e40a480b807d0ca603fc7334017802e006400e800f00fe3f9a00ec0170032023c0058d76802f005c00c803f008e26e4007801d1ca63b1c1d780e11fe100764dc808f05520e4c1cb801d00e6028c18684e90496119432b80dd0f7617cc20a828d022a066405540198032018c06640198032018c6ed4091807600dc67e406380c63ed400c80630149022601d8edc80c7006403181e31fad01fe0268ff280c7006401f806305d201fc388903d206626a481c407f8006122c7f0406380c6000c3b8841d01c5018e01d837a8033018c00c8dcc80eb00ec03a4077800601f2031c019007e3eac02380631372023c81e8d39006e21f4722406380c63aea039c08f072600741cb80a3061a092c23280dd0cae05840c68253036e0a3404881768063023c6f94019803237f400c8df3007e36840188039013900c643e8d8e803300fc00c8031011e405a018c08f00ed006600b80a3007e006403980030de2405c81e804705520e4c1cb824b003a11941c4865701ba0ea40b08337051a0d3c0cc8030803300fc00b8019007e01de76e803b00ed00660088047003200ec06c40198626000c429871100fa086c03f80191cfe0264067407f80061dc420e8e8080fb1bc40854077875e062c73340178112005c0038c8680eb00dc67d401781123aec00b80891b99005e044803f002e01d403b8333144e3e9c56686f109e6204c7d789b91f6101d600b807480ef2b343788c8101923e4203ac089007e01dc7d38acd0e0601d420e8e3e80ef02247d3803f0112320456686f100760ebc088831d1f5e3ea427789b92055005e00b803f0112018c01380ba80c73ed412c8fc2802f00fc0448077190e00ec03e8acd190e00ec00b81551f2d005e7cc8017083a018a03ec07d1f2501de01f8089190e023c69c807f1f7a13bc154838b0c2a07040dd81d900ed01fe1ac807e8193) (ReplayFast.packedGroup 6 0xbc4538d5f00c20d6480f4013801e3dd400a902b00160f0428290171be6039c34a8d5f204e001401b808b01420bac7eb860500250056011800fa05600340108f3e8017003c00580e70079003e00a800b8016003a00ac03d003a064c013806502b2006413681e502e1002e006800a801f003c7c4400b801e40ac01e800f0016000c785400b801e3f14007800b002e013481e400b801e00546bb8ef5001600e436b871104ae4124827842120a1005600a80af007d00760078cbe802f003c04c8ff2801f003c01e800f004a007400b8caf004e273200ec00f004a06440e78a24802f003c00b802503220bd400e884303ca05c41368269063e272409c401d801e0074014804d192100961618030803b0b0c0358a2305560312007c017003a00cc63c800f051e3df401284f70055003e00e8f7d037a01347b384f700b6003c23280968067005c00e80031e0d00760068000802f005c006801d1ee900c601780c4803b005c00e8029194900be14682ae8053009c03283d70031007600b801d0586210c0f28443037600a465289ad0356272200ec017001a3dd200bc023004201b40288c6a801f06fc0fe838907320e5c32b8161016a2824367814b03d6012400e40038006003c09a8016801f3d7c001800f050a3e22007cf7500063e242b2800f08422a3c7c28f6702563df2007cf6d1f06003c7b38f7d005e002c71d87631a4d00be7b68f83001e3d9c7be802f1f0a3aa41118e3b10fa107401c803b0386349c6dd80b118f100be7be8f6d04a2349c754802d807221f471d400f801e3df41528e3a8007000c0a08023807a3dd2001c141007a3df40118141007a000c7b6804d1ece22d41cc83a9070e116c4f58f868007008c0a0803d1d523db4693800b0072000c0ba8f868047050401e80231ebd00960268f668047008c1c08025008600d41b081d304e500960a0803d015e3d9a011c141007a3e2200ac00d002a3caa00ec06b039a072402d8397072615845478023005a01ec00e80a3008a00bc12540238ac2016c1c984f501be00941158022805f030409180c3010d00b602d839300f6028c03581cd039201c427a802d06fe08ac197835d008a15fc50585be805b158427a815b016e17640904025804a07240ff8156804b0094014c1cd0061009602e815a803b068c3ec401b802a3fca006c00d002a3fcc026903d001b006c0068fb48037013400680151f2d003600680af002a3f84006802f003a02bc00d401d870228bc01683bb01ce029a00dc0151ca608fc0298015001a00bc729823f112a197c13b81c9050a007401389cd055606fc0ec801b075200946ed401b87020e241c2846300aa0e9c00d8346804b213c763401d847e22543228015003a009401480d10106027200ec091003a3332017c00d002a03f2012c3ab04ae395a006c00d004a00547e48e5d047e014c44a8d510ab23b3a012c00d009a00547e6400d805e00340e782771ce10036019802506aa00bc80b8d671ce208fc006820311290096012802f1cde08fc02988951aca15647704033805e00547f040318556036a017c04d002a22847eb402d804e01da015c665033e2734022402981722bb2012c4f1004a00ac2b1853705a208c40e482ab02f60c640148a0d037e13ac2f981d90a3a0df422d816507f61aa43d083f7200900ae278866507ae009400a8075006601141478a1b00523ff40df81d91f9a403c1208d5502d21aa45219005001a055449085591b4500a601284f10cca00cc0228a1b051e01d41eb802b037e0764016802f01aa09040b486a90d4e41a4083802918ba1564618402f809a40ea016c015005a03547f0402d802a377c7f280671cad00ae2788a1b00ea05740e3842f04aa40a41208df3202e106c1d789d880531e940544015805e00840148001005a00a400a802f000200841708f2c805300ac01784f7005200c401a4029805200547d0402b9f5600a601784f7005200c401a802a8063102c54c402b805600a427b83d700a240a465290171dba357c08e8e66805300bc00a8031008200a47fe4041805e13dc020805700820a2c00a802b00b601ac1c581c11936403c09b863f1aaa001402580bf04ad00c601784f7002a01d40188ffc80570574017802b09ee15940278a1900b1013e01784f7218a1404020cffd002b00bc0108129009e00bc27b8015066601d4020802989ee016c1cb839300d6017c0e4809703a609740498237045200a415581be80bf132408b404f805e13dc2b2815d00560ccc027805b015a0e4c50c809703a60974049807d046d013e7d5802f004204a4153802f00420574027802b0251013e017802102520054199802f02ba13dc027842f04aa01d403b804100b601ac14e805f01f62254377903b1ce2108c361853b13c9017e02f88991c4233cc73e80f118a901de33289cd03b901d633280250066030c063404f805e05742b28a1b009e0166052809a809f00bc50d84f70aca0054332815d0102021403e815b0d6205ec105831f03b2059435486ef0f42399c0f390168057158c027841500560162027c4f7009d0056017802100e613dc1eb8014809f10540d882d10462201a00ac02f004201cc27b807900b601ac0e48015139a02ac155835d08ca058200ac079005e00840398015009e13dc0ae808d013601d46e48dcf1876023c6e5407580ea01dc07a8c86802b)) (q (ReplayFast.packedGroup 3 0xb2007c00d000200240058f67000601cc145806b00b6349c0e0838b0c2a36ea006c04d00023df2003d03d00fe0004004800b00223e2401e84f700b601ac1eb838b0382073400f8d770c2a3834221840512f50006009800b0012003c0b58007001a00040088ef515da00ec706806f2021004e0058009001e05ac0068001020e006a007c00d00c5002600a800f20563dd40048df31086110c14781728013006400b80090112004c00e8ffc801300540058009000a3f5c0f68d5e803b0ebc4144019802e004c7fe801500160d3c1ab8fd703da088421a80471abd005e0098ffd002a003c7ba82c32056002c0bd8191032a) (q (ReplayFast.packedGroup 1 0x401e800721520092000c009001e0004003800d1ece01a47b68ea9000a000c0944005801600240078001000e00347b380691eda3df41458d27000a) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31584 : (runProg 6 (evenMask 217) (s31584,get4 s31584 0) p31584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h55 h57 h69 h73 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u54 := (R u55 (R u53 (R u49 Z2682 49) 53) 55)
  have u61 := (R u55 (R u53 (R u49 Z2692 49) 53) 55)
  have u37 := (R u55 (R u53 (R u49 Z2693 49) 53) 55)
  have good : Claims4 f s31584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4968,(R Z7774 u37 37),(R u1 Z4 1)⟩,⟨(R u96 Z1235 96),Z5733,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,(R (R Z6652 u61 61) u105 105),Z2144,Z2144⟩,⟨Z3194,(R Z7156 u105 105),Z3194,Z3194⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5080,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1466,Z6048,Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R (R Z6831 u37 37) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3443,(R (R (R Z7390 u54 54) u75 75) u118 118),Z3443,Z3443⟩⟩,⟨⟨(R Z693 u10 10),Z5258,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1650 96),(R Z6288 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2615 113),(R (R Z6939 u77 77) u105 105),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3704,Z7492,Z3704,Z3704⟩⟩,⟨⟨Z992,Z5379,Z992,Z992⟩,⟨Z1870,(R Z6496 u89 89),Z1870,Z1870⟩,⟨Z2989,(R Z7054 u75 75),Z2989,Z2989⟩,⟨Z4776,(R Z7616 u105 105),Z4776,Z4776⟩⟩⟩,⟨⟨⟨Z160,Z4993,(R Z7805 u37 37),Z160⟩,⟨Z1314,Z5816,Z1314,Z1314⟩,⟨Z2208,(R Z6710 u61 61),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7305 u75 75) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z392,Z5147,Z392,Z392⟩,⟨(R u32 Z1532 32),(R Z6106 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),(R (R Z6856 u37 37) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3498,(R Z7413 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z749,Z5280,Z749,Z749⟩,⟨Z1749,(R Z6326 u77 77),Z1749,Z1749⟩,⟨Z2669,Z6962,Z2669,Z2669⟩,⟨Z3799,(R Z7524 u105 105),Z3799,Z3799⟩⟩,⟨⟨Z1028,Z5505,Z1028,Z1028⟩,⟨(R Z1971 u118 118),(R (R Z6532 u61 61) u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7077 u54 54) u77 77) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4902,(R (R (R Z7700 u54 54) u89 89) u118 118),Z4902,Z4902⟩⟩⟩,⟨⟨⟨Z260,Z5018,(R (R Z7831 u61 61) u105 105),Z260⟩,⟨Z1375,Z5871,Z1375,Z1375⟩,⟨(R u48 Z2255 48),(R Z6741 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3328,Z3328⟩⟩,⟨⟨Z519,Z5200,Z519,Z519⟩,⟨(R u32 Z1574 32),Z6148,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2466 48),Z6881,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3561,(R (R (R Z7443 u61 61) u77 77) u89 89),Z3561,Z3561⟩⟩,⟨⟨Z883,Z5327,Z883,Z883⟩,⟨Z1799,Z6366,Z1799,Z1799⟩,⟨(R u55 Z2796 55),Z6992,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3859,(R Z7543 u37 37),Z3859,Z3859⟩⟩,⟨⟨Z1095,Z5597,Z1095,Z1095⟩,⟨(R Z2024 u119 119),(R Z6572 u37 37),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3049,(R Z7106 u61 61),Z3049,Z3049⟩,⟨Z4926,(R (R (R Z7724 u54 54) u89 89) u118 118),Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z303,Z5058,Z303,Z303⟩,⟨(R u32 Z1420 32),Z5996,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z6790 u77 77),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3390,(R (R (R Z7365 u54 54) u75 75) u118 118),Z3390,Z3390⟩⟩,⟨⟨Z622,Z5235,Z622,Z622⟩,⟨(R u96 Z1606 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R Z6918 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3637,(R (R Z7468 u77 77) u105 105),Z3637,Z3637⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5356,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1846,(R Z6418 u37 37),Z1846,Z1846⟩,⟨(R u113 Z2921 113),(R Z7014 u37 37),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3885,Z7588,Z3885,Z3885⟩⟩,⟨⟨Z1180,Z5690,Z1180,Z1180⟩,⟨(R u112 Z2061 112),(R (R (R Z6611 u37 37) u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3104,(R Z7136 u61 61),Z3104,Z3104⟩,⟨Z4942,(R (R (R Z7749 u54 54) u105 105) u118 118),Z4942,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4972,(R (R Z7782 u54 54) u118 118),(R u1 Z39 1)⟩,⟨(R u96 Z1242 96),Z5746,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2176,Z6664,Z2176,Z2176⟩,⟨(R u55 Z3228 55),(R (R Z7164 u54 54) u118 118),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z353,Z5122,Z353,Z353⟩,⟨(R Z1489 u61 61),Z6064,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2377 112),Z6839,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3451,(R (R Z7397 u61 61) u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u74 Z715 74),Z5263,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1654 96),(R Z6295 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2628,(R Z6944 u77 77),Z2628,Z2628⟩,⟨Z3715,Z7499,Z3715,Z3715⟩⟩,⟨⟨Z1005,Z5390,Z1005,Z1005⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6503 u37 37) u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2994,(R (R Z7060 u37 37) u75 75),Z2994,Z2994⟩,⟨Z4787,(R (R (R Z7626 u54 54) u61 61) u118 118),Z4787,Z4787⟩⟩⟩,⟨⟨⟨Z186,Z4997,(R (R (R Z7810 u37 37) u54 54) u118 118),Z186⟩,⟨(R u74 Z1347 74),Z5832,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2236 u105 105),Z6717,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7312 u37 37) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5183,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u96 Z1546 96),Z6118,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),(R Z6861 u37 37),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,(R (R (R Z7418 u54 54) u77 77) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5296,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R Z1759 u97 97),(R (R (R Z6331 u54 54) u77 77) u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2673,Z6968,Z2673,Z2673⟩,⟨Z3825,Z7529,Z3825,Z3825⟩⟩,⟨⟨Z1035,Z5529,Z1035,Z1035⟩,⟨Z1977,(R Z6538 u37 37),Z1977,Z1977⟩,⟨Z3031,Z7085,Z3031,Z3031⟩,⟨Z4909,(R (R Z7706 u37 37) u89 89),Z4909,Z4909⟩⟩⟩,⟨⟨⟨Z265,Z5029,(R (R (R Z7836 u54 54) u61 61) u118 118),Z265⟩,⟨Z1380,Z5942,Z1380,Z1380⟩,⟨(R u112 Z2269 112),(R Z6765 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,(R (R Z7351 u75 75) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5204,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z6152 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2473 112),Z6887,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3593,(R Z7450 u77 77),Z3593,Z3593⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5334,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6378,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u55 (R u53 Z2803 53) 55),(R (R Z6996 u54 54) u118 118),(R u55 (R u53 Z2803 53) 55),(R u55 (R u53 Z2803 53) 55)⟩,⟨Z3864,(R Z7550 u105 105),Z3864,Z3864⟩⟩,⟨⟨(R u85 Z1122 85),Z5651,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2028 u119 119),Z6580,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3054,(R (R Z7121 u89 89) u105 105),Z3054,Z3054⟩,⟨Z4930,(R Z7734 u105 105),Z4930,Z4930⟩⟩⟩,⟨⟨⟨Z310,Z5063,Z310,Z310⟩,⟨(R u32 Z1431 32),Z6008,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6796,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3397,(R (R Z7374 u37 37) u75 75),Z3397,Z3397⟩⟩,⟨⟨Z632,Z5241,Z632,Z632⟩,⟨(R u32 Z1628 32),(R (R Z6262 u37 37) u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),(R Z6923 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R (R (R Z7474 u54 54) u77 77) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5360,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,⟨Z2946,(R Z7019 u105 105),Z2946,Z2946⟩,⟨Z4739,Z7594,Z4739,Z4739⟩⟩,⟨⟨Z1191,Z5697,Z1191,Z1191⟩,⟨(R u112 Z2070 112),(R Z6624 u37 37),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3150,(R (R Z7140 u54 54) u118 118),Z3150,Z3150⟩,⟨Z4946,(R (R Z7754 u54 54) u118 118),Z4946,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4977,(R (R (R Z7790 u54 54) u61 61) u118 118),Z141⟩,⟨(R (R Z1275 u9 9) u17 17),Z5778,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u74 Z2180 74),(R (R Z6678 u54 54) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3250,(R Z7172 u61 61),Z3250,Z3250⟩⟩,⟨⟨Z359,Z5135,Z359,Z359⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6076 u105 105),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2387 112),(R (R Z6843 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3456,(R Z7402 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z736,Z5267,Z736,Z736⟩,⟨(R u96 Z1658 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6950,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3758,(R (R Z7515 u89 89) u105 105),Z3758,Z3758⟩⟩,⟨⟨Z1017,Z5403,Z1017,Z1017⟩,⟨(R Z1950 u54 54),(R Z6511 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2998,(R Z7065 u75 75),Z2998,Z2998⟩,⟨Z4839,(R (R Z7689 u37 37) u89 89),Z4839,Z4839⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5001,(R (R Z7817 u37 37) u61 61),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z5837,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2240 u75 75),(R Z6724 u105 105),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3320,(R Z7317 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5189,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1556 96),Z6132,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R Z6866 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3528,(R (R Z7434 u77 77) u89 89),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5302,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6342 u77 77),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2677,(R Z6983 u89 89),Z2677,Z2677⟩,⟨Z3847,Z7533,Z3847,Z3847⟩⟩,⟨⟨Z1039,Z5574,Z1039,Z1039⟩,⟨(R u55 Z1997 55),Z6546,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z3037,(R (R Z7090 u54 54) u118 118),Z3037,Z3037⟩,⟨Z4915,(R (R (R Z7711 u37 37) u61 61) u89 89),Z4915,Z4915⟩⟩⟩,⟨⟨⟨Z293,Z5034,(R (R (R Z7848 u54 54) u61 61) u118 118),Z293⟩,⟨(R Z1408 u89 89),(R Z5970 u77 77),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6772 u75 75) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3352,(R Z7356 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R Z588 u10 10),Z5212,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1582 32),Z6164,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),(R Z6893 u37 37),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,(R Z7455 u77 77),Z3615,Z3615⟩⟩,⟨⟨Z922,Z5344,Z922,Z922⟩,⟨Z1819,Z6394,Z1819,Z1819⟩,⟨(R u55 Z2846 55),(R Z7002 u105 105),(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3874,(R (R Z7558 u54 54) u118 118),Z3874,Z3874⟩⟩,⟨⟨(R u85 Z1129 85),Z5668,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2038 48),Z6592,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,(R Z7126 u89 89),Z3077,Z3077⟩,⟨Z4934,(R Z7740 u61 61),Z4934,Z4934⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5068,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1445 96),Z6022,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2348,(R (R Z6801 u54 54) u118 118),Z2348,Z2348⟩,⟨Z3428,(R (R (R (R Z7378 u54 54) u75 75) u105 105) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R Z639 u9 9),Z5248,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1642 32),(R Z6272 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2552 113),(R Z6929 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,(R (R (R Z7480 u54 54) u77 77) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5366,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1858,(R (R Z6432 u54 54) u118 118),Z1858,Z1858⟩,⟨Z2965,Z7025,Z2965,Z2965⟩,⟨Z4757,(R (R Z7605 u37 37) u105 105),Z4757,Z4757⟩⟩,⟨⟨(R u32 Z1212 32),Z5703,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,(R Z6632 u105 105),Z2084,Z2084⟩,⟨(R Z3156 u117 117),(R Z7146 u37 37),(R Z3156 u117 117),(R Z3156 u117 117)⟩,⟨Z4950,(R (R Z7761 u54 54) u118 118),Z4950,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z4983,(R (R Z7800 u37 37) u105 105),Z155⟩,⟨Z1307,Z5801,Z1307,Z1307⟩,⟨Z2189,(R (R (R Z6686 u54 54) u61 61) u118 118),Z2189,Z2189⟩,⟨Z3264,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3264,Z3264⟩⟩,⟨⟨Z379,Z5143,Z379,Z379⟩,⟨(R u32 Z1522 32),Z6090,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,Z6850,Z2401,Z2401⟩,⟨Z3489,(R (R (R Z7406 u54 54) u77 77) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z740,Z5272,Z740,Z740⟩,⟨(R Z1734 u33 33),(R (R Z6318 u37 37) u77 77),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2660,Z6957,Z2660,Z2660⟩,⟨Z3763,(R Z7520 u89 89),Z3763,Z3763⟩⟩,⟨⟨Z1023,Z5451,Z1023,Z1023⟩,⟨Z1957,(R Z6524 u89 89),Z1957,Z1957⟩,⟨Z3009,(R Z7072 u77 77),Z3009,Z3009⟩,⟨Z4854,(R Z7694 u89 89),Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5007,(R (R (R Z7824 u54 54) u105 105) u118 118),(R u1 Z199 1)⟩,⟨Z1368,Z5860,Z1368,Z1368⟩,⟨(R u48 Z2248 48),Z6734,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,(R (R Z7325 u75 75) u105 105),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z501 74),Z5196,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1560 96),(R Z6140 u37 37),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R Z6873 u61 61),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3553,(R (R Z7438 u77 77) u89 89),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5306,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6350,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u55 (R u53 Z2789 53) 55),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u55 (R u53 Z2789 53) 55),(R u55 (R u53 Z2789 53) 55)⟩,⟨Z3855,(R Z7538 u61 61),Z3855,Z3855⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5583,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2014,Z6558,Z2014,Z2014⟩,⟨Z3045,Z7101,Z3045,Z3045⟩,⟨Z4922,(R (R Z7716 u89 89) u105 105),Z4922,Z4922⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5044,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z5988 u89 89),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2287 112),(R Z6783 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,(R (R Z7361 u61 61) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u74 Z606 74),Z5222,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1602 96),(R Z6238 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),Z6898,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,(R (R (R Z7461 u37 37) u77 77) u105 105),Z3619,Z3619⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5348,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1828,(R Z6408 u89 89),Z1828,Z1828⟩,⟨(R (R Z2888 u118 118) u119 119),Z7007,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3878,(R (R Z7580 u37 37) u89 89),Z3878,Z3878⟩⟩,⟨⟨Z1148,Z5681,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z6600 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3082,Z7131,Z3082,Z3082⟩,⟨Z4938,(R Z7745 u37 37),Z4938,Z4938⟩⟩⟩,⟨⟨⟨Z334,Z5072,Z334,Z334⟩,⟨(R u96 Z1452 96),(R Z6042 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2359 48),(R (R Z6813 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,(R (R (R Z7383 u54 54) u75 75) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z671,Z5253,Z671,Z671⟩,⟨(R u96 Z1646 96),(R (R (R Z6276 u54 54) u75 75) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2574 u118 118),(R Z6933 u77 77),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3697,(R (R Z7487 u61 61) u77 77),Z3697,Z3697⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5374,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1865,Z6444,Z1865,Z1865⟩,⟨Z2984,Z7034,Z2984,Z2984⟩,⟨Z4772,(R Z7610 u37 37),Z4772,Z4772⟩⟩,⟨⟨(R u32 Z1219 32),Z5707,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6642 u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3181 u61 61),(R (R Z7151 u37 37) u61 61),(R Z3181 u61 61),(R Z3181 u61 61)⟩,⟨Z4958,(R (R Z7769 u37 37) u105 105),Z4958,Z4958⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4969,(R (R Z7775 u37 37) u61 61),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1236 96),Z5743,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2158 u10 10),(R (R Z6654 u54 54) u118 118),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3208 u118 118),(R (R Z7157 u61 61) u105 105),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5083,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1472,Z6050,Z1472,Z1472⟩,⟨(R u48 Z2364 48),(R (R Z6832 u89 89) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3445,(R (R (R (R Z7391 u54 54) u61 61) u75 75) u118 118),Z3445,Z3445⟩⟩,⟨⟨(R Z694 u10 10),Z5259,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1651 96),(R (R Z6290 u61 61) u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2616 113),(R Z6940 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3706,(R Z7493 u37 37),Z3706,Z3706⟩⟩,⟨⟨Z993,Z5380,Z993,Z993⟩,⟨Z1899,(R Z6498 u89 89),Z1899,Z1899⟩,⟨Z2990,(R (R Z7057 u75 75) u89 89),Z2990,Z2990⟩,⟨Z4778,(R (R Z7618 u54 54) u118 118),Z4778,Z4778⟩⟩⟩,⟨⟨⟨Z161,Z4994,(R Z7806 u37 37),Z161⟩,⟨Z1316,Z5824,Z1316,Z1316⟩,⟨Z2209,(R Z6712 u61 61),Z2209,Z2209⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7306 u61 61) u75 75) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z403,Z5151,Z403,Z403⟩,⟨(R u32 Z1533 32),(R Z6108 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),(R Z6857 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3500,(R (R Z7415 u37 37) u77 77),Z3500,Z3500⟩⟩,⟨⟨Z770,Z5284,Z770,Z770⟩,⟨Z1750,(R Z6328 u77 77),Z1750,Z1750⟩,⟨Z2670,(R Z6964 u105 105),Z2670,Z2670⟩,⟨Z3800,Z7525,Z3800,Z3800⟩⟩,⟨⟨Z1029,Z5507,Z1029,Z1029⟩,⟨Z1972,Z6534,Z1972,Z1972⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7079 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4904,(R Z7702 u89 89),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z261,Z5019,(R (R Z7832 u61 61) u105 105),Z261⟩,⟨Z1376,Z5872,Z1376,Z1376⟩,⟨(R u48 Z2259 48),Z6742,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R (R Z7347 u75 75) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z522,Z5201,Z522,Z522⟩,⟨(R u32 Z1575 32),(R (R Z6149 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2467 48),(R Z6882 u61 61),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3564,(R Z7444 u77 77),Z3564,Z3564⟩⟩,⟨⟨Z897,Z5328,Z897,Z897⟩,⟨Z1808,(R Z6370 u37 37),Z1808,Z1808⟩,⟨(R u55 Z2797 55),(R Z6993 u37 37),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3860,(R Z7544 u37 37),Z3860,Z3860⟩⟩,⟨⟨(R Z1116 u21 21),Z5603,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2025,(R Z6574 u105 105),Z2025,Z2025⟩,⟨Z3050,(R Z7118 u89 89),Z3050,Z3050⟩,⟨Z4927,(R (R (R Z7725 u54 54) u89 89) u118 118),Z4927,Z4927⟩⟩⟩,⟨⟨⟨Z304,Z5060,Z304,Z304⟩,⟨(R u32 Z1425 32),(R Z5998 u37 37),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2329,(R Z6791 u77 77),Z2329,Z2329⟩,⟨Z3393,(R (R (R Z7370 u37 37) u75 75) u105 105),Z3393,Z3393⟩⟩,⟨⟨Z626,Z5236,Z626,Z626⟩,⟨(R u96 Z1607 96),(R Z6254 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),(R Z6919 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3639,(R (R (R (R Z7469 u54 54) u77 77) u105 105) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5357,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1847,(R Z6420 u37 37),Z1847,Z1847⟩,⟨(R u113 Z2924 113),(R (R Z7015 u37 37) u61 61),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3886,(R Z7589 u37 37),Z3886,Z3886⟩⟩,⟨⟨(R u85 Z1185 85),Z5692,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2064 112),(R (R (R Z6612 u37 37) u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3134,(R Z7137 u37 37),Z3134,Z3134⟩,⟨Z4943,(R Z7751 u105 105),Z4943,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4973,Z7784,(R u1 Z41 1)⟩,⟨(R u96 Z1244 96),Z5760,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2177 74),Z6666,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u55 Z3229 55),(R (R Z7165 u54 54) u118 118),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z354,Z5127,Z354,Z354⟩,⟨(R (R Z1490 u21 21) u61 61),Z6066,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u112 Z2378 112),(R Z6840 u37 37),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3452,(R Z7398 u77 77),Z3452,Z3452⟩⟩,⟨⟨(R Z721 u77 77),Z5264,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1655 96),(R Z6296 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2645,Z6946,Z2645,Z2645⟩,⟨Z3733,(R Z7500 u61 61),Z3733,Z3733⟩⟩,⟨⟨Z1010,Z5391,Z1010,Z1010⟩,⟨Z1924,(R (R Z6506 u89 89) u105 105),Z1924,Z1924⟩,⟨Z2995,(R (R Z7061 u75 75) u105 105),Z2995,Z2995⟩,⟨Z4789,Z7630,Z4789,Z4789⟩⟩⟩,⟨⟨⟨Z187,Z4998,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),Z187⟩,⟨Z1348,Z5833,Z1348,Z1348⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6720 u89 89),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3317,(R (R Z7313 u75 75) u105 105),Z3317,Z3317⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5184,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6126 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),(R (R Z6862 u37 37) u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3506,(R Z7420 u77 77),Z3506,Z3506⟩⟩,⟨⟨(R Z774 u77 77),Z5298,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6332 u54 54) u77 77) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2674,Z6969,Z2674,Z2674⟩,⟨Z3827,(R Z7530 u61 61),Z3827,Z3827⟩⟩,⟨⟨Z1036,Z5537,Z1036,Z1036⟩,⟨(R u55 Z1987 55),(R Z6539 u37 37),(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨Z3032,Z7086,Z3032,Z3032⟩,⟨Z4910,(R (R (R (R Z7707 u37 37) u54 54) u89 89) u118 118),Z4910,Z4910⟩⟩⟩,⟨⟨⟨Z270,Z5030,Z7840,Z270⟩,⟨Z1395,Z5954,Z1395,Z1395⟩,⟨(R u112 Z2273 112),(R Z6769 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R Z7353 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5205,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z6158,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2474 112),(R Z6890 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3595,(R Z7451 u77 77),Z3595,Z3595⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5337,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6382 u54 54) u118 118),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u55 Z2807 55),Z6999,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3866,(R (R Z7551 u61 61) u105 105),Z3866,Z3866⟩⟩,⟨⟨(R u85 Z1124 85),Z5658,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2029 u119 119),(R (R Z6582 u54 54) u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3055,(R Z7122 u89 89),Z3055,Z3055⟩,⟨Z4931,Z7735,Z4931,Z4931⟩⟩⟩,⟨⟨⟨Z314,Z5064,Z314,Z314⟩,⟨(R u32 Z1432 32),(R (R Z6010 u54 54) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2345 u77 77),(R Z6798 u37 37),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3424,(R (R Z7375 u37 37) u75 75),Z3424,Z3424⟩⟩,⟨⟨Z633,Z5242,Z633,Z633⟩,⟨(R u32 Z1629 32),(R (R Z6266 u75 75) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6925 u75 75) u105 105),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3645,(R Z7476 u77 77),Z3645,Z3645⟩⟩,⟨⟨Z967,Z5362,Z967,Z967⟩,⟨Z1854,Z6427,Z1854,Z1854⟩,⟨Z2958,(R Z7020 u105 105),Z2958,Z2958⟩,⟨Z4745,Z7599,Z4745,Z4745⟩⟩,⟨⟨(R Z1199 u119 119),Z5699,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2071 112),(R (R Z6626 u37 37) u61 61),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3152 u117 117),Z7142,(R Z3152 u117 117),(R Z3152 u117 117)⟩,⟨Z4947,Z7756,Z4947,Z4947⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z4978,Z7794,Z152⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5783,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2181 74),(R (R Z6680 u54 54) u118 118),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3260,(R (R Z7293 u75 75) u77 77),Z3260,Z3260⟩⟩,⟨⟨Z360,Z5137,Z360,Z360⟩,⟨Z1519,Z6078,Z1519,Z1519⟩,⟨(R u112 Z2388 112),Z6845,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3460,(R (R Z7403 u37 37) u77 77),Z3460,Z3460⟩⟩,⟨⟨Z737,Z5268,Z737,Z737⟩,⟨Z1712,(R Z6310 u77 77),Z1712,Z1712⟩,⟨(R (R Z2650 u50 50) u51 51),Z6953,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3759,(R Z7516 u89 89),Z3759,Z3759⟩⟩,⟨⟨Z1018,Z5405,Z1018,Z1018⟩,⟨Z1951,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1951,Z1951⟩,⟨Z2999,(R (R Z7067 u61 61) u75 75),Z2999,Z2999⟩,⟨Z4843,(R (R Z7690 u89 89) u105 105),Z4843,Z4843⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5002,(R (R (R Z7818 u54 54) u105 105) u118 118),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1355 u89 89),Z5849,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z6726 u54 54) u118 118),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3321,(R Z7318 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5193,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1557 96),Z6134,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),(R (R Z6868 u61 61) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3530,(R (R Z7435 u77 77) u89 89),Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5303,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R Z6344 u77 77),Z1765,Z1765⟩,⟨Z2678,(R (R Z6984 u37 37) u89 89),Z2678,Z2678⟩,⟨Z3848,(R (R Z7534 u54 54) u118 118),Z3848,Z3848⟩⟩,⟨⟨Z1040,Z5576,Z1040,Z1040⟩,⟨Z2004,Z6548,Z2004,Z2004⟩,⟨Z3041,Z7093,Z3041,Z3041⟩,⟨Z4916,(R (R Z7712 u89 89) u105 105),Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5035,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5974,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z6774 u54 54) u75 75) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3357,(R (R (R Z7357 u54 54) u75 75) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z590,Z5216,Z590,Z590⟩,⟨(R u96 Z1599 96),(R Z6166 u61 61),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z6894 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,(R (R (R Z7456 u54 54) u77 77) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z924,Z5345,Z924,Z924⟩,⟨Z1820,(R Z6398 u61 61),Z1820,Z1820⟩,⟨(R u55 Z2847 55),Z7003,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3875,(R (R Z7559 u54 54) u118 118),Z3875,Z3875⟩⟩,⟨⟨Z1133,Z5671,Z1133,Z1133⟩,⟨(R u48 Z2039 48),Z6594,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,Z7128,Z3078,Z3078⟩,⟨Z4935,(R (R Z7741 u37 37) u105 105),Z4935,Z4935⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5069,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1446 96),(R Z6026 u61 61),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2349 48),Z6804,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3430,(R (R Z7380 u75 75) u105 105),Z3430,Z3430⟩⟩,⟨⟨(R Z640 u9 9),Z5249,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1643 96),(R (R (R Z6273 u54 54) u75 75) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2556 113),(R Z6930 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,(R (R (R Z7481 u54 54) u77 77) u118 118),Z3672,Z3672⟩⟩,⟨⟨(R Z984 u81 81),Z5367,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1859,Z6438,Z1859,Z1859⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7028 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4763,(R Z7606 u37 37),Z4763,Z4763⟩⟩,⟨⟨(R u32 Z1215 32),Z5704,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6634 u54 54) u105 105) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3157 u117 117),(R (R (R Z7147 u37 37) u54 54) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩,⟨Z4951,(R (R (R Z7762 u54 54) u61 61) u118 118),Z4951,Z4951⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z4985,(R (R Z7801 u37 37) u105 105),Z156⟩,⟨Z1309,Z5806,Z1309,Z1309⟩,⟨Z2203,(R (R (R Z6688 u54 54) u61 61) u118 118),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7301 u75 75) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z380,Z5144,Z380,Z380⟩,⟨(R u32 Z1523 32),Z6092,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),(R (R Z6851 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3493,(R Z7409 u77 77),Z3493,Z3493⟩⟩,⟨⟨Z741,Z5274,Z741,Z741⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6322 u77 77) u105 105),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2662,(R Z6958 u61 61),Z2662,Z2662⟩,⟨Z3764,(R (R Z7521 u61 61) u89 89),Z3764,Z3764⟩⟩,⟨⟨Z1024,Z5453,Z1024,Z1024⟩,⟨Z1959,(R Z6526 u89 89),Z1959,Z1959⟩,⟨Z3018,(R Z7073 u77 77),Z3018,Z3018⟩,⟨Z4875,(R (R Z7696 u61 61) u89 89),Z4875,Z4875⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5013,(R (R (R Z7825 u54 54) u105 105) u118 118),(R u1 Z205 1)⟩,⟨Z1370,Z5861,Z1370,Z1370⟩,⟨(R u48 Z2249 48),(R Z6737 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,(R (R (R Z7327 u54 54) u75 75) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u74 Z504 74),Z5197,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1561 96),(R Z6142 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),(R (R Z6875 u54 54) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3555,(R (R (R (R Z7439 u54 54) u77 77) u89 89) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5309,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6358 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u55 (R u53 Z2790 53) 55),(R Z6989 u89 89),(R u55 (R u53 Z2790 53) 55),(R u55 (R u53 Z2790 53) 55)⟩,⟨Z3856,(R (R Z7539 u37 37) u105 105),Z3856,Z3856⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5585,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2016,Z6562,Z2016,Z2016⟩,⟨Z3046,(R (R Z7102 u54 54) u118 118),Z3046,Z3046⟩,⟨Z4923,(R (R (R Z7717 u61 61) u89 89) u105 105),Z4923,Z4923⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5046,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1413,Z5990,Z1413,Z1413⟩,⟨Z2295,(R Z6784 u77 77),Z2295,Z2295⟩,⟨Z3385,(R (R Z7362 u37 37) u75 75),Z3385,Z3385⟩⟩,⟨⟨Z611,Z5223,Z611,Z611⟩,⟨(R u96 Z1603 96),(R Z6240 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),Z6899,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,(R (R Z7462 u37 37) u77 77),Z3620,Z3620⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5349,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1830,Z6410,Z1830,Z1830⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7009 u37 37) u105 105),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3879,(R (R Z7581 u89 89) u105 105),Z3879,Z3879⟩⟩,⟨⟨(R u55 Z1167 55),Z5683,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2048 48),(R Z6606 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3094,(R (R Z7132 u54 54) u118 118),Z3094,Z3094⟩,⟨Z4939,(R Z7746 u37 37),Z4939,Z4939⟩⟩⟩,⟨⟨⟨Z336,Z5074,Z336,Z336⟩,⟨(R u96 Z1456 96),(R Z6043 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2360 48),Z6816,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3436,(R Z7385 u75 75),Z3436,Z3436⟩⟩,⟨⟨Z679,Z5254,Z679,Z679⟩,⟨(R u96 Z1647 96),(R Z6282 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2603 113),(R (R Z6935 u77 77) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3699,(R (R Z7488 u61 61) u77 77),Z3699,Z3699⟩⟩,⟨⟨Z989,Z5375,Z989,Z989⟩,⟨Z1866,(R Z6446 u61 61),Z1866,Z1866⟩,⟨Z2985,(R Z7035 u61 61),Z2985,Z2985⟩,⟨Z4773,(R (R Z7611 u37 37) u61 61),Z4773,Z4773⟩⟩,⟨⟨(R u32 Z1221 32),Z5712,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,(R Z6644 u105 105),Z2136,Z2136⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7152 u105 105),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩,⟨Z4960,(R Z7770 u37 37),Z4960,Z4960⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4970,(R (R (R Z7777 u54 54) u105 105) u118 118),(R u1 Z36 1)⟩,⟨(R u96 Z1238 96),Z5744,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2159 u10 10),(R (R Z6656 u54 54) u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3210 u118 118),(R (R Z7158 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z350 u69 69),Z5097,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1478,(R Z6058 u89 89),Z1478,Z1478⟩,⟨(R u112 Z2375 112),(R Z6833 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3446,(R Z7395 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R Z697 u10 10),Z5261,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),(R (R Z6292 u61 61) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2617 113),(R (R (R Z6941 u54 54) u77 77) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3708,(R Z7494 u105 105),Z3708,Z3708⟩⟩,⟨⟨Z999,Z5381,Z999,Z999⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6501 u37 37) u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2991,(R Z7058 u75 75),Z2991,Z2991⟩,⟨Z4779,(R (R Z7624 u54 54) u118 118),Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4995,(R (R Z7807 u37 37) u61 61),(R Z164 u3 3)⟩,⟨(R Z1328 u10 10),Z5825,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2223,Z6713,Z2223,Z2223⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7310 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z404,Z5160,Z404,Z404⟩,⟨(R u32 Z1534 32),(R Z6110 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z6858 u37 37) u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3501,(R (R Z7416 u77 77) u105 105),Z3501,Z3501⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5286,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1752,(R (R (R Z6329 u54 54) u77 77) u118 118),Z1752,Z1752⟩,⟨Z2671,Z6965,Z2671,Z2671⟩,⟨Z3823,(R (R Z7526 u54 54) u118 118),Z3823,Z3823⟩⟩,⟨⟨Z1030,Z5524,Z1030,Z1030⟩,⟨(R Z1974 u118 118),Z6536,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3026,(R (R Z7081 u61 61) u77 77),Z3026,Z3026⟩,⟨Z4905,(R Z7703 u89 89),Z4905,Z4905⟩⟩⟩,⟨⟨⟨Z262,Z5020,(R (R Z7834 u54 54) u118 118),Z262⟩,⟨Z1377,Z5930,Z1377,Z1377⟩,⟨(R u48 Z2260 48),(R (R Z6743 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,(R (R (R (R Z7348 u54 54) u75 75) u89 89) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z531,Z5202,Z531,Z531⟩,⟨(R u32 Z1576 32),(R (R Z6150 u54 54) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),(R Z6883 u61 61),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3566,(R Z7447 u77 77),Z3566,Z3566⟩⟩,⟨⟨Z900,Z5330,Z900,Z900⟩,⟨(R Z1812 u97 97),(R Z6374 u105 105),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u55 (R u53 Z2801 53) 55),(R Z6994 u105 105),(R u55 (R u53 Z2801 53) 55),(R u55 (R u53 Z2801 53) 55)⟩,⟨Z3861,(R (R Z7545 u37 37) u61 61),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5624,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z2026 u119 119),(R Z6576 u105 105),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3051,(R Z7119 u89 89),Z3051,Z3051⟩,⟨Z4928,(R (R (R (R Z7726 u54 54) u61 61) u89 89) u118 118),Z4928,Z4928⟩⟩⟩,⟨⟨⟨Z308,Z5061,Z308,Z308⟩,⟨(R u32 Z1426 32),(R Z6002 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2335,(R (R Z6792 u61 61) u77 77),Z2335,Z2335⟩,⟨Z3394,(R (R Z7371 u37 37) u75 75),Z3394,Z3394⟩⟩,⟨⟨Z627,Z5237,Z627,Z627⟩,⟨(R u96 Z1608 96),(R Z6256 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2506 113),(R (R Z6921 u75 75) u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,(R (R Z7471 u77 77) u105 105),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5358,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,(R Z6422 u105 105),Z1848,Z1848⟩,⟨(R u113 Z2930 113),(R Z7016 u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4734,Z7591,Z4734,Z4734⟩⟩,⟨⟨(R u85 Z1186 85),Z5694,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2065 112),(R Z6618 u37 37),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3141,(R Z7138 u105 105),Z3141,Z3141⟩,⟨Z4944,(R Z7752 u105 105),Z4944,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4974,(R (R Z7788 u54 54) u118 118),(R u1 Z42 1)⟩,⟨(R u96 Z1245 96),Z5768,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2178 74),Z6668,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3234 u61 61),(R (R (R Z7166 u54 54) u61 61) u118 118),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z356,Z5132,Z356,Z356⟩,⟨(R u85 Z1501 85),(R Z6070 u37 37),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2385 112),(R Z6841 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3454,(R (R Z7400 u77 77) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z724,Z5265,Z724,Z724⟩,⟨(R u96 Z1656 96),(R Z6298 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2646,(R Z6948 u89 89),Z2646,Z2646⟩,⟨Z3735,(R Z7513 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z1015,Z5394,Z1015,Z1015⟩,⟨Z1937,(R (R Z6508 u89 89) u105 105),Z1937,Z1937⟩,⟨Z2996,(R Z7062 u75 75),Z2996,Z2996⟩,⟨Z4793,(R Z7632 u61 61),Z4793,Z4793⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4999,(R Z7815 u37 37),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1349 74),Z5834,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6721,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3318,(R Z7314 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5185,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u96 Z1548 96),(R Z6128 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z6863 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,(R Z7421 u77 77),Z3510,Z3510⟩⟩,⟨⟨(R Z775 u75 75),Z5299,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6338 u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2675,(R Z6970 u61 61),Z2675,Z2675⟩,⟨Z3828,(R Z7531 u37 37),Z3828,Z3828⟩⟩,⟨⟨Z1037,Z5560,Z1037,Z1037⟩,⟨(R u55 Z1994 55),(R Z6542 u105 105),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z3033,(R Z7087 u37 37),Z3033,Z3033⟩,⟨Z4911,(R (R Z7709 u37 37) u89 89),Z4911,Z4911⟩⟩⟩,⟨⟨⟨Z287,Z5031,(R (R Z7846 u54 54) u118 118),Z287⟩,⟨Z1404,Z5958,Z1404,Z1404⟩,⟨(R u112 Z2274 112),(R Z6770 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3341,(R (R Z7354 u37 37) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5207,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z6160,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),Z6891,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3613,(R (R Z7452 u61 61) u77 77),Z3613,Z3613⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5340,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6384 u54 54) u118 118),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u55 (R Z2812 u51 51) 55),(R Z7000 u61 61),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩,⟨Z3868,(R (R Z7552 u54 54) u118 118),Z3868,Z3868⟩⟩,⟨⟨(R u85 Z1126 85),Z5662,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2032 48),(R (R Z6584 u54 54) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3061,(R (R (R Z7123 u54 54) u89 89) u118 118),Z3061,Z3061⟩,⟨Z4932,(R (R Z7736 u54 54) u118 118),Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z316,Z5066,Z316,Z316⟩,⟨(R u96 Z1440 96),(R (R Z6012 u54 54) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z6799 u105 105),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3425,(R (R (R Z7376 u37 37) u61 61) u75 75),Z3425,Z3425⟩⟩,⟨⟨Z634,Z5243,Z634,Z634⟩,⟨(R u32 Z1633 32),(R (R Z6268 u75 75) u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2550 113),(R Z6926 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3647,(R Z7477 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z969,Z5363,Z969,Z969⟩,⟨Z1856,Z6428,Z1856,Z1856⟩,⟨Z2959,(R (R Z7022 u54 54) u118 118),Z2959,Z2959⟩,⟨Z4751,(R (R Z7600 u54 54) u118 118),Z4751,Z4751⟩⟩,⟨⟨(R u32 Z1203 32),Z5701,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R (R Z6628 u37 37) u61 61),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3153 u117 117),(R Z7144 u61 61),(R Z3153 u117 117),(R Z3153 u117 117)⟩,⟨Z4948,Z7757,Z4948,Z4948⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z4979,(R (R Z7797 u37 37) u105 105),Z153⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5785,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2182 74),(R (R Z6682 u54 54) u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3261 u119 119),(R (R (R Z7296 u75 75) u77 77) u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z377,Z5141,Z377,Z377⟩,⟨(R u32 Z1520 32),(R (R Z6082 u54 54) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),Z6846,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R (R Z7404 u77 77) u105 105),Z3465,Z3465⟩⟩,⟨⟨Z738,Z5270,Z738,Z738⟩,⟨Z1727,(R Z6312 u77 77),Z1727,Z1727⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6954 u54 54) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3760,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3760,Z3760⟩⟩,⟨⟨Z1019,Z5407,Z1019,Z1019⟩,⟨Z1954,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1954,Z1954⟩,⟨Z3005,(R Z7068 u77 77),Z3005,Z3005⟩,⟨Z4846,(R Z7691 u89 89),Z4846,Z4846⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5004,(R Z7820 u105 105),(R Z193 u66 66)⟩,⟨Z1360,Z5857,Z1360,Z1360⟩,⟨Z2242,Z6729,Z2242,Z2242⟩,⟨Z3322,(R (R Z7319 u61 61) u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u74 Z497 74),Z5194,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1558 96),Z6136,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3531,(R (R (R Z7436 u37 37) u77 77) u89 89),Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5304,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6346 u61 61) u77 77),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2679,(R (R Z6985 u89 89) u105 105),Z2679,Z2679⟩,⟨Z3852,Z7536,Z3852,Z3852⟩⟩,⟨⟨Z1041,Z5581,Z1041,Z1041⟩,⟨Z2007,(R (R Z6550 u54 54) u118 118),Z2007,Z2007⟩,⟨Z3042,Z7097,Z3042,Z3042⟩,⟨Z4920,(R (R (R (R Z7713 u54 54) u89 89) u105 105) u118 118),Z4920,Z4920⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5036,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5978,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2285 112),(R Z6777 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,(R Z7359 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z591 u10 10),Z5217,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1600 96),(R Z6168 u61 61),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),Z6895,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,(R Z7458 u77 77),Z3617,Z3617⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5346,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1821,(R Z6400 u61 61),Z1821,Z1821⟩,⟨(R Z2866 u54 54),(R (R Z7004 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3876,(R (R (R Z7560 u54 54) u61 61) u118 118),Z3876,Z3876⟩⟩,⟨⟨Z1138,Z5677,Z1138,Z1138⟩,⟨(R u48 Z2044 48),Z6596,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3080,(R Z7129 u37 37),Z3080,Z3080⟩,⟨Z4936,(R Z7742 u37 37),Z4936,Z4936⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5070,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1450 96),Z6030,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),Z6808,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,(R (R Z7381 u75 75) u105 105),Z3432,Z3432⟩⟩,⟨⟨(R Z643 u9 9),Z5250,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1644 96),(R (R (R Z6274 u54 54) u75 75) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2557 113),(R (R Z6931 u61 61) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,(R (R (R (R Z7482 u54 54) u61 61) u77 77) u118 118),Z3675,Z3675⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5368,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1860,Z6440,Z1860,Z1860⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7029 u54 54) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4768,(R (R (R Z7607 u37 37) u54 54) u118 118),Z4768,Z4768⟩⟩,⟨⟨(R u32 Z1216 32),Z5705,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6635 u54 54) u105 105) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R Z7149 u37 37),Z3158,Z3158⟩,⟨Z4952,(R Z7767 u61 61),Z4952,Z4952⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4991,(R (R (R Z7802 u37 37) u61 61) u105 105),Z158⟩,⟨Z1311,Z5813,Z1311,Z1311⟩,⟨Z2204,Z6702,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7302 u54 54) u75 75) u77 77) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z385,Z5145,Z385,Z385⟩,⟨(R u32 Z1530 32),Z6094,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),Z6853,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R (R Z7410 u61 61) u77 77),Z3495,Z3495⟩⟩,⟨⟨Z742,Z5275,Z742,Z742⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6323 u77 77) u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2663,(R Z6960 u89 89),Z2663,Z2663⟩,⟨Z3793,Z7522,Z3793,Z3793⟩⟩,⟨⟨Z1025,Z5459,Z1025,Z1025⟩,⟨Z1963,(R Z6528 u89 89),Z1963,Z1963⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7075 u77 77) u105 105),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4877,(R (R Z7697 u37 37) u89 89),Z4877,Z4877⟩⟩⟩,⟨⟨⟨Z247,Z5014,(R (R (R (R Z7826 u54 54) u61 61) u105 105) u118 118),Z247⟩,⟨Z1372,Z5865,Z1372,Z1372⟩,⟨(R u48 Z2253 48),Z6738,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,(R (R Z7343 u75 75) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5198,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1572,(R Z6144 u105 105),Z1572,Z1572⟩,⟨(R u48 Z2461 48),(R (R Z6876 u54 54) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3559,(R (R Z7441 u77 77) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5317,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z6362,Z1796,Z1796⟩,⟨(R u55 (R u53 Z2791 53) 55),(R Z6990 u89 89),(R u55 (R u53 Z2791 53) 55),(R u55 (R u53 Z2791 53) 55)⟩,⟨Z3857,(R Z7540 u37 37),Z3857,Z3857⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5586,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2018,(R Z6566 u61 61),Z2018,Z2018⟩,⟨Z3047,Z7104,Z3047,Z3047⟩,⟨Z4924,(R (R (R Z7718 u54 54) u89 89) u118 118),Z4924,Z4924⟩⟩⟩,⟨⟨⟨Z300,Z5053,Z300,Z300⟩,⟨(R u32 Z1414 32),Z5992,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2302,(R (R Z6786 u77 77) u105 105),Z2302,Z2302⟩,⟨Z3386,(R (R Z7363 u75 75) u105 105),Z3386,Z3386⟩⟩,⟨⟨(R Z616 u75 75),Z5225,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1604 96),(R Z6242 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R Z6900 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3632,(R (R (R (R Z7463 u37 37) u54 54) u77 77) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z936,Z5353,Z936,Z936⟩,⟨Z1834,Z6414,Z1834,Z1834⟩,⟨(R Z2891 u119 119),(R Z7010 u37 37),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3880,(R Z7582 u89 89),Z3880,Z3880⟩⟩,⟨⟨(R u85 Z1175 85),Z5684,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2050 48),(R (R (R Z6609 u37 37) u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3101,Z7134,Z3101,Z3101⟩,⟨Z4940,(R (R Z7747 u37 37) u61 61),Z4940,Z4940⟩⟩⟩,⟨⟨⟨Z346,Z5077,Z346,Z346⟩,⟨(R u96 Z1457 96),(R Z6044 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2361 48),(R Z6829 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3437,(R Z7386 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z680,Z5255,Z680,Z680⟩,⟨(R u96 Z1648 96),(R Z6284 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2604 113),(R Z6936 u77 77),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3701,(R Z7490 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z990,Z5376,Z990,Z990⟩,⟨Z1868,(R Z6448 u61 61),Z1868,Z1868⟩,⟨Z2987,(R Z7036 u61 61),Z2987,Z2987⟩,⟨Z4774,(R (R (R Z7613 u54 54) u105 105) u118 118),Z4774,Z4774⟩⟩,⟨⟨(R u96 Z1229 96),Z5720,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2138,(R Z6646 u105 105),Z2138,Z2138⟩,⟨(R Z3184 u54 54),(R (R (R Z7153 u54 54) u105 105) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩,⟨Z4966,(R (R (R Z7771 u37 37) u54 54) u118 118),Z4966,Z4966⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4971,(R (R Z7781 u61 61) u105 105),(R u1 Z38 1)⟩,⟨(R u96 Z1241 96),Z5745,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2162 u10 10),Z6662,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3211,Z7161,Z3211,Z3211⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5104,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1488 u21 21) u61 61),Z6062,(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨(R u112 Z2376 112),(R (R (R Z6834 u54 54) u89 89) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3447,(R (R Z7396 u61 61) u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u74 Z714 74),Z5262,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1653 96),(R Z6294 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2626 u119 119),(R Z6943 u77 77),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3710,(R (R Z7496 u54 54) u118 118),Z3710,Z3710⟩⟩,⟨⟨Z1002,Z5389,Z1002,Z1002⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6502 u37 37) u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2993,(R Z7059 u75 75),Z2993,Z2993⟩,⟨Z4786,(R (R Z7625 u54 54) u118 118),Z4786,Z4786⟩⟩⟩,⟨⟨⟨Z185,Z4996,(R (R (R Z7809 u37 37) u54 54) u118 118),Z185⟩,⟨(R Z1333 u10 10),Z5827,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2232,(R Z6716 u77 77),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7311 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z405,Z5164,Z405,Z405⟩,⟨(R u32 Z1535 32),Z6114,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R Z6860 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3503,(R Z7417 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5293,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1755,(R (R (R Z6330 u54 54) u77 77) u118 118),Z1755,Z1755⟩,⟨Z2672,(R (R Z6966 u54 54) u118 118),Z2672,Z2672⟩,⟨Z3824,Z7528,Z3824,Z3824⟩⟩,⟨⟨Z1031,Z5526,Z1031,Z1031⟩,⟨(R Z1976 u118 118),(R Z6537 u37 37),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3030,(R Z7084 u89 89),Z3030,Z3030⟩,⟨Z4907,(R (R (R Z7705 u37 37) u89 89) u105 105),Z4907,Z4907⟩⟩⟩,⟨⟨⟨Z263,Z5028,(R (R Z7835 u54 54) u118 118),Z263⟩,⟨Z1379,(R (R Z5934 u54 54) u118 118),Z1379,Z1379⟩,⟨(R u48 Z2261 48),Z6745,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,(R (R Z7350 u75 75) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5203,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6151 u54 54) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2472 112),(R Z6885 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3589,(R (R (R Z7448 u54 54) u77 77) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5332,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6376 u105 105),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u55 (R u53 Z2802 53) 55),Z6995,(R u55 (R u53 Z2802 53) 55),(R u55 (R u53 Z2802 53) 55)⟩,⟨Z3863,(R (R (R Z7547 u54 54) u105 105) u118 118),Z3863,Z3863⟩⟩,⟨⟨(R Z1121 u54 54),Z5649,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2027 u119 119),Z6578,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3052,(R (R Z7120 u37 37) u89 89),Z3052,Z3052⟩,⟨Z4929,(R Z7733 u37 37),Z4929,Z4929⟩⟩⟩,⟨⟨⟨Z309,Z5062,Z309,Z309⟩,⟨(R u32 Z1430 32),Z6006,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6795 u89 89),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3395,(R (R (R (R Z7372 u37 37) u54 54) u75 75) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z628,Z5239,Z628,Z628⟩,⟨Z1624,(R Z6258 u75 75),Z1624,Z1624⟩,⟨(R u113 Z2508 113),(R Z6922 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3642,(R (R Z7472 u77 77) u105 105),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5359,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R Z6424 u105 105),Z1852,Z1852⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R (R Z7017 u54 54) u105 105) u118 118),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z4735,(R (R Z7592 u54 54) u118 118),Z4735,Z4735⟩⟩,⟨⟨(R u85 Z1188 85),Z5695,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2067 112),(R Z6622 u37 37),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3147,Z7139,Z3147,Z3147⟩,⟨Z4945,(R (R Z7753 u61 61) u105 105),Z4945,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4976,(R (R Z7789 u54 54) u118 118),(R u1 Z45 1)⟩,⟨Z1255,Z5775,Z1255,Z1255⟩,⟨Z2179,(R Z6672 u61 61),Z2179,Z2179⟩,⟨Z3249,Z7170,Z3249,Z3249⟩⟩,⟨⟨Z357,Z5133,Z357,Z357⟩,⟨(R u85 Z1507 85),(R Z6074 u105 105),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2386 112),Z6842,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3455,(R Z7401 u77 77),Z3455,Z3455⟩⟩,⟨⟨Z735,Z5266,Z735,Z735⟩,⟨(R u96 Z1657 96),(R (R Z6306 u77 77) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,Z6949,Z2648,Z2648⟩,⟨Z3756,(R (R Z7514 u37 37) u89 89),Z3756,Z3756⟩⟩,⟨⟨Z1016,Z5397,Z1016,Z1016⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6510 u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2997,(R (R (R Z7063 u54 54) u75 75) u118 118),Z2997,Z2997⟩,⟨Z4814,(R Z7688 u89 89),Z4814,Z4814⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5000,(R (R Z7816 u37 37) u61 61),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z5836,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6722,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3319,(R (R (R Z7315 u54 54) u75 75) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5186,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1549 96),Z6130,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6864 u54 54) u105 105) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,(R (R Z7422 u61 61) u77 77),Z3512,Z3512⟩⟩,⟨⟨Z777,Z5300,Z777,Z777⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6340 u77 77),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2676,(R Z6982 u89 89),Z2676,Z2676⟩,⟨Z3830,(R Z7532 u105 105),Z3830,Z3830⟩⟩,⟨⟨Z1038,Z5573,Z1038,Z1038⟩,⟨(R u55 Z1996 55),(R Z6544 u105 105),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3035,(R Z7088 u105 105),Z3035,Z3035⟩,⟨Z4913,(R (R Z7710 u37 37) u89 89),Z4913,Z4913⟩⟩⟩,⟨⟨⟨Z289,Z5033,(R (R (R Z7847 u54 54) u61 61) u118 118),Z289⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z5966 u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6771 u37 37) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,(R (R Z7355 u75 75) u105 105),Z3351,Z3351⟩⟩,⟨⟨Z565,Z5211,Z565,Z565⟩,⟨(R u32 Z1581 32),Z6162,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),Z6892,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3614,(R (R Z7454 u77 77) u105 105),Z3614,Z3614⟩⟩,⟨⟨Z920,Z5342,Z920,Z920⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨Z2840,(R Z7001 u37 37),Z2840,Z2840⟩,⟨Z3873,Z7555,Z3873,Z3873⟩⟩,⟨⟨(R u85 Z1127 85),Z5666,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2035 48),Z6590,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R Z7125 u89 89),Z3075,Z3075⟩,⟨Z4933,Z7738,Z4933,Z4933⟩⟩⟩,⟨⟨⟨Z320,Z5067,Z320,Z320⟩,⟨(R u96 Z1444 96),Z6018,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6800,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3427,(R (R Z7377 u75 75) u105 105),Z3427,Z3427⟩⟩,⟨⟨Z638,Z5247,Z638,Z638⟩,⟨(R u32 Z1635 32),(R Z6270 u75 75),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2551 113),(R (R (R Z6927 u54 54) u75 75) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,(R (R Z7478 u61 61) u77 77),Z3649,Z3649⟩⟩,⟨⟨Z980,Z5365,Z980,Z980⟩,⟨Z1857,(R (R Z6430 u54 54) u118 118),Z1857,Z1857⟩,⟨Z2962,Z7024,Z2962,Z2962⟩,⟨Z4756,Z7602,Z4756,Z4756⟩⟩,⟨⟨(R u32 Z1209 32),Z5702,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R Z6630 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3155 u117 117),(R (R Z7145 u37 37) u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩,⟨Z4949,(R (R Z7760 u54 54) u118 118),Z4949,Z4949⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z4981,(R (R (R (R Z7798 u37 37) u54 54) u105 105) u118 118),Z154⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5787,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2183 u105 105),(R (R Z6684 u54 54) u118 118),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R Z3262 u119 119),(R (R Z7297 u75 75) u77 77),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z378,Z5142,Z378,Z378⟩,⟨(R u32 Z1521 32),(R (R Z6084 u54 54) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),(R Z6848 u37 37),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,(R Z7405 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z739,Z5271,Z739,Z739⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6314 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6956,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3762,(R Z7519 u89 89),Z3762,Z3762⟩⟩,⟨⟨Z1021,Z5414,Z1021,Z1021⟩,⟨Z1955,(R Z6522 u89 89),Z1955,Z1955⟩,⟨Z3006,(R (R Z7071 u77 77) u89 89),Z3006,Z3006⟩,⟨Z4848,(R (R (R Z7692 u54 54) u89 89) u118 118),Z4848,Z4848⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5006,(R Z7821 u105 105),(R u1 Z195 1)⟩,⟨Z1363,Z5859,Z1363,Z1363⟩,⟨(R u48 Z2243 48),(R Z6732 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3323,(R (R Z7324 u37 37) u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z498 74),Z5195,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1559 96),(R Z6138 u37 37),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),Z6872,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3533,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3533,Z3533⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5305,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6348 u61 61) u77 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2680,(R Z6986 u89 89),Z2680,Z2680⟩,⟨Z3854,Z7537,Z3854,Z3854⟩⟩,⟨⟨(R u85 Z1070 85),Z5582,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2010,(R (R Z6552 u54 54) u118 118),Z2010,Z2010⟩,⟨Z3043,(R Z7100 u105 105),Z3043,Z3043⟩,⟨Z4921,(R (R Z7715 u89 89) u105 105),Z4921,Z4921⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5043,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1411 u75 75),(R Z5986 u89 89),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2286 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3378,(R Z7360 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u74 Z605 74),Z5218,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1601 96),(R (R Z6234 u75 75) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R (R Z6896 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3618,(R Z7459 u77 77),Z3618,Z3618⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5347,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1822,(R Z6406 u89 89),Z1822,Z1822⟩,⟨(R (R Z2887 u118 118) u119 119),Z7006,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3877,Z7564,Z3877,Z3877⟩⟩,⟨⟨(R Z1147 u118 118),Z5679,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2045 48),(R Z6598 u61 61),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3081,(R Z7130 u105 105),Z3081,Z3081⟩,⟨Z4937,(R (R (R Z7743 u37 37) u54 54) u118 118),Z4937,Z4937⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5071,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1451 96),(R Z6038 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2352 48),Z6812,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R (R (R Z7382 u61 61) u75 75) u105 105),Z3433,Z3433⟩⟩,⟨⟨(R Z644 u9 9),Z5252,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1645 96),(R (R (R Z6275 u54 54) u75 75) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2558 113),(R Z6932 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3677,(R Z7486 u77 77),Z3677,Z3677⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5373,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1864,Z6442,Z1864,Z1864⟩,⟨Z2978,(R (R (R Z7030 u54 54) u61 61) u118 118),Z2978,Z2978⟩,⟨Z4771,(R Z7609 u37 37),Z4771,Z4771⟩⟩,⟨⟨(R u32 Z1218 32),Z5706,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6636 u54 54) u105 105) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7150 u37 37),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩,⟨Z4956,(R Z7768 u61 61),Z4956,Z4956⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4992,(R (R (R Z7803 u37 37) u54 54) u118 118),Z159⟩,⟨Z1312,Z5815,Z1312,Z1312⟩,⟨Z2205,Z6704,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7304 u75 75) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z386,Z5146,Z386,Z386⟩,⟨(R u32 Z1531 32),(R Z6098 u61 61),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),Z6854,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R (R Z7412 u77 77) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z748,Z5279,Z748,Z748⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6324 u77 77) u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2664,Z6961,Z2664,Z2664⟩,⟨Z3794,(R Z7523 u37 37),Z3794,Z3794⟩⟩,⟨⟨Z1027,Z5480,Z1027,Z1027⟩,⟨Z1968,(R (R Z6530 u61 61) u89 89),Z1968,Z1968⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7076 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4900,(R Z7699 u89 89),Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z258,Z5015,(R Z7830 u105 105),Z258⟩,⟨Z1374,Z5870,Z1374,Z1374⟩,⟨(R u48 Z2254 48),(R Z6740 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R (R (R Z7345 u37 37) u75 75) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z518,Z5199,Z518,Z518⟩,⟨(R u32 Z1573 32),Z6146,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2463 48),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3560,(R (R Z7442 u77 77) u89 89),Z3560,Z3560⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5319,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1797,Z6364,Z1797,Z1797⟩,⟨(R u55 Z2795 55),(R (R Z6991 u61 61) u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3858,(R (R (R Z7541 u37 37) u54 54) u118 118),Z3858,Z3858⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5592,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,(R Z6570 u37 37),Z2021,Z2021⟩,⟨Z3048,Z7105,Z3048,Z3048⟩,⟨Z4925,(R Z7721 u89 89),Z4925,Z4925⟩⟩⟩,⟨⟨⟨Z302,Z5057,Z302,Z302⟩,⟨(R u32 Z1419 32),Z5994,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2308,(R Z6787 u77 77),Z2308,Z2308⟩,⟨Z3388,(R Z7364 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z621,Z5230,Z621,Z621⟩,⟨(R u96 Z1605 96),(R (R Z6250 u75 75) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),(R (R Z6917 u75 75) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3633,(R (R (R Z7467 u37 37) u61 61) u77 77),Z3633,Z3633⟩⟩,⟨⟨Z941,Z5355,Z941,Z941⟩,⟨Z1845,Z6416,Z1845,Z1845⟩,⟨(R Z2892 u118 118),(R (R (R Z7011 u37 37) u54 54) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3881,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3881,Z3881⟩⟩,⟨⟨(R u85 Z1177 85),Z5686,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2058 112),(R (R (R Z6610 u37 37) u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3103,Z7135,Z3103,Z3103⟩,⟨Z4941,(R Z7748 u105 105),Z4941,Z4941⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5078,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z6046,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2362 48),(R Z6830 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3439,(R (R (R Z7389 u54 54) u75 75) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z692 u10 10),Z5257,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1649 96),(R Z6286 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2605 113),(R Z6937 u77 77),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3703,Z7491,Z3703,Z3703⟩⟩,⟨⟨Z991,Z5377,Z991,Z991⟩,⟨Z1869,(R Z6494 u89 89),Z1869,Z1869⟩,⟨Z2988,(R (R Z7053 u75 75) u77 77),Z2988,Z2988⟩,⟨Z4775,(R Z7615 u105 105),Z4775,Z4775⟩⟩,⟨⟨(R u96 Z1232 96),Z5724,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2141,(R Z6648 u105 105),Z2141,Z2141⟩,⟨Z3190,(R Z7155 u105 105),Z3190,Z3190⟩,⟨Z4967,(R Z7773 u37 37),Z4967,Z4967⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31584 ok31584)
